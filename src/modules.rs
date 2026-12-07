//! Demand-driven module map for project-mode declaration lookup.
//!
//! The crate root is read only when a name is not in the vocabulary of
//! one file. Child modules are registered from `mod` items and parsed
//! when a path enters them. `use` names settle by iterating unresolved
//! imports, including `pub use` chains. A `#[cfg]` that drops a name is
//! reported separately from a name that is not there.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};

use syn::parse::Parser as _;
use syn::{Item, ItemEnum, ItemFn, ItemStruct, Visibility};

/// Modules deeper than this are not expanded. A `#[path]` cycle and a
/// pathological tree both stop here instead of recursing.
const MAX_MODULE_DEPTH: usize = 64;

/// Unresolved-import iterations. A chain that does not settle is left
/// unresolved rather than guessed.
const MAX_IMPORT_ITERS: usize = 64;

/// Where a type or module name resolved, or why it did not.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Resolve {
    /// An enum item. `name` is the item's own identifier.
    Enum { module: usize, name: String },
    /// A struct item. `name` is the item's own identifier.
    Struct { module: usize, name: String },
    /// `#[cfg]` dropped the name, or the predicate could not be evaluated.
    Cfg { path: String },
    /// Both `name.rs` and `name/mod.rs` exist. Neither file is chosen.
    Ambiguous { name: String },
    /// Two items in one module share the name.
    Duplicate { name: String },
    /// The path does not name a visible enum or struct.
    Missing,
}

/// Why a module path is ambiguous: rustc's E0761, without picking a file.
#[must_use]
pub(crate) fn ambiguous_module_reason(name: &str) -> String {
    format!("module `{name}` matches both `{name}.rs` and `{name}/mod.rs`")
}

/// Crate-local declaration index. Owns nothing borrowed from the caller.
///
/// Building the index reads the default feature set from the manifest.
/// The module tree stays unread until [`CrateIndex::module_of`].
pub(crate) struct CrateIndex {
    features: BTreeSet<String>,
    inner: RefCell<Inner>,
}

impl CrateIndex {
    /// Reads enabled features from `root/Cargo.toml`. Missing or
    /// unreadable manifests enable nothing.
    pub(crate) fn new(root: &Path) -> Self {
        let features = read_features(&root.join("Cargo.toml"));
        Self {
            features: features.clone(),
            inner: RefCell::new(Inner {
                root: root.to_path_buf(),
                features,
                modules: Vec::new(),
                owner: HashMap::new(),
                started: false,
            }),
        }
    }

    /// Whether every `#[cfg]` on `attrs` is known to be true.
    ///
    /// File mode does not call this. An unevaluable predicate is not true,
    /// so a project-mode item behind it stays out of the namespace.
    #[must_use]
    pub(crate) fn keeps(&self, attrs: &[syn::Attribute]) -> bool {
        cfg_tri(attrs, &self.features) == Tri::True
    }

    /// The module that owns `file`, loading ancestors until it is registered.
    ///
    /// `None` when `file` is outside the crate module tree (an integration
    /// test, for example). Parsing stops at the file; siblings stay unread.
    pub(crate) fn module_of(&self, file: &Path) -> Option<usize> {
        self.inner.borrow_mut().module_of(file)
    }

    /// Resolves a type path from `module`. `crate`, `self`, and `super` are
    /// the path's own roots. A name that does not settle is [`Resolve::Missing`].
    pub(crate) fn resolve_type(&self, module: usize, segments: &[String]) -> Resolve {
        self.inner.borrow_mut().resolve_type(module, segments)
    }

    /// The enum item `name` in `module`, when that module defines one.
    #[must_use]
    pub(crate) fn clone_enum(&self, module: usize, name: &str) -> Option<ItemEnum> {
        self.inner.borrow().clone_enum(module, name)
    }

    /// The struct item `name` in `module`, when that module defines one.
    #[must_use]
    pub(crate) fn clone_struct(&self, module: usize, name: &str) -> Option<ItemStruct> {
        self.inner.borrow().clone_struct(module, name)
    }

    /// The free function named by `segments`, as seen from `module`.
    ///
    /// The last segment is the function. Earlier segments walk `crate`,
    /// `self`, `super`, and child modules. A `#[cfg]` that drops the
    /// function is [`FnHit::Missing`].
    pub(crate) fn resolve_function(&self, module: usize, segments: &[String]) -> FnHit {
        self.inner.borrow_mut().resolve_function(module, segments)
    }

    /// `use` bindings in `module`, including ones that do not name a type.
    ///
    /// Each pair is the local name and the path segments, function name
    /// included. Globs are omitted.
    #[must_use]
    pub(crate) fn function_imports(&self, module: usize) -> Vec<(String, Vec<String>)> {
        self.inner.borrow().function_imports(module)
    }
}

/// Where a free-function path resolved, or why it did not.
pub(crate) enum FnHit {
    /// A function defined in `module`.
    Found {
        /// Module that defines the function.
        module: usize,
        /// The function item. Boxed so the other variants stay small.
        item: Box<ItemFn>,
    },
    /// The path does not name a free function.
    Missing,
    /// The function exists and is not visible from the caller.
    Hidden,
    /// Two functions in the module share the name.
    Duplicate,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tri {
    True,
    False,
    Unknown,
}

#[derive(Clone)]
enum Vis {
    Inherited,
    Public,
    Crate,
    InPath(Vec<String>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeKind {
    Enum,
    Struct,
}

#[derive(Clone)]
enum ChildKind {
    Module(usize),
    Cfg,
    Ambiguous,
    Missing,
}

struct Child {
    name: String,
    vis: Vis,
    kind: ChildKind,
}

enum ImportState {
    Pending,
    Type {
        module: usize,
        name: String,
        kind: TypeKind,
    },
    Module(usize),
    Missing,
    Cfg {
        path: String,
    },
    Ambiguous {
        name: String,
    },
}

struct Import {
    local: String,
    vis: Vis,
    segments: Vec<String>,
    state: ImportState,
}

struct Glob {
    vis: Vis,
    segments: Vec<String>,
    exhausted: bool,
}

enum TypeBody {
    Enum(ItemEnum),
    Struct(ItemStruct),
}

struct StoredType {
    vis: Vis,
    body: TypeBody,
}

struct StoredFn {
    vis: Vis,
    item: ItemFn,
}

struct Module {
    path: Option<PathBuf>,
    parent: Option<usize>,
    child_dir: PathBuf,
    depth: usize,
    loaded: bool,
    children: Vec<Child>,
    types: Vec<StoredType>,
    functions: Vec<StoredFn>,
    cfg_names: Vec<String>,
    imports: Vec<Import>,
    globs: Vec<Glob>,
}

struct Inner {
    root: PathBuf,
    features: BTreeSet<String>,
    modules: Vec<Module>,
    owner: HashMap<PathBuf, usize>,
    started: bool,
}

enum Walk {
    Type {
        module: usize,
        name: String,
        kind: TypeKind,
    },
    Module(usize),
    Cfg {
        path: String,
    },
    Ambiguous {
        name: String,
    },
    Duplicate {
        name: String,
    },
    Missing,
    Blocked,
}

enum PathAttr {
    None,
    Explicit(String),
    Indeterminate,
}

impl Inner {
    fn module_of(&mut self, file: &Path) -> Option<usize> {
        self.ensure_roots();
        let key = canonical(file);
        if let Some(id) = self.owner.get(&key).copied() {
            self.load(id);
            return Some(id);
        }
        let roots: Vec<usize> = self
            .modules
            .iter()
            .enumerate()
            .filter_map(|(id, module)| module.parent.is_none().then_some(id))
            .collect();
        for root in roots {
            if let Some(id) = self.expand_until(root, &key) {
                self.load(id);
                return Some(id);
            }
        }
        None
    }

    fn resolve_type(&mut self, module: usize, segments: &[String]) -> Resolve {
        if self.modules.get(module).is_none() {
            return Resolve::Missing;
        }
        self.load(module);
        for _ in 0..MAX_IMPORT_ITERS {
            let outcome = self.walk_path(module, segments, module);
            if !matches!(outcome, Walk::Blocked) {
                return finish(outcome);
            }
            if !self.settle_once() {
                return Resolve::Missing;
            }
        }
        Resolve::Missing
    }

    fn clone_enum(&self, module: usize, name: &str) -> Option<ItemEnum> {
        let module = self.modules.get(module)?;
        module.types.iter().find_map(|stored| match &stored.body {
            TypeBody::Enum(item) if item.ident == name => Some(item.clone()),
            TypeBody::Enum(_) | TypeBody::Struct(_) => None,
        })
    }

    fn resolve_function(&mut self, user: usize, segments: &[String]) -> FnHit {
        let Some((name, prefix)) = segments.split_last() else {
            return FnHit::Missing;
        };
        let Some(defined) = self.walk_fn_prefix(user, prefix) else {
            return FnHit::Missing;
        };
        self.load(defined);
        let matches: Vec<(Vis, ItemFn)> = self
            .modules
            .get(defined)
            .map(|module| {
                module
                    .functions
                    .iter()
                    .filter(|function| function.item.sig.ident == name.as_str())
                    .map(|function| (function.vis.clone(), function.item.clone()))
                    .collect()
            })
            .unwrap_or_default();
        let mut matches = matches;
        match matches.len() {
            0 => FnHit::Missing,
            1 => {
                let Some((vis, item)) = matches.pop() else {
                    return FnHit::Missing;
                };
                if self.visible(defined, &vis, user) {
                    FnHit::Found {
                        module: defined,
                        item: Box::new(item),
                    }
                } else {
                    FnHit::Hidden
                }
            }
            _ => FnHit::Duplicate,
        }
    }

    /// Walks `prefix` from `user`. An empty prefix is `user` itself.
    fn walk_fn_prefix(&mut self, user: usize, prefix: &[String]) -> Option<usize> {
        let mut module = user;
        let mut index = 0usize;
        if prefix.first().is_some_and(|segment| segment == "crate") {
            module = self.crate_root(user)?;
            index = 1;
        } else if prefix.first().is_some_and(|segment| segment == "self") {
            index = 1;
        }
        let mut guard = 0usize;
        while prefix.get(index).is_some_and(|segment| segment == "super") {
            if guard > MAX_MODULE_DEPTH {
                return None;
            }
            module = self.modules.get(module)?.parent?;
            index = index.saturating_add(1);
            guard = guard.saturating_add(1);
        }
        while let Some(name) = prefix.get(index) {
            self.load(module);
            module = self.child_module(module, name)?;
            index = index.saturating_add(1);
        }
        Some(module)
    }

    fn function_imports(&self, module: usize) -> Vec<(String, Vec<String>)> {
        self.modules.get(module).map_or_else(Vec::new, |module| {
            module
                .imports
                .iter()
                .map(|import| (import.local.clone(), import.segments.clone()))
                .collect()
        })
    }

    fn clone_struct(&self, module: usize, name: &str) -> Option<ItemStruct> {
        let module = self.modules.get(module)?;
        module.types.iter().find_map(|stored| match &stored.body {
            TypeBody::Struct(item) if item.ident == name => Some(item.clone()),
            TypeBody::Enum(_) | TypeBody::Struct(_) => None,
        })
    }

    fn ensure_roots(&mut self) {
        if self.started {
            return;
        }
        self.started = true;
        for path in root_files(&self.root) {
            self.add_file_module(None, path, 0);
        }
    }

    /// Loads modules under `root` until `key` is registered.
    ///
    /// A module is parsed only to discover its `mod` children. The search
    /// returns as soon as the file is in the map, so sibling files of the
    /// target stay unparsed.
    fn expand_until(&mut self, root: usize, key: &Path) -> Option<usize> {
        let mut queue = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(id) = queue.pop() {
            if !seen.insert(id) {
                continue;
            }
            self.load(id);
            if let Some(found) = self.owner.get(key).copied() {
                return Some(found);
            }
            let children = self.child_ids(id);
            queue.extend(children);
        }
        None
    }

    fn child_ids(&self, id: usize) -> Vec<usize> {
        self.modules.get(id).map_or_else(Vec::new, |module| {
            module
                .children
                .iter()
                .filter_map(|child| match child.kind {
                    ChildKind::Module(child_id) => Some(child_id),
                    ChildKind::Cfg | ChildKind::Ambiguous | ChildKind::Missing => None,
                })
                .collect()
        })
    }

    fn add_file_module(&mut self, parent: Option<usize>, path: PathBuf, depth: usize) -> usize {
        let key = canonical(&path);
        if let Some(existing) = self.owner.get(&key).copied() {
            return existing;
        }
        let child_dir = child_dir_for(&path, parent.is_none());
        let id = self.modules.len();
        self.modules.push(Module {
            path: Some(path),
            parent,
            child_dir,
            depth,
            loaded: false,
            children: Vec::new(),
            types: Vec::new(),
            functions: Vec::new(),
            cfg_names: Vec::new(),
            imports: Vec::new(),
            globs: Vec::new(),
        });
        self.owner.insert(key, id);
        id
    }

    fn load(&mut self, id: usize) {
        let Some(module) = self.modules.get(id) else {
            return;
        };
        if module.loaded {
            return;
        }
        let path = module.path.clone();
        if let Some(module) = self.modules.get_mut(id) {
            module.loaded = true;
        }
        let Some(path) = path else {
            return;
        };
        let Ok(source) = fs::read_to_string(&path) else {
            return;
        };
        let Ok(file) = syn::parse_file(&source) else {
            return;
        };
        self.ingest(id, file.items);
    }

    fn ingest(&mut self, id: usize, items: Vec<Item>) {
        let depth = self.modules.get(id).map_or(0, |module| module.depth);
        for item in items {
            match item {
                Item::Mod(module) => {
                    if depth >= MAX_MODULE_DEPTH {
                        continue;
                    }
                    self.register_mod(id, module);
                }
                Item::Enum(declaration) => self.register_enum(id, declaration),
                Item::Struct(declaration) => self.register_struct(id, declaration),
                Item::Fn(function) => self.register_fn(id, function),
                Item::Use(declaration) => self.register_use(id, &declaration),
                _ => {}
            }
        }
    }

    fn register_enum(&mut self, id: usize, declaration: ItemEnum) {
        let tri = cfg_tri(&declaration.attrs, &self.features);
        let name = declaration.ident.to_string();
        if tri == Tri::True {
            self.push_type(
                id,
                StoredType {
                    vis: parse_vis(&declaration.vis),
                    body: TypeBody::Enum(declaration),
                },
            );
        } else {
            self.push_cfg_name(id, name);
        }
    }

    fn register_fn(&mut self, id: usize, function: ItemFn) {
        if cfg_tri(&function.attrs, &self.features) != Tri::True {
            return;
        }
        let vis = parse_vis(&function.vis);
        self.push_fn(
            id,
            StoredFn {
                vis,
                item: function,
            },
        );
    }

    fn register_struct(&mut self, id: usize, declaration: ItemStruct) {
        let tri = cfg_tri(&declaration.attrs, &self.features);
        let name = declaration.ident.to_string();
        if tri == Tri::True {
            self.push_type(
                id,
                StoredType {
                    vis: parse_vis(&declaration.vis),
                    body: TypeBody::Struct(declaration),
                },
            );
        } else {
            self.push_cfg_name(id, name);
        }
    }

    fn register_use(&mut self, id: usize, item: &syn::ItemUse) {
        let tri = cfg_tri(&item.attrs, &self.features);
        if item.leading_colon.is_some() {
            // `use ::std::...` names another crate. Those types stay in the
            // ordinary vocabulary; recording them would pretend we resolved
            // an external crate.
            if tri != Tri::True {
                self.record_cfg_use(id, &[], &item.tree);
            }
            return;
        }
        if tri != Tri::True {
            self.record_cfg_use(id, &[], &item.tree);
            return;
        }
        let vis = parse_vis(&item.vis);
        self.flatten_use(id, &vis, &[], &item.tree);
    }

    fn register_mod(&mut self, parent: usize, module: syn::ItemMod) {
        let name = module.ident.to_string();
        let vis = parse_vis(&module.vis);
        let tri = cfg_tri(&module.attrs, &self.features);
        if tri != Tri::True {
            self.push_child(
                parent,
                Child {
                    name,
                    vis,
                    kind: ChildKind::Cfg,
                },
            );
            return;
        }
        if let Some((_, items)) = module.content {
            let depth = self
                .modules
                .get(parent)
                .map_or(1, |module| module.depth.saturating_add(1));
            let child_dir = self.modules.get(parent).map_or_else(
                || PathBuf::from(&name),
                |module| module.child_dir.join(&name),
            );
            let id = self.modules.len();
            self.modules.push(Module {
                path: None,
                parent: Some(parent),
                child_dir,
                depth,
                loaded: true,
                children: Vec::new(),
                types: Vec::new(),
                functions: Vec::new(),
                cfg_names: Vec::new(),
                imports: Vec::new(),
                globs: Vec::new(),
            });
            self.push_child(
                parent,
                Child {
                    name,
                    vis,
                    kind: ChildKind::Module(id),
                },
            );
            self.ingest(id, items);
            return;
        }
        match path_attribute(&module.attrs, &self.features) {
            PathAttr::Indeterminate => {
                self.push_child(
                    parent,
                    Child {
                        name,
                        vis,
                        kind: ChildKind::Cfg,
                    },
                );
            }
            PathAttr::None => self.bind_file_child(parent, name, vis, None),
            PathAttr::Explicit(relative) => {
                self.bind_file_child(parent, name, vis, Some(&relative));
            }
        }
    }

    fn bind_file_child(&mut self, parent: usize, name: String, vis: Vis, explicit: Option<&str>) {
        let choice = self.choose_file(parent, &name, explicit);
        let depth = self
            .modules
            .get(parent)
            .map_or(1, |module| module.depth.saturating_add(1));
        let kind = match choice {
            FileChoice::Ambiguous => ChildKind::Ambiguous,
            FileChoice::Missing => ChildKind::Missing,
            FileChoice::Found(path) => {
                let id = self.add_file_module(Some(parent), path, depth);
                ChildKind::Module(id)
            }
        };
        self.push_child(parent, Child { name, vis, kind });
    }

    fn choose_file(&self, parent: usize, name: &str, explicit: Option<&str>) -> FileChoice {
        if let Some(relative) = explicit {
            let asked = PathBuf::from(relative);
            let full = if asked.is_absolute() {
                asked
            } else {
                self.file_dir(parent).join(asked)
            };
            return if full.is_file() {
                FileChoice::Found(full)
            } else {
                FileChoice::Missing
            };
        }
        let Some(dir) = self
            .modules
            .get(parent)
            .map(|module| module.child_dir.clone())
        else {
            return FileChoice::Missing;
        };
        let sibling = dir.join(format!("{name}.rs"));
        let nested = dir.join(name).join("mod.rs");
        match (sibling.is_file(), nested.is_file()) {
            (true, true) => FileChoice::Ambiguous,
            (true, false) => FileChoice::Found(sibling),
            (false, true) => FileChoice::Found(nested),
            (false, false) => FileChoice::Missing,
        }
    }

    /// Directory of the nearest file module. `#[path]` is relative to the
    /// file that contains the `mod` item, which for an inline module is
    /// the file that contains the inline item.
    fn file_dir(&self, mut id: usize) -> PathBuf {
        let mut guard = 0;
        loop {
            if guard > MAX_MODULE_DEPTH {
                break;
            }
            if let Some(module) = self.modules.get(id)
                && let Some(path) = &module.path
            {
                return path
                    .parent()
                    .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
            }
            let Some(parent) = self.modules.get(id).and_then(|module| module.parent) else {
                break;
            };
            id = parent;
            guard = guard.saturating_add(1);
        }
        PathBuf::from(".")
    }

    fn flatten_use(&mut self, module: usize, vis: &Vis, prefix: &[String], tree: &syn::UseTree) {
        match tree {
            syn::UseTree::Path(path) => {
                let mut next = prefix.to_vec();
                next.push(path.ident.to_string());
                self.flatten_use(module, vis, &next, &path.tree);
            }
            syn::UseTree::Name(name) => {
                if name.ident == "self" {
                    let Some(local) = prefix.last().cloned() else {
                        return;
                    };
                    self.push_import(
                        module,
                        Import {
                            local,
                            vis: vis.clone(),
                            segments: prefix.to_vec(),
                            state: ImportState::Pending,
                        },
                    );
                } else {
                    let mut segments = prefix.to_vec();
                    segments.push(name.ident.to_string());
                    self.push_import(
                        module,
                        Import {
                            local: name.ident.to_string(),
                            vis: vis.clone(),
                            segments,
                            state: ImportState::Pending,
                        },
                    );
                }
            }
            syn::UseTree::Rename(name) => {
                let mut segments = prefix.to_vec();
                segments.push(name.ident.to_string());
                self.push_import(
                    module,
                    Import {
                        local: name.rename.to_string(),
                        vis: vis.clone(),
                        segments,
                        state: ImportState::Pending,
                    },
                );
            }
            syn::UseTree::Glob(_) => {
                self.push_glob(
                    module,
                    Glob {
                        vis: vis.clone(),
                        segments: prefix.to_vec(),
                        exhausted: false,
                    },
                );
            }
            syn::UseTree::Group(group) => {
                for item in &group.items {
                    self.flatten_use(module, vis, prefix, item);
                }
            }
        }
    }

    /// Records the local names of a `use` that cfg removed.
    ///
    /// A glob is not expanded: a disabled `use path::*` must not make
    /// every missing name look cfg-gated.
    fn record_cfg_use(&mut self, module: usize, prefix: &[String], tree: &syn::UseTree) {
        match tree {
            syn::UseTree::Path(path) => {
                let mut next = prefix.to_vec();
                next.push(path.ident.to_string());
                self.record_cfg_use(module, &next, &path.tree);
            }
            syn::UseTree::Name(name) => {
                if name.ident == "self" {
                    if let Some(local) = prefix.last() {
                        self.push_cfg_name(module, local.clone());
                    }
                } else {
                    self.push_cfg_name(module, name.ident.to_string());
                }
            }
            syn::UseTree::Rename(name) => {
                self.push_cfg_name(module, name.rename.to_string());
            }
            syn::UseTree::Glob(_) => {}
            syn::UseTree::Group(group) => {
                for item in &group.items {
                    self.record_cfg_use(module, prefix, item);
                }
            }
        }
    }

    fn settle_once(&mut self) -> bool {
        let mut progress = false;
        let module_count = self.modules.len();
        for id in 0..module_count {
            let pending: Vec<usize> = self
                .modules
                .get(id)
                .map(|module| {
                    module
                        .imports
                        .iter()
                        .enumerate()
                        .filter_map(|(index, import)| {
                            matches!(import.state, ImportState::Pending).then_some(index)
                        })
                        .collect()
                })
                .unwrap_or_default();
            for index in pending {
                let segments = self
                    .modules
                    .get(id)
                    .and_then(|module| module.imports.get(index))
                    .map(|import| import.segments.clone())
                    .unwrap_or_default();
                let outcome = self.walk_path(id, &segments, id);
                let Some(state) = import_state(&outcome) else {
                    continue;
                };
                if let Some(import) = self
                    .modules
                    .get_mut(id)
                    .and_then(|module| module.imports.get_mut(index))
                {
                    import.state = state;
                    progress = true;
                }
            }
        }
        let module_count = self.modules.len();
        for id in 0..module_count {
            if self.expand_globs(id) {
                progress = true;
            }
        }
        progress
    }

    fn expand_globs(&mut self, module: usize) -> bool {
        let count = self.modules.get(module).map_or(0, |item| item.globs.len());
        let mut progress = false;
        for index in 0..count {
            let exhausted = self
                .modules
                .get(module)
                .and_then(|item| item.globs.get(index))
                .is_some_and(|glob| glob.exhausted);
            if exhausted {
                continue;
            }
            let segments = self
                .modules
                .get(module)
                .and_then(|item| item.globs.get(index))
                .map(|glob| glob.segments.clone())
                .unwrap_or_default();
            let vis = self
                .modules
                .get(module)
                .and_then(|item| item.globs.get(index))
                .map_or(Vis::Inherited, |glob| glob.vis.clone());
            match self.walk_path(module, &segments, module) {
                Walk::Blocked => {}
                Walk::Module(target) if target == module => {
                    self.exhaust_glob(module, index);
                    progress = true;
                }
                Walk::Module(target) => {
                    if self.import_visible(module, target, &vis) {
                        progress = true;
                    }
                    if self.glob_target_stable(target) {
                        self.exhaust_glob(module, index);
                        progress = true;
                    }
                }
                Walk::Type { .. }
                | Walk::Cfg { .. }
                | Walk::Ambiguous { .. }
                | Walk::Duplicate { .. }
                | Walk::Missing => {
                    self.exhaust_glob(module, index);
                    progress = true;
                }
            }
        }
        progress
    }

    fn exhaust_glob(&mut self, module: usize, index: usize) {
        if let Some(glob) = self
            .modules
            .get_mut(module)
            .and_then(|item| item.globs.get_mut(index))
        {
            glob.exhausted = true;
        }
    }

    fn glob_target_stable(&self, target: usize) -> bool {
        let Some(module) = self.modules.get(target) else {
            return true;
        };
        if !module.loaded {
            return false;
        }
        let imports_settled = module
            .imports
            .iter()
            .all(|import| !matches!(import.state, ImportState::Pending));
        let globs_done = module.globs.iter().all(|glob| glob.exhausted);
        imports_settled && globs_done
    }

    fn import_visible(&mut self, importer: usize, target: usize, vis: &Vis) -> bool {
        self.load(target);
        let mut additions = Vec::new();
        let children: Vec<(String, Vis, ChildKind)> = self
            .modules
            .get(target)
            .map(|module| {
                module
                    .children
                    .iter()
                    .map(|child| (child.name.clone(), child.vis.clone(), child.kind.clone()))
                    .collect()
            })
            .unwrap_or_default();
        for (name, child_vis, kind) in children {
            if !self.visible(target, &child_vis, importer) || self.name_taken(importer, &name) {
                continue;
            }
            if let ChildKind::Module(id) = kind {
                additions.push(resolved_module(name, vis.clone(), id));
            }
        }
        let types: Vec<(String, Vis, TypeKind)> = self
            .modules
            .get(target)
            .map(|module| {
                module
                    .types
                    .iter()
                    .map(|stored| {
                        let (name, kind) = match &stored.body {
                            TypeBody::Enum(item) => (item.ident.to_string(), TypeKind::Enum),
                            TypeBody::Struct(item) => (item.ident.to_string(), TypeKind::Struct),
                        };
                        (name, stored.vis.clone(), kind)
                    })
                    .collect()
            })
            .unwrap_or_default();
        for (name, type_vis, kind) in types {
            if !self.visible(target, &type_vis, importer) || self.name_taken(importer, &name) {
                continue;
            }
            additions.push(resolved_type(name.clone(), vis.clone(), target, name, kind));
        }
        let reexports = self.reexports(target, importer, vis);
        additions.extend(reexports);
        let mut added = false;
        for import in additions {
            if self.name_taken(importer, &import.local) {
                continue;
            }
            self.push_import(importer, import);
            added = true;
        }
        added
    }

    fn reexports(&self, target: usize, importer: usize, glob_vis: &Vis) -> Vec<Import> {
        let snapshot: Vec<(String, Vis, ImportState)> = self
            .modules
            .get(target)
            .map(|module| {
                module
                    .imports
                    .iter()
                    .map(|import| {
                        (
                            import.local.clone(),
                            import.vis.clone(),
                            snapshot(&import.state),
                        )
                    })
                    .collect()
            })
            .unwrap_or_default();
        let mut out = Vec::new();
        for (local, vis, state) in snapshot {
            if !self.visible_borrowed(target, &vis, importer) || self.name_taken(importer, &local) {
                continue;
            }
            let state = match state {
                ImportState::Type { module, name, kind } => {
                    ImportState::Type { module, name, kind }
                }
                ImportState::Module(id) => ImportState::Module(id),
                ImportState::Cfg { path } => ImportState::Cfg { path },
                ImportState::Pending | ImportState::Missing | ImportState::Ambiguous { .. } => {
                    continue;
                }
            };
            out.push(Import {
                local,
                vis: glob_vis.clone(),
                segments: Vec::new(),
                state,
            });
        }
        out
    }

    fn name_taken(&self, module: usize, name: &str) -> bool {
        let Some(item) = self.modules.get(module) else {
            return false;
        };
        item.children.iter().any(|child| child.name == name)
            || item
                .types
                .iter()
                .any(|stored| type_name(&stored.body) == name)
            || item.cfg_names.iter().any(|found| found == name)
            || item.imports.iter().any(|import| import.local == name)
    }

    fn walk_path(&mut self, from: usize, segments: &[String], user: usize) -> Walk {
        if segments.is_empty() {
            return Walk::Missing;
        }
        let Some((start, rest)) = self.anchor(from, segments) else {
            return Walk::Missing;
        };
        if rest.is_empty() {
            return Walk::Module(start);
        }
        self.walk_in(start, &rest, user)
    }

    /// `crate` / `self` / leading `super` move the start module. Other
    /// paths stay relative to `from`.
    fn anchor(&self, from: usize, segments: &[String]) -> Option<(usize, Vec<String>)> {
        let first = segments.first()?;
        if first == "crate" {
            let root = self.crate_root(from)?;
            return Some((root, slice_from(segments, 1)));
        }
        if first == "self" {
            return Some((from, slice_from(segments, 1)));
        }
        if first == "super" {
            let mut module = from;
            let mut index = 0;
            while segments
                .get(index)
                .is_some_and(|segment| segment == "super")
            {
                module = self.modules.get(module)?.parent?;
                index = index.saturating_add(1);
            }
            return Some((module, slice_from(segments, index)));
        }
        Some((from, segments.to_vec()))
    }

    fn walk_in(&mut self, module: usize, segments: &[String], user: usize) -> Walk {
        self.load(module);
        let Some(first) = segments.first() else {
            return Walk::Module(module);
        };
        let tail = slice_from(segments, 1);
        if let Some(outcome) = self.walk_child(module, first, &tail, user) {
            return outcome;
        }
        if tail.is_empty()
            && let Some(outcome) = self.local_type(module, first, user)
        {
            return outcome;
        }
        if tail.is_empty() && self.cfg_has(module, first) {
            return Walk::Cfg {
                path: first.clone(),
            };
        }
        if let Some(outcome) = self.walk_import(module, first, &tail, user) {
            return outcome;
        }
        if self.glob_might(module) {
            return Walk::Blocked;
        }
        Walk::Missing
    }

    fn walk_child(
        &mut self,
        module: usize,
        name: &str,
        tail: &[String],
        user: usize,
    ) -> Option<Walk> {
        let child = self.modules.get(module).and_then(|item| {
            item.children
                .iter()
                .find(|child| child.name == name)
                .map(|child| (child.vis.clone(), child.kind.clone()))
        })?;
        let (vis, kind) = child;
        let path = join_path(name, tail);
        match kind {
            ChildKind::Cfg => Some(Walk::Cfg { path }),
            ChildKind::Ambiguous => Some(Walk::Ambiguous {
                name: name.to_owned(),
            }),
            ChildKind::Missing => Some(Walk::Missing),
            ChildKind::Module(id) => {
                if !self.visible(module, &vis, user) {
                    return Some(Walk::Missing);
                }
                if tail.is_empty() {
                    Some(Walk::Module(id))
                } else {
                    Some(self.walk_in(id, tail, user))
                }
            }
        }
    }

    fn local_type(&mut self, module: usize, name: &str, user: usize) -> Option<Walk> {
        let found: Vec<(Vis, TypeKind, String)> = self
            .modules
            .get(module)
            .map(|item| {
                item.types
                    .iter()
                    .filter_map(|stored| {
                        let (item_name, kind) = match &stored.body {
                            TypeBody::Enum(declaration) => {
                                (declaration.ident.to_string(), TypeKind::Enum)
                            }
                            TypeBody::Struct(declaration) => {
                                (declaration.ident.to_string(), TypeKind::Struct)
                            }
                        };
                        (item_name == name).then_some((stored.vis.clone(), kind, item_name))
                    })
                    .collect()
            })
            .unwrap_or_default();
        let visible: Vec<(TypeKind, String)> = found
            .into_iter()
            .filter(|(vis, _, _)| self.visible(module, vis, user))
            .map(|(_, kind, item_name)| (kind, item_name))
            .collect();
        match visible.as_slice() {
            [] => None,
            [_] => {
                let (kind, item_name) = visible
                    .first()
                    .map(|(kind, item_name)| (*kind, item_name.clone()))?;
                Some(Walk::Type {
                    module,
                    name: item_name,
                    kind,
                })
            }
            _ => Some(Walk::Duplicate {
                name: name.to_owned(),
            }),
        }
    }

    fn walk_import(
        &mut self,
        module: usize,
        name: &str,
        tail: &[String],
        user: usize,
    ) -> Option<Walk> {
        let found = self.modules.get(module).and_then(|item| {
            item.imports
                .iter()
                .find(|import| import.local == name)
                .map(|import| (import.vis.clone(), snapshot(&import.state)))
        })?;
        let (vis, state) = found;
        if !self.visible(module, &vis, user) {
            return Some(Walk::Missing);
        }
        Some(match state {
            ImportState::Pending => Walk::Blocked,
            ImportState::Missing => Walk::Missing,
            ImportState::Cfg { path } => Walk::Cfg {
                path: join_owned(&path, tail),
            },
            ImportState::Ambiguous { name } => Walk::Ambiguous { name },
            ImportState::Module(id) => {
                if tail.is_empty() {
                    Walk::Module(id)
                } else {
                    self.walk_in(id, tail, user)
                }
            }
            ImportState::Type {
                module: defined,
                name: item_name,
                kind,
            } => {
                if tail.is_empty() {
                    Walk::Type {
                        module: defined,
                        name: item_name,
                        kind,
                    }
                } else {
                    // `Type::Variant` is a value path. The type resolver
                    // stops at the type.
                    Walk::Missing
                }
            }
        })
    }

    fn glob_might(&self, module: usize) -> bool {
        self.modules
            .get(module)
            .is_some_and(|item| item.globs.iter().any(|glob| !glob.exhausted))
    }

    fn cfg_has(&self, module: usize, name: &str) -> bool {
        self.modules
            .get(module)
            .is_some_and(|item| item.cfg_names.iter().any(|found| found == name))
    }

    fn visible(&mut self, defined_in: usize, vis: &Vis, user: usize) -> bool {
        match vis {
            Vis::Public | Vis::Crate => true,
            Vis::Inherited => user == defined_in || self.is_descendant(user, defined_in),
            Vis::InPath(path) => {
                let Some(target) = self.resolve_vis_path(defined_in, path) else {
                    return false;
                };
                user == target || self.is_descendant(user, target)
            }
        }
    }

    fn visible_borrowed(&self, defined_in: usize, vis: &Vis, user: usize) -> bool {
        match vis {
            Vis::Public | Vis::Crate => true,
            Vis::Inherited => user == defined_in || self.is_descendant(user, defined_in),
            // `pub(in path)` on a glob target is resolved by the mutating
            // check. Reexports copied here are `pub` in the fixtures; an
            // unexpanded restriction is not treated as visible.
            Vis::InPath(_) => false,
        }
    }

    fn resolve_vis_path(&mut self, from: usize, path: &[String]) -> Option<usize> {
        if path.is_empty() {
            return None;
        }
        let mut index = 0;
        let mut module = from;
        if path.first().is_some_and(|segment| segment == "crate") {
            module = self.crate_root(from)?;
            index = 1;
        } else if path.first().is_some_and(|segment| segment == "self") {
            index = 1;
        }
        while path.get(index).is_some_and(|segment| segment == "super") {
            module = self.modules.get(module)?.parent?;
            index = index.saturating_add(1);
        }
        while let Some(name) = path.get(index) {
            self.load(module);
            module = self.child_module(module, name)?;
            index = index.saturating_add(1);
        }
        Some(module)
    }

    fn child_module(&self, module: usize, name: &str) -> Option<usize> {
        self.modules.get(module).and_then(|item| {
            item.children.iter().find_map(|child| {
                if child.name != name {
                    return None;
                }
                match child.kind {
                    ChildKind::Module(id) => Some(id),
                    ChildKind::Cfg | ChildKind::Ambiguous | ChildKind::Missing => None,
                }
            })
        })
    }

    fn is_descendant(&self, mut user: usize, ancestor: usize) -> bool {
        let mut guard = 0;
        while guard <= MAX_MODULE_DEPTH {
            let Some(parent) = self.modules.get(user).and_then(|module| module.parent) else {
                return false;
            };
            if parent == ancestor {
                return true;
            }
            user = parent;
            guard = guard.saturating_add(1);
        }
        false
    }

    fn crate_root(&self, mut module: usize) -> Option<usize> {
        let mut guard = 0;
        loop {
            if guard > MAX_MODULE_DEPTH {
                return None;
            }
            match self.modules.get(module).and_then(|item| item.parent) {
                Some(parent) => module = parent,
                None => return Some(module),
            }
            guard = guard.saturating_add(1);
        }
    }

    fn push_child(&mut self, module: usize, child: Child) {
        if let Some(item) = self.modules.get_mut(module) {
            item.children.push(child);
        }
    }

    fn push_type(&mut self, module: usize, stored: StoredType) {
        if let Some(item) = self.modules.get_mut(module) {
            item.types.push(stored);
        }
    }

    fn push_fn(&mut self, module: usize, function: StoredFn) {
        if let Some(item) = self.modules.get_mut(module) {
            item.functions.push(function);
        }
    }

    fn push_cfg_name(&mut self, module: usize, name: String) {
        if let Some(item) = self.modules.get_mut(module) {
            item.cfg_names.push(name);
        }
    }

    fn push_import(&mut self, module: usize, import: Import) {
        if let Some(item) = self.modules.get_mut(module) {
            item.imports.push(import);
        }
    }

    fn push_glob(&mut self, module: usize, glob: Glob) {
        if let Some(item) = self.modules.get_mut(module) {
            item.globs.push(glob);
        }
    }
}

enum FileChoice {
    Found(PathBuf),
    Ambiguous,
    Missing,
}

fn finish(outcome: Walk) -> Resolve {
    match outcome {
        Walk::Type {
            module,
            name,
            kind: TypeKind::Enum,
        } => Resolve::Enum { module, name },
        Walk::Type {
            module,
            name,
            kind: TypeKind::Struct,
        } => Resolve::Struct { module, name },
        Walk::Cfg { path } => Resolve::Cfg { path },
        Walk::Ambiguous { name } => Resolve::Ambiguous { name },
        Walk::Duplicate { name } => Resolve::Duplicate { name },
        Walk::Module(_) | Walk::Missing | Walk::Blocked => Resolve::Missing,
    }
}

fn import_state(outcome: &Walk) -> Option<ImportState> {
    Some(match outcome {
        Walk::Blocked => return None,
        Walk::Type { module, name, kind } => ImportState::Type {
            module: *module,
            name: name.clone(),
            kind: *kind,
        },
        Walk::Module(id) => ImportState::Module(*id),
        Walk::Cfg { path } => ImportState::Cfg { path: path.clone() },
        Walk::Ambiguous { name } => ImportState::Ambiguous { name: name.clone() },
        Walk::Duplicate { .. } | Walk::Missing => ImportState::Missing,
    })
}

fn snapshot(state: &ImportState) -> ImportState {
    match state {
        ImportState::Pending => ImportState::Pending,
        ImportState::Type { module, name, kind } => ImportState::Type {
            module: *module,
            name: name.clone(),
            kind: *kind,
        },
        ImportState::Module(id) => ImportState::Module(*id),
        ImportState::Missing => ImportState::Missing,
        ImportState::Cfg { path } => ImportState::Cfg { path: path.clone() },
        ImportState::Ambiguous { name } => ImportState::Ambiguous { name: name.clone() },
    }
}

fn resolved_module(local: String, vis: Vis, id: usize) -> Import {
    Import {
        local,
        vis,
        segments: Vec::new(),
        state: ImportState::Module(id),
    }
}

fn resolved_type(local: String, vis: Vis, module: usize, name: String, kind: TypeKind) -> Import {
    Import {
        local,
        vis,
        segments: Vec::new(),
        state: ImportState::Type { module, name, kind },
    }
}

fn type_name(body: &TypeBody) -> String {
    match body {
        TypeBody::Enum(item) => item.ident.to_string(),
        TypeBody::Struct(item) => item.ident.to_string(),
    }
}

fn join_path(first: &str, tail: &[String]) -> String {
    if tail.is_empty() {
        first.to_owned()
    } else {
        format!("{first}::{}", tail.join("::"))
    }
}

fn join_owned(prefix: &str, tail: &[String]) -> String {
    if tail.is_empty() {
        prefix.to_owned()
    } else {
        format!("{prefix}::{}", tail.join("::"))
    }
}

fn canonical(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// Crate roots use the directory that contains the root file.
/// `foo.rs` uses `foo/`. `mod.rs` uses the directory that contains it.
fn child_dir_for(path: &Path, crate_root: bool) -> PathBuf {
    let parent = path
        .parent()
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
    let mod_rs = path.file_name().is_some_and(|name| name == "mod.rs");
    if crate_root || mod_rs {
        parent
    } else {
        path.with_extension("")
    }
}

fn root_files(root: &Path) -> Vec<PathBuf> {
    let src = root.join("src");
    let mut files = Vec::new();
    for name in ["lib.rs", "main.rs"] {
        let path = src.join(name);
        if path.is_file() {
            files.push(path);
        }
    }
    let bin = src.join("bin");
    let Ok(entries) = fs::read_dir(&bin) else {
        return files;
    };
    let mut bins: Vec<PathBuf> = entries
        .filter_map(|entry| entry.ok().map(|item| item.path()))
        .filter(|path| path.extension().is_some_and(|ext| ext == "rs"))
        .collect();
    bins.sort();
    files.extend(bins);
    files
}

fn parse_vis(vis: &Visibility) -> Vis {
    match vis {
        Visibility::Public(_) => Vis::Public,
        Visibility::Inherited => Vis::Inherited,
        Visibility::Restricted(restricted) => {
            let segments: Vec<String> = restricted
                .path
                .segments
                .iter()
                .map(|segment| segment.ident.to_string())
                .collect();
            if restricted.in_token.is_none()
                && segments.len() == 1
                && segments.first().is_some_and(|segment| segment == "crate")
            {
                Vis::Crate
            } else {
                Vis::InPath(segments)
            }
        }
    }
}

fn cfg_tri(attrs: &[syn::Attribute], features: &BTreeSet<String>) -> Tri {
    let mut acc = Tri::True;
    for attr in attrs {
        if attr.path().is_ident("cfg") {
            let syn::Meta::List(list) = &attr.meta else {
                acc = and(acc, Tri::Unknown);
                continue;
            };
            let parsed = syn::parse2::<syn::Meta>(list.tokens.clone())
                .map_or(Tri::Unknown, |meta| eval_meta(&meta, features));
            acc = and(acc, parsed);
        } else if attr.path().is_ident("cfg_attr") {
            acc = and(acc, cfg_attr_tri(attr, features));
        }
    }
    acc
}

/// `#[cfg_attr(pred, cfg(...))]` applies the inner cfg when `pred` is known.
/// An unknown predicate that carries a cfg leaves the item indeterminate.
fn cfg_attr_tri(attr: &syn::Attribute, features: &BTreeSet<String>) -> Tri {
    let Some((predicate, metas)) = split_cfg_attr(attr) else {
        return Tri::Unknown;
    };
    let inner = fold_cfg_metas(&metas, features);
    match eval_meta(&predicate, features) {
        Tri::True => inner,
        Tri::False => Tri::True,
        Tri::Unknown => {
            if inner == Tri::True && !metas.iter().any(|meta| meta.path().is_ident("cfg")) {
                Tri::True
            } else {
                Tri::Unknown
            }
        }
    }
}

fn fold_cfg_metas(metas: &[syn::Meta], features: &BTreeSet<String>) -> Tri {
    let mut acc = Tri::True;
    for meta in metas {
        if meta.path().is_ident("cfg") {
            let syn::Meta::List(list) = meta else {
                acc = and(acc, Tri::Unknown);
                continue;
            };
            let parsed = syn::parse2::<syn::Meta>(list.tokens.clone())
                .map_or(Tri::Unknown, |inner| eval_meta(&inner, features));
            acc = and(acc, parsed);
        }
    }
    acc
}

fn path_attribute(attrs: &[syn::Attribute], features: &BTreeSet<String>) -> PathAttr {
    let mut found = PathAttr::None;
    for attr in attrs {
        if attr.path().is_ident("path") {
            if let Some(value) = name_value_string(attr) {
                found = PathAttr::Explicit(value);
            }
        } else if attr.path().is_ident("cfg_attr") {
            match cfg_attr_path(attr, features) {
                CfgPath::Absent => {}
                CfgPath::Path(value) => found = PathAttr::Explicit(value),
                CfgPath::Unknown => return PathAttr::Indeterminate,
            }
        }
    }
    found
}

enum CfgPath {
    Absent,
    Path(String),
    Unknown,
}

fn cfg_attr_path(attr: &syn::Attribute, features: &BTreeSet<String>) -> CfgPath {
    let Some((predicate, metas)) = split_cfg_attr(attr) else {
        return CfgPath::Unknown;
    };
    let path = metas.iter().find_map(meta_path_string);
    if path.is_none() {
        return CfgPath::Absent;
    }
    match eval_meta(&predicate, features) {
        Tri::True => path.map_or(CfgPath::Absent, CfgPath::Path),
        Tri::False => CfgPath::Absent,
        Tri::Unknown => CfgPath::Unknown,
    }
}

/// `cfg_attr(pred, meta, ...)` is a predicate followed by nested metas.
fn split_cfg_attr(attr: &syn::Attribute) -> Option<(syn::Meta, Vec<syn::Meta>)> {
    let syn::Meta::List(list) = &attr.meta else {
        return None;
    };
    let parsed = syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated
        .parse2(list.tokens.clone())
        .ok()?;
    let mut metas = parsed.into_iter();
    let predicate = metas.next()?;
    Some((predicate, metas.collect()))
}

fn meta_path_string(meta: &syn::Meta) -> Option<String> {
    let syn::Meta::NameValue(name) = meta else {
        return None;
    };
    if !name.path.is_ident("path") {
        return None;
    }
    expr_string(&name.value)
}

fn name_value_string(attr: &syn::Attribute) -> Option<String> {
    let syn::Meta::NameValue(name) = &attr.meta else {
        return None;
    };
    expr_string(&name.value)
}

fn expr_string(expr: &syn::Expr) -> Option<String> {
    let syn::Expr::Lit(literal) = expr else {
        return None;
    };
    let syn::Lit::Str(value) = &literal.lit else {
        return None;
    };
    Some(value.value())
}

fn eval_meta(meta: &syn::Meta, features: &BTreeSet<String>) -> Tri {
    match meta {
        syn::Meta::Path(path) => {
            let Some(ident) = path.get_ident() else {
                return Tri::Unknown;
            };
            eval_pred(&ident.to_string(), None, features)
        }
        syn::Meta::NameValue(name) => {
            let Some(ident) = name.path.get_ident() else {
                return Tri::Unknown;
            };
            let Some(value) = expr_string(&name.value) else {
                return Tri::Unknown;
            };
            eval_pred(&ident.to_string(), Some(&value), features)
        }
        syn::Meta::List(list) => {
            let Some(ident) = list.path.get_ident() else {
                return Tri::Unknown;
            };
            let nested = syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated
                .parse2(list.tokens.clone())
                .map(|items| items.into_iter().collect::<Vec<_>>())
                .unwrap_or_default();
            match ident.to_string().as_str() {
                "not" => {
                    let [one] = nested.as_slice() else {
                        return Tri::Unknown;
                    };
                    match eval_meta(one, features) {
                        Tri::True => Tri::False,
                        Tri::False => Tri::True,
                        Tri::Unknown => Tri::Unknown,
                    }
                }
                "all" => fold_all(&nested, features),
                "any" => fold_any(&nested, features),
                _ => Tri::Unknown,
            }
        }
    }
}

fn fold_all(metas: &[syn::Meta], features: &BTreeSet<String>) -> Tri {
    let mut acc = Tri::True;
    for meta in metas {
        acc = and(acc, eval_meta(meta, features));
    }
    acc
}

fn fold_any(metas: &[syn::Meta], features: &BTreeSet<String>) -> Tri {
    let mut unknown = false;
    for meta in metas {
        match eval_meta(meta, features) {
            Tri::True => return Tri::True,
            Tri::Unknown => unknown = true,
            Tri::False => {}
        }
    }
    if unknown { Tri::Unknown } else { Tri::False }
}

fn and(left: Tri, right: Tri) -> Tri {
    match (left, right) {
        (Tri::False, _) | (_, Tri::False) => Tri::False,
        (Tri::Unknown, _) | (_, Tri::Unknown) => Tri::Unknown,
        (Tri::True, Tri::True) => Tri::True,
    }
}

fn eval_pred(name: &str, value: Option<&str>, features: &BTreeSet<String>) -> Tri {
    match name {
        "feature" => match value {
            Some(feature) => {
                if features.contains(feature) {
                    Tri::True
                } else {
                    Tri::False
                }
            }
            None => Tri::Unknown,
        },
        // The lib or bin being diagnosed is not built with `cfg(test)`.
        "test" => Tri::False,
        "unix" => known(cfg!(unix)),
        "windows" => known(cfg!(windows)),
        "target_os" => match value {
            Some(wanted) => known(wanted == std::env::consts::OS),
            None => Tri::Unknown,
        },
        "target_family" => match value {
            Some("unix") => known(cfg!(unix)),
            Some("windows") => known(cfg!(windows)),
            Some("wasm") => known(cfg!(target_family = "wasm")),
            Some(_) => Tri::False,
            None => Tri::Unknown,
        },
        "target_arch" => match value {
            Some(wanted) => known(wanted == std::env::consts::ARCH),
            None => Tri::Unknown,
        },
        "target_endian" => match value {
            Some("little") => known(cfg!(target_endian = "little")),
            Some("big") => known(cfg!(target_endian = "big")),
            Some(_) => Tri::False,
            None => Tri::Unknown,
        },
        "target_pointer_width" => {
            let width = usize::BITS.to_string();
            match value {
                Some(wanted) => known(wanted == width),
                None => Tri::Unknown,
            }
        }
        _ => Tri::Unknown,
    }
}

fn known(value: bool) -> Tri {
    if value { Tri::True } else { Tri::False }
}

/// Enabled features: the `default` key and the features it turns on.
///
/// The parser is line-oriented on purpose. A manifest this function does
/// not understand contributes no features, which makes `feature = "..."`
/// false rather than a guess that the feature is on.
fn read_features(manifest: &Path) -> BTreeSet<String> {
    let Ok(text) = fs::read_to_string(manifest) else {
        return BTreeSet::new();
    };
    let mut in_features = false;
    let mut defaults = Vec::new();
    let mut deps: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for line in text.lines() {
        let line = strip_comment(line).trim().to_owned();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') {
            in_features = line == "[features]";
            continue;
        }
        if !in_features {
            continue;
        }
        let Some((key, value)) = line.split_once('=') else {
            continue;
        };
        let key = key.trim();
        let names = string_list(value);
        if key == "default" {
            defaults = names;
        } else if !key.is_empty() {
            deps.insert(key.to_owned(), names);
        }
    }
    let mut enabled = BTreeSet::new();
    let mut stack = defaults;
    while let Some(name) = stack.pop() {
        if !enabled.insert(name.clone()) {
            continue;
        }
        if let Some(children) = deps.get(&name) {
            stack.extend(children.iter().cloned());
        }
    }
    enabled
}

fn strip_comment(line: &str) -> String {
    let mut out = String::new();
    let mut quoted = false;
    for character in line.chars() {
        if character == '"' {
            quoted = !quoted;
        }
        if character == '#' && !quoted {
            break;
        }
        out.push(character);
    }
    out
}

fn string_list(value: &str) -> Vec<String> {
    let mut names = Vec::new();
    let mut rest = value;
    while let Some(start) = rest.find('"') {
        let Some(next) = rest.get(start.saturating_add(1)..) else {
            break;
        };
        rest = next;
        let Some(end) = rest.find('"') else {
            break;
        };
        let Some(quoted) = rest.get(..end) else {
            break;
        };
        names.push(quoted.to_owned());
        let Some(next) = rest.get(end.saturating_add(1)..) else {
            break;
        };
        rest = next;
    }
    names
}

fn slice_from(segments: &[String], index: usize) -> Vec<String> {
    segments.get(index..).unwrap_or(&[]).to_vec()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let root =
            std::env::temp_dir().join(format!("futomani-modules-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        for (relative, text) in files {
            let path = root.join(relative);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::write(&path, text).unwrap();
        }
        root
    }

    fn segs(parts: &[&str]) -> Vec<String> {
        parts.iter().map(|part| (*part).to_owned()).collect()
    }

    #[test]
    fn sibling_rs_and_mod_rs_both_resolve() {
        let root = scratch(
            "layout",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"layout\"\nversion = \"0.1.0\"\n",
                ),
                ("src/lib.rs", "pub mod sibling;\npub mod nested;\n"),
                ("src/sibling.rs", "pub enum Tok { A }\n"),
                ("src/nested/mod.rs", "pub struct Point { pub x: i32 }\n"),
            ],
        );
        let index = CrateIndex::new(&root);
        let module = index.module_of(&root.join("src/lib.rs")).unwrap();
        assert!(matches!(
            index.resolve_type(module, &segs(&["sibling", "Tok"])),
            Resolve::Enum { name, .. } if name == "Tok"
        ));
        assert!(matches!(
            index.resolve_type(module, &segs(&["nested", "Point"])),
            Resolve::Struct { name, .. } if name == "Point"
        ));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn path_attribute_points_at_the_named_file() {
        let root = scratch(
            "pathattr",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"pathattr\"\nversion = \"0.1.0\"\n",
                ),
                ("src/lib.rs", "#[path = \"renamed.rs\"]\npub mod alias;\n"),
                ("src/renamed.rs", "pub enum Tok { A }\n"),
            ],
        );
        let index = CrateIndex::new(&root);
        let module = index.module_of(&root.join("src/lib.rs")).unwrap();
        assert!(matches!(
            index.resolve_type(module, &segs(&["alias", "Tok"])),
            Resolve::Enum { name, .. } if name == "Tok"
        ));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn path_cycle_stops() {
        let root = scratch(
            "cycle",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"cycle\"\nversion = \"0.1.0\"\n",
                ),
                ("src/lib.rs", "pub mod a;\n"),
                (
                    "src/a.rs",
                    "#[path = \"b.rs\"]\npub mod b;\npub enum Tok { A }\n",
                ),
                ("src/b.rs", "#[path = \"a.rs\"]\npub mod a;\n"),
            ],
        );
        let index = CrateIndex::new(&root);
        let module = index
            .module_of(&root.join("src/a.rs"))
            .expect("a.rs is a module");
        assert!(matches!(
            index.resolve_type(module, &segs(&["Tok"])),
            Resolve::Enum { name, .. } if name == "Tok"
        ));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn cfg_feature_off_is_not_missing_and_on_resolves() {
        let manifest_off =
            "[package]\nname = \"gated\"\nversion = \"0.1.0\"\n\n[features]\nextra = []\n";
        let manifest_on = "[package]\nname = \"gated\"\nversion = \"0.1.0\"\n\n[features]\ndefault = [\"extra\"]\nextra = []\n";
        let sources = [
            (
                "src/lib.rs",
                "#[cfg(feature = \"extra\")]\npub mod gated;\n",
            ),
            ("src/gated.rs", "pub enum Tok { A, B }\n"),
        ];
        let off = scratch(
            "cfgoff",
            &[("Cargo.toml", manifest_off), sources[0], sources[1]],
        );
        let index = CrateIndex::new(&off);
        let module = index.module_of(&off.join("src/lib.rs")).unwrap();
        assert_eq!(
            index.resolve_type(module, &segs(&["gated", "Tok"])),
            Resolve::Cfg {
                path: "gated::Tok".to_owned()
            }
        );
        let on = scratch(
            "cfgon",
            &[("Cargo.toml", manifest_on), sources[0], sources[1]],
        );
        let index = CrateIndex::new(&on);
        let module = index.module_of(&on.join("src/lib.rs")).unwrap();
        assert!(matches!(
            index.resolve_type(module, &segs(&["gated", "Tok"])),
            Resolve::Enum { name, .. } if name == "Tok"
        ));
        let _ = fs::remove_dir_all(&off);
        let _ = fs::remove_dir_all(&on);
    }

    #[test]
    fn unevaluable_cfg_is_indeterminate() {
        let root = scratch(
            "cfgunknown",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"u\"\nversion = \"0.1.0\"\n",
                ),
                ("src/lib.rs", "#[cfg(custom_predicate)]\npub mod mystery;\n"),
                ("src/mystery.rs", "pub enum Tok { A }\n"),
            ],
        );
        let index = CrateIndex::new(&root);
        let module = index.module_of(&root.join("src/lib.rs")).unwrap();
        assert_eq!(
            index.resolve_type(module, &segs(&["mystery", "Tok"])),
            Resolve::Cfg {
                path: "mystery::Tok".to_owned()
            }
        );
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn pub_use_chain_resolves_without_a_local_use() {
        let root = scratch(
            "reexport",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"re\"\nversion = \"0.1.0\"\n",
                ),
                (
                    "src/lib.rs",
                    "pub mod types;\npub use types::Tok;\npub mod logic;\n",
                ),
                ("src/types.rs", "pub enum Tok { Word, Eof }\n"),
                ("src/logic.rs", "pub fn f(t: crate::Tok) -> bool { true }\n"),
            ],
        );
        let index = CrateIndex::new(&root);
        let module = index
            .module_of(&root.join("src/logic.rs"))
            .expect("logic.rs");
        assert!(matches!(
            index.resolve_type(module, &segs(&["crate", "Tok"])),
            Resolve::Enum { name, .. } if name == "Tok"
        ));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn both_module_files_are_not_guessed() {
        let root = scratch(
            "ambig",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"ambig\"\nversion = \"0.1.0\"\n",
                ),
                ("src/lib.rs", "pub mod foo;\n"),
                ("src/foo.rs", "pub enum Tok { A }\n"),
                ("src/foo/mod.rs", "pub enum Tok { B }\n"),
            ],
        );
        let index = CrateIndex::new(&root);
        let module = index.module_of(&root.join("src/lib.rs")).unwrap();
        assert_eq!(
            index.resolve_type(module, &segs(&["foo", "Tok"])),
            Resolve::Ambiguous {
                name: "foo".to_owned()
            }
        );
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn a_private_module_is_visible_to_siblings_and_its_private_type_is_not() {
        let root = scratch(
            "vis",
            &[
                (
                    "Cargo.toml",
                    "[package]\nname = \"vis\"\nversion = \"0.1.0\"\n",
                ),
                ("src/lib.rs", "mod a;\nmod b;\n"),
                ("src/a.rs", "pub enum Shown { A }\nenum Hidden { A }\n"),
                ("src/b.rs", "pub fn f() {}\n"),
            ],
        );
        let index = CrateIndex::new(&root);
        let module = index.module_of(&root.join("src/b.rs")).unwrap();
        assert!(matches!(
            index.resolve_type(module, &segs(&["crate", "a", "Shown"])),
            Resolve::Enum { name, .. } if name == "Shown"
        ));
        assert_eq!(
            index.resolve_type(module, &segs(&["crate", "a", "Hidden"])),
            Resolve::Missing
        );
        let _ = fs::remove_dir_all(&root);
    }
}
