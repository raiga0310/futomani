//! One-level inlining of small pure helpers (D69).
//!
//! A free-function call in the diagnosed body is replaced with the callee's
//! body when the callee is in this file (file mode) or this crate (project
//! mode), is not on a call cycle, and its body is a short plain expression.
//! Calls that appear only after that substitution are not inlined. Loops and
//! method calls refuse the helper. A nested helper call does not: depth 1
//! leaves that call as an extraction limit.

use std::collections::{HashMap, HashSet};

use syn::visit::Visit;
use syn::visit_mut::VisitMut;
use syn::{BinOp, Expr, FnArg, Ident, Item, ItemFn, LitInt, Local, Pat, Stmt, UnOp};

use crate::modules::{CrateIndex, FnHit};

/// Bodies with more statements than this stay extraction limits.
const MAX_HELPER_STATEMENTS: usize = 8;

/// Same cap as the frontend's `let` expansion. Applied to the helper alone.
const MAX_HELPER_NODES: usize = 256;

/// Remote functions pulled into one call graph. Past this, a call stays unread.
const MAX_REMOTE_FUNCTIONS: usize = 64;

/// Marker the frontend reads back as an extraction-limit reason.
const LIMIT_MACRO: &str = "__futomani_inline_limit";

/// How far a call sits from the diagnosed function.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// A call written in the diagnosed body. Eligible helpers are inlined.
    Inline,
    /// A call that showed up inside a helper body. It is not inlined.
    Depth,
}

/// Whether a resolved function calls itself, or only sits on a longer cycle.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Recursion {
    None,
    SelfCall,
    Mutual,
}

/// Result of resolving one call path against the helper table.
enum Hit {
    /// Not a helper this phase rewrites. The existing parser keeps the call.
    Miss,
    /// A helper-shaped call this phase will not inline.
    Refuse(String),
    /// A function this phase may inline.
    Found(usize),
}

/// A `let` body this phase will not substitute.
enum ExpandFail {
    NotPlain,
    Nodes,
}

impl ExpandFail {
    fn detail(self) -> &'static str {
        match self {
            Self::NotPlain => "its body is not a single expression or plain let bindings",
            Self::Nodes => "let expansion exceeds the maximum of 256 expression nodes",
        }
    }
}

struct FnRec {
    name: String,
    item: ItemFn,
    /// `None` in file mode. Project mode uses the defining module.
    module: Option<usize>,
}

/// Rewrites helper calls in `function`. The signature is unchanged.
///
/// Returns whether the body changed. `index` and `module_file` are the
/// project-mode crate map; file mode passes `None` and only sees `file`.
/// Globs (`use path::*`) are not resolved.
pub(crate) fn apply(
    function: &mut ItemFn,
    file: &syn::File,
    index: Option<&CrateIndex>,
    module_file: Option<&std::path::Path>,
) -> bool {
    if !contains_call(function) {
        return false;
    }
    let module = index.and_then(|index| module_file.and_then(|path| index.module_of(path)));
    let imports = module
        .and_then(|module| index.map(|index| index.function_imports(module)))
        .unwrap_or_default();
    let mut table = Table::from_file(file, module, index, imports);
    let mut walker = Walker {
        table: &mut table,
        mode: Mode::Inline,
        changed: false,
    };
    walker.visit_block_mut(&mut function.block);
    if walker.changed {
        let params = target_params(function);
        normalize_affine(&mut function.block, &params);
    }
    walker.changed
}

/// The extraction-limit sentence planted in `expr`, if one is present.
#[must_use]
pub(crate) fn find_limit(expr: &Expr) -> Option<String> {
    struct Find {
        reason: Option<String>,
    }

    impl Visit<'_> for Find {
        fn visit_expr(&mut self, expr: &Expr) {
            if self.reason.is_some() {
                return;
            }
            if let Some(reason) = macro_reason(expr) {
                self.reason = Some(reason);
                return;
            }
            syn::visit::visit_expr(self, expr);
        }
    }

    let mut find = Find { reason: None };
    find.visit_expr(expr);
    find.reason
}

struct Table<'a> {
    fns: Vec<FnRec>,
    flags: Vec<Recursion>,
    dirty: bool,
    /// Module of the file under diagnosis. `None` in file mode.
    module: Option<usize>,
    index: Option<&'a CrateIndex>,
    imports: Vec<(String, Vec<String>)>,
    locals: usize,
}

impl<'a> Table<'a> {
    fn from_file(
        file: &syn::File,
        module: Option<usize>,
        index: Option<&'a CrateIndex>,
        imports: Vec<(String, Vec<String>)>,
    ) -> Self {
        let fns = file
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Fn(function) => Some(FnRec {
                    name: function.sig.ident.to_string(),
                    item: function.clone(),
                    module,
                }),
                _ => None,
            })
            .collect::<Vec<_>>();
        let locals = fns.len();
        Self {
            fns,
            flags: Vec::new(),
            dirty: true,
            module,
            index,
            imports,
            locals,
        }
    }

    fn lookup(&mut self, segments: &[String]) -> Hit {
        let Some(name) = segments.last() else {
            return Hit::Miss;
        };
        if is_local_path(segments) {
            return self.local_hit(name);
        }
        self.qualified_hit(segments)
    }

    fn local_hit(&mut self, name: &str) -> Hit {
        match self.ids_named(self.module, name).as_slice() {
            [] => self.import_hit(name),
            [id] => Hit::Found(*id),
            _ => Hit::Refuse(duplicate_reason(name)),
        }
    }

    fn import_hit(&mut self, name: &str) -> Hit {
        let Some(index) = self.index else {
            return Hit::Miss;
        };
        let Some(module) = self.module else {
            return Hit::Miss;
        };
        let mut found: Option<Vec<String>> = None;
        for (local, segments) in &self.imports {
            if !same_name(local, name) {
                continue;
            }
            if found.is_some() {
                return Hit::Refuse(duplicate_reason(name));
            }
            found = Some(segments.clone());
        }
        let Some(segments) = found else {
            return Hit::Miss;
        };
        self.hit_from_index(index, module, &segments)
    }

    fn qualified_hit(&mut self, segments: &[String]) -> Hit {
        let Some(index) = self.index else {
            return Hit::Miss;
        };
        let Some(module) = self.module else {
            return Hit::Miss;
        };
        self.hit_from_index(index, module, segments)
    }

    fn hit_from_index(&mut self, index: &CrateIndex, module: usize, segments: &[String]) -> Hit {
        let name = segments
            .last()
            .cloned()
            .unwrap_or_else(|| "function".to_owned());
        match index.resolve_function(module, segments) {
            FnHit::Missing => Hit::Miss,
            FnHit::Hidden => Hit::Refuse(format!(
                "function `{name}` was not inlined: it is not visible from this module"
            )),
            FnHit::Duplicate => Hit::Refuse(duplicate_reason(&name)),
            FnHit::Found {
                module: defined,
                item,
            } => {
                if Some(defined) == self.module {
                    return match self
                        .ids_named(self.module, &item.sig.ident.to_string())
                        .as_slice()
                    {
                        [id] => Hit::Found(*id),
                        [] => Hit::Miss,
                        _ => Hit::Refuse(duplicate_reason(&name)),
                    };
                }
                match self.intern(*item, defined) {
                    Some(id) => Hit::Found(id),
                    None => Hit::Miss,
                }
            }
        }
    }

    fn intern(&mut self, item: ItemFn, module: usize) -> Option<usize> {
        let name = item.sig.ident.to_string();
        if let Some(id) = self.only_id(Some(module), &name) {
            return Some(id);
        }
        if self.fns.len().saturating_sub(self.locals) >= MAX_REMOTE_FUNCTIONS {
            return None;
        }
        let id = self.fns.len();
        self.fns.push(FnRec {
            name,
            item,
            module: Some(module),
        });
        self.dirty = true;
        Some(id)
    }

    fn ids_named(&self, module: Option<usize>, name: &str) -> Vec<usize> {
        self.fns
            .iter()
            .enumerate()
            .filter(|(_, func)| func.module == module && same_name(&func.name, name))
            .map(|(id, _)| id)
            .collect()
    }

    fn only_id(&self, module: Option<usize>, name: &str) -> Option<usize> {
        let ids = self.ids_named(module, name);
        match ids.as_slice() {
            [id] => Some(*id),
            _ => None,
        }
    }

    fn ensure_flags(&mut self) {
        if !self.dirty {
            return;
        }
        let edges = self.build_edges();
        self.flags = recursion_flags(&edges);
        self.dirty = false;
    }

    fn build_edges(&self) -> Vec<Vec<usize>> {
        let calls: Vec<Vec<Vec<String>>> =
            self.fns.iter().map(|func| call_paths(&func.item)).collect();
        let homes: Vec<Option<usize>> = self.fns.iter().map(|func| func.module).collect();
        calls
            .into_iter()
            .zip(homes)
            .map(|(paths, home)| {
                paths
                    .into_iter()
                    .filter_map(|segments| self.edge_target(home, &segments))
                    .collect()
            })
            .collect()
    }

    fn edge_target(&self, from: Option<usize>, segments: &[String]) -> Option<usize> {
        let name = segments.last()?;
        if is_local_path(segments) {
            return self.only_id(from, name);
        }
        let index = self.index?;
        let module = from?;
        match index.resolve_function(module, segments) {
            FnHit::Found {
                module: defined,
                item,
            } => self.only_id(Some(defined), &item.sig.ident.to_string()),
            FnHit::Missing | FnHit::Hidden | FnHit::Duplicate => None,
        }
    }

    fn expand(&mut self, id: usize, call: &Expr) -> Result<Expr, String> {
        if let Some(reason) = self.refusal(id) {
            return Err(reason);
        }
        let Some(func) = self.fns.get(id) else {
            return Err("helper was not inlined: it is missing".to_owned());
        };
        let name = func.name.clone();
        let item = func.item.clone();
        let params = match plain_params(&item) {
            Ok(params) => params,
            Err(detail) => return Err(helper_reason(&name, detail)),
        };
        let args = call_args(call);
        if params.len() != args.len() {
            let detail = format!(
                "the call has {} arguments and `{name}` has {} arguments",
                args.len(),
                params.len()
            );
            return Err(helper_reason(&name, &detail));
        }
        let mut body = match expand_body(&item) {
            Ok(body) => body,
            Err(fail) => return Err(helper_reason(&name, fail.detail())),
        };
        rename_bindings(&mut body, &args);
        mark_remaining(self, &mut body);
        substitute_params(&mut body, &params, &args);
        Ok(paren(&body))
    }

    fn refusal(&mut self, id: usize) -> Option<String> {
        self.ensure_flags();
        let func = self.fns.get(id)?;
        let name = func.name.clone();
        let item = func.item.clone();
        if let Some(detail) = qualifier_problem(&item) {
            return Some(helper_reason(&name, detail));
        }
        if item.attrs.iter().any(|attr| !attribute_is_inert(attr)) {
            return Some(helper_reason(&name, "it has an unsupported attribute"));
        }
        let recursion = self.flags.get(id).copied().unwrap_or(Recursion::None);
        if let Some(detail) = recursion_detail(recursion) {
            return Some(helper_reason(&name, detail));
        }
        let count = item.block.stmts.len();
        if count > MAX_HELPER_STATEMENTS {
            return Some(helper_reason(
                &name,
                &format!(
                    "its body has {count} statements, above the limit of {MAX_HELPER_STATEMENTS}"
                ),
            ));
        }
        unsupported_syntax(&item).map(|detail| helper_reason(&name, detail))
    }
}

fn recursion_detail(recursion: Recursion) -> Option<&'static str> {
    match recursion {
        Recursion::None => None,
        Recursion::SelfCall => Some("it is recursive"),
        Recursion::Mutual => Some("it is mutually recursive"),
    }
}

fn mark_remaining(table: &mut Table<'_>, body: &mut Expr) {
    let mut walker = Walker {
        table,
        mode: Mode::Depth,
        changed: false,
    };
    walker.visit_expr_mut(body);
}

struct Walker<'a, 'b> {
    table: &'a mut Table<'b>,
    mode: Mode,
    changed: bool,
}

impl VisitMut for Walker<'_, '_> {
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        let hit = match callee_path(expr) {
            Some(path) => self.classify(path, call_has_attrs(expr)),
            None => Hit::Miss,
        };
        match hit {
            Hit::Miss => syn::visit_mut::visit_expr_mut(self, expr),
            Hit::Refuse(reason) => {
                let reason = match self.mode {
                    Mode::Inline => reason,
                    Mode::Depth => depth_reason(&call_name(expr)),
                };
                *expr = limit_expr(&reason);
                self.changed = true;
            }
            Hit::Found(id) => match self.mode {
                Mode::Depth => {
                    *expr = limit_expr(&depth_reason(&call_name(expr)));
                    self.changed = true;
                }
                Mode::Inline => self.inline_at(expr, id),
            },
        }
    }
}

impl Walker<'_, '_> {
    fn classify(&mut self, path: &syn::ExprPath, attrs: bool) -> Hit {
        if path.qself.is_some() || path.path.leading_colon.is_some() {
            return Hit::Miss;
        }
        let segments: Vec<String> = path
            .path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        if segments.is_empty() || segments.iter().any(|segment| is_pascal(segment)) {
            return Hit::Miss;
        }
        let turbofish = path
            .path
            .segments
            .iter()
            .any(|segment| !matches!(segment.arguments, syn::PathArguments::None));
        let hit = self.table.lookup(&segments);
        if turbofish || attrs {
            return match hit {
                Hit::Found(_) | Hit::Refuse(_) => {
                    let name = segments.last().map_or("function", String::as_str);
                    let detail = if turbofish {
                        "turbofish arguments are not inlined"
                    } else {
                        "the call has an attribute"
                    };
                    Hit::Refuse(format!("function call `{name}` was not inlined: {detail}"))
                }
                Hit::Miss => Hit::Miss,
            };
        }
        hit
    }

    fn inline_at(&mut self, expr: &mut Expr, id: usize) {
        self.walk_args(expr);
        let replaced = match self.table.expand(id, expr) {
            Ok(body) => body,
            Err(reason) => limit_expr(&reason),
        };
        *expr = replaced;
        self.changed = true;
    }

    fn walk_args(&mut self, expr: &mut Expr) {
        let Expr::Call(call) = expr else {
            return;
        };
        for arg in &mut call.args {
            self.visit_expr_mut(arg);
        }
    }
}

fn is_local_path(segments: &[String]) -> bool {
    match segments {
        [_] => true,
        [root, _] => root == "self",
        _ => false,
    }
}

/// Whether `function`'s body contains a call expression.
///
/// Method calls are not included. A body without one is left untouched,
/// so project mode does not open the crate map.
pub(crate) fn contains_call(function: &ItemFn) -> bool {
    struct Find {
        found: bool,
    }

    impl Visit<'_> for Find {
        fn visit_expr(&mut self, expr: &Expr) {
            if self.found {
                return;
            }
            if matches!(expr, Expr::Call(_)) {
                self.found = true;
                return;
            }
            syn::visit::visit_expr(self, expr);
        }
    }

    let mut find = Find { found: false };
    find.visit_block(&function.block);
    find.found
}

fn call_paths(function: &ItemFn) -> Vec<Vec<String>> {
    struct Finder {
        paths: Vec<Vec<String>>,
    }

    impl Visit<'_> for Finder {
        fn visit_expr(&mut self, expr: &Expr) {
            if let Some(path) = callee_path(expr)
                && path.qself.is_none()
                && path.path.leading_colon.is_none()
                && !call_has_attrs(expr)
            {
                let segments: Vec<String> = path
                    .path
                    .segments
                    .iter()
                    .map(|segment| segment.ident.to_string())
                    .collect();
                if !segments.is_empty() && segments.iter().all(|segment| !is_pascal(segment)) {
                    self.paths.push(segments);
                }
            }
            syn::visit::visit_expr(self, expr);
        }
    }

    let mut finder = Finder { paths: Vec::new() };
    finder.visit_block(&function.block);
    finder.paths
}

fn recursion_flags(edges: &[Vec<usize>]) -> Vec<Recursion> {
    edges
        .iter()
        .enumerate()
        .map(|(id, edge)| {
            if !reaches_self(edges, id) {
                Recursion::None
            } else if edge.contains(&id) {
                Recursion::SelfCall
            } else {
                Recursion::Mutual
            }
        })
        .collect()
}

fn reaches_self(edges: &[Vec<usize>], start: usize) -> bool {
    let mut stack = vec![start];
    let mut seen = HashSet::new();
    while let Some(node) = stack.pop() {
        let Some(nexts) = edges.get(node) else {
            continue;
        };
        for &next in nexts {
            if next == start {
                return true;
            }
            if seen.insert(next) {
                stack.push(next);
            }
        }
    }
    false
}

fn qualifier_problem(function: &ItemFn) -> Option<&'static str> {
    let signature = &function.sig;
    if signature.unsafety.is_some() {
        return Some("it is unsafe");
    }
    if signature.asyncness.is_some() {
        return Some("it is async");
    }
    if signature.abi.is_some() || signature.variadic.is_some() {
        return Some("it is not a Rust function");
    }
    if !signature.generics.params.is_empty() || signature.generics.where_clause.is_some() {
        return Some("it has generic parameters");
    }
    None
}

fn plain_params(function: &ItemFn) -> Result<Vec<String>, &'static str> {
    let mut names = Vec::new();
    for arg in &function.sig.inputs {
        let FnArg::Typed(typed) = arg else {
            return Err("its parameters are not plain bindings");
        };
        let Some(ident) = plain_ident(&typed.pat) else {
            return Err("its parameters are not plain bindings");
        };
        names.push(ident.ident.to_string());
    }
    Ok(names)
}

fn plain_ident(pat: &Pat) -> Option<&syn::PatIdent> {
    match pat {
        Pat::Ident(ident)
            if ident.attrs.is_empty()
                && ident.by_ref.is_none()
                && ident.mutability.is_none()
                && ident.subpat.is_none() =>
        {
            Some(ident)
        }
        Pat::Type(typed) => plain_ident(&typed.pat),
        _ => None,
    }
}

fn unsupported_syntax(function: &ItemFn) -> Option<&'static str> {
    struct Scan {
        reason: Option<&'static str>,
    }

    impl Visit<'_> for Scan {
        fn visit_expr(&mut self, expr: &Expr) {
            if self.reason.is_some() {
                return;
            }
            self.reason = syntax_problem(expr);
            if self.reason.is_some() {
                return;
            }
            syn::visit::visit_expr(self, expr);
        }

        fn visit_stmt(&mut self, stmt: &Stmt) {
            if self.reason.is_some() {
                return;
            }
            if matches!(stmt, Stmt::Item(_) | Stmt::Macro(_)) {
                self.reason = Some("its body contains unsupported syntax");
                return;
            }
            syn::visit::visit_stmt(self, stmt);
        }
    }

    let mut scan = Scan { reason: None };
    scan.visit_block(&function.block);
    scan.reason
}

fn syntax_problem(expr: &Expr) -> Option<&'static str> {
    match expr {
        Expr::Loop(_) | Expr::ForLoop(_) | Expr::While(_) => Some("its body contains a loop"),
        Expr::MethodCall(_) => Some("its body contains a method call"),
        Expr::Assign(_) => Some("its body contains an assignment"),
        Expr::Binary(binary) if is_assign_op(&binary.op) => Some("its body contains an assignment"),
        Expr::Await(_)
        | Expr::Try(_)
        | Expr::Yield(_)
        | Expr::Unsafe(_)
        | Expr::Closure(_)
        | Expr::Break(_)
        | Expr::Continue(_)
        | Expr::Async(_)
        | Expr::TryBlock(_)
        | Expr::Macro(_) => Some("its body contains unsupported syntax"),
        _ => None,
    }
}

fn is_assign_op(op: &BinOp) -> bool {
    matches!(
        op,
        BinOp::AddAssign(_)
            | BinOp::SubAssign(_)
            | BinOp::MulAssign(_)
            | BinOp::DivAssign(_)
            | BinOp::RemAssign(_)
            | BinOp::BitAndAssign(_)
            | BinOp::BitOrAssign(_)
            | BinOp::BitXorAssign(_)
            | BinOp::ShlAssign(_)
            | BinOp::ShrAssign(_)
    )
}

fn expand_body(function: &ItemFn) -> Result<Expr, ExpandFail> {
    let mut block = function.block.clone();
    let mut flattener = Flattener { error: None };
    flattener.visit_block_mut(&mut block);
    if let Some(error) = flattener.error {
        return Err(error);
    }
    let expr = match block.stmts.as_slice() {
        [Stmt::Expr(expr, None)] => expr.clone(),
        _ => return Err(ExpandFail::NotPlain),
    };
    if node_count(&expr) > MAX_HELPER_NODES {
        return Err(ExpandFail::Nodes);
    }
    Ok(expr)
}

struct Flattener {
    error: Option<ExpandFail>,
}

impl VisitMut for Flattener {
    fn visit_block_mut(&mut self, block: &mut syn::Block) {
        if self.error.is_some() {
            return;
        }
        for stmt in &mut block.stmts {
            self.visit_stmt_mut(stmt);
            if self.error.is_some() {
                return;
            }
        }
        match expand_block_lets(block) {
            Ok(expr) => block.stmts = vec![Stmt::Expr(expr, None)],
            Err(fail) => self.error = Some(fail),
        }
    }
}

fn expand_block_lets(block: &syn::Block) -> Result<Expr, ExpandFail> {
    let Some((tail, prefix)) = block.stmts.split_last() else {
        return Err(ExpandFail::NotPlain);
    };
    let mut tail = match tail {
        Stmt::Expr(Expr::Return(returned), _) => {
            let Some(expr) = &returned.expr else {
                return Err(ExpandFail::NotPlain);
            };
            expr.as_ref().clone()
        }
        Stmt::Expr(expr, None) => expr.clone(),
        _ => return Err(ExpandFail::NotPlain),
    };
    let mut bindings = HashMap::new();
    for statement in prefix {
        let Stmt::Local(local) = statement else {
            return Err(ExpandFail::NotPlain);
        };
        let Some(name) = plain_let_name(local) else {
            return Err(ExpandFail::NotPlain);
        };
        let Some(init) = &local.init else {
            return Err(ExpandFail::NotPlain);
        };
        if init.diverge.is_some() || !local.attrs.is_empty() {
            return Err(ExpandFail::NotPlain);
        }
        let mut expr = init.expr.as_ref().clone();
        substitute_bindings(&mut expr, &bindings);
        if node_count(&expr) > MAX_HELPER_NODES {
            return Err(ExpandFail::Nodes);
        }
        bindings.insert(stripped(&name).to_owned(), paren(&expr));
    }
    substitute_bindings(&mut tail, &bindings);
    if node_count(&tail) > MAX_HELPER_NODES {
        return Err(ExpandFail::Nodes);
    }
    Ok(tail)
}

fn plain_let_name(local: &Local) -> Option<String> {
    plain_ident(&local.pat).map(|ident| ident.ident.to_string())
}

fn substitute_bindings(expr: &mut Expr, bindings: &HashMap<String, Expr>) {
    struct Substituter<'a> {
        bindings: &'a HashMap<String, Expr>,
    }

    impl VisitMut for Substituter<'_> {
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            if let Some(bound) = bound_expr(expr, self.bindings) {
                *expr = bound;
                return;
            }
            syn::visit_mut::visit_expr_mut(self, expr);
        }
    }

    Substituter { bindings }.visit_expr_mut(expr);
}

fn bound_expr(expr: &Expr, bindings: &HashMap<String, Expr>) -> Option<Expr> {
    let name = lone_ident(expr)?;
    bindings.get(stripped(&name)).cloned()
}

fn rename_bindings(body: &mut Expr, args: &[Expr]) {
    let mut avoid = HashSet::new();
    collect_idents(body, &mut avoid);
    for arg in args {
        collect_idents(arg, &mut avoid);
    }
    let mut renamer = Renamer {
        scopes: Vec::new(),
        avoid,
        next: 0,
    };
    renamer.visit_expr_mut(body);
}

struct Renamer {
    scopes: Vec<HashMap<String, Ident>>,
    avoid: HashSet<String>,
    next: usize,
}

impl Renamer {
    fn fresh(&mut self) -> Ident {
        loop {
            let name = format!("__inl_{}", self.next);
            self.next = self.next.saturating_add(1);
            if self.avoid.insert(name.clone()) {
                return Ident::new(&name, proc_macro2::Span::call_site());
            }
            if self.next == 0 {
                let fallback = format!("__inl_overflow_{}", self.avoid.len());
                self.avoid.insert(fallback.clone());
                return Ident::new(&fallback, proc_macro2::Span::call_site());
            }
        }
    }

    fn lookup(&self, name: &str) -> Option<Ident> {
        let key = stripped(name);
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(key).cloned())
    }

    fn bind_pat(&mut self, pat: &mut Pat) {
        match pat {
            Pat::Ident(ident) => {
                let fresh = self.fresh();
                if let Some(scope) = self.scopes.last_mut() {
                    scope.insert(stripped(&ident.ident.to_string()).to_owned(), fresh.clone());
                }
                ident.ident = fresh;
                if let Some((_, sub)) = &mut ident.subpat {
                    self.bind_pat(sub);
                }
            }
            Pat::Tuple(tuple) => {
                for element in &mut tuple.elems {
                    self.bind_pat(element);
                }
            }
            Pat::TupleStruct(tuple) => {
                for element in &mut tuple.elems {
                    self.bind_pat(element);
                }
            }
            Pat::Struct(item) => {
                for field in &mut item.fields {
                    self.bind_pat(&mut field.pat);
                }
            }
            Pat::Slice(slice) => {
                for element in &mut slice.elems {
                    self.bind_pat(element);
                }
            }
            Pat::Reference(reference) => self.bind_pat(&mut reference.pat),
            Pat::Paren(paren) => self.bind_pat(&mut paren.pat),
            Pat::Type(typed) => self.bind_pat(&mut typed.pat),
            Pat::Or(or) => {
                for case in &mut or.cases {
                    self.bind_pat(case);
                }
            }
            _ => {}
        }
    }
}

impl VisitMut for Renamer {
    fn visit_block_mut(&mut self, block: &mut syn::Block) {
        self.scopes.push(HashMap::new());
        for stmt in &mut block.stmts {
            match stmt {
                Stmt::Local(local) => {
                    if let Some(init) = &mut local.init {
                        self.visit_expr_mut(&mut init.expr);
                    }
                    self.bind_pat(&mut local.pat);
                }
                Stmt::Expr(expr, _) => self.visit_expr_mut(expr),
                Stmt::Item(_) | Stmt::Macro(_) => {}
            }
        }
        self.scopes.pop();
    }

    fn visit_expr_match_mut(&mut self, expr: &mut syn::ExprMatch) {
        self.visit_expr_mut(&mut expr.expr);
        for arm in &mut expr.arms {
            self.scopes.push(HashMap::new());
            self.bind_pat(&mut arm.pat);
            if let Some((_, guard)) = &mut arm.guard {
                self.visit_expr_mut(guard);
            }
            self.visit_expr_mut(&mut arm.body);
            self.scopes.pop();
        }
    }

    fn visit_expr_path_mut(&mut self, expr: &mut syn::ExprPath) {
        let Some(current) = expr.path.get_ident().map(ToString::to_string) else {
            return;
        };
        let Some(fresh) = self.lookup(&current) else {
            return;
        };
        if let Some(segment) = expr.path.segments.first_mut() {
            segment.ident = fresh;
        }
    }
}

fn substitute_params(body: &mut Expr, params: &[String], args: &[Expr]) {
    struct Subst {
        pairs: Vec<(String, Expr)>,
    }
    impl VisitMut for Subst {
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            if let Some(name) = lone_ident(expr)
                && let Some((_, arg)) = self.pairs.iter().find(|(param, _)| same_name(param, &name))
            {
                *expr = paren(arg);
                return;
            }
            syn::visit_mut::visit_expr_mut(self, expr);
        }
    }
    let pairs = params.iter().cloned().zip(args.iter().cloned()).collect();
    Subst { pairs }.visit_expr_mut(body);
}

fn collect_idents(expr: &Expr, into: &mut HashSet<String>) {
    struct Collector<'a> {
        into: &'a mut HashSet<String>,
    }
    impl Visit<'_> for Collector<'_> {
        fn visit_ident(&mut self, ident: &Ident) {
            self.into.insert(ident.to_string());
        }
    }
    Collector { into }.visit_expr(expr);
}

fn node_count(expr: &Expr) -> usize {
    struct Counter {
        count: usize,
    }
    impl Visit<'_> for Counter {
        fn visit_expr(&mut self, expr: &Expr) {
            self.count = self.count.saturating_add(1);
            syn::visit::visit_expr(self, expr);
        }
    }
    let mut counter = Counter { count: 0 };
    counter.visit_expr(expr);
    counter.count
}

fn callee_path(expr: &Expr) -> Option<&syn::ExprPath> {
    let Expr::Call(call) = expr else {
        return None;
    };
    path_of(&call.func)
}

fn path_of(expr: &Expr) -> Option<&syn::ExprPath> {
    match expr {
        Expr::Path(path) => Some(path),
        Expr::Paren(paren) if paren.attrs.is_empty() => path_of(&paren.expr),
        Expr::Group(group) if group.attrs.is_empty() => path_of(&group.expr),
        _ => None,
    }
}

fn call_has_attrs(expr: &Expr) -> bool {
    match expr {
        Expr::Call(call) => !call.attrs.is_empty(),
        _ => false,
    }
}

fn call_args(expr: &Expr) -> Vec<Expr> {
    let Expr::Call(call) = expr else {
        return Vec::new();
    };
    call.args.iter().cloned().collect()
}

fn call_name(expr: &Expr) -> String {
    callee_path(expr)
        .and_then(|path| path.path.segments.last())
        .map_or_else(
            || "function".to_owned(),
            |segment| segment.ident.to_string(),
        )
}

fn lone_ident(expr: &Expr) -> Option<String> {
    let Expr::Path(path) = expr else {
        return None;
    };
    if path.qself.is_some() || path.path.leading_colon.is_some() {
        return None;
    }
    path.path.get_ident().map(ToString::to_string)
}

fn is_pascal(name: &str) -> bool {
    stripped(name)
        .chars()
        .next()
        .is_some_and(char::is_uppercase)
}

fn same_name(left: &str, right: &str) -> bool {
    stripped(left) == stripped(right)
}

fn stripped(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

fn helper_reason(name: &str, detail: &str) -> String {
    format!("helper `{name}` was not inlined: {detail}")
}

fn duplicate_reason(name: &str) -> String {
    helper_reason(
        name,
        &format!("more than one function in this file is named `{name}`"),
    )
}

fn depth_reason(name: &str) -> String {
    format!("function call `{name}` remains after one level of helper inlining")
}

fn limit_expr(reason: &str) -> Expr {
    let name = Ident::new(LIMIT_MACRO, proc_macro2::Span::call_site());
    let lit = syn::LitStr::new(reason, proc_macro2::Span::call_site());
    syn::parse_quote!(#name!(#lit))
}

fn paren(expr: &Expr) -> Expr {
    syn::parse_quote!((#expr))
}

fn macro_reason(expr: &Expr) -> Option<String> {
    let Expr::Macro(mac) = expr else {
        return None;
    };
    if !mac.mac.path.is_ident(LIMIT_MACRO) {
        return None;
    }
    Some(match syn::parse2::<syn::LitStr>(mac.mac.tokens.clone()) {
        Ok(lit) => lit.value(),
        Err(_) => "function call remains after one level of helper inlining".to_owned(),
    })
}

fn target_params(function: &ItemFn) -> Vec<String> {
    plain_params(function).unwrap_or_default()
}

fn normalize_affine(block: &mut syn::Block, params: &[String]) {
    struct Norm<'a> {
        params: &'a [String],
    }

    impl VisitMut for Norm<'_> {
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            if let Expr::Binary(binary) = expr {
                fold_comparison(binary, self.params);
            }
            syn::visit_mut::visit_expr_mut(self, expr);
        }
    }

    Norm { params }.visit_block_mut(block);
}

fn fold_comparison(binary: &mut syn::ExprBinary, params: &[String]) {
    if !is_comparison(&binary.op) {
        return;
    }
    if let Some((name, offset)) = affine(&binary.left, params)
        && offset != 0
        && let Some(literal) = const_int(&binary.right)
        && let Some(shifted) = literal.checked_sub(offset)
        && let Some(right) = lit_expr(shifted)
    {
        *binary.left = path_expr(&name);
        *binary.right = right;
        return;
    }
    if let Some((name, offset)) = affine(&binary.right, params)
        && offset != 0
        && let Some(literal) = const_int(&binary.left)
        && let Some(shifted) = literal.checked_sub(offset)
        && let Some(left) = lit_expr(shifted)
    {
        *binary.right = path_expr(&name);
        *binary.left = left;
    }
}

fn is_comparison(op: &BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_)
    )
}

/// `param + k` or `param - k`, parentheses included. `k` is the amount added to the parameter.
fn affine(expr: &Expr, params: &[String]) -> Option<(String, i128)> {
    let expr = strip(expr);
    match expr {
        Expr::Path(_) => {
            let name = lone_ident(expr)?;
            params
                .iter()
                .any(|param| same_name(param, &name))
                .then_some((name, 0))
        }
        Expr::Binary(binary) => match &binary.op {
            BinOp::Add(_) => add_offset(&binary.left, &binary.right, params),
            BinOp::Sub(_) => {
                let (name, offset) = affine(&binary.left, params)?;
                let right = const_int(&binary.right)?;
                Some((name, offset.checked_sub(right)?))
            }
            _ => None,
        },
        _ => None,
    }
}

fn add_offset(left: &Expr, right: &Expr, params: &[String]) -> Option<(String, i128)> {
    if let Some((name, offset)) = affine(left, params)
        && affine(right, params).is_none()
        && let Some(value) = const_int(right)
    {
        return Some((name, offset.checked_add(value)?));
    }
    if let Some((name, offset)) = affine(right, params)
        && affine(left, params).is_none()
        && let Some(value) = const_int(left)
    {
        return Some((name, offset.checked_add(value)?));
    }
    None
}

fn const_int(expr: &Expr) -> Option<i128> {
    match strip(expr) {
        Expr::Lit(lit) => match &lit.lit {
            syn::Lit::Int(value) => value.base10_parse().ok(),
            _ => None,
        },
        Expr::Unary(unary) if matches!(unary.op, UnOp::Neg(_)) => {
            const_int(&unary.expr)?.checked_neg()
        }
        Expr::Binary(binary) => {
            let left = const_int(&binary.left)?;
            let right = const_int(&binary.right)?;
            match &binary.op {
                BinOp::Add(_) => left.checked_add(right),
                BinOp::Sub(_) => left.checked_sub(right),
                BinOp::Mul(_) => left.checked_mul(right),
                _ => None,
            }
        }
        _ => None,
    }
}

fn strip(expr: &Expr) -> &Expr {
    match expr {
        Expr::Paren(paren) if paren.attrs.is_empty() => strip(&paren.expr),
        Expr::Group(group) if group.attrs.is_empty() => strip(&group.expr),
        other => other,
    }
}

fn path_expr(name: &str) -> Expr {
    let ident = if let Some(raw) = name.strip_prefix("r#") {
        Ident::new_raw(raw, proc_macro2::Span::call_site())
    } else {
        Ident::new(name, proc_macro2::Span::call_site())
    };
    syn::parse_quote!(#ident)
}

/// An integer literal. Negatives are unary minus, because `-2` is not one token.
/// `i128::MIN` has no positive magnitude and is left unfolded.
fn lit_expr(value: i128) -> Option<Expr> {
    let span = proc_macro2::Span::call_site();
    if value < 0 {
        let positive = value.checked_neg()?;
        let literal = LitInt::new(&positive.to_string(), span);
        return Some(syn::parse_quote!(-(#literal)));
    }
    let literal = LitInt::new(&value.to_string(), span);
    Some(Expr::Lit(syn::ExprLit {
        attrs: Vec::new(),
        lit: syn::Lit::Int(literal),
    }))
}

/// Documentation, lints, and inert markers. `cfg` is not inert: it can remove the item.
fn attribute_is_inert(attr: &syn::Attribute) -> bool {
    if matches!(attr.style, syn::AttrStyle::Inner(_)) {
        return false;
    }
    match &attr.meta {
        syn::Meta::NameValue(meta) => meta.path.is_ident("doc"),
        syn::Meta::List(meta) => {
            meta.path.is_ident("doc")
                || is_lint_level(&meta.path)
                || meta.path.is_ident("must_use")
                || meta.path.is_ident("inline")
        }
        syn::Meta::Path(path) => {
            path.is_ident("must_use") || path.is_ident("inline") || path.is_ident("track_caller")
        }
    }
}

fn is_lint_level(path: &syn::Path) -> bool {
    path.is_ident("allow")
        || path.is_ident("expect")
        || path.is_ident("warn")
        || path.is_ident("deny")
        || path.is_ident("forbid")
}

#[cfg(test)]
mod tests {
    use syn::Item;
    use syn::visit::Visit;

    use super::{apply, find_limit};

    fn rewrite(source: &str, name: &str) -> syn::ItemFn {
        let file = syn::parse_file(source).unwrap_or_else(|error| panic!("parse: {error}"));
        let mut target = file
            .items
            .iter()
            .find_map(|item| match item {
                Item::Fn(function) if function.sig.ident == name => Some(function.clone()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing {name}"));
        apply(&mut target, &file, None, None);
        target
    }

    fn idents(function: &syn::ItemFn) -> (Vec<String>, Vec<String>) {
        struct Names<'a> {
            bindings: &'a mut Vec<String>,
            paths: &'a mut Vec<String>,
        }
        impl Visit<'_> for Names<'_> {
            fn visit_pat_ident(&mut self, ident: &syn::PatIdent) {
                self.bindings.push(ident.ident.to_string());
                syn::visit::visit_pat_ident(self, ident);
            }
            fn visit_expr_path(&mut self, expr: &syn::ExprPath) {
                if let Some(ident) = expr.path.get_ident() {
                    self.paths.push(ident.to_string());
                }
            }
        }
        let mut bindings = Vec::new();
        let mut paths = Vec::new();
        let mut names = Names {
            bindings: &mut bindings,
            paths: &mut paths,
        };
        names.visit_block(&function.block);
        (bindings, paths)
    }

    #[test]
    fn alpha_rename_keeps_the_argument_binding() {
        let target = rewrite(
            "fn helper(x: i32) -> i32 { match x { y if y > 0 => y, _ => 0 } }\nfn call(y: i32) -> i32 { helper(y + 2) }\n",
            "call",
        );
        let (bindings, paths) = idents(&target);
        assert!(
            bindings.iter().any(|name| name.starts_with("__inl_")),
            "bindings {bindings:?}"
        );
        assert!(
            !bindings.iter().any(|name| name == "y"),
            "bindings {bindings:?}"
        );
        assert!(paths.iter().any(|name| name == "y"), "paths {paths:?}");
    }

    #[test]
    fn a_let_binding_is_substituted_before_the_argument() {
        let target = rewrite(
            "fn helper(x: i32) -> i32 { let y = 1; x + y }\nfn call(y: i32) -> i32 { helper(y) }\n",
            "call",
        );
        let (bindings, paths) = idents(&target);
        assert!(
            bindings.is_empty(),
            "the let should be substituted, bindings {bindings:?}"
        );
        assert!(paths.iter().any(|name| name == "y"), "paths {paths:?}");
    }

    #[test]
    fn a_recursive_helper_keeps_a_recursion_reason() {
        let target = rewrite(
            "fn steps(n: i32) -> i32 { steps(n) }\nfn quick(n: i32) -> bool { steps(n) < 5 }\n",
            "quick",
        );
        let reason = target.block.stmts.iter().find_map(|stmt| {
            let syn::Stmt::Expr(expr, _) = stmt else {
                return None;
            };
            find_limit(expr)
        });
        assert!(
            reason
                .as_deref()
                .is_some_and(|text| text.contains("it is recursive")),
            "reason {reason:?}"
        );
    }

    #[test]
    fn an_inlined_offset_comparison_shifts_the_literal() {
        let target = rewrite(
            "fn base(x: i32) -> i32 { x + 1 }\nfn f(x: i32) -> bool { base(x) > 10 }\n",
            "f",
        );
        assert!(
            contains_int(&target, "9") && !contains_add(&target),
            "expected x > 9"
        );
    }

    #[test]
    fn shifting_below_zero_uses_unary_minus() {
        let target = rewrite(
            "fn helper(x: i32) -> i32 { x + 20 }\nfn call(x: i32) -> bool { helper(x) > 10 }\n",
            "call",
        );
        assert!(
            contains_negated(&target, "10") && !contains_add(&target),
            "expected a comparison with -(10) and no addition"
        );
    }

    fn contains_int(function: &syn::ItemFn, digits: &str) -> bool {
        let mut found = false;
        Digit {
            digits,
            found: &mut found,
        }
        .visit_block(&function.block);
        found
    }

    fn contains_add(function: &syn::ItemFn) -> bool {
        let mut found = false;
        Add { found: &mut found }.visit_block(&function.block);
        found
    }

    fn contains_negated(function: &syn::ItemFn, digits: &str) -> bool {
        let mut found = false;
        Negated {
            digits,
            found: &mut found,
        }
        .visit_block(&function.block);
        found
    }

    struct Digit<'a> {
        digits: &'a str,
        found: &'a mut bool,
    }

    impl Visit<'_> for Digit<'_> {
        fn visit_lit_int(&mut self, lit: &syn::LitInt) {
            if lit.base10_digits() == self.digits {
                *self.found = true;
            }
        }
    }

    struct Add<'a> {
        found: &'a mut bool,
    }

    impl Visit<'_> for Add<'_> {
        fn visit_bin_op(&mut self, op: &syn::BinOp) {
            if matches!(op, syn::BinOp::Add(_)) {
                *self.found = true;
            }
        }
    }

    struct Negated<'a> {
        digits: &'a str,
        found: &'a mut bool,
    }

    impl Visit<'_> for Negated<'_> {
        fn visit_expr_unary(&mut self, expr: &syn::ExprUnary) {
            let inner = match &*expr.expr {
                syn::Expr::Paren(paren) => &*paren.expr,
                syn::Expr::Group(group) => &*group.expr,
                other => other,
            };
            if matches!(expr.op, syn::UnOp::Neg(_))
                && let syn::Expr::Lit(lit) = inner
                && let syn::Lit::Int(value) = &lit.lit
                && value.base10_digits() == self.digits
            {
                *self.found = true;
            }
            syn::visit::visit_expr_unary(self, expr);
        }
    }
}
