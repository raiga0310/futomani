//! Whole-project scanning for project mode.
//!
//! When no files are named, the target and its tests are resolved
//! across a Cargo project: `cargo metadata` supplies the workspace
//! model, and every Rust source of the member packages' library,
//! binary, and integration-test targets is read. Type and function
//! information is picked up from the sources themselves; nothing is
//! compiled.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// One source file of the project.
#[derive(Debug, Clone)]
pub struct ProjectFile {
    /// The file path.
    pub path: PathBuf,
    /// The file contents.
    pub source: String,
}

/// A loaded Cargo project: its root and every scanned source file.
#[derive(Debug, Clone)]
pub struct Project {
    /// The workspace root.
    pub root: PathBuf,
    /// The scanned files, sorted by path.
    pub files: Vec<ProjectFile>,
}

/// Loads the Cargo project at the manifest (or the project containing
/// the working directory) and reads its sources.
///
/// # Errors
///
/// Returns a message when `cargo metadata` fails or no source files
/// are found.
pub fn load_project(manifest_path: Option<&Path>) -> Result<Project, String> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut command = Command::new(cargo);
    command.args([
        "metadata",
        "--format-version",
        "1",
        "--no-deps",
        "--offline",
    ]);
    if let Some(manifest) = manifest_path {
        command.arg("--manifest-path").arg(manifest);
    }
    let output = command
        .output()
        .map_err(|error| format!("could not run cargo metadata: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let metadata: serde_json::Value = serde_json::from_slice(&output.stdout)
        .map_err(|error| format!("could not parse cargo metadata: {error}"))?;
    let root = metadata
        .get("workspace_root")
        .and_then(serde_json::Value::as_str)
        .map(PathBuf::from)
        .ok_or_else(|| "cargo metadata did not report a workspace root".to_string())?;
    let members: Vec<&str> = metadata
        .get("workspace_members")
        .and_then(serde_json::Value::as_array)
        .map(|ids| ids.iter().filter_map(serde_json::Value::as_str).collect())
        .unwrap_or_default();
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Some(packages) = metadata
        .get("packages")
        .and_then(serde_json::Value::as_array)
    {
        for package in packages {
            let is_member = package
                .get("id")
                .and_then(serde_json::Value::as_str)
                .is_some_and(|id| members.contains(&id));
            if !is_member {
                continue;
            }
            let Some(targets) = package.get("targets").and_then(serde_json::Value::as_array) else {
                continue;
            };
            for target in targets {
                let kinds: Vec<&str> = target
                    .get("kind")
                    .and_then(serde_json::Value::as_array)
                    .map(|kinds| kinds.iter().filter_map(serde_json::Value::as_str).collect())
                    .unwrap_or_default();
                if !kinds
                    .iter()
                    .any(|kind| matches!(*kind, "lib" | "bin" | "test"))
                {
                    continue;
                }
                if let Some(src_path) = target.get("src_path").and_then(serde_json::Value::as_str)
                    && let Some(dir) = Path::new(src_path).parent()
                {
                    dirs.push(dir.to_path_buf());
                }
            }
        }
    }
    dirs.sort();
    dirs.dedup();
    let mut paths: Vec<PathBuf> = Vec::new();
    for dir in &dirs {
        collect_rs_files(dir, &mut paths);
    }
    paths.sort();
    paths.dedup();
    let mut files = Vec::new();
    for path in paths {
        if let Ok(source) = fs::read_to_string(&path) {
            files.push(ProjectFile { path, source });
        }
    }
    if files.is_empty() {
        return Err("the project has no readable Rust sources".to_string());
    }
    Ok(Project { root, files })
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = entries
        .filter_map(|entry| entry.ok().map(|e| e.path()))
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
}

/// The view of one file that a free-function diagnosis reads: its
/// top-level functions, struct and enum declarations, sliced from
/// the original text. Module declarations and other items the
/// implementation reader does not accept are left out.
#[must_use]
pub fn function_view(source: &str) -> String {
    use syn::spanned::Spanned;
    let Ok(file) = syn::parse_file(source) else {
        return source.to_string();
    };
    let mut view = String::new();
    for item in &file.items {
        if matches!(
            item,
            syn::Item::Fn(_) | syn::Item::Struct(_) | syn::Item::Enum(_)
        ) {
            let range = item.span().byte_range();
            if let Some(text) = source.get(range) {
                view.push_str(text);
                view.push('\n');
            }
        }
    }
    view
}
