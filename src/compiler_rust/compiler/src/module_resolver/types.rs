//! Type definitions for module resolution.
//!
//! This module contains the core types used in module resolution:
//! - DirectoryManifest: Parsed __init__.spl structure
//! - ChildModule: Child module declaration
//! - ResolvedModule: Resolved module information
//! - ModuleResolver: Main resolver struct

use crate::fs_probe::{p_exists, p_is_dir, p_is_file};
use simple_dependency_tracker::symbol::ProjectSymbols;
use simple_parser::ast::{Attribute, AutoImportStmt, Capability, CommonUseStmt, ExportUseStmt, ModulePath, Visibility};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use crate::error::CompileError;

/// Compiler backend for a file extension
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerBackend {
    /// Full interpreter pipeline
    Interpreted,
    /// Cranelift JIT compilation
    Cranelift,
}

/// File mode determines auto-imports and default behavior
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FileMode {
    /// Standard Simple code
    Standard,
    /// Shell scripting mode (auto-imports std.shell.*)
    Shell,
    /// Data notation (SDN)
    Data,
}

/// Configuration for a file extension
#[derive(Debug, Clone)]
pub struct ExtensionConfig {
    /// File extension (without dot)
    pub extension: &'static str,
    /// Compiler backend
    pub backend: CompilerBackend,
    /// File mode
    pub mode: FileMode,
    /// Description
    pub description: &'static str,
}

/// Known extension configurations
pub static EXTENSION_CONFIGS: &[ExtensionConfig] = &[
    ExtensionConfig {
        extension: "spl",
        backend: CompilerBackend::Interpreted,
        mode: FileMode::Standard,
        description: "Simple language source",
    },
    ExtensionConfig {
        extension: "simple",
        backend: CompilerBackend::Interpreted,
        mode: FileMode::Standard,
        description: "Simple language source (alt extension)",
    },
    ExtensionConfig {
        extension: "sscript",
        backend: CompilerBackend::Interpreted,
        mode: FileMode::Standard,
        description: "Simple script",
    },
    ExtensionConfig {
        extension: "shs",
        backend: CompilerBackend::Interpreted,
        mode: FileMode::Shell,
        description: "Simple shell script",
    },
    ExtensionConfig {
        extension: "sdn",
        backend: CompilerBackend::Interpreted,
        mode: FileMode::Data,
        description: "Simple data notation",
    },
];

/// Look up extension config by extension string
pub fn get_extension_config(ext: &str) -> Option<&'static ExtensionConfig> {
    EXTENSION_CONFIGS.iter().find(|c| c.extension == ext)
}

/// Get the file mode for an extension
pub fn get_file_mode(ext: &str) -> FileMode {
    get_extension_config(ext).map(|c| c.mode).unwrap_or(FileMode::Standard)
}

/// Get the compiler backend for an extension
pub fn get_compiler_backend(ext: &str) -> CompilerBackend {
    get_extension_config(ext)
        .map(|c| c.backend)
        .unwrap_or(CompilerBackend::Interpreted)
}

/// Result type for module resolution operations
pub type ResolveResult<T> = Result<T, CompileError>;

/// Represents a parsed __init__.spl directory manifest
#[derive(Debug, Clone, Default)]
pub struct DirectoryManifest {
    /// Directory name (must match directory)
    pub name: String,
    /// Directory-level attributes (#[no_gc], #[async], etc.)
    pub attributes: Vec<Attribute>,
    /// Child module declarations (mod name, pub mod name)
    pub child_modules: Vec<ChildModule>,
    /// Directory prelude imports (common use)
    pub common_uses: Vec<CommonUseStmt>,
    /// Public re-exports (export use)
    pub exports: Vec<ExportUseStmt>,
    /// Macro auto-imports (auto import)
    pub auto_imports: Vec<AutoImportStmt>,
    /// Friend packages declared via `friend <package.path>`
    pub friends: Vec<ModulePath>,
    /// Symbols exported to friends via `internal_export <name>`
    pub internal_exports: Vec<String>,
    /// Required capabilities (from `requires [pure, io, ...]`)
    /// Empty means unrestricted (all effects allowed)
    pub capabilities: Vec<Capability>,
    /// Whether this directory has the #[bypass] attribute.
    /// Bypass directories are transparent for access control — they act as if
    /// no __init__.spl exists. Only valid for directories with no .spl code files.
    pub is_bypass: bool,
}

/// A child module declaration from __init__.spl
#[derive(Debug, Clone)]
pub struct ChildModule {
    /// Module name
    pub name: String,
    /// Visibility (pub mod vs mod)
    pub visibility: Visibility,
    /// Module-specific attributes
    pub attributes: Vec<Attribute>,
}

/// Resolved module information
#[derive(Debug, Clone)]
pub struct ResolvedModule {
    /// Filesystem path to the module
    pub path: PathBuf,
    /// The module path used to reference it
    pub module_path: simple_parser::ast::ModulePath,
    /// Whether this is a directory module (__init__.spl)
    pub is_directory: bool,
    /// Directory manifest if this is a directory module
    pub manifest: Option<DirectoryManifest>,
}

//==============================================================================
// Module Lifecycle Management (FR-COMPILER-010)
//==============================================================================

/// Lifecycle state of a module in the compilation pipeline.
///
/// States advance monotonically: Unloaded → Loading → Parsed → TypeChecked
/// → Lowered → Compiled.  The `Loading` state guards against circular imports.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ModuleState {
    /// Module has not been encountered yet.
    Unloaded,
    /// Module is currently being parsed/lowered (cycle guard).
    Loading,
    /// Source file has been parsed into an AST.
    Parsed,
    /// Types have been resolved and checked.
    TypeChecked,
    /// HIR has been lowered from the AST.
    Lowered,
    /// Machine code / bytecode has been emitted.
    Compiled,
}

impl ModuleState {
    /// Returns `true` if the module has progressed at least to `Lowered`.
    pub fn is_lowered(&self) -> bool {
        *self >= ModuleState::Lowered
    }

    /// Returns `true` while the module is actively being processed (cycle guard).
    pub fn is_loading(&self) -> bool {
        *self == ModuleState::Loading
    }
}

/// Tracks the lifecycle state for each module seen during a compilation run.
///
/// Wraps the raw `loaded_modules: HashSet<PathBuf>` already stored in
/// `Lowerer` by recording the fine-grained state instead of a boolean.
/// The `Lowerer` can delegate its duplicate-loading checks to this tracker.
#[derive(Debug, Default)]
pub struct ModuleLifecycle {
    states: HashMap<PathBuf, ModuleState>,
}

impl ModuleLifecycle {
    /// Create an empty lifecycle tracker.
    pub fn new() -> Self {
        Self { states: HashMap::new() }
    }

    /// Return the current state of a module, defaulting to `Unloaded`.
    pub fn state(&self, path: &Path) -> ModuleState {
        self.states.get(path).copied().unwrap_or(ModuleState::Unloaded)
    }

    /// Advance a module to the given state.  Silently ignores regressions
    /// (a state can never move backwards).
    pub fn advance(&mut self, path: PathBuf, new_state: ModuleState) {
        let entry = self.states.entry(path).or_insert(ModuleState::Unloaded);
        if new_state > *entry {
            *entry = new_state;
        }
    }

    /// Returns `true` if the module is already loaded (at or past `Lowered`).
    pub fn is_loaded(&self, path: &Path) -> bool {
        self.state(path).is_lowered()
    }

    /// Returns `true` if the module is currently mid-load (cycle guard).
    pub fn is_loading(&self, path: &Path) -> bool {
        self.state(path).is_loading()
    }

    /// Mark a module as `Loading` to begin processing it.  Returns `false`
    /// if the module is already being loaded (circular import detected).
    pub fn begin_loading(&mut self, path: PathBuf) -> bool {
        let current = self.state(&path);
        if current == ModuleState::Loading || current.is_lowered() {
            return false;
        }
        self.advance(path, ModuleState::Loading);
        true
    }
}

/// Module resolver that maps module paths to filesystem locations
#[derive(Debug)]
pub struct ModuleResolver {
    /// Project root directory (where simple.toml lives)
    pub(super) project_root: PathBuf,
    /// Source root directory (from simple.toml [project].root)
    pub(super) source_root: PathBuf,
    /// Additional source roots available for native multi-root builds.
    pub(super) extra_source_roots: Vec<PathBuf>,
    /// Project-scoped logical type root (project_root/src/type)
    pub(super) type_root: PathBuf,
    /// Default owned domain used for bare type imports
    pub(super) default_type_domain: String,
    /// Standard library root directory (src/lib/std/src)
    pub(super) stdlib_root: Option<PathBuf>,
    /// Cached directory manifests
    pub(super) manifests: HashMap<PathBuf, DirectoryManifest>,
    /// Enabled features
    pub(super) features: HashSet<String>,
    /// Profile definitions (name -> (attributes, imports))
    pub(super) profiles: HashMap<String, (Vec<String>, Vec<String>)>,
    /// Project-wide symbol tables
    pub(super) project_symbols: ProjectSymbols,
    /// Variant overlay (`variants/`) candidate roots, absolute, in precedence
    /// order (selected before default). Empty = overlay inactive (default).
    /// Searched after relative resolution, before stdlib. Mirrors the
    /// self-hosted resolver (src/compiler/99.loader/module_resolver).
    pub(super) var_roots: Vec<PathBuf>,
}

impl ModuleResolver {
    /// Create a new module resolver for a project
    pub fn new(project_root: PathBuf, source_root: PathBuf) -> Self {
        let stdlib_root = detect_stdlib_root(&project_root, &source_root);
        let var_roots = super::var_overlay::compute_var_roots(&project_root);

        Self {
            type_root: project_root.join("src").join("type"),
            project_root,
            source_root,
            extra_source_roots: Vec::new(),
            default_type_domain: "simple-lang".to_string(),
            stdlib_root,
            manifests: HashMap::new(),
            features: HashSet::new(),
            profiles: HashMap::new(),
            project_symbols: ProjectSymbols::new(),
            var_roots,
        }
    }

    /// Activate the `variants/` overlay with absolute candidate roots in
    /// precedence order (selected before default). No-op when `roots` is empty.
    pub fn with_var_roots(mut self, roots: Vec<PathBuf>) -> Self {
        self.var_roots = roots;
        self
    }

    /// Create a resolver for single-file mode (no project)
    pub fn single_file(file_path: &Path) -> Self {
        Self::single_file_with_project_hint(file_path, None)
    }

    /// Create a resolver for single-file mode, optionally borrowing project context
    /// from a separate hint path when the source file itself lives outside the project tree.
    pub fn single_file_with_project_hint(file_path: &Path, project_hint: Option<&Path>) -> Self {
        let normalized_file_path = normalize_input_path(file_path);
        let parent = normalized_file_path.parent().unwrap_or(Path::new(".")).to_path_buf();
        let project_root = project_hint
            .and_then(find_project_root)
            .or_else(|| find_project_root(&normalized_file_path))
            .unwrap_or_else(|| parent.clone());
        let source_root = if p_is_dir(&project_root.join("src")) {
            project_root.join("src")
        } else {
            parent.clone()
        };
        let stdlib_root = detect_stdlib_root(&project_root, &parent);
        let var_roots = super::var_overlay::compute_var_roots(&project_root);

        Self {
            type_root: project_root.join("src").join("type"),
            project_root,
            source_root,
            extra_source_roots: Vec::new(),
            default_type_domain: "simple-lang".to_string(),
            stdlib_root,
            manifests: HashMap::new(),
            features: HashSet::new(),
            profiles: HashMap::new(),
            project_symbols: ProjectSymbols::new(),
            var_roots,
        }
    }

    /// Set enabled features
    pub fn with_features(mut self, features: HashSet<String>) -> Self {
        self.features = features;
        self
    }

    /// Set additional source roots searched for top-level imports.
    pub fn with_extra_source_roots(mut self, roots: Vec<PathBuf>) -> Self {
        self.extra_source_roots = roots;
        self
    }

    /// Set profile definitions
    pub fn with_profiles(mut self, profiles: HashMap<String, (Vec<String>, Vec<String>)>) -> Self {
        self.profiles = profiles;
        self
    }

    /// Get the project root
    pub fn project_root(&self) -> &std::path::Path {
        &self.project_root
    }

    /// The project root and the directories above it up to the enclosing
    /// repository (`.git` or `.jj`), nearest first. Only the project root when
    /// no repository encloses it: a folder above it is then unrelated.
    /// Bug: seed_import_binds_to_unrelated_src_without_repository_2026-12-24.
    pub(super) fn enclosing_roots(&self) -> Vec<PathBuf> {
        let mut roots = Vec::new();
        for dir in self.project_root.ancestors() {
            roots.push(dir.to_path_buf());
            if p_exists(&dir.join(".git")) || p_is_dir(&dir.join(".jj")) {
                return roots;
            }
        }
        roots.truncate(1);
        roots
    }

    /// Get the source root
    pub fn source_root(&self) -> &std::path::Path {
        &self.source_root
    }

    /// Check if a feature is enabled
    pub fn is_feature_enabled(&self, name: &str) -> bool {
        self.features.contains(name)
    }

    /// Get profile definition
    pub fn get_profile(&self, name: &str) -> Option<&(Vec<String>, Vec<String>)> {
        self.profiles.get(name)
    }

    /// Get mutable access to project symbols.
    pub fn project_symbols_mut(&mut self) -> &mut ProjectSymbols {
        &mut self.project_symbols
    }

    /// Get project symbols.
    pub fn project_symbols(&self) -> &ProjectSymbols {
        &self.project_symbols
    }
}

fn normalize_input_path(path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map(|cwd| cwd.join(path))
            .unwrap_or_else(|_| path.to_path_buf())
    }
}

fn find_project_root(path: &Path) -> Option<PathBuf> {
    let normalized = normalize_input_path(path);
    let mut current = if p_is_dir(&normalized) {
        normalized
    } else {
        normalized.parent()?.to_path_buf()
    };

    loop {
        if p_is_dir(&current.join("src")) || p_is_file(&current.join("Cargo.toml")) {
            return Some(workspace_root_enclosing_src(&current).unwrap_or(current));
        }
        if !current.pop() {
            return None;
        }
    }
}

/// A `src/`-bearing directory that itself lives under the enclosing
/// repository/workspace's `src/` tree (e.g. `src/lib/nogc_sync_mut/src/`) is a
/// nested library package, not a project. Taking it as the project root made
/// `source_root` = `<pkg>/src`, so a `src/lib/<pkg>/**` ENTRY file could not
/// resolve `app.*` (E1034, `module path segment 'app' not found`) while the
/// same file imported from an `src/app/**` entry resolved fine. Return the
/// workspace root instead. A Cargo crate is a real project and is kept; a
/// `src/`-bearing dir outside the workspace's `src/` (spec-mirror dirs under
/// `test/**`) is kept too.
/// See doc/08_tracking/bug/lib_entry_file_cannot_resolve_app_prefix_imports_2026-08-17.md
fn workspace_root_enclosing_src(nearest: &Path) -> Option<PathBuf> {
    if p_is_file(&nearest.join("Cargo.toml")) {
        return None;
    }
    let mut current = nearest.parent()?.to_path_buf();
    loop {
        if p_exists(&current.join(".git")) || p_is_dir(&current.join(".jj")) {
            let ws_src = current.join("src");
            return if p_is_dir(&ws_src) && nearest.starts_with(&ws_src) {
                Some(current)
            } else {
                None
            };
        }
        if !current.pop() {
            return None;
        }
    }
}

fn detect_stdlib_root(project_root: &Path, file_parent: &Path) -> Option<PathBuf> {
    let stdlib_candidates = [
        "src/compiler_rust/lib/std/src",
        "src/lib",
        "src/std",
        "src/std/src",
        "src/lib/std/src",
        "simple/std_lib/src",
        "std_lib/src",
    ];

    for candidate_path in &stdlib_candidates {
        let candidate = project_root.join(candidate_path);
        if p_exists(&candidate) {
            return Some(candidate);
        }
    }

    // Climb to the repository/workspace boundary below (or to `/` when no
    // `.git`/`.jj` ancestor exists), not a fixed depth.
    // A five-level cap stopped short of the repo root for any file six or more
    // directories deep (e.g. test/01_unit/lib/nogc_async_mut/gpu/x_spec.spl)
    // whenever `project_root` was a spec-mirror dir holding its own `src/`
    // (test/01_unit/lib/nogc_async_mut/src/), so `common.*` / `std.*` imports
    // failed on the run/HIR lane while the interpreter lane resolved them.
    // On the climb, the project stdlib `src/lib` (where `std.*` and the
    // `common`/`nogc_*` families live) wins over the Rust seed's own
    // `src/compiler_rust/lib/std/src`, which sits first in the list above and
    // would otherwise be picked at the repository root. The first `src/lib`
    // met on the climb wins, including an intermediate one.
    let mut current = file_parent.to_path_buf();
    loop {
        let project_stdlib = current.join("src/lib");
        if p_is_dir(&project_stdlib) {
            return Some(project_stdlib);
        }
        for candidate_path in &stdlib_candidates {
            let candidate = current.join(candidate_path);
            if p_exists(&candidate) {
                return Some(candidate);
            }
        }
        // Never climb out of the enclosing repository/workspace: a sibling
        // checkout or a scratch tree in the parent directory is a different
        // project and must not supply this one's stdlib. A nested git worktree
        // marks its root with a `.git` *file*, so `exists()` (not `is_dir()`)
        // is the right test.
        if p_exists(&current.join(".git")) || p_is_dir(&current.join(".jj")) {
            break;
        }
        if let Some(parent) = current.parent() {
            current = parent.to_path_buf();
        } else {
            break;
        }
    }

    None
}

#[cfg(test)]
mod project_root_tests {
    use super::*;
    use std::fs;

    fn unique_tmp(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "simple_modroot_{}_{}_{}",
            tag,
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// Repro for `lib_entry_file_cannot_resolve_app_prefix_imports_2026-08-17`:
    /// `src/lib/<pkg>/` carries its own nested `src/` (as
    /// `src/lib/nogc_sync_mut/src/` does), so the nearest `src/`-bearing
    /// ancestor of a `src/lib/<pkg>/**` ENTRY file is the package itself, not
    /// the workspace. `app.*` then resolves against `<pkg>/src/app` and fails
    /// with E1034 while the same file imported from an `src/app/**` entry works.
    #[test]
    fn lib_entry_inside_workspace_src_uses_workspace_root() {
        let ws = unique_tmp("libentry");
        fs::write(ws.join(".git"), "gitdir: elsewhere\n").unwrap();
        fs::create_dir_all(ws.join("src/app/test_daemon")).unwrap();
        fs::write(ws.join("src/app/test_daemon/session_types.spl"), "val X = 1\n").unwrap();
        fs::create_dir_all(ws.join("src/lib/pkg/src/app")).unwrap();
        fs::write(ws.join("src/lib/pkg/src/__init__.spl"), "").unwrap();
        fs::create_dir_all(ws.join("src/lib/pkg/runner")).unwrap();
        let entry = ws.join("src/lib/pkg/runner/main.spl");
        fs::write(&entry, "use app.test_daemon.session_types\n").unwrap();

        let resolver = ModuleResolver::single_file(&entry);
        assert_eq!(resolver.project_root(), ws.as_path(), "project root must be the workspace");
        assert_eq!(resolver.source_root(), ws.join("src").as_path(), "source root must be <workspace>/src");

        let resolved = resolver
            .resolve(&simple_parser::ast::ModulePath::new(vec!["app".into(), "test_daemon".into(), "session_types".into()]), &entry)
            .expect("app.* must resolve from a src/lib/** entry file");
        assert_eq!(resolved.path, ws.join("src/app/test_daemon/session_types.spl"));
        let _ = fs::remove_dir_all(&ws);
    }

    /// A project that is NOT inside another workspace's `src/` keeps the
    /// nearest `src/`-bearing ancestor (spec-mirror dirs under `test/**` rely
    /// on this, see `detect_stdlib_root`).
    #[test]
    fn nearest_src_root_kept_outside_workspace_src() {
        let ws = unique_tmp("mirror");
        fs::write(ws.join(".git"), "gitdir: elsewhere\n").unwrap();
        fs::create_dir_all(ws.join("src")).unwrap();
        fs::create_dir_all(ws.join("test/unit/lib/src")).unwrap();
        let entry = ws.join("test/unit/lib/x_spec.spl");
        fs::write(&entry, "").unwrap();

        let resolver = ModuleResolver::single_file(&entry);
        assert_eq!(resolver.project_root(), ws.join("test/unit/lib").as_path());
        let _ = fs::remove_dir_all(&ws);
    }
}
