//! Module path resolution logic.
//!
//! This module handles resolving module paths to filesystem locations,
//! including support for both absolute (crate.*) and relative paths.

use crate::fs_probe::{p_exists, p_is_dir, p_is_file};
use super::types::{DirectoryManifest, ModuleResolver, ResolveResult, ResolvedModule};
use simple_dependency_tracker::{
    graph::ImportKind,
    macro_import::{MacroExports, MacroSymbol},
    resolution::ModPath,
    visibility::Visibility as TrackerVisibility,
};
use simple_parser::ast::{CommonUseStmt, ImportTarget, ModulePath, Visibility};
use simple_parser::Parser;
use std::path::{Path, PathBuf};

use crate::error::{codes, CompileError, ErrorContext};
use crate::stdlib_variant::stdlib_root_candidates_present;

use super::STDLIB_FAMILY_SEARCH_ORDER as STDLIB_FAMILY_DIRS;

thread_local! {
    /// Per-process memo of `find_numbered_dir(parent, segment)`.
    ///
    /// Sibling of `IMPORTED_MODULE_AST` (`hir/lower/import_loader.rs`),
    /// `PATH_KIND_CACHE` (`fs_probe.rs`), and `DIR_LISTING_CACHE`
    /// (`interpreter_module/path_resolution.rs`) — the last of which is the
    /// already-fixed TWIN of this file's `find_numbered_dir`. This copy was
    /// never memoized: every call did a fresh `read_dir(parent)` plus a
    /// `p_is_dir` per entry, and import resolution calls it for every import
    /// of every file, so the same `(parent, segment)` pairs were recomputed
    /// enormous numbers of times.
    ///
    /// Measured 2026-08-31 on a hung
    /// `check-bootstrap-stage2-struct-receiver.shs` route step (93% CPU,
    /// ~3.2 GB RSS, spinning in `NativeProjectBuilder::build`): before this
    /// memo, `find_numbered_dir` / `find_segment_within_numbered_dirs` were
    /// the two most frequently occurring frames in a `sample`; after it, a
    /// re-`sample` of the same route puts all of `module_resolver::resolution`
    /// at under 300 of ~19,000 weighted samples. The hit/miss counters
    /// (`SIMPLE_PERF_COUNTERS=1`, `NUMBERED_DIR_HITS` / `_MISSES`) report the
    /// redundancy directly. NOTE: this memo removes a real redundancy but is
    /// NOT sufficient to make that route finish — the remaining cost is in
    /// `pipeline::native_project::imports` and `hir::lower::import_loader`.
    ///
    /// BUILD-LIFETIME ASSUMPTION: this is a memo of a filesystem probe, so it
    /// is sound only because the source tree is not mutated while a build is
    /// running. That is the same assumption the three sibling caches above
    /// already make. No invalidation mechanism is added here beyond the
    /// existing `clear_module_cache` chain, because nothing in the build
    /// mutates the tree it is reading.
    ///
    /// Per-PROCESS only, NEVER persisted to disk — the repo relies on "edit
    /// `src/lib`, no build needed" (the stdlib is read as source every run),
    /// so an on-disk cache would break that property. A fresh process always
    /// re-probes the filesystem.
    static NUMBERED_DIR_CACHE: std::cell::RefCell<
        std::collections::HashMap<(PathBuf, String), Option<PathBuf>>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());

    /// Per-process memo of `find_segment_within_numbered_dirs(parent, segment)`.
    ///
    /// Deliberately a SEPARATE map from `NUMBERED_DIR_CACHE`: the two
    /// functions answer different questions about the same key ("is there a
    /// `NN.segment` under parent?" vs "is there a `segment` under some
    /// `NN.*` under parent?"). Same lifetime and same assumptions.
    static SEGMENT_WITHIN_NUMBERED_CACHE: std::cell::RefCell<
        std::collections::HashMap<(PathBuf, String), Option<PathBuf>>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
}

/// Drop both numbered-directory memos. Wired into the `clear_module_cache`
/// chain alongside `clear_path_resolution_cache` / `clear_fs_probe_cache`, so
/// a long-lived process that clears the probe caches clears these too — a memo
/// that outlived `PATH_KIND_CACHE` would pin pre-clear answers while `p_is_dir`
/// returned fresh ones.
pub fn clear_numbered_dir_cache() {
    NUMBERED_DIR_CACHE.with(|c| c.borrow_mut().clear());
    SEGMENT_WITHIN_NUMBERED_CACHE.with(|c| c.borrow_mut().clear());
}

/// Find a numbered directory matching the pattern `NN.name` or `NNN.name`.
///
/// The Simple compiler organizes source into numbered layers like:
///   src/compiler/00.common/
///   src/compiler/10.frontend/
///   src/compiler/70.backend/
///
/// When resolving `compiler.frontend`, this function finds `10.frontend` for segment `frontend`.
///
/// Memoized per process — see `NUMBERED_DIR_CACHE`.
fn find_numbered_dir(parent: &Path, segment: &str) -> Option<PathBuf> {
    let key = (parent.to_path_buf(), segment.to_string());
    if let Some(hit) = NUMBERED_DIR_CACHE.with(|c| c.borrow().get(&key).cloned()) {
        crate::perf_counters::bump(&crate::perf_counters::NUMBERED_DIR_HITS, 1);
        return hit;
    }
    crate::perf_counters::bump(&crate::perf_counters::NUMBERED_DIR_MISSES, 1);
    let answer = find_numbered_dir_uncached(parent, segment);
    NUMBERED_DIR_CACHE.with(|c| c.borrow_mut().insert(key, answer.clone()));
    answer
}

fn find_numbered_dir_uncached(parent: &Path, segment: &str) -> Option<PathBuf> {
    let entries = std::fs::read_dir(parent).ok()?;
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        // Match pattern: 1-3 digits, dot, then the segment name
        if let Some(after_dot) = name_str.find('.') {
            let prefix = &name_str[..after_dot];
            let suffix = &name_str[after_dot + 1..];
            // `!prefix.is_empty()` matters here as it does in the two helpers
            // below: `all(is_ascii_digit)` is vacuously true for the empty
            // string, so without it every dotfile directory (`.git`, `.claude`,
            // `.codex-worktrees`) qualifies as a numbered layer directory.
            if suffix == segment
                && !prefix.is_empty()
                && prefix.len() <= 3
                && prefix.chars().all(|c| c.is_ascii_digit())
            {
                let path = parent.join(&*name_str);
                if p_is_dir(&path) {
                    return Some(path);
                }
            }
        }
    }
    None
}

fn find_explicit_numbered_dir(parent: &Path, prefix: &str, suffix: &str) -> Option<PathBuf> {
    if prefix.is_empty() || prefix.len() > 3 || !prefix.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }

    let path = parent.join(format!("{}.{}", prefix, suffix));
    if p_is_dir(&path) {
        Some(path)
    } else {
        None
    }
}

/// Memoized per process — see `SEGMENT_WITHIN_NUMBERED_CACHE`.
fn find_segment_within_numbered_dirs(parent: &Path, segment: &str) -> Option<PathBuf> {
    let key = (parent.to_path_buf(), segment.to_string());
    if let Some(hit) = SEGMENT_WITHIN_NUMBERED_CACHE.with(|c| c.borrow().get(&key).cloned()) {
        crate::perf_counters::bump(&crate::perf_counters::SEGMENT_WITHIN_NUMBERED_HITS, 1);
        return hit;
    }
    crate::perf_counters::bump(&crate::perf_counters::SEGMENT_WITHIN_NUMBERED_MISSES, 1);
    let answer = find_segment_within_numbered_dirs_uncached(parent, segment);
    SEGMENT_WITHIN_NUMBERED_CACHE.with(|c| c.borrow_mut().insert(key, answer.clone()));
    answer
}

fn find_segment_within_numbered_dirs_uncached(parent: &Path, segment: &str) -> Option<PathBuf> {
    let entries = std::fs::read_dir(parent).ok()?;
    for entry in entries.flatten() {
        let path = entry.path();
        if !p_is_dir(&path) {
            continue;
        }
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        let Some(after_dot) = name_str.find('.') else {
            continue;
        };
        let prefix = &name_str[..after_dot];
        if prefix.is_empty() || prefix.len() > 3 || !prefix.chars().all(|c| c.is_ascii_digit()) {
            continue;
        }
        let nested = path.join(segment);
        if p_is_dir(&nested) {
            return Some(nested);
        }
    }
    None
}

fn find_compiler_root(from_file: &Path) -> Option<PathBuf> {
    let mut current = from_file.parent()?;
    loop {
        if current.file_name().and_then(|name| name.to_str()) == Some("compiler") {
            return Some(current.to_path_buf());
        }
        current = current.parent()?;
    }
}

fn find_stdlib_package_root(from_file: &Path) -> Option<PathBuf> {
    let mut current = from_file.parent()?;
    loop {
        let parent = current.parent()?;
        if parent.file_name().and_then(|name| name.to_str()) == Some("lib")
            && parent
                .parent()
                .and_then(|grandparent| grandparent.file_name())
                .and_then(|name| name.to_str())
                == Some("src")
        {
            return Some(current.to_path_buf());
        }
        current = parent;
    }
}

fn find_dotted_dir(current: &Path, segment: &str) -> Option<PathBuf> {
    let parent = current.parent()?;
    let current_name = current.file_name()?.to_str()?;
    let dotted_dir = parent.join(format!("{}.{}", current_name, segment));
    if p_is_dir(&dotted_dir) {
        Some(dotted_dir)
    } else {
        None
    }
}

fn layered_dir_alias_name(current: &Path) -> Option<String> {
    let name = current.file_name()?.to_str()?;
    if let Some(after_dot) = name.find('.') {
        let prefix = &name[..after_dot];
        let suffix = &name[after_dot + 1..];
        if !prefix.is_empty() && prefix.len() <= 3 && prefix.chars().all(|c| c.is_ascii_digit()) {
            return Some(suffix.to_string());
        }
    }
    Some(name.to_string())
}

fn layered_alias_child_dir(current: &Path, segment: &str) -> Option<PathBuf> {
    let alias_name = layered_dir_alias_name(current)?;
    let nested = current.join(alias_name).join(segment);
    if p_is_dir(&nested) {
        Some(nested)
    } else {
        None
    }
}

fn resolve_module_in_dir(dir: &Path, last: &str, original_path: &ModulePath) -> Option<ResolvedModule> {
    let file_path = dir.join(format!("{}.spl", last));
    if p_exists(&file_path) && p_is_file(&file_path) {
        return Some(ResolvedModule {
            path: file_path,
            module_path: original_path.clone(),
            is_directory: false,
            manifest: None,
        });
    }

    // The directory itself may BE the numbered module named `last` (segment
    // `mir_opt` -> `60.mir_opt`): after the same-named file marker, prefer
    // the directory's own package marker over a same-named CHILD package
    // inside it. Without this, `compiler.mir_opt` resolved into the
    // subpackage `60.mir_opt/mir_opt/` whenever one existed, and every name
    // the outer package re-exported (optimizationconfig_debug and friends)
    // silently resolved to nothing in entry-closure builds.
    let dir_name = dir.file_name().and_then(|name| name.to_str()).unwrap_or("");
    let dir_module_name = dir_name.split_once('.').map_or(dir_name, |(_, rest)| rest);
    if dir_module_name == last {
        if let Some(resolved) = resolve_exact_directory_module(dir, original_path) {
            return Some(resolved);
        }
    }

    let dir_path = dir.join(last);
    let init_path = dir_path.join("__init__.spl");
    if p_exists(&init_path) && p_is_file(&init_path) {
        return Some(ResolvedModule {
            path: init_path,
            module_path: original_path.clone(),
            is_directory: true,
            manifest: None,
        });
    }

    let mod_path = dir_path.join("mod.spl");
    if p_exists(&mod_path) && p_is_file(&mod_path) {
        return Some(ResolvedModule {
            path: mod_path,
            module_path: original_path.clone(),
            is_directory: true,
            manifest: None,
        });
    }

    if last == "mod_" {
        let escaped_mod_path = dir.join("mod.spl");
        if p_exists(&escaped_mod_path) && p_is_file(&escaped_mod_path) {
            return Some(ResolvedModule {
                path: escaped_mod_path,
                module_path: original_path.clone(),
                is_directory: false,
                manifest: None,
            });
        }
    }

    let shs_path = dir.join(format!("{}.shs", last));
    if p_exists(&shs_path) && p_is_file(&shs_path) {
        return Some(ResolvedModule {
            path: shs_path,
            module_path: original_path.clone(),
            is_directory: false,
            manifest: None,
        });
    }

    let smf_path = dir.join(format!("{}.smf", last));
    if p_exists(&smf_path) && p_is_file(&smf_path) {
        return Some(ResolvedModule {
            path: smf_path,
            module_path: original_path.clone(),
            is_directory: false,
            manifest: None,
        });
    }

    None
}

fn resolve_exact_directory_module(dir: &Path, original_path: &ModulePath) -> Option<ResolvedModule> {
    let init_path = dir.join("__init__.spl");
    if p_exists(&init_path) && p_is_file(&init_path) {
        return Some(ResolvedModule {
            path: init_path,
            module_path: original_path.clone(),
            is_directory: true,
            manifest: None,
        });
    }

    let mod_path = dir.join("mod.spl");
    if p_exists(&mod_path) && p_is_file(&mod_path) {
        return Some(ResolvedModule {
            path: mod_path,
            module_path: original_path.clone(),
            is_directory: true,
            manifest: None,
        });
    }

    None
}

fn resolve_module_within_numbered_dirs(
    parent: &Path,
    last: &str,
    original_path: &ModulePath,
) -> Option<ResolvedModule> {
    let entries = std::fs::read_dir(parent).ok()?;
    for entry in entries.flatten() {
        let path = entry.path();
        if !p_is_dir(&path) {
            continue;
        }

        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        let Some(after_dot) = name_str.find('.') else {
            continue;
        };
        let prefix = &name_str[..after_dot];
        if prefix.is_empty() || prefix.len() > 3 || !prefix.chars().all(|c| c.is_ascii_digit()) {
            continue;
        }

        if let Some(resolved) = resolve_module_in_dir(&path, last, original_path) {
            return Some(resolved);
        }
    }

    None
}

fn domain_to_dir(domain: &str) -> String {
    domain.replace('-', "_")
}

fn normalize_type_segments(resolver: &ModuleResolver, segments: &[String]) -> Option<Vec<String>> {
    if segments.is_empty() || segments[0] == "crate" {
        return None;
    }

    if segments.len() >= 2 && segments[0].contains('-') {
        let mut normalized = vec!["type".to_string(), domain_to_dir(&segments[0])];
        normalized.extend(segments[1..].iter().cloned());
        return Some(normalized);
    }

    if segments.len() == 1 {
        return Some(vec![
            "type".to_string(),
            domain_to_dir(&resolver.default_type_domain),
            segments[0].clone(),
        ]);
    }

    None
}

fn resolve_stdlib_from_root(
    resolver: &ModuleResolver,
    root: &Path,
    segments: &[String],
    original_path: &ModulePath,
) -> ResolveResult<ResolvedModule> {
    // A "package is its own module" match (`a.pkg.pkg` -> `a/pkg/__init__.spl`,
    // see `resolve_module_in_dir`) is only a fallback: a later family that has
    // the real `a/pkg/pkg.spl` must win. Otherwise an importer outside every
    // family (native-project entry under `test/`) bound
    // `std.mcp_sdk.transport.transport` to `nogc_async_mut/.../transport/__init__.spl`
    // instead of `nogc_sync_mut/.../transport/transport.spl`, so no trait
    // declaration was bound for it.
    // doc/08_tracking/bug/native_user_class_imported_trait_vtable_missing_2026-11-15.md
    let mut deferred: Option<ResolvedModule> = None;
    let bases = std::iter::once(root.to_path_buf())
        .chain(STDLIB_FAMILY_DIRS.iter().map(|subdir| root.join(subdir)).filter(|c| p_is_dir(c)));
    for base in bases {
        if let Ok(resolved) = resolver.resolve_from_base(&base, segments, original_path) {
            if !is_self_package_match(&resolved, segments) {
                return Ok(resolved);
            }
            deferred.get_or_insert(resolved);
        }
    }

    deferred.ok_or_else(|| CompileError::semantic("stdlib module not found".to_string()))
}

/// `segments = [.., pkg, pkg]` resolved to `pkg/__init__.spl` (the package
/// itself), not to a child package `pkg/pkg/__init__.spl`.
fn is_self_package_match(resolved: &ResolvedModule, segments: &[String]) -> bool {
    let n = segments.len();
    if !resolved.is_directory || n < 2 || segments[n - 1] != segments[n - 2] {
        return false;
    }
    let module_name = |dir: Option<&Path>| {
        dir.and_then(|d| d.file_name()).and_then(|s| s.to_str())
            .map(|name| name.split_once('.').map_or(name, |(_, rest)| rest).to_string())
    };
    let package_dir = resolved.path.parent();
    module_name(package_dir).as_deref() == Some(segments[n - 1].as_str())
        && module_name(package_dir.and_then(Path::parent)).as_deref() != Some(segments[n - 1].as_str())
}

fn resolve_stdlib_namespace_from_root(root: &Path, original_path: &ModulePath) -> ResolveResult<ResolvedModule> {
    if let Some(resolved) = resolve_exact_directory_module(root, original_path) {
        return Ok(resolved);
    }

    for subdir in STDLIB_FAMILY_DIRS {
        let candidate = root.join(subdir);
        if p_is_dir(&candidate) {
            if let Some(resolved) = resolve_exact_directory_module(&candidate, original_path) {
                return Ok(resolved);
            }
        }
    }

    Err(CompileError::semantic("stdlib namespace not found".to_string()))
}

fn ordered_source_roots(resolver: &ModuleResolver) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    roots.push(resolver.source_root.clone());
    for root in &resolver.extra_source_roots {
        if !roots.iter().any(|existing| existing == root) {
            roots.push(root.clone());
        }
    }
    roots
}

fn relative_import_base<'a>(from_file: &Path, segments: &'a [String]) -> Option<(PathBuf, &'a [String])> {
    let mut dot_segments = 0usize;
    let mut parent_hops = 0usize;

    for segment in segments {
        if segment.is_empty() || !segment.chars().all(|ch| ch == '.') {
            break;
        }

        dot_segments += 1;
        parent_hops += segment.len().saturating_sub(1);
    }

    if dot_segments == 0 {
        return None;
    }

    let mut base = from_file.parent().unwrap_or(Path::new(".")).to_path_buf();
    for _ in 0..parent_hops {
        if !base.pop() {
            break;
        }
    }

    Some((base, &segments[dot_segments..]))
}

impl ModuleResolver {
    fn resolve_from_stdlib_package_aliases(
        &self,
        package_root: &Path,
        segments: &[String],
        path: &ModulePath,
        from_file: &Path,
    ) -> Option<ResolvedModule> {
        if segments.is_empty() {
            return None;
        }

        let package_src = package_root.join("src");
        let mut attempts: Vec<(&Path, &[String])> = Vec::new();
        attempts.push((package_root, segments));
        let lib_root = package_root.parent();
        if let Some(package_name) = package_root.file_name().and_then(|name| name.to_str()) {
            if segments.len() > 1 && segments[0] == package_name {
                attempts.push((package_root, &segments[1..]));
            }
        }
        if p_is_dir(&package_src) {
            attempts.push((package_src.as_path(), segments));
        }

        if (segments[0] == "std" || segments[0] == "lib") && segments.len() > 1 {
            if p_is_dir(&package_src) {
                attempts.push((package_src.as_path(), &segments[1..]));
            }
            attempts.push((package_root, &segments[1..]));
        }

        if segments[0] == "std" && segments.len() > 2 {
            if segments[1] == "lib" {
                if let Some(lib_root) = lib_root {
                    attempts.push((lib_root, &segments[2..]));
                }
            } else {
                attempts.push((package_root, &segments[1..]));
                if let Some(lib_root) = lib_root {
                    attempts.push((lib_root, &segments[1..]));
                }
            }
        }

        if segments[0] == "src" && segments.len() > 2 && segments[1] == "std" {
            attempts.push((package_root, &segments[2..]));
        }

        if segments[0] == "lib" && segments.len() > 1 {
            if let Some(lib_root) = lib_root {
                attempts.push((lib_root, &segments[1..]));
            }
        }

        if segments[0] == "core" && segments.len() > 1 && p_is_dir(&package_src) {
            attempts.push((package_src.as_path(), &segments[1..]));
        }

        if segments[0] == "app" && segments.len() > 1 {
            attempts.push((package_root, &segments[1..]));
            if segments.len() > 2 && segments[1] == "mcp_jj" {
                let mut mcp_jj_segments = vec!["mcp".to_string(), "jj".to_string()];
                mcp_jj_segments.extend(segments[2..].iter().cloned());
                if let Ok(resolved) = self.resolve_from_base(package_root, &mcp_jj_segments, path) {
                    return Some(resolved);
                }
            }
        }

        for (base, remaining) in attempts {
            if let Ok(resolved) = self.resolve_from_base(base, remaining, path) {
                // An import never names the file it stands in: `std.sffi.x` inside
                // the facade `nogc_sync_mut/sffi/x.spl` is its owner `lib/sffi/x.spl`.
                // Taking the facade left the owner out of the file closure of a
                // native build, and each name re-exported by it became a stub.
                if resolved.path == from_file {
                    continue;
                }
                return Some(resolved);
            }
        }

        None
    }

    /// Resolve a module path to a filesystem path
    ///
    /// # Arguments
    /// * `path` - The module path to resolve (e.g., crate.sys.http.router)
    /// * `from_file` - The file making the import (for relative resolution)
    ///
    /// # Returns
    /// The resolved module information including filesystem path
    pub fn resolve(&self, path: &ModulePath, from_file: &Path) -> ResolveResult<ResolvedModule> {
        let segments = &path.segments;
        if segments.is_empty() {
            let ctx = ErrorContext::new()
                .with_code(codes::MODULE_NOT_FOUND)
                .with_help("provide at least one module path segment");
            return Err(CompileError::semantic_with_context(
                "empty module path".to_string(),
                ctx,
            ));
        }

        if let Some((base_dir, remaining)) = relative_import_base(from_file, segments) {
            let relative_result = if remaining.is_empty() {
                if let Some(resolved) = resolve_exact_directory_module(&base_dir, path) {
                    Ok(resolved)
                } else {
                    Err(CompileError::semantic("relative package module not found".to_string()))
                }
            } else {
                self.resolve_from_base(&base_dir, remaining, path)
            };

            match relative_result {
                Ok(resolved) => return Ok(resolved),
                Err(err) => {
                    if !remaining.is_empty() {
                        if let Some(compiler_root) = find_compiler_root(from_file) {
                            if let Ok(resolved) = self.resolve_from_base(&compiler_root, remaining, path) {
                                return Ok(resolved);
                            }
                        }
                    }
                    return Err(err);
                }
            }
        }

        // `lib.*` is the canonical project stdlib namespace, never a package
        // relative to the importing file. Otherwise `src/app/lib/x.spl` can
        // shadow the intended `src/lib/x.spl` during entry-closure discovery.
        if segments[0] == "lib" && segments.len() > 1 {
            let project_lib = self.project_root.join("src/lib");
            if p_is_dir(&project_lib) {
                return self.resolve_from_base(&project_lib, &segments[1..], path);
            }
        }

        if segments[0] == "compiler_shared" && segments.len() > 2 && segments[1] == "interpreter" {
            for root in ordered_source_roots(self) {
                let compiler_dir = root.join("compiler");
                if p_is_dir(&compiler_dir) {
                    if let Ok(resolved) = self.resolve_from_base(&compiler_dir, &segments[1..], path) {
                        return Ok(resolved);
                    }
                }
            }
        }

        // Treat `compiler.*` as an absolute namespace import.
        // Compiler sources mix numbered layer directories (e.g. `10.frontend`)
        // with symlink aliases (e.g. `frontend`), and routing these imports
        // through the current file's parent first can strand resolution inside
        // alias directories like `src/compiler/frontend/core/compiler`.
        if segments[0] == "compiler" || segments[0] == "compiler_shared" {
            for root in ordered_source_roots(self) {
                let namespace_dir = root.join(&segments[0]);
                if p_is_dir(&namespace_dir) {
                    if segments.len() == 1 {
                        if let Some(resolved) = resolve_exact_directory_module(&namespace_dir, path) {
                            return Ok(resolved);
                        }
                    } else if let Ok(resolved) = self.resolve_from_base(&namespace_dir, &segments[1..], path) {
                        return Ok(resolved);
                    }
                }
            }

            let alt_namespace_dir = self.project_root.join("src").join(&segments[0]);
            if p_is_dir(&alt_namespace_dir) {
                if segments.len() == 1 {
                    if let Some(resolved) = resolve_exact_directory_module(&alt_namespace_dir, path) {
                        return Ok(resolved);
                    }
                } else if let Ok(resolved) = self.resolve_from_base(&alt_namespace_dir, &segments[1..], path) {
                    return Ok(resolved);
                }
            }
        }

        // Determine base directory
        let (base_dir, remaining) = if segments[0] == "crate" {
            // Absolute path from project root
            (self.source_root.clone(), &segments[1..])
        } else {
            // Relative path from current file's directory
            let parent = from_file.parent().unwrap_or(Path::new("."));
            (parent.to_path_buf(), &segments[..])
        };

        // `std.*` / `std_lib.*` are the project's own stdlib namespace and are
        // never a package relative to the importing file — the same rule the
        // `lib.*` branch above already applies. Without it, `use std.x` first
        // tries `<importer's directory>/std/x.spl`, so any `std/` folder that
        // happens to sit near a source file (a spec fixture tree, a scratch
        // checkout, a nested worktree) outranks `src/lib/x.spl`. Editing the
        // real `src/lib` file then changes nothing, which is indistinguishable
        // from "the edit did not matter" — measurements taken that way are
        // silently about a different tree. Skip straight to the project-rooted
        // stdlib strategy below.
        // A bare reserved root (`use lib.{X}`, one segment) is the stdlib root
        // itself. The `lib.*` branch above needs two segments, so a bare `lib`
        // used to fall through to the importer's directory and load a sibling
        // `lib.spl`'s TYPES -- which the interpreter and the flattening loader
        // never load, so JIT `run` died at runtime ("Function 'Acc.add' not
        // found"). When such a sibling exists, say so at compile time.
        let bare_reserved_root = segments.len() == 1 && matches!(segments[0].as_str(), "std" | "std_lib" | "lib");
        let anchored_stdlib = segments[0] == "std" || segments[0] == "std_lib" || bare_reserved_root;
        if bare_reserved_root {
            let root = segments[0].as_str();
            if p_is_file(&base_dir.join(format!("{root}.spl"))) || p_is_file(&base_dir.join(root).join("__init__.spl")) {
                return Err(CompileError::semantic(format!(
                    "cannot resolve import: `{root}` is a reserved stdlib root, so `use {root}...` never imports the sibling module `{root}` beside {}; rename that module",
                    from_file.display()
                )));
            }
        }
        let base_result = if anchored_stdlib {
            Err(CompileError::semantic(format!(
                "stdlib import `{}` resolves from the project stdlib roots only",
                segments.join(".")
            )))
        } else {
            self.resolve_from_base(&base_dir, remaining, path)
        };

        // Try resolving from the base directory first
        match base_result {
            Ok(resolved) => Ok(resolved),
            Err(err) => {
                // Also importer-relative — excluded for the stdlib namespace
                // for the reason given above.
                if let Some(current_dir_name) = layered_dir_alias_name(&base_dir).filter(|_| !anchored_stdlib) {
                    if remaining.len() > 1 && remaining[0] == current_dir_name {
                        if let Ok(resolved) = self.resolve_from_base(&base_dir, &remaining[1..], path) {
                            return Ok(resolved);
                        }
                    }
                }

                if let Some(type_segments) = normalize_type_segments(self, segments) {
                    if let Ok(resolved) = self.resolve_from_base(&self.type_root, &type_segments[1..], path) {
                        return Ok(resolved);
                    }
                }

                if segments[0] != "crate" {
                    if let Some(compiler_root) = find_compiler_root(from_file) {
                        if let Ok(resolved) = self.resolve_from_base(&compiler_root, segments, path) {
                            return Ok(resolved);
                        }
                    }

                    if let Some(package_root) = find_stdlib_package_root(from_file) {
                        if let Some(resolved) =
                            self.resolve_from_stdlib_package_aliases(&package_root, segments, path, from_file)
                        {
                            return Ok(resolved);
                        }
                    }
                }

                // If relative resolution failed, try alternative resolution strategies

                // Strategy 0: Variant overlay (`variants/`) roots — after
                // relative resolution fails, before stdlib. Stable imports only
                // (never crate.*). Roots are absolute, in precedence order
                // (selected before default). Empty by default = inert. Mirrors
                // the self-hosted resolver (src/compiler/99.loader/module_resolver).
                if segments[0] != "crate" {
                    for var_root in &self.var_roots {
                        if let Ok(resolved) = self.resolve_from_base(var_root, segments, path) {
                            return Ok(resolved);
                        }
                    }
                }

                // Strategy 1: Try stdlib
                let mut searched_stdlib_root = false;
                if segments[0] != "crate" {
                    let stdlib_segments = if !segments.is_empty()
                        && (segments[0] == "std_lib" || segments[0] == "std" || segments[0] == "lib")
                    {
                        &segments[1..]
                    } else {
                        segments
                    };

                    let mut stdlib_roots = vec![
                        self.project_root.join("src/lib"),
                        self.project_root.join("src/std"),
                        self.project_root.join("src/compiler_rust/lib/std/src"),
                    ];
                    if let Some(ref stdlib_root) = self.stdlib_root {
                        stdlib_roots.push(stdlib_root.clone());
                    }

                    for root in stdlib_roots {
                        if p_is_dir(&root) {
                            if stdlib_segments.is_empty() {
                                for candidate in stdlib_root_candidates_present(&root) {
                                    searched_stdlib_root = true;
                                    if let Ok(resolved) = resolve_stdlib_namespace_from_root(&candidate, path) {
                                        return Ok(resolved);
                                    }
                                }
                            } else {
                                if stdlib_segments.len() == 1 && stdlib_segments[0] == "io" {
                                    let compat_root = root.join("nogc_sync_mut");
                                    if p_is_dir(&compat_root) {
                                        searched_stdlib_root = true;
                                        if let Ok(resolved) =
                                            self.resolve_from_base(&compat_root, stdlib_segments, path)
                                        {
                                            return Ok(resolved);
                                        }
                                    }
                                }
                                for candidate in stdlib_root_candidates_present(&root) {
                                    searched_stdlib_root = true;
                                    if let Ok(resolved) =
                                        resolve_stdlib_from_root(self, &candidate, stdlib_segments, path)
                                    {
                                        return Ok(resolved);
                                    }
                                }
                            }
                        }
                    }
                }

                // Strategy 2: Try "compiler.*" → source_root/compiler/ with numbered prefix support
                if segments[0] == "compiler" && segments.len() > 1 {
                    for root in ordered_source_roots(self) {
                        let compiler_dir = root.join("compiler");
                        if p_is_dir(&compiler_dir) {
                            if let Ok(resolved) = self.resolve_from_base(&compiler_dir, &segments[1..], path) {
                                return Ok(resolved);
                            }
                        }
                    }
                    // Also try project_root/src/compiler/
                    let alt_compiler_dir = self.project_root.join("src").join("compiler");
                    if p_is_dir(&alt_compiler_dir) {
                        if let Ok(resolved) = self.resolve_from_base(&alt_compiler_dir, &segments[1..], path) {
                            return Ok(resolved);
                        }
                    }
                }

                // Strategy 3: Try numbered directory at source root level
                if segments[0] != "crate" && !segments.is_empty() {
                    for root in ordered_source_roots(self) {
                        if let Some(numbered) = find_numbered_dir(&root, &segments[0]) {
                            if segments.len() > 1 {
                                if let Ok(resolved) = self.resolve_from_base(&numbered, &segments[1..], path) {
                                    return Ok(resolved);
                                }
                            }
                        }
                    }
                }

                // Strategy 4: Try source_root as base for top-level module names
                // e.g., "use app.sffi_gen.parser" → source_root/app/sffi_gen/parser.spl
                // This handles cross-project imports declared in simple.sdn
                if segments[0] != "crate" && segments.len() > 1 {
                    for root in ordered_source_roots(self) {
                        let top_dir = root.join(&segments[0]);
                        if p_is_dir(&top_dir) {
                            if let Ok(resolved) = self.resolve_from_base(&top_dir, &segments[1..], path) {
                                return Ok(resolved);
                            }
                        }
                    }
                }

                // Strategy 4b: a single-segment name ("use trust_cfg.{...}") may be
                // a module file directly under a source root, e.g. a build-generated
                // module passed as `--source <gendir>`. Native discovery already
                // finds it there (discovery.rs source-root fallback); resolve it the
                // same way. Runs after the importer-directory attempt, so siblings win.
                // Only the EXTRA roots (--source dirs): bare `use app`/`use compiler`
                // must not start binding to top-level packages under the main src/.
                if segments[0] != "crate" && segments.len() == 1 {
                    for root in &self.extra_source_roots {
                        if let Ok(resolved) = self.resolve_from_base(root, &segments[..], path) {
                            return Ok(resolved);
                        }
                    }
                }

                // Strategy 5: Try project_root for top-level dirs not under source_root
                // e.g., "use examples.browser.*" → project_root/examples/browser/
                if segments[0] != "crate" && segments.len() > 1 {
                    let proj_dir = self.project_root.join(&segments[0]);
                    if p_is_dir(&proj_dir) {
                        if let Ok(resolved) = self.resolve_from_base(&proj_dir, &segments[1..], path) {
                            return Ok(resolved);
                        }
                    }
                }

                // Strategy 6: the detected project root may be a NESTED
                // directory that merely contains a `src` folder (the test tree
                // mirrors `src/lib/<x>/src` as `test/01_unit/lib/<x>/src`, so a
                // spec below it gets that directory as its root). A top-level
                // namespace such as `test.fixtures.*` then lives in an
                // ENCLOSING root. Last resort only, so no import that resolves
                // today can change.
                if segments[0] != "crate" && segments.len() > 1 {
                    let mut outer = self.project_root.parent();
                    while let Some(candidate) = outer {
                        if p_is_dir(&candidate.join("src")) {
                            let outer_dir = candidate.join(&segments[0]);
                            if p_is_dir(&outer_dir) {
                                if let Ok(resolved) = self.resolve_from_base(&outer_dir, &segments[1..], path) {
                                    return Ok(resolved);
                                }
                            }
                        }
                        outer = candidate.parent();
                    }
                }

                // Strategy 7: from the same nested root, `compiler.*` and
                // `app.*` live in the enclosing root's `src`. Searched after
                // everything above, and only up to the repository boundary, so
                // a nested checkout never binds to the outer one.
                if segments[0] != "crate" && segments.len() > 1 {
                    for root in self.project_root.ancestors() {
                        let source_dir = root.join("src").join(&segments[0]);
                        if p_is_dir(&source_dir) {
                            if let Ok(resolved) = self.resolve_from_base(&source_dir, &segments[1..], path) {
                                return Ok(resolved);
                            }
                        }
                        if p_exists(&root.join(".git")) || p_is_dir(&root.join(".jj")) {
                            break;
                        }
                    }
                }

                if anchored_stdlib && searched_stdlib_root {
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNRESOLVED_IMPORT)
                        .with_note("check for typos in the stdlib import path");
                    return Err(CompileError::semantic_with_context(
                        format!("cannot resolve import: stdlib module `{}` not found", segments.join(".")),
                        ctx,
                    ));
                }

                Err(err)
            }
        }
    }

    /// Resolve from a base directory with remaining path segments
    pub(super) fn resolve_from_base(
        &self,
        base: &Path,
        segments: &[String],
        original_path: &ModulePath,
    ) -> ResolveResult<ResolvedModule> {
        if segments.is_empty() {
            let ctx = ErrorContext::new()
                .with_code(codes::MODULE_NOT_FOUND)
                .with_help("module path must contain at least one segment");
            return Err(CompileError::semantic_with_context(
                "empty module path segments".to_string(),
                ctx,
            ));
        }

        self.resolve_from_base_recursive(base, segments, original_path)
    }

    fn resolve_from_base_recursive(
        &self,
        current: &Path,
        segments: &[String],
        original_path: &ModulePath,
    ) -> ResolveResult<ResolvedModule> {
        if segments.len() == 1 {
            let last = &segments[0];

            if let Some(resolved) = resolve_module_in_dir(current, last, original_path) {
                return Ok(resolved);
            }

            // Try numbered directory fallback for the last segment
            // e.g., "backend" → "70.backend/__init__.spl" or "70.backend/backend.spl"
            if let Some(numbered_dir) = find_numbered_dir(current, last) {
                if let Some(resolved) = resolve_module_in_dir(&numbered_dir, last, original_path) {
                    return Ok(resolved);
                }
            }

            // Try nested child directories under numbered layers for the last segment
            // e.g. compiler.core -> src/compiler/10.frontend/core/__init__.spl
            if let Some(nested_numbered_dir) = find_segment_within_numbered_dirs(current, last) {
                if let Some(resolved) = resolve_exact_directory_module(&nested_numbered_dir, original_path) {
                    return Ok(resolved);
                }
            }

            // Try modules directly inside numbered layer directories for legacy bare imports,
            // e.g. resolving `ast` from src/compiler to src/compiler/10.frontend/ast.spl.
            if let Some(resolved) = resolve_module_within_numbered_dirs(current, last, original_path) {
                return Ok(resolved);
            }

            // Try dotted directory fallback for the last segment
            // e.g. app.ui.web -> src/app/ui.web/__init__.spl
            if let Some(dotted_dir) = find_dotted_dir(current, last) {
                if let Some(resolved) = resolve_module_in_dir(&dotted_dir, last, original_path) {
                    return Ok(resolved);
                }
            }

            // Support layered aliases that contain a same-name child directory,
            // e.g. src/compiler/blocks -> 15.blocks and modules under blocks/value.spl.
            if let Some(alias_name) = layered_dir_alias_name(current) {
                let nested_alias_dir = current.join(alias_name);
                if p_is_dir(&nested_alias_dir) {
                    if let Some(resolved) = resolve_module_in_dir(&nested_alias_dir, last, original_path) {
                        return Ok(resolved);
                    }
                }
            }

            // E1034 - Unresolved Import
            let dir_path = current.join(last);
            let init_path = dir_path.join("__init__.spl");
            let file_path = current.join(format!("{}.spl", last));
            let ctx = ErrorContext::new()
                .with_code(codes::UNRESOLVED_IMPORT)
                .with_help(format!("create either {:?} or {:?}", file_path, init_path))
                .with_note("check for typos in the import path");

            return Err(CompileError::semantic_with_context(
                format!("cannot resolve import: module `{}` not found", last),
                ctx,
            ));
        }

        // Backtrack across intermediate strategies so a nested twin directory
        // without the requested leaf falls back per-leaf to its dotted twin
        // (parity with `_driver_resolve_entry_import` and `path_resolution`).
        let segment = &segments[0];
        let rest = &segments[1..];
        let direct = current.join(segment);
        let mut first_branch_err: Option<CompileError> = None;
        let mut try_branch = |dir: &Path, remaining: &[String]| -> Option<ResolvedModule> {
            match self.resolve_from_base_recursive(dir, remaining, original_path) {
                Ok(resolved) => Some(resolved),
                Err(err) => {
                    if first_branch_err.is_none() {
                        first_branch_err = Some(err);
                    }
                    None
                }
            }
        };

        if p_is_dir(&direct) {
            if let Some(resolved) = try_branch(&direct, rest) {
                return Ok(resolved);
            }
        }

        if rest.len() >= 2 {
            if let Some(numbered) = find_explicit_numbered_dir(current, segment, &segments[1]) {
                if let Some(resolved) = try_branch(&numbered, &segments[2..]) {
                    return Ok(resolved);
                }
            }
        }

        if let Some(numbered) = find_numbered_dir(current, segment) {
            if let Some(resolved) = try_branch(&numbered, rest) {
                return Ok(resolved);
            }
        }

        if let Some(nested_numbered) = find_segment_within_numbered_dirs(current, segment) {
            if let Some(resolved) = try_branch(&nested_numbered, rest) {
                return Ok(resolved);
            }
        }

        if let Some(dotted) = find_dotted_dir(current, segment) {
            if let Some(resolved) = try_branch(&dotted, rest) {
                return Ok(resolved);
            }
        }

        if let Some(nested_alias) = layered_alias_child_dir(current, segment) {
            if let Some(resolved) = try_branch(&nested_alias, rest) {
                return Ok(resolved);
            }
        }

        // Strategy 5 parity: dotted directory formed by joining 2+ pending segments.
        for window in (2..=segments.len()).rev() {
            let dotted = segments[..window].join(".");
            let dotted_dir = current.join(&dotted);
            if !p_is_dir(&dotted_dir) {
                continue;
            }
            if window == segments.len() {
                if let Some(resolved) = resolve_exact_directory_module(&dotted_dir, original_path) {
                    return Ok(resolved);
                }
            } else if let Some(resolved) = try_branch(&dotted_dir, &segments[window..]) {
                return Ok(resolved);
            }
        }

        if let Some(err) = first_branch_err {
            return Err(err);
        }

        // E1034 - Unresolved Import
        let ctx = ErrorContext::new()
            .with_code(codes::UNRESOLVED_IMPORT)
            .with_help(format!("check that the module exists at {:?}", direct))
            .with_note("ensure the module file or __init__.spl exists");

        Err(CompileError::semantic_with_context(
            format!("cannot resolve import: module path segment `{}` not found", segment),
            ctx,
        ))
    }

    /// Get all symbols exported by a module
    pub fn get_exports(&self, resolved: &ResolvedModule) -> ResolveResult<Vec<String>> {
        let manifest = if let Some(manifest) = &resolved.manifest {
            Some(manifest.clone())
        } else if resolved.is_directory && resolved.path.file_name().is_some_and(|name| name == "__init__.spl") {
            let mut source = crate::read_trace::rts(file!(), line!(), &resolved.path)
                .map_err(|e| crate::error::factory::failed_to_read_file(&resolved.path, &e))?;
            if source.contains('\r') {
                source = source.replace('\r', "");
            }
            let mut parser = Parser::new(&source);
            let module = parser
                .parse()
                .map_err(|e| crate::error::factory::failed_to_parse_file("__init__.spl", &e))?;
            Some(self.extract_manifest(&module, resolved.path.parent().unwrap_or_else(|| Path::new(".")))?)
        } else {
            None
        };

        if let Some(manifest) = manifest.as_ref() {
            let mut exports = Vec::new();

            // Add re-exported symbols
            for export in &manifest.exports {
                match &export.target {
                    ImportTarget::Single(name) => exports.push(name.clone()),
                    ImportTarget::Aliased { alias, .. } => exports.push(alias.clone()),
                    ImportTarget::Group(targets) => {
                        for target in targets {
                            match target {
                                ImportTarget::Single(name) => exports.push(name.clone()),
                                ImportTarget::Aliased { alias, .. } => exports.push(alias.clone()),
                                _ => {}
                            }
                        }
                    }
                    ImportTarget::Glob => {
                        // export * — re-export all public child modules (sibling .spl files)
                        for child in &manifest.child_modules {
                            if child.visibility == Visibility::Public {
                                exports.push(child.name.clone());
                            }
                        }
                    }
                }
            }

            // Add public child modules
            for child in &manifest.child_modules {
                if child.visibility == Visibility::Public {
                    exports.push(child.name.clone());
                }
            }

            Ok(exports)
        } else {
            // Non-directory module - would need to parse and extract pub items
            Ok(Vec::new())
        }
    }

    /// Get common use imports that apply to a file
    pub fn get_common_uses(&self, file_path: &Path) -> Vec<CommonUseStmt> {
        let mut uses = Vec::new();

        // Walk up the directory tree collecting common uses
        let mut current = file_path.parent();
        while let Some(dir) = current {
            if let Some(manifest) = self.manifests.get(&dir.join("__init__.spl")) {
                uses.extend(manifest.common_uses.iter().cloned());
            }
            if dir == self.source_root {
                break;
            }
            current = dir.parent();
        }

        uses
    }

    /// Get auto-import macros that apply to glob imports from a module
    pub fn get_auto_imports(&self, _module_path: &ModulePath) -> Vec<String> {
        // Would resolve the module and check its manifest
        // For now, return empty
        Vec::new()
    }

    // `record_import`, `record_import_from_hir` and `check_circular_dependencies`
    // were removed along with the `import_graph` they operated on.
    //
    // They formed a complete, tested cycle detector that could never run: the
    // graph was only ever populated by the two `record_import*` methods, whose
    // sole callers were this module's own unit tests. In production the graph
    // stayed empty, so `check_circular_dependencies` was a guaranteed `Ok(())`
    // -- and nothing called it either. Keeping it would leave a decoy that reads
    // like cycle protection while providing none.
    //
    // Cycles are now recorded where the import graph is actually walked, in
    // `hir::lower::Lowerer::load_imported_types`: `loaded_modules` is the active
    // import path, so re-entering a module still on it is exactly a cycle. See
    // `Lowerer::record_import_cycle` and `LoweringOutput::import_cycles`.

    /// Convert a parser ModulePath to a tracker ModPath.
    pub fn to_tracker_mod_path(path: &ModulePath) -> Option<ModPath> {
        ModPath::parse(&path.segments.join("."))
    }

    /// Filter glob imports to only include auto-imported macros.
    ///
    /// This implements the formal model's `globImport` function.
    pub fn filter_glob_import(&self, dir_manifest: &DirectoryManifest, exports: &MacroExports) -> Vec<MacroSymbol> {
        use simple_dependency_tracker as tracker;
        let macro_manifest = dir_manifest.to_tracker_macro_manifest();
        tracker::macro_import::glob_import(&macro_manifest, exports)
    }

    /// Calculate effective visibility using the formal model.
    ///
    /// This implements the formal model's `effectiveVisibility` function.
    pub fn effective_visibility(
        &self,
        manifest: &DirectoryManifest,
        module_name: &str,
        symbol_name: &str,
        symbol_visibility: Visibility,
    ) -> TrackerVisibility {
        use simple_dependency_tracker as tracker;
        let tracker_manifest = manifest.to_tracker_visibility_manifest();
        let sym_id = tracker::visibility::SymbolId::new(symbol_name);

        // Create a minimal module contents with just this symbol
        let mut mc = tracker::visibility::ModuleContents::new();
        mc.add_symbol(tracker::visibility::Symbol::new(
            symbol_name,
            if symbol_visibility == Visibility::Public {
                TrackerVisibility::Public
            } else {
                TrackerVisibility::Private
            },
        ));

        tracker::visibility::effective_visibility(&tracker_manifest, module_name, &mc, &sym_id)
    }

    /// Calculate ancestor visibility using the formal model.
    ///
    /// This implements the formal model's `ancestorVisibility` function.
    pub fn ancestor_visibility(&self, path: &[TrackerVisibility]) -> TrackerVisibility {
        use simple_dependency_tracker as tracker;
        tracker::visibility::ancestor_visibility(path)
    }
}
