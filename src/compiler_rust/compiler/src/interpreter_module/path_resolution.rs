//! Module path resolution for the Simple interpreter.
//!
//! This module handles resolving module paths from import statements to actual file paths.
//! It supports:
//! - Relative imports (sibling files)
//! - Project-root-relative imports
//! - Standard library imports
//! - __init__.spl directory modules
//! - Numbered directory matching (e.g., 10.frontend → "frontend")

use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use tracing::trace;

use crate::error::CompileError;
use crate::fs_probe::{clear_fs_probe_cache, p_exists, p_is_dir, p_is_file, STAT_CALLS, STAT_MISSES};
use crate::stdlib_variant::{active_simd_tier_name, stdlib_root_candidates_present};

fn normalize_base_dir(base_dir: &Path) -> PathBuf {
    if base_dir.is_absolute() {
        return base_dir.to_path_buf();
    }

    std::env::current_dir()
        .map(|cwd| cwd.join(base_dir))
        .unwrap_or_else(|_| base_dir.to_path_buf())
}

// Profiling counters (active when SIMPLE_PROFILE env var is set)
static RESOLVE_CALLS: AtomicU64 = AtomicU64::new(0);
static CACHE_HITS: AtomicU64 = AtomicU64::new(0);
static DIR_LIST_CALLS: AtomicU64 = AtomicU64::new(0);

/// Print resolution statistics if SIMPLE_PROFILE env var is set.
pub fn print_resolve_stats() {
    if std::env::var("SIMPLE_PROFILE").is_ok() {
        let calls = RESOLVE_CALLS.load(Ordering::Relaxed);
        let hits = CACHE_HITS.load(Ordering::Relaxed);
        let dir_lists = DIR_LIST_CALLS.load(Ordering::Relaxed);
        let hit_rate = if calls > 0 { (hits * 100) / calls } else { 0 };
        eprintln!(
            "[resolve-stats] calls={} cache_hits={} hit_rate={}% dir_list={} stat_calls={} stat_misses={} stat_syscalls={} probe_dir_listings={} shared_parses={}",
            calls,
            hits,
            hit_rate,
            dir_lists,
            STAT_CALLS.load(Ordering::Relaxed),
            STAT_MISSES.load(Ordering::Relaxed),
            crate::fs_probe::METADATA_CALLS.load(Ordering::Relaxed),
            crate::fs_probe::DIR_LISTINGS.load(Ordering::Relaxed),
            super::module_cache::SHARED_SOURCE_PARSES.load(Ordering::Relaxed)
        );
    }
}

/// Reset profiling counters.
pub fn reset_resolve_stats() {
    RESOLVE_CALLS.store(0, Ordering::Relaxed);
    CACHE_HITS.store(0, Ordering::Relaxed);
    DIR_LIST_CALLS.store(0, Ordering::Relaxed);
}

/// Compute a u64 cache key from parts + base_dir without allocating.
fn compute_cache_key(parts: &[String], base_dir: &Path) -> u64 {
    let mut hasher = ahash::AHasher::default();
    parts.hash(&mut hasher);
    base_dir.hash(&mut hasher);
    active_simd_tier_name().hash(&mut hasher);
    hasher.finish()
}

// Thread-local cache for directory listings to avoid repeated read_dir calls.
thread_local! {
    static DIR_LISTING_CACHE: RefCell<HashMap<PathBuf, Vec<(String, PathBuf)>>> = RefCell::new(HashMap::new());
}

/// Get cached directory listing. Each entry is (name, full_path).
fn cached_read_dir(dir: &Path) -> Vec<(String, PathBuf)> {
    let cached = DIR_LISTING_CACHE.with(|cache| cache.borrow().get(dir).cloned());
    if let Some(entries) = cached {
        return entries;
    }

    DIR_LIST_CALLS.fetch_add(1, Ordering::Relaxed);
    let mut entries = Vec::new();
    if let Ok(read_dir) = std::fs::read_dir(dir) {
        for entry in read_dir.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            let path = entry.path();
            entries.push((name, path));
        }
    }

    DIR_LISTING_CACHE.with(|cache| {
        cache.borrow_mut().insert(dir.to_path_buf(), entries.clone());
    });
    entries
}

/// Find a numbered directory matching the pattern `NN.name` or `NNN.name`.
///
/// The Simple compiler organizes source into numbered layers like:
///   src/compiler/00.common/
///   src/compiler/10.frontend/
///   src/compiler/70.backend/
///
/// When resolving `compiler.frontend`, this function finds `10.frontend` for segment `frontend`.
fn find_numbered_dir(parent: &Path, segment: &str) -> Option<PathBuf> {
    for (name_str, path) in cached_read_dir(parent) {
        // Match pattern: 1-3 digits, dot, then the segment name
        if let Some(after_dot) = name_str.find('.') {
            let prefix = &name_str[..after_dot];
            let suffix = &name_str[after_dot + 1..];
            // `!prefix.is_empty()` matters: `all(is_ascii_digit)` is vacuously
            // true for the empty string, so dotfile directories (`.git`,
            // `.claude`, `.codex-worktrees`) used to be accepted as numbered
            // layer directories and pulled into the candidate set.
            if suffix == segment
                && !prefix.is_empty()
                && prefix.len() <= 3
                && prefix.chars().all(|c| c.is_ascii_digit())
                && p_is_dir(&path)
            {
                return Some(path);
            }
        }
    }
    None
}

/// Find a segment as a subdirectory inside any numbered directory.
///
/// For `compiler.core.parser`, when "core" is not found as `NN.core`,
/// this searches inside each numbered dir (like `10.frontend/`) for
/// a subdirectory named "core". Returns all matches sorted by numbered prefix.
fn find_segment_in_numbered_dirs(parent: &Path, segment: &str) -> Vec<PathBuf> {
    let mut results = Vec::new();
    for (name_str, numbered_path) in cached_read_dir(parent) {
        // Check if this is a numbered directory (NN.name pattern)
        if let Some(after_dot) = name_str.find('.') {
            let prefix = &name_str[..after_dot];
            // See find_numbered_dir: an empty prefix passes `all(is_ascii_digit)`
            // vacuously, which made every dotfile directory a "numbered" layer.
            if !prefix.is_empty()
                && prefix.len() <= 3
                && prefix.chars().all(|c| c.is_ascii_digit())
                && p_is_dir(&numbered_path)
            {
                let sub = numbered_path.join(segment);
                if p_is_dir(&sub) {
                    results.push(sub);
                }
            }
        }
    }
    results.sort();
    results
}

/// Try to resolve the last segment from a given directory.
/// Checks .spl file, .shs file, __init__.spl, and numbered directory variants.
fn try_resolve_last_segment(current: &Path, last: &str) -> Option<PathBuf> {
    // Try .spl file
    let file_path = current.join(format!("{}.spl", last));
    if p_exists(&file_path) && p_is_file(&file_path) {
        return Some(file_path);
    }

    // Try .shs file
    let shs_path = current.join(format!("{}.shs", last));
    if p_exists(&shs_path) && p_is_file(&shs_path) {
        return Some(shs_path);
    }

    // Try directory with __init__.spl
    let dir_path = current.join(last);
    let init_path = dir_path.join("__init__.spl");
    if p_exists(&init_path) && p_is_file(&init_path) {
        return Some(init_path);
    }

    // Try numbered directory for the last segment
    if let Some(numbered_dir) = find_numbered_dir(current, last) {
        let numbered_init = numbered_dir.join("__init__.spl");
        if p_exists(&numbered_init) && p_is_file(&numbered_init) {
            return Some(numbered_init);
        }
        let numbered_file = numbered_dir.join(format!("{}.spl", last));
        if p_exists(&numbered_file) && p_is_file(&numbered_file) {
            return Some(numbered_file);
        }
    }

    None
}

/// Resolve a path through segments, supporting numbered directories at each level.
///
/// For each intermediate segment, tries direct match first, then numbered directory fallback.
/// When a direct match exists but doesn't lead to a final resolution, backtracks and tries
/// the numbered directory alternative. This handles cases like `compiler.core.X` where
/// `src/compiler/core/` exists but doesn't contain X, while `src/compiler/10.frontend/core/`
/// does contain X.
fn resolve_with_numbered_dirs(base: &Path, parts: &[String]) -> Option<PathBuf> {
    if parts.is_empty() {
        return None;
    }

    // Depth limit: avoid deep recursion that could trigger compiler tree loading.
    // Most legitimate imports have <= 5 segments.
    if parts.len() > 5 {
        return None;
    }

    // Only attempt numbered dir resolution if base is within a project source tree.
    // Scanning arbitrary dirs like /tmp or / for numbered subdirs wastes ~90 syscalls.
    // Normalize separators so the gate also matches Windows backslash paths.
    // Measured 2026-08-31 on win32: every `compiler.core.*` import failed with
    // "Cannot resolve module" under `bin/simple test` because this gate never
    // matched `C:\...\src\compiler` and numbered-dir resolution was skipped.
    let base_str = base.to_string_lossy().replace('\\', "/");
    let in_src =
        base_str.contains("/src/") || base_str.ends_with("/src") || base_str.starts_with("src/") || base_str == "src";
    if !in_src {
        return None;
    }

    let result = resolve_with_numbered_dirs_recursive(base, parts, 0);

    // Blocklist: prevent test files (outside src/compiler) from accidentally loading
    // the entire compiler tree (~600K lines) via package __init__.spl imports.
    // Individual module file imports (e.g., ast.spl, wide_public.spl) are allowed
    // since they're small and won't cause OOM.
    if let Some(ref resolved) = result {
        if is_blocked_compiler_resolution(base, resolved) {
            return None;
        }
    }

    result
}

/// Check if a resolved path would pull in the compiler tree from an external caller.
/// Only blocks package-level imports (__init__.spl) which could trigger loading entire
/// subtrees. Individual module file imports are allowed.
fn is_blocked_compiler_resolution(base: &Path, resolved: &Path) -> bool {
    // Separator-normalized for Windows (see resolve_with_numbered_dirs): with
    // backslash paths none of the substring tests below ever matched, so the
    // OOM blocklist silently failed open on win32.
    let base_str = base.to_string_lossy().replace('\\', "/");
    let resolved_str = resolved.to_string_lossy().replace('\\', "/");
    if resolved_str.contains("src/compiler/80.driver/__init__.spl") {
        return false;
    }
    // Only block if: caller is NOT in src/compiler, resolved IS in src/compiler,
    // AND the resolved path is a package __init__.spl (which loads entire subtrees).
    // Individual .spl files are safe to load.
    if !base_str.contains("src/compiler") && resolved_str.contains("src/compiler") {
        return resolved_str.ends_with("__init__.spl");
    }
    false
}

fn resolve_with_numbered_dirs_recursive(current: &Path, parts: &[String], depth: usize) -> Option<PathBuf> {
    if depth >= parts.len() {
        return None;
    }

    let segment = &parts[depth];

    // Base case: last segment
    if depth == parts.len() - 1 {
        return try_resolve_last_segment(current, segment);
    }

    // Recursive case: intermediate segment
    // Strategy 1: Try direct path first
    let direct = current.join(segment);
    if p_exists(&direct) && p_is_dir(&direct) {
        if let Some(found) = resolve_with_numbered_dirs_recursive(&direct, parts, depth + 1) {
            return Some(found);
        }
    }

    // Strategy 2: Try numbered directory matching segment (e.g., 10.frontend for "frontend")
    if let Some(numbered) = find_numbered_dir(current, segment) {
        if let Some(found) = resolve_with_numbered_dirs_recursive(&numbered, parts, depth + 1) {
            return Some(found);
        }
    }

    // Strategy 3: Try segment as subdirectory inside numbered directories.
    // For `compiler.core.parser`, "core" is inside `10.frontend/core/`, not `NN.core/`.
    for sub_dir in find_segment_in_numbered_dirs(current, segment) {
        if let Some(found) = resolve_with_numbered_dirs_recursive(&sub_dir, parts, depth + 1) {
            return Some(found);
        }
    }

    // Strategy 4: Try dotted directory — join current dir name with segment via dot.
    // e.g., for current=src/app/ui/ and segment="tauri", try src/app/ui.tauri/
    // This supports the app module layout where backends live in ui.tauri/, ui.tui/, etc.
    if let Some(parent) = current.parent() {
        if let Some(current_name) = current.file_name().and_then(|n| n.to_str()) {
            let dotted = format!("{}.{}", current_name, segment);
            let dotted_dir = parent.join(&dotted);
            if p_exists(&dotted_dir) && p_is_dir(&dotted_dir) {
                if let Some(found) = resolve_with_numbered_dirs_recursive(&dotted_dir, parts, depth + 1) {
                    return Some(found);
                }
            }
        }
    }

    // Strategy 5: Try a dotted directory formed by joining 2+ *pending* segments
    // with a literal dot, longest match first.
    //
    // Strategy 4 above only ever joins the current directory's OWN name with one
    // segment, so from current=src/app and pending [package, registry, config] it
    // probes src/app.package/ and never src/app/package.registry/ — which is where
    // `app.package.registry.config` actually lives. Dotted directory names are a
    // repo-wide convention (~20 dirs: app/package.registry/, app/ui.browser/,
    // app/game.breakout/, ...) that the pure-Simple driver handles via the rewrite
    // table at src/compiler/80.driver/driver_source_loading.spl:801. This makes the
    // seed agree with that driver for ALL dotted dirs rather than a hardcoded list.
    //
    // The window may consume ALL remaining segments, in which case the dotted
    // directory IS the module being imported and resolves through its
    // __init__.spl -- `use app.ui.chromium.acid2.{...}` names the package
    // `src/app/ui.chromium.acid2/`, with no segment left over to be a file.
    // Bounding the window at parts.len() - 1 instead would silently miss that
    // whole shape.
    let remaining = parts.len() - depth;
    if remaining >= 2 {
        for window in (2..=remaining).rev() {
            let dotted = parts[depth..depth + window].join(".");
            let dotted_dir = current.join(&dotted);
            if !p_is_dir(&dotted_dir) {
                continue;
            }
            if depth + window == parts.len() {
                let init_path = dotted_dir.join("__init__.spl");
                if p_is_file(&init_path) {
                    return Some(init_path);
                }
            } else if let Some(found) = resolve_with_numbered_dirs_recursive(&dotted_dir, parts, depth + window) {
                return Some(found);
            }
        }
    }

    None
}

// Thread-local cache for resolved module paths to avoid repeated filesystem probing.
// Keyed by u64 hash of (parts, base_dir) to avoid cloning Vec<String> + PathBuf on every lookup.
thread_local! {
    static PATH_RESOLUTION_CACHE: RefCell<HashMap<u64, Option<PathBuf>>> = RefCell::new(HashMap::new());
    // Cached project root to avoid re-discovering it per import.
    static PROJECT_ROOT_CACHE: RefCell<HashMap<PathBuf, Option<PathBuf>>> = RefCell::new(HashMap::new());
    // Cached enclosing repository/workspace root (see find_workspace_boundary).
    static WORKSPACE_BOUNDARY_CACHE: RefCell<HashMap<PathBuf, Option<PathBuf>>> = RefCell::new(HashMap::new());
}

/// Find the project root by walking up from `start` looking for `src/` or `Cargo.toml`.
fn find_project_root(start: &Path) -> Option<PathBuf> {
    // Check thread-local cache first
    let cached = PROJECT_ROOT_CACHE.with(|cache| cache.borrow().get(start).cloned());
    if let Some(result) = cached {
        return result;
    }

    let mut dir = start.to_path_buf();
    let result = loop {
        if p_is_dir(&dir.join("src")) || p_is_file(&dir.join("Cargo.toml")) {
            break Some(workspace_root_enclosing_src(&dir).unwrap_or(dir));
        }
        if !dir.pop() {
            break None;
        }
    };

    PROJECT_ROOT_CACHE.with(|cache| {
        cache.borrow_mut().insert(start.to_path_buf(), result.clone());
    });
    result
}

/// A `src/`-bearing directory that itself lives under the enclosing
/// workspace's `src/` tree (e.g. `src/lib/nogc_sync_mut/src/`) is a nested
/// library package, not a project; its workspace is the project root. Mirrors
/// `module_resolver::types::workspace_root_enclosing_src` (same bug, HIR lane).
/// Cargo crates are real projects and are kept.
/// See doc/08_tracking/bug/lib_entry_file_cannot_resolve_app_prefix_imports_2026-08-17.md
fn workspace_root_enclosing_src(nearest: &Path) -> Option<PathBuf> {
    if p_is_file(&nearest.join("Cargo.toml")) {
        return None;
    }
    let boundary = find_workspace_boundary(nearest.parent()?)?;
    let ws_src = boundary.join("src");
    if p_is_dir(&ws_src) && nearest.starts_with(&ws_src) {
        Some(boundary)
    } else {
        None
    }
}

/// Outermost directory a module search is allowed to climb to.
///
/// Module resolution used to walk up to ten ancestors unconditionally, so a
/// build under `/home/u/dev/pub/<repo>` also probed `/home/u/dev/pub`,
/// `/home/u/dev` and `/home/u` for `src/lib`, `src/std` and `<segment>/`
/// directories. That let a *sibling* checkout, a stray `std/` folder, or any
/// scratch tree outside the project contribute modules to a build, silently
/// shadowing the project's own sources.
///
/// The boundary is the enclosing repository/workspace root, detected by a `.git`
/// entry (a directory in a normal clone, a *file* in a git worktree) or a `.jj`
/// directory. This excludes stray trees **by construction** rather than by
/// blacklisting directory names: a nested worktree (`build/worktrees/x`,
/// `.claude/worktrees/y`) carries its own `.git`, so it is its own boundary and
/// can never be reached from — nor reach into — the parent project.
///
/// Returns `None` for sources that live outside any repository (e.g. a script
/// under `/tmp`); a module search then stops at the project root, because no
/// folder above it is known to belong to the program. Only the stdlib search
/// (`std.*`, `lib.*`) keeps climbing there.
fn find_workspace_boundary(start: &Path) -> Option<PathBuf> {
    let cached = WORKSPACE_BOUNDARY_CACHE.with(|cache| cache.borrow().get(start).cloned());
    if let Some(result) = cached {
        return result;
    }

    let mut dir = start.to_path_buf();
    let result = loop {
        if p_exists(&dir.join(".git")) || p_is_dir(&dir.join(".jj")) {
            break Some(dir.clone());
        }
        if !dir.pop() {
            break None;
        }
    };

    WORKSPACE_BOUNDARY_CACHE.with(|cache| {
        cache.borrow_mut().insert(start.to_path_buf(), result.clone());
    });
    result
}

/// `abs` relative to its enclosing repository/workspace root
/// ([`find_workspace_boundary`]); `None` outside any repository. Lets a
/// test-file check look at the project-relative path, so a checkout that
/// itself lives under some `/test/` directory does not exempt product code.
pub(super) fn workspace_relative_path(abs: &Path) -> Option<PathBuf> {
    let root = find_workspace_boundary(abs.parent()?)?;
    abs.strip_prefix(&root).ok().map(Path::to_path_buf)
}

/// True when `current` is the last directory an ancestor climb started at
/// `boundary_start` may examine.
fn at_search_boundary(current: &Path, boundary: &Option<PathBuf>) -> bool {
    match boundary {
        Some(b) => current == b.as_path(),
        None => false,
    }
}

/// Check if parts represent a stdlib-prefixed import.
///
/// `verification.*` lives under the stdlib source tree even though it does not
/// use the `std.` prefix, so treat it as stdlib-rooted for resolution.
fn is_stdlib_import(parts: &[String]) -> bool {
    !parts.is_empty() && matches!(parts[0].as_str(), "std" | "lib" | "std_lib" | "verification")
}

fn stdlib_relative_parts(parts: &[String]) -> &[String] {
    if parts.first().map(|p| p.as_str()) == Some("verification") {
        parts
    } else if is_stdlib_import(parts) {
        &parts[1..]
    } else {
        parts
    }
}

fn preferred_stdlib_variant(base_dir: &Path) -> Option<&'static str> {
    const VARIANTS: &[&str] = &[
        "nogc_async_mut",
        "nogc_sync_mut",
        "nogc_async_immut",
        "gc_async_mut",
        "nogc_async_mut_noalloc",
        "common",
    ];

    let base = base_dir.to_string_lossy();
    // Windows paths may mix separators. POSIX backslashes are filename bytes,
    // so retain them rather than inventing a stdlib-family path component.
    #[cfg(windows)]
    let base = base.replace('\\', "/");
    VARIANTS.iter().copied().find(|variant| {
        let marker = format!("/src/lib/{variant}");
        base.contains(&format!("{marker}/")) || base.ends_with(&marker)
    })
}

fn try_variant_stdlib_root(search_root: &Path, variant: &str, stdlib_parts: &[String]) -> Option<PathBuf> {
    for lib_root in ["src/lib", "src/std"] {
        let base_root = search_root.join(lib_root);
        if !p_is_dir(&base_root) {
            continue;
        }

        // Look up the concurrency-variant directory (`nogc_sync_mut`,
        // `gc_async_mut`, etc.) directly by name. `stdlib_root_candidates`
        // is a *hardware SIMD-tier* helper (avx2/sse2/scalar variants under
        // `variants/<tier>`); it never returns a path ending in a
        // concurrency-variant name, so filtering its output by `variant`
        // here always failed and this fast path never fired. That silently
        // let bare `std.io` (etc.) fall through to the generic subpath scan
        // below, where a stale duplicate stdlib tree earlier in the search
        // order (`src/compiler_rust/lib/std/src`) could win over the real
        // package (see `loads_real_exports_from_std_io_package` /
        // `prefers_variant_std_io_for_nogc_sync_mut_callers`).
        let variant_root = base_root.join(variant);
        if !p_is_dir(&variant_root) {
            continue;
        }

        let relative: PathBuf = stdlib_parts.iter().collect();

        // Package (__init__.spl) wins over a same-named file HERE,
        // deliberately, unlike the subdir loop in
        // resolve_module_path_uncached below (see the comment there).
        // This "preferred variant" fast path also fires while resolving
        // imports *from inside* a facade file such as
        // `nogc_sync_mut/io.spl`, which re-exports its own package
        // (`nogc_sync_mut/io/__init__.spl`) via the fully-qualified
        // `use std.nogc_sync_mut.io.{...}`. If the file won here, that
        // self-referencing facade would resolve back to itself instead
        // of the package, and its re-exports would come up empty.
        let mut init_path = variant_root.join(&relative);
        init_path.push("__init__.spl");
        if p_is_file(&init_path) {
            return Some(init_path);
        }

        let mut file_path = variant_root.join(&relative);
        file_path.set_extension("spl");
        if p_is_file(&file_path) {
            return Some(file_path);
        }
    }

    None
}

/// Sentinel path returned for `use unit.*` imports when no concrete file is
/// found on disk. The module loader recognises this marker and treats the
/// import as an empty, well-known namespace (no symbols imported, no error).
///
/// Using a path rather than a dedicated `Result` variant keeps the existing
/// `resolve_module_path_uncached -> Result<PathBuf, _>` signature intact.
pub(crate) const UNIT_OPAQUE_SENTINEL: &str = "<unit-opaque>";

/// Returns true if the resolved path is the opaque-unit sentinel.
pub(crate) fn is_unit_opaque_sentinel(path: &Path) -> bool {
    path.as_os_str() == UNIT_OPAQUE_SENTINEL
}

/// Resolve a `use unit.<...>` import path.
///
/// Try the canonical on-disk locations first (these will begin to exist as
/// Track C lands catalog files), then fall back to an opaque sentinel so
/// `use unit.length.km` never fails during the seed bootstrap.
fn resolve_unit_module_path(parts: &[String], base_dir: &Path) -> Result<PathBuf, CompileError> {
    // Candidate roots to try, in priority order. `base_dir` is often a file's
    // parent so we also walk upward to the project root to find `src/unit/`.
    let mut search_roots: Vec<PathBuf> = Vec::new();
    if let Some(root) = find_project_root(base_dir) {
        search_roots.push(root);
    }
    if let Ok(cwd) = std::env::current_dir() {
        if !search_roots.iter().any(|r| r == &cwd) {
            search_roots.push(cwd);
        }
    }

    // `parts` looks like ["unit", ...tail]. Strip the leading "unit" segment.
    let tail: &[String] = if parts.len() > 1 { &parts[1..] } else { &[] };

    // Default-org rule: if first tail segment is not a known org directory,
    // assume `simple-lang`. Matches arch §2.
    let default_org = "simple-lang";
    for root in &search_roots {
        let unit_root = root.join("src/unit");
        if !p_exists(&unit_root) {
            continue;
        }

        // Org detection: try <first_tail> directly, then <first_tail>.com,
        // finally default org.
        let (org_dir, rest): (PathBuf, &[String]) = if let Some(first) = tail.first() {
            let direct = unit_root.join(first);
            let dotcom = unit_root.join(format!("{}.com", first));
            if p_is_dir(&direct) {
                (direct, &tail[1..])
            } else if p_is_dir(&dotcom) {
                (dotcom, &tail[1..])
            } else {
                (unit_root.join(default_org), tail)
            }
        } else {
            (unit_root.join(default_org), tail)
        };

        if !p_exists(&org_dir) {
            continue;
        }

        // Strip optional `.com` segment mid-path: `unit.acme.com.foo` →
        // `unit/acme.com/foo`.
        let rest: Vec<&str> = rest.iter().map(|s| s.as_str()).filter(|s| *s != "com").collect();

        let rel: PathBuf = rest.iter().collect();

        // Candidate 1: <org>/<rest>.spl
        let mut cand = org_dir.join(&rel);
        cand.set_extension("spl");
        if p_exists(&cand) && p_is_file(&cand) {
            return Ok(cand);
        }

        // Candidate 2: <org>/<rest>/__init__.spl
        let init = org_dir.join(&rel).join("__init__.spl");
        if p_exists(&init) && p_is_file(&init) {
            return Ok(init);
        }
    }

    // Opaque soft-accept: no concrete file found, return the sentinel so the
    // module loader can treat the import as an empty well-known namespace.
    Ok(PathBuf::from(UNIT_OPAQUE_SENTINEL))
}

/// Clear the path resolution cache (called between test runs)
/// `src/app/<name>` entries that are git symlinks. With `core.symlinks=false`
/// (the Windows default) git checks them out as plain text files holding the
/// link target, so `app.<name>.*` must resolve to the target directory.
/// Keep in sync with `driver_entry_closure_core.spl` and the tracked links.
const APP_SYMLINK_ALIASES: &[(&str, &str)] = &[
    ("cmm_lsp", "examples/10_tooling/trace32_tools/cmm_lsp"),
    ("t32_lsp_mcp", "examples/10_tooling/trace32_tools/t32_lsp_mcp"),
    ("mcp_t32", "examples/10_tooling/trace32_tools/t32_mcp"),
    ("t32_cli", "examples/10_tooling/trace32_tools/t32_cli"),
];

fn resolve_app_symlink_alias(root: &Path, parts: &[String]) -> Option<PathBuf> {
    let target = APP_SYMLINK_ALIASES.iter().find(|(name, _)| *name == parts[1])?.1;
    let alias_dir = root.join(target);
    if !p_is_dir(&alias_dir) {
        return None;
    }
    let rest: PathBuf = parts[2..].iter().collect();
    if !parts[2..].is_empty() {
        let mut file = alias_dir.join(&rest);
        file.set_extension("spl");
        if p_exists(&file) && p_is_file(&file) {
            return Some(file);
        }
    }
    let init = alias_dir.join(&rest).join("__init__.spl");
    if p_exists(&init) && p_is_file(&init) {
        return Some(init);
    }
    None
}

pub fn clear_path_resolution_cache() {
    PATH_RESOLUTION_CACHE.with(|cache| cache.borrow_mut().clear());
    PROJECT_ROOT_CACHE.with(|cache| cache.borrow_mut().clear());
    DIR_LISTING_CACHE.with(|cache| cache.borrow_mut().clear());
    clear_fs_probe_cache();
}

/// Resolve module path from segments
///
/// Attempts to resolve a module path by trying multiple strategies in order:
/// 1. Relative to base directory (sibling files)
/// 2. __init__.spl in directory (package modules)
/// 3. Parent directories (project-root-relative imports)
/// 4. Standard library locations
///
/// # Arguments
/// * `parts` - Module path segments (e.g., ["std", "spec"])
/// * `base_dir` - Base directory to resolve from (usually parent of current file)
///
/// # Returns
/// Absolute path to the module file, or an error if not found
pub fn resolve_module_path(parts: &[String], base_dir: &Path) -> Result<PathBuf, CompileError> {
    RESOLVE_CALLS.fetch_add(1, Ordering::Relaxed);
    let normalized_base_dir = normalize_base_dir(base_dir);

    // Check cache first — O(1) hash lookup, no allocation
    let cache_key = compute_cache_key(parts, &normalized_base_dir);
    let cached = PATH_RESOLUTION_CACHE.with(|cache| cache.borrow().get(&cache_key).cloned());
    if let Some(cached_result) = cached {
        CACHE_HITS.fetch_add(1, Ordering::Relaxed);
        return cached_result.ok_or_else(|| crate::error::factory::cannot_resolve_module(&parts.join(".")));
    }

    let result = resolve_module_path_uncached(parts, &normalized_base_dir);

    // Cache the result
    let cache_value = result.as_ref().ok().cloned();
    PATH_RESOLUTION_CACHE.with(|cache| {
        cache.borrow_mut().insert(cache_key, cache_value);
    });

    result
}

/// Resolve `parts` as imported by the file `importer`: an import never names
/// the file it appears in.
///
/// The preferred-family fast path ([`preferred_stdlib_variant`]) maps
/// `std.<x>` imported from a file under `src/lib/<family>/` to
/// `src/lib/<family>/<x>`. For a same-named family facade — e.g.
/// `src/lib/nogc_sync_mut/sffi/system_env_core.spl`, which is
/// `export use std.sffi.system_env_core.{...}` over the neutral leaf
/// `src/lib/sffi/system_env_core.spl` — that candidate is the importer
/// itself. The load then took the circular-import path, the facade exported
/// nothing, and every ALIASED re-export through it (`system.spl`'s
/// `{env_get_nilable as sffi_env_get}`) bound nothing: `sffi_env_get not
/// found`. Unaliased names hid the defect because they still resolve by
/// bare global-function name.
///
/// When the shared answer is the importer, resolve again without the family
/// preference, which reaches the neutral leaf the same way the HIR/JIT
/// resolver and the pure-Simple loader (no family preference) do. The shared
/// cache keeps the family answer: sibling importers in that directory
/// legitimately resolve to the facade. A genuine self-import (no other
/// candidate) still resolves to the importer and is reported circular.
pub fn resolve_module_path_for_importer(
    parts: &[String],
    base_dir: &Path,
    importer: Option<&Path>,
) -> Result<PathBuf, CompileError> {
    let resolved = resolve_module_path(parts, base_dir)?;
    let Some(importer) = importer else {
        return Ok(resolved);
    };
    let normalized_base_dir = normalize_base_dir(base_dir);
    if !is_stdlib_import(parts) || preferred_stdlib_variant(&normalized_base_dir).is_none() {
        return Ok(resolved);
    }
    let key = |p: &Path| super::module_cache::normalize_path_key(p);
    if key(&resolved) != key(importer) {
        return Ok(resolved);
    }
    match resolve_module_path_uncached_with(parts, &normalized_base_dir, false) {
        Ok(other) if key(&other) != key(importer) => Ok(other),
        _ => Ok(resolved),
    }
}

fn resolve_module_path_uncached(parts: &[String], base_dir: &Path) -> Result<PathBuf, CompileError> {
    resolve_module_path_uncached_with(parts, base_dir, true)
}

fn resolve_module_path_uncached_with(
    parts: &[String],
    base_dir: &Path,
    prefer_importer_family: bool,
) -> Result<PathBuf, CompileError> {
    // `unit.*` well-known namespace (see .sstack/unit-system-consolidation).
    // The full unit-tree lives under `src/unit/simple-lang/...` and is resolved
    // by the self-hosted compiler. The Rust seed only needs to accept the
    // `use unit.<path>` form — if the tree is not yet on disk (e.g. before
    // Track C lands catalog files), the unit literals still work via the
    // seed fallback table in `lexer::numbers::SEED_UNITS`, so the resolver
    // treats `unit.*` as opaque: try real paths first, return sentinel if
    // missing.  The module loader recognises the sentinel and returns an
    // empty module instead of raising a semantic error.
    if let Some(first) = parts.first() {
        if first == "unit" {
            return resolve_unit_module_path(parts, base_dir);
        }
    }

    // Pre-compute the relative path segments once — reused across all strategies
    let relative: PathBuf = parts.iter().collect();

    // Determine project root once for early break in parent traversal
    let project_root = find_project_root(base_dir);
    // Outermost directory any ancestor climb below may examine. Without a
    // repository that is the project root: nothing above it is known to belong
    // to the program.
    let boundary = find_workspace_boundary(base_dir).or_else(|| project_root.clone());

    // `std.*` / `lib.*` / `std_lib.*` name the *project's own* stdlib and must
    // resolve from its stdlib roots (`src/lib`, `src/std`) and nothing else.
    // They deliberately skip the sibling-file and parent-directory strategies
    // below: those join the import verbatim onto the importer's directory and
    // onto every ancestor, so any `std/` folder that happens to sit next to a
    // source file — a spec fixture directory, a scratch checkout, a nested
    // worktree — silently outranked the real stdlib. Edits to `src/lib` then had
    // no observable effect, which is indistinguishable from "the change did not
    // matter".
    //
    // `verification.*` is stdlib-*rooted* for prefix purposes but its tree lives
    // at `src/verification`, which the `src/` strategy inside the root-anchored
    // search below handles; it keeps the generic strategies.
    let is_stdlib = is_stdlib_import(parts);
    let anchored_stdlib = parts
        .first()
        .map(|p| matches!(p.as_str(), "std" | "lib" | "std_lib"))
        .unwrap_or(false);

    if !anchored_stdlib {
        // Try resolving from base directory first (sibling files)
        let mut resolved = base_dir.join(&relative);
        resolved.set_extension("spl");
        if p_exists(&resolved) && p_is_file(&resolved) {
            return Ok(resolved);
        }

        // Try .shs extension (Simple shell scripts)
        resolved.set_extension("shs");
        if p_exists(&resolved) && p_is_file(&resolved) {
            return Ok(resolved);
        }

        // Try __init__.spl in directory
        let mut init_resolved = base_dir.join(&relative);
        init_resolved.push("__init__.spl");
        if p_exists(&init_resolved) && p_is_file(&init_resolved) {
            return Ok(init_resolved);
        }

        // Try with numbered directory support from base directory
        if let Some(found) = resolve_with_numbered_dirs(base_dir, parts) {
            return Ok(found);
        }
    }

    // Try resolving from parent directories (for project-root-relative imports)
    let mut parent_dir = base_dir.to_path_buf();
    for _ in 0..10 {
        // The importer may sit in the boundary directory itself.
        if anchored_stdlib || at_search_boundary(&parent_dir, &boundary) {
            break;
        }
        if let Some(parent) = parent_dir.parent() {
            parent_dir = parent.to_path_buf();

            // Try module.spl
            let mut parent_resolved = parent_dir.join(&relative);
            parent_resolved.set_extension("spl");
            if p_exists(&parent_resolved) && p_is_file(&parent_resolved) {
                trace!(path = ?parent_resolved, "Found module in parent directory");
                return Ok(parent_resolved);
            }

            // Try __init__.spl
            let mut parent_init_resolved = parent_dir.join(&relative);
            parent_init_resolved.push("__init__.spl");
            if p_exists(&parent_init_resolved) && p_is_file(&parent_init_resolved) {
                trace!(path = ?parent_init_resolved, "Found module __init__.spl in parent directory");
                return Ok(parent_init_resolved);
            }

            // Try with numbered directory support from parent
            if let Some(found) = resolve_with_numbered_dirs(&parent_dir, parts) {
                trace!(path = ?found, "Found module via numbered directory in parent");
                return Ok(found);
            }

            // Early break: stop at project root, workspace root, or filesystem root
            if at_search_boundary(&parent_dir, &boundary) {
                break;
            }
            // A nested directory that merely contains a `src/` folder (e.g.
            // `test/01_unit/lib/nogc_sync_mut/src`) must not end the climb before
            // the repository root, or `test.*` imports from specs beneath it never
            // reach `<repo>/test`. With a workspace boundary, the boundary check
            // above is authoritative.
            if boundary.is_none() {
                if let Some(ref root) = project_root {
                    if parent_dir == *root || parent_dir.parent().is_none() {
                        break;
                    }
                }
            }
        } else {
            break;
        }
    }

    // Variant overlay (`variants/`) search — after relative/parent resolution
    // fails, before stdlib. Stable imports only (never crate.*). Roots come from
    // config/var.sdn + variants/__init__.spl and are empty (inert) when the
    // overlay is not configured. Mirrors the namespace resolver's Strategy 0
    // (module_resolver/resolution.rs) so `run` and compiled paths agree.
    if parts.first().map(|s| s != "crate").unwrap_or(false) {
        if let Some(ref root) = project_root {
            for var_root in crate::module_resolver::var_overlay::compute_var_roots(root) {
                let mut cand = var_root.join(&relative);
                cand.set_extension("spl");
                if p_exists(&cand) && p_is_file(&cand) {
                    return Ok(cand);
                }
                let mut init = var_root.join(&relative);
                init.push("__init__.spl");
                if p_exists(&init) && p_is_file(&init) {
                    return Ok(init);
                }
            }
        }
    }

    // Stdlib search: try canonical paths first, then legacy.
    // Skip stdlib search entirely for non-stdlib imports (parts[0] != std/lib/std_lib).
    // `is_stdlib` is computed near the top of this function.

    // `std.*`/`lib.*` drop their synthetic prefix, but `verification.*` is an
    // actual stdlib subtree and must keep its leading segment.
    let stdlib_parts: &[String] = stdlib_relative_parts(parts);

    // External scripts are often executed from /tmp while the user invokes the
    // CLI from the repository root. In that case the script-relative base_dir is
    // useless for project imports, so also search from the current working tree.
    let mut search_roots: Vec<PathBuf> = Vec::new();
    if let Some(root) = project_root.clone() {
        search_roots.push(root);
    } else {
        search_roots.push(base_dir.to_path_buf());
    }
    if let Ok(cwd) = std::env::current_dir() {
        if let Some(cwd_root) = find_project_root(&cwd) {
            if !search_roots.iter().any(|root| root == &cwd_root) {
                search_roots.push(cwd_root);
            }
        }
    }

    for search_start in &search_roots {
        // No repository: stop at the root itself, like the compiled resolver
        // (seed_import_binds_to_unrelated_src_without_repository_2026-12-24).
        let search_boundary =
            find_workspace_boundary(search_start).or_else(|| (!is_stdlib).then(|| search_start.to_path_buf()));
        let mut current = search_start.to_path_buf();
        for _ in 0..10 {
            // Only search stdlib paths if this looks like a stdlib import
            if is_stdlib && !stdlib_parts.is_empty() {
                if let Some(variant) = preferred_stdlib_variant(base_dir).filter(|_| prefer_importer_family) {
                    if let Some(path) = try_variant_stdlib_root(&current, variant, stdlib_parts) {
                        return Ok(path);
                    }
                }

                // Canonical paths first (most likely to hit), then legacy.
                //
                // The project's own current tiered stdlib (`src/std` / `src/lib` —
                // `src/std` is a symlink to `src/lib`) must win over
                // `src/compiler_rust/lib/std/src`, a stale, un-tiered snapshot
                // vendored alongside the Rust seed (its own README documents it as
                // superseded: "Previous location: lib/std/. New location:
                // simple/std_lib/src/."). Checking it first shadowed real, current
                // modules that share a name with something in that stale tree —
                // e.g. `use std.spec` resolved to the vendored tree's unrelated
                // `spec/__init__.spl` (no `print_summary`/`get_exit_code`/
                // `get_executed_test_count`) instead of the real
                // `src/lib/<tier>/spec.spl`. See
                // doc/08_tracking/bug/std_spec_package_shadows_file_print_summary_2026-07-17.md
                // (Root cause 1). Keep the vendored path as a final fallback for
                // anything not (yet) present under the project tree.
                for stdlib_subpath in &[
                    "src/std",
                    "src/lib",
                    "src/compiler_rust/lib/std/src",
                    "src/std/src",
                    "src/lib/std/src",
                    "lib/std/src",
                    "rust/lib/std/src",
                    "simple/std_lib/src",
                    "std_lib/src",
                ] {
                    let stdlib_candidate = current.join(stdlib_subpath);
                    if !p_exists(&stdlib_candidate) {
                        continue;
                    }

                    let stdlib_relative: PathBuf = stdlib_parts.iter().collect();

                    for stdlib_root in stdlib_root_candidates_present(&stdlib_candidate) {
                        if stdlib_parts.len() == 1 && stdlib_parts[0] == "io" {
                            let compat_init = stdlib_root.join("nogc_sync_mut").join("io").join("__init__.spl");
                            if p_exists(&compat_init) && p_is_file(&compat_init) {
                                return Ok(compat_init);
                            }
                        }

                        let mut stdlib_path = stdlib_root.join(&stdlib_relative);
                        stdlib_path.set_extension("spl");
                        if p_exists(&stdlib_path) && p_is_file(&stdlib_path) {
                            return Ok(stdlib_path);
                        }

                        let mut stdlib_init_path = stdlib_root.join(&stdlib_relative);
                        stdlib_init_path.push("__init__.spl");
                        if p_exists(&stdlib_init_path) && p_is_file(&stdlib_init_path) {
                            return Ok(stdlib_init_path);
                        }

                        for subdir in crate::module_resolver::STDLIB_FAMILY_SEARCH_ORDER.iter() {
                            // File wins over a same-named package directory
                            // (see the matching precedence note in
                            // try_variant_stdlib_root above). Checking
                            // __init__.spl first here let `use std.spec.{...}`
                            // resolve to the `spec/` package instead of the
                            // sibling `spec.spl` file, hiding print_summary/
                            // get_exit_code/get_executed_test_count.
                            let mut sub_path = stdlib_root.join(subdir).join(&stdlib_relative);
                            sub_path.set_extension("spl");
                            if p_exists(&sub_path) && p_is_file(&sub_path) {
                                return Ok(sub_path);
                            }
                            let mut sub_init = stdlib_root.join(subdir).join(&stdlib_relative);
                            sub_init.push("__init__.spl");
                            if p_exists(&sub_init) && p_is_file(&sub_init) {
                                return Ok(sub_init);
                            }
                        }

                        if let Some(found) = resolve_with_numbered_dirs(&stdlib_root, stdlib_parts) {
                            return Ok(found);
                        }
                    }
                }
            }

            // Try src/ directory (for app modules like app.lsp.server)
            let src_candidate = current.join("src");
            if p_exists(&src_candidate) {
                // Try module.spl in src/
                let mut src_path = src_candidate.join(&relative);
                src_path.set_extension("spl");
                if p_exists(&src_path) && p_is_file(&src_path) {
                    return Ok(src_path);
                }

                // Try __init__.spl in src/
                let mut src_init_path = src_candidate.join(&relative);
                src_init_path.push("__init__.spl");
                if p_exists(&src_init_path) && p_is_file(&src_init_path) {
                    return Ok(src_init_path);
                }

                // Try with numbered directory support in src/
                if let Some(found) = resolve_with_numbered_dirs(&src_candidate, parts) {
                    return Ok(found);
                }

                // Strategy: "compiler.*" → src/compiler/ with numbered prefix support
                if parts.len() > 1 && parts[0] == "compiler" {
                    let compiler_dir = src_candidate.join("compiler");
                    if p_is_dir(&compiler_dir) {
                        if let Some(found) = resolve_with_numbered_dirs(&compiler_dir, &parts[1..]) {
                            return Ok(found);
                        }
                    }
                }

                // Strategy: "compiler_shared.*" → src/compiler_shared/ with numbered prefix support
                if parts.len() > 1 && parts[0] == "compiler_shared" {
                    let compiler_shared_dir = src_candidate.join("compiler_shared");
                    if p_is_dir(&compiler_shared_dir) {
                        if let Some(found) = resolve_with_numbered_dirs(&compiler_shared_dir, &parts[1..]) {
                            return Ok(found);
                        }
                    }
                }

                if parts.len() > 1 && parts[0] == "app" {
                    if let Some(found) = resolve_app_symlink_alias(&current, parts) {
                        return Ok(found);
                    }
                }

                if parts.len() > 1 && parts[0] == "core" {
                    let compiler_dir = src_candidate.join("compiler");
                    if p_is_dir(&compiler_dir) {
                        if let Some(found) = resolve_with_numbered_dirs(&compiler_dir, parts) {
                            return Ok(found);
                        }
                    }
                }

                // Strategy: bare stdlib subdir prefix (common.*, nogc_sync_mut.*, etc.)
                // Handles imports like `use common.ui.widget.{...}` without `std.` prefix
                // by resolving through src/lib/ directly.
                {
                    const STDLIB_SUBDIRS: &[&str] = &[
                        "common",
                        "nogc_async_mut",
                        "nogc_sync_mut",
                        "nogc_async_immut",
                        "gc_async_mut",
                        "nogc_async_mut_noalloc",
                    ];
                    if parts.len() > 1 && STDLIB_SUBDIRS.contains(&parts[0].as_str()) {
                        for lib_path in &["src/lib", "src/std"] {
                            let lib_candidate = src_candidate.join(lib_path.trim_start_matches("src/"));
                            if p_is_dir(&lib_candidate) {
                                if let Some(found) = resolve_with_numbered_dirs(&lib_candidate, parts) {
                                    return Ok(found);
                                }
                            }
                        }
                    }
                }
            }

            // Never climb past the enclosing repository/workspace root: anything
            // above it belongs to a different project (or to no project at all).
            if at_search_boundary(&current, &search_boundary) {
                break;
            }
            if let Some(parent) = current.parent() {
                current = parent.to_path_buf();
            } else {
                break;
            }
        }
    }

    for search_start in &search_roots {
        // No repository: stop at the root itself, like the compiled resolver
        // (seed_import_binds_to_unrelated_src_without_repository_2026-12-24).
        let search_boundary =
            find_workspace_boundary(search_start).or_else(|| (!is_stdlib).then(|| search_start.to_path_buf()));
        let mut current = search_start.to_path_buf();
        for _ in 0..10 {
            // Final fallback for non-stdlib imports: search lib subdirectories
            // This handles imports like `use sdn.parser.{parse}` where the module lives
            // under src/lib/common/sdn/parser.spl but doesn't have a `std.` prefix.
            if !is_stdlib {
                // Root facade first: a bare legacy `import string` from a script
                // outside the library tree names the ROOT `src/lib/string.spl`
                // compatibility facade, not whichever concurrency family happens
                // to carry a same-named package — the family hit served only the
                // 8 `bm_*` symbols and ignored every facade export (`char_at`,
                // `str_char_at`, ...). See doc/08_tracking/bug/legacy_import_string_namespace_dict_ignores_source_content_2026-08-11.md.
                // Mirrors the pure-Simple resolver, which probes the root facade
                // before the family fallback.
                for lib_subpath in &["src/lib", "src/std"] {
                    let lib_candidate = current.join(lib_subpath);
                    if !p_exists(&lib_candidate) {
                        continue;
                    }
                    let facade_relative: PathBuf = parts.iter().collect();
                    let mut facade_path = lib_candidate.join(&facade_relative);
                    facade_path.set_extension("spl");
                    if p_exists(&facade_path) && p_is_file(&facade_path) {
                        trace!(path = ?facade_path, "Found bare import at root lib facade (file)");
                        return Ok(facade_path);
                    }
                    let mut facade_init = lib_candidate.join(&facade_relative);
                    facade_init.push("__init__.spl");
                    if p_exists(&facade_init) && p_is_file(&facade_init) {
                        trace!(path = ?facade_init, "Found bare import at root lib facade (package)");
                        return Ok(facade_init);
                    }
                }
                for stdlib_subpath in &["src/lib", "src/std"] {
                    let stdlib_candidate = current.join(stdlib_subpath);
                    if !p_exists(&stdlib_candidate) {
                        continue;
                    }

                    // Search lib subdirectories for the original parts
                    for subdir in crate::module_resolver::STDLIB_FAMILY_SEARCH_ORDER.iter() {
                        let non_std_relative: PathBuf = parts.iter().collect();
                        let mut sub_path = stdlib_candidate.join(subdir).join(&non_std_relative);
                        sub_path.set_extension("spl");
                        if p_exists(&sub_path) && p_is_file(&sub_path) {
                            trace!(path = ?sub_path, "Found non-stdlib import in lib subdirectory");
                            return Ok(sub_path);
                        }
                        // Also try __init__.spl in subdirectory
                        let mut sub_init = stdlib_candidate.join(subdir).join(&non_std_relative);
                        sub_init.push("__init__.spl");
                        if p_exists(&sub_init) && p_is_file(&sub_init) {
                            trace!(path = ?sub_init, "Found non-stdlib import __init__.spl in lib subdirectory");
                            return Ok(sub_init);
                        }
                    }
                }
            }

            // Never climb past the enclosing repository/workspace root.
            if at_search_boundary(&current, &search_boundary) {
                break;
            }
            if let Some(parent) = current.parent() {
                current = parent.to_path_buf();
            } else {
                break;
            }
        }
    }

    // Relative imports (`import ..`, `import ..sibling`) produce empty leading
    // path segments. When they can't be resolved — e.g. a standalone file with
    // no parent package — soft-accept them as an empty namespace (the same
    // sentinel `unit.*` uses) instead of raising a fatal error. The compiled
    // pipeline only warns here; this keeps the interpreter consistent so a
    // deprecated relative import doesn't abort an otherwise-valid program.
    if parts
        .first()
        .map(|s| s.is_empty() || s.starts_with('.'))
        .unwrap_or(false)
    {
        return Ok(PathBuf::from(UNIT_OPAQUE_SENTINEL));
    }

    Err(crate::error::factory::cannot_resolve_module(&parts.join(".")))
}

#[cfg(test)]
mod tests {
    use super::{
        compute_cache_key, find_numbered_dir, find_workspace_boundary, normalize_base_dir, preferred_stdlib_variant,
        resolve_module_path, resolve_module_path_for_importer, workspace_relative_path,
    };
    use simple_simd::{host_cpu_config, reset_host_cpu_config_cache_for_tests, HostCpuConfig, SimdTier};
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::sync::{Mutex, OnceLock};

    fn simd_tier_env_lock() -> &'static Mutex<()> {
        static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
        LOCK.get_or_init(|| Mutex::new(()))
    }

    fn with_simd_tier_env<T>(value: &str, f: impl FnOnce() -> T) -> T {
        let _guard = simd_tier_env_lock().lock().unwrap();
        let previous = std::env::var("SIMPLE_SIMD_TIER").ok();
        std::env::set_var("SIMPLE_SIMD_TIER", value);
        reset_host_cpu_config_cache_for_tests();
        let result = f();
        reset_host_cpu_config_cache_for_tests();
        match previous.as_deref() {
            Some(value) => std::env::set_var("SIMPLE_SIMD_TIER", value),
            None => std::env::remove_var("SIMPLE_SIMD_TIER"),
        }
        reset_host_cpu_config_cache_for_tests();
        result
    }

    fn with_simd_envs<T>(simd_tier: Option<&str>, cpu_config_path: Option<&Path>, f: impl FnOnce() -> T) -> T {
        let _guard = simd_tier_env_lock().lock().unwrap();
        let previous_simd_tier = std::env::var("SIMPLE_SIMD_TIER").ok();
        let previous_cpu_config_path = std::env::var("SIMPLE_CPU_CONFIG_PATH").ok();

        match simd_tier {
            Some(value) => std::env::set_var("SIMPLE_SIMD_TIER", value),
            None => std::env::remove_var("SIMPLE_SIMD_TIER"),
        }

        match cpu_config_path {
            Some(path) => std::env::set_var("SIMPLE_CPU_CONFIG_PATH", path),
            None => std::env::remove_var("SIMPLE_CPU_CONFIG_PATH"),
        }

        reset_host_cpu_config_cache_for_tests();
        let result = f();
        reset_host_cpu_config_cache_for_tests();

        match previous_simd_tier.as_deref() {
            Some(value) => std::env::set_var("SIMPLE_SIMD_TIER", value),
            None => std::env::remove_var("SIMPLE_SIMD_TIER"),
        }

        match previous_cpu_config_path.as_deref() {
            Some(value) => std::env::set_var("SIMPLE_CPU_CONFIG_PATH", value),
            None => std::env::remove_var("SIMPLE_CPU_CONFIG_PATH"),
        }

        reset_host_cpu_config_cache_for_tests();
        result
    }

    // --- variants/ overlay round-trip (lib.crypto lane) ---------------------
    // Proves the production-safe pattern: source keeps its existing import
    // (`std.common.crypto.constant_time`); the canonical impl lives in src and
    // is selected when the active profile picks `default` (fall-through), while
    // a non-default profile (`openssl`) resolves the mirrored variant file.

    fn unique_overlay_dir(tag: &str) -> PathBuf {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        std::env::temp_dir().join(format!("var_overlay_{}_{}_{}", tag, std::process::id(), n))
    }

    fn write_overlay_project(root: &Path, profile: &str, make_openssl_variant: bool) {
        // project-root marker + an entry file dir
        fs::create_dir_all(root.join("src/app")).unwrap();
        fs::write(root.join("src/app/main.spl"), "fn main():\n    0\n").unwrap();
        // canonical (src) impl — what `default` must fall through to
        fs::create_dir_all(root.join("src/lib/common/crypto")).unwrap();
        fs::write(
            root.join("src/lib/common/crypto/constant_time.spl"),
            "# canonical\nfn marker() -> text:\n    \"src-default\"\n",
        )
        .unwrap();
        // overlay manifest + config
        fs::create_dir_all(root.join("variants")).unwrap();
        fs::write(root.join("variants/__init__.spl"), "var:\n  order: [lib.crypto]\n").unwrap();
        fs::create_dir_all(root.join("config")).unwrap();
        fs::write(
            root.join("config/var.sdn"),
            format!(
                "var:\n  profile: {profile}\n  profiles:\n    prod: {{ lib.crypto: openssl }}\n    base: {{ lib.crypto: default }}\n"
            ),
        )
        .unwrap();
        if make_openssl_variant {
            // variant file mirrors the FULL import segments (std.common.crypto.*)
            let vdir = root.join("variants/lib/crypto/openssl/std/common/crypto");
            fs::create_dir_all(&vdir).unwrap();
            fs::write(
                vdir.join("constant_time.spl"),
                "# openssl\nfn marker() -> text:\n    \"openssl\"\n",
            )
            .unwrap();
        }
    }

    #[test]
    fn var_overlay_default_profile_falls_through_to_src() {
        let root = unique_overlay_dir("default");
        write_overlay_project(&root, "base", true);
        let base_dir = root.join("src/app");
        let parts: Vec<String> = ["std", "common", "crypto", "constant_time"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let resolved = resolve_module_path(&parts, &base_dir).unwrap();
        assert_eq!(resolved, root.join("src/lib/common/crypto/constant_time.spl"));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn var_overlay_openssl_profile_selects_variant() {
        let root = unique_overlay_dir("openssl");
        write_overlay_project(&root, "prod", true);
        let base_dir = root.join("src/app");
        let parts: Vec<String> = ["std", "common", "crypto", "constant_time"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let resolved = resolve_module_path(&parts, &base_dir).unwrap();
        assert_eq!(
            resolved,
            root.join("variants/lib/crypto/openssl/std/common/crypto/constant_time.spl")
        );
        let _ = fs::remove_dir_all(&root);
    }

    // --- per-family subdir loop: file-vs-package precedence ----------------
    // Narrow regression for the per-family subdir loop in
    // resolve_module_path_uncached (doc/08_tracking/bug/std_spec_package_shadows_file_print_summary_2026-07-17.md,
    // "shipped hardening"): when a `src/lib/<family>/` directory has both
    // `spec.spl` (file) and a same-named `spec/` package directory, that
    // loop must prefer the file. It previously checked `__init__.spl` first.
    //
    // IMPORTANT — this test does NOT prove `use std.spec` is reachable
    // end-to-end. The real interpreter also probes a seed-bundled
    // `src/compiler_rust/lib/std/src` tree *before* it ever reaches this
    // per-family loop (see the bug doc's Root Cause 1); that tree has its
    // own `spec/__init__.spl` with no `print_summary`, and it wins first in
    // the real repo. This synthetic fixture has no such tree, so it only
    // isolates and proves the narrow subdir-loop precedence fix, not the
    // reported symptom.
    fn write_spec_shadow_project(root: &Path, family: &str) {
        fs::create_dir_all(root.join("src/app")).unwrap();
        fs::write(root.join("src/app/main.spl"), "fn main():\n    0\n").unwrap();
        fs::create_dir_all(root.join(format!("src/lib/{family}"))).unwrap();
        fs::write(
            root.join(format!("src/lib/{family}/spec.spl")),
            "pub fn print_summary():\n    0\n",
        )
        .unwrap();
        fs::create_dir_all(root.join(format!("src/lib/{family}/spec"))).unwrap();
        fs::write(
            root.join(format!("src/lib/{family}/spec/__init__.spl")),
            "export check\nfn check():\n    0\n",
        )
        .unwrap();
    }

    #[test]
    fn family_subdir_loop_prefers_file_over_same_named_package_directory() {
        let root = unique_overlay_dir("spec_shadow");
        // Populate every family the subdir search iterates (nogc_async_mut is
        // checked first) so the fix is proven regardless of search order.
        for family in [
            "nogc_async_mut",
            "nogc_sync_mut",
            "nogc_async_immut",
            "common",
            "gc_async_mut",
            "nogc_async_mut_noalloc",
        ] {
            write_spec_shadow_project(&root, family);
        }
        let base_dir = root.join("src/app");
        let parts: Vec<String> = ["std", "spec"].iter().map(|s| s.to_string()).collect();
        let resolved = resolve_module_path(&parts, &base_dir).unwrap();
        assert!(
            resolved.ends_with("spec.spl") && !resolved.ends_with("__init__.spl"),
            "expected `use std.spec` to resolve to the spec.spl FILE, not the spec/ package \
             directory; got {resolved:?}"
        );
        let _ = fs::remove_dir_all(&root);
    }

    fn render_string_list(values: &[String]) -> String {
        format!(
            "[{}]",
            values
                .iter()
                .map(|value| format!("\"{value}\""))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }

    fn render_tier_list(values: &[SimdTier]) -> String {
        format!(
            "[{}]",
            values
                .iter()
                .map(|value| format!("\"{}\"", value.as_str()))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }

    fn instruction_sets_for_tier(tier: SimdTier) -> &'static [&'static str] {
        match tier {
            SimdTier::Scalar => &[],
            SimdTier::X86_64Sse2 => &["sse2"],
            SimdTier::X86_64Avx2 => &["sse2", "avx2"],
            SimdTier::X86_64Avx512 => &["sse2", "avx2", "avx512f"],
            SimdTier::Aarch64Neon => &["neon"],
            SimdTier::Aarch64Sve => &["neon", "sve"],
            SimdTier::Aarch64Sve2 => &["neon", "sve", "sve2"],
            SimdTier::Riscv64Rvv => &["rvv"],
            SimdTier::Wasm128 => &["wasm128"],
        }
    }

    fn config_document(base: &HostCpuConfig, enabled_tier: SimdTier) -> String {
        let enabled_instruction_sets = instruction_sets_for_tier(enabled_tier)
            .iter()
            .filter(|instruction_set| {
                base.simple_support
                    .instruction_sets
                    .iter()
                    .any(|supported| supported == **instruction_set)
            })
            .map(|instruction_set| (*instruction_set).to_string())
            .collect::<Vec<_>>();

        format!(
            concat!(
                "version: 1\n",
                "target_triple: \"{}\"\n",
                "generated_by: \"test\"\n",
                "support:\n",
                "    simd_tier: \"{}\"\n",
                "    instruction_sets: {}\n",
                "simple_support:\n",
                "    simd_tier_fallbacks: {}\n",
                "    instruction_sets: {}\n",
                "enabled:\n",
                "    simd_tier: \"{}\"\n",
                "    instruction_sets: {}\n"
            ),
            base.target_triple,
            base.support.simd_tier.as_str(),
            render_string_list(&base.support.instruction_sets),
            render_tier_list(&base.simple_support.simd_tier_fallbacks),
            render_string_list(&base.simple_support.instruction_sets),
            enabled_tier.as_str(),
            render_string_list(&enabled_instruction_sets),
        )
    }

    #[test]
    fn normalizes_relative_base_dirs_to_absolute_paths() {
        let normalized = normalize_base_dir(Path::new("src/lib/nogc_sync_mut/test_runner"));
        assert!(normalized.is_absolute());
        assert!(normalized.ends_with("src/lib/nogc_sync_mut/test_runner"));
    }

    #[test]
    fn resolves_std_io_from_relative_base_dir() {
        let parts = vec!["std".to_string(), "io".to_string()];
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .and_then(|p| p.parent())
            .unwrap()
            .to_path_buf();
        let base_dir = repo_root.join("src/lib/nogc_sync_mut/test_runner");
        let resolved = resolve_module_path(&parts, &base_dir).unwrap();
        assert!(
            resolved.ends_with("src/compiler_rust/lib/std/src/io/__init__.spl")
                || resolved.ends_with("src/lib/nogc_sync_mut/io/__init__.spl")
                || resolved.ends_with("src/std/nogc_sync_mut/io/__init__.spl"),
            "resolved path was {:?}",
            resolved
        );
    }

    #[test]
    fn prefers_variant_std_io_for_nogc_sync_mut_callers() {
        let parts = vec!["std".to_string(), "io".to_string()];
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .and_then(|p| p.parent())
            .unwrap()
            .to_path_buf();
        let base_dir = repo_root.join("src/lib/nogc_sync_mut/test_runner");
        let resolved = resolve_module_path(&parts, &base_dir).unwrap();

        assert!(
            resolved.ends_with("src/lib/nogc_sync_mut/io/__init__.spl")
                || resolved.ends_with("src/std/nogc_sync_mut/io/__init__.spl"),
            "resolved path was {:?}",
            resolved
        );
    }

    #[test]
    fn resolves_compiler_driver_for_external_callers() {
        let parts = vec!["compiler".to_string(), "driver".to_string()];
        let resolved = resolve_module_path(&parts, Path::new("/tmp")).unwrap();
        assert!(
            resolved.ends_with("src/compiler/80.driver/__init__.spl")
                || resolved.ends_with("src/compiler/driver/__init__.spl"),
            "resolved path was {:?}",
            resolved
        );
    }

    #[test]
    fn resolves_core_ast_for_external_callers() {
        let parts = vec!["core".to_string(), "ast".to_string()];
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .and_then(|p| p.parent())
            .unwrap()
            .to_path_buf();
        let base_dir = repo_root.join("test/unit/core");
        let resolved = resolve_module_path(&parts, &base_dir).unwrap();

        assert!(
            resolved.ends_with("src/compiler/10.frontend/core/ast.spl"),
            "resolved path was {:?}",
            resolved
        );
    }

    #[test]
    fn cache_key_changes_with_simd_tier() {
        let parts = vec!["std".to_string(), "io".to_string()];
        let base_dir = Path::new("/tmp/project/src");

        let scalar = with_simd_tier_env("scalar", || compute_cache_key(&parts, base_dir));
        let avx2 = with_simd_tier_env("x86_64_avx2", || compute_cache_key(&parts, base_dir));

        assert_ne!(scalar, avx2);
    }

    #[test]
    fn cache_key_changes_with_configured_active_tier_without_override() {
        let temp = tempfile::tempdir().unwrap();
        let scalar_path = temp.path().join("scalar_cpu_config.sdn");
        let configured_path = temp.path().join("configured_cpu_config.sdn");
        let base = with_simd_envs(None, Some(&scalar_path), || host_cpu_config().unwrap());
        let Some(configured_tier) = base
            .simple_support
            .simd_tier_fallbacks
            .iter()
            .copied()
            .find(|tier| !tier.is_scalar())
        else {
            return;
        };
        fs::write(&scalar_path, config_document(&base, SimdTier::Scalar)).unwrap();
        fs::write(&configured_path, config_document(&base, configured_tier)).unwrap();

        let parts = vec!["std".to_string(), "io".to_string()];
        let base_dir = Path::new("/tmp/project/src");

        let scalar = with_simd_envs(None, Some(&scalar_path), || compute_cache_key(&parts, base_dir));
        let configured = with_simd_envs(None, Some(&configured_path), || compute_cache_key(&parts, base_dir));

        assert_ne!(scalar, configured);
    }

    #[test]
    fn resolve_module_path_uses_configured_variant_roots_without_override() {
        let temp = tempfile::tempdir().unwrap();
        let project_root = temp.path();
        let base_dir = project_root.join("src/app");
        let scalar_config = project_root.join("scalar_cpu_config.sdn");
        let variant_config = project_root.join("variant_cpu_config.sdn");
        let base = with_simd_envs(None, Some(&scalar_config), || host_cpu_config().unwrap());
        let Some(variant_tier) = base
            .simple_support
            .simd_tier_fallbacks
            .iter()
            .copied()
            .find(|tier| !tier.is_scalar())
        else {
            return;
        };
        let variant_name = variant_tier.as_str();

        fs::create_dir_all(base_dir.as_path()).unwrap();
        fs::create_dir_all(project_root.join("src/lib/std/src/io")).unwrap();
        fs::create_dir_all(project_root.join(format!("src/lib/std/variants/{variant_name}/src/io"))).unwrap();
        fs::write(
            project_root.join("src/lib/std/src/io/__init__.spl"),
            "fn scalar() -> i64:\n    return 0\n",
        )
        .unwrap();
        fs::write(
            project_root.join(format!("src/lib/std/variants/{variant_name}/src/io/__init__.spl")),
            "fn sse2() -> i64:\n    return 1\n",
        )
        .unwrap();
        fs::write(&scalar_config, config_document(&base, SimdTier::Scalar)).unwrap();
        fs::write(&variant_config, config_document(&base, variant_tier)).unwrap();

        let parts = vec!["std".to_string(), "io".to_string()];
        let scalar = with_simd_envs(None, Some(&scalar_config), || {
            resolve_module_path(&parts, &base_dir).unwrap()
        });
        let variant = with_simd_envs(None, Some(&variant_config), || {
            resolve_module_path(&parts, &base_dir).unwrap()
        });

        assert_eq!(scalar, project_root.join("src/lib/std/src/io/__init__.spl"));
        assert_eq!(
            variant,
            project_root.join(format!("src/lib/std/variants/{variant_name}/src/io/__init__.spl"))
        );
    }

    // ---------------------------------------------------------------------
    // Resolution scope: a module search must stay inside the project that owns
    // the importing file.
    // ---------------------------------------------------------------------

    /// `use std.x` must come from the project's own `src/lib`, never from a
    /// `std/` folder that merely happens to sit next to the importing file.
    /// Before this was enforced, a spec in a directory with a sibling `std/`
    /// tree loaded that tree instead, so edits to the real `src/lib` had no
    /// observable effect at all.
    #[test]
    fn stdlib_import_ignores_stray_std_dir_beside_importer() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        fs::create_dir_all(root.join(".git")).unwrap();
        fs::create_dir_all(root.join("src/lib")).unwrap();
        fs::write(
            root.join("src/lib/scope_probe.spl"),
            "fn marker() -> text:\n    \"real\"\n",
        )
        .unwrap();

        let importer_dir = root.join("pkg");
        fs::create_dir_all(importer_dir.join("std")).unwrap();
        fs::write(
            importer_dir.join("std/scope_probe.spl"),
            "fn marker() -> text:\n    \"stray\"\n",
        )
        .unwrap();

        let parts = vec!["std".to_string(), "scope_probe".to_string()];
        let resolved = resolve_module_path(&parts, &importer_dir).unwrap();
        assert_eq!(
            fs::canonicalize(&resolved).unwrap(),
            fs::canonicalize(root.join("src/lib/scope_probe.spl")).unwrap(),
            "resolved {resolved:?}"
        );
    }

    /// A module search must not climb out of the enclosing repository. A
    /// sibling checkout or a scratch tree in the parent directory is a
    /// different project and must never supply modules to this one.
    #[test]
    fn module_search_stops_at_workspace_boundary() {
        let temp = tempfile::tempdir().unwrap();
        let outer = temp.path();
        // Outside the repository: looks exactly like a valid stdlib root.
        fs::create_dir_all(outer.join("src/lib")).unwrap();
        fs::write(outer.join("src/lib/outside_only_probe.spl"), "fn marker():\n    0\n").unwrap();

        // The repository that owns the importing file.
        let repo = outer.join("repo");
        fs::create_dir_all(repo.join(".git")).unwrap();
        fs::create_dir_all(repo.join("src")).unwrap();

        let parts = vec!["std".to_string(), "outside_only_probe".to_string()];
        assert!(
            resolve_module_path(&parts, &repo.join("src")).is_err(),
            "a module outside the enclosing repository must not resolve"
        );
    }

    /// With `core.symlinks=false`, `src/app/cmm_lsp` is a text file holding the
    /// link target; `app.cmm_lsp.*` must still resolve to the real directory.
    #[test]
    fn app_symlink_placeholder_file_resolves_through_alias_table() {
        let temp = tempfile::tempdir().unwrap();
        let repo = temp.path();
        fs::create_dir_all(repo.join(".git")).unwrap();
        fs::create_dir_all(repo.join("src/app")).unwrap();
        fs::write(repo.join("src/app/cmm_lsp"), "../../examples/10_tooling/trace32_tools/cmm_lsp").unwrap();
        let target = repo.join("examples/10_tooling/trace32_tools/cmm_lsp");
        fs::create_dir_all(&target).unwrap();
        fs::write(target.join("cmm_parser.spl"), "fn marker():\n    0\n").unwrap();
        fs::write(target.join("__init__.spl"), "").unwrap();

        let leaf = vec!["app".to_string(), "cmm_lsp".to_string(), "cmm_parser".to_string()];
        assert_eq!(
            resolve_module_path(&leaf, &repo.join("src")).unwrap(),
            target.join("cmm_parser.spl")
        );
        let pkg = vec!["app".to_string(), "cmm_lsp".to_string()];
        assert_eq!(
            resolve_module_path(&pkg, &repo.join("src")).unwrap(),
            target.join("__init__.spl")
        );
        let unknown = vec!["app".to_string(), "not_aliased".to_string(), "x".to_string()];
        assert!(resolve_module_path(&unknown, &repo.join("src")).is_err());
    }

    /// A nested git worktree marks its root with a `.git` *file*, not a
    /// directory. Treating only directories as the marker would let the parent
    /// project's search walk straight through a nested worktree.
    #[test]
    fn workspace_boundary_recognises_git_file_worktree() {
        let temp = tempfile::tempdir().unwrap();
        let nested = temp.path().join("build/worktrees/agent-1");
        fs::create_dir_all(nested.join("src/lib")).unwrap();
        fs::write(nested.join(".git"), "gitdir: /elsewhere/.git/worktrees/agent-1\n").unwrap();

        assert_eq!(find_workspace_boundary(&nested.join("src/lib")), Some(nested));
    }

    /// `""`.chars().all(is_ascii_digit) is vacuously true, so every dotfile
    /// directory used to qualify as a numbered layer directory (`NN.name`) and
    /// was probed for modules.
    #[test]
    fn dotfile_directory_is_not_a_numbered_dir() {
        let temp = tempfile::tempdir().unwrap();
        fs::create_dir_all(temp.path().join(".claude")).unwrap();
        fs::create_dir_all(temp.path().join("10.frontend")).unwrap();

        assert_eq!(find_numbered_dir(temp.path(), "claude"), None);
        assert_eq!(
            find_numbered_dir(temp.path(), "frontend"),
            Some(temp.path().join("10.frontend"))
        );
    }

    #[test]
    fn stdlib_family_preference_keeps_component_boundaries() {
        assert_eq!(preferred_stdlib_variant(Path::new("/repo/src/lib/nogc_sync_mut")), Some("nogc_sync_mut"));
        assert_eq!(preferred_stdlib_variant(Path::new("/repo/src/lib/nogc_sync_mut/module")), Some("nogc_sync_mut"));
        assert_eq!(preferred_stdlib_variant(Path::new("/repo/src/lib/nogc_sync_mut_extra/module")), None);
        assert_eq!(preferred_stdlib_variant(Path::new("/repo/not_src/lib/nogc_sync_mut/module")), None);
    }

    #[cfg(windows)]
    #[test]
    fn stdlib_family_preference_accepts_windows_and_mixed_separators() {
        for variant in ["nogc_async_mut", "nogc_sync_mut", "nogc_async_immut", "gc_async_mut", "nogc_async_mut_noalloc", "common"] {
            let native = format!(r"C:\repo\src\lib\{variant}\module");
            let mixed = format!(r"C:\repo/src/lib\{variant}/module");
            let family_root = format!(r"C:\repo\src\lib\{variant}");
            assert_eq!(preferred_stdlib_variant(Path::new(&native)), Some(variant));
            assert_eq!(preferred_stdlib_variant(Path::new(&mixed)), Some(variant));
            assert_eq!(preferred_stdlib_variant(Path::new(&family_root)), Some(variant));
        }
        assert_eq!(preferred_stdlib_variant(Path::new(r"C:\repo\src\lib\nogc_sync_mut_extra\module")), None);
        assert_eq!(preferred_stdlib_variant(Path::new(r"C:\repo\not_src\lib\nogc_sync_mut\module")), None);
    }

    #[cfg(not(windows))]
    #[test]
    fn stdlib_family_preference_preserves_posix_backslash_filename_bytes() {
        assert_eq!(preferred_stdlib_variant(Path::new(r"/repo/src/lib\nogc_sync_mut/module")), None);
        assert_eq!(preferred_stdlib_variant(Path::new(r"/repo\src\lib\nogc_sync_mut/module")), None);
    }

    /// A same-named family facade (`src/lib/nogc_sync_mut/x/m.spl` doing
    /// `export use std.x.m.{..}`) must reach the neutral leaf
    /// `src/lib/x/m.spl`, not itself, while a sibling importer in that family
    /// still resolves `std.x.m` to the facade. Live shape:
    /// `nogc_sync_mut/sffi/system_env_core.spl` -> `sffi/system_env_core.spl`.
    #[test]
    fn family_facade_import_of_same_named_leaf_never_resolves_to_itself() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        fs::create_dir_all(root.join(".git")).unwrap();
        fs::create_dir_all(root.join("src/lib/zzfam")).unwrap();
        fs::create_dir_all(root.join("src/lib/nogc_sync_mut/zzfam")).unwrap();
        let leaf = root.join("src/lib/zzfam/m.spl");
        let facade = root.join("src/lib/nogc_sync_mut/zzfam/m.spl");
        let sibling = root.join("src/lib/nogc_sync_mut/zzfam/other.spl");
        fs::write(&leaf, "fn f_leaf() -> i64:\n    42\nexport f_leaf\n").unwrap();
        fs::write(&facade, "export use std.zzfam.m.{f_leaf}\n").unwrap();
        fs::write(&sibling, "use std.zzfam.m.{f_leaf}\n").unwrap();
        let canon = |p: &Path| fs::canonicalize(p).unwrap();
        let parts = vec!["std".to_string(), "zzfam".to_string(), "m".to_string()];
        let fam_dir = root.join("src/lib/nogc_sync_mut/zzfam");

        let from_facade = resolve_module_path_for_importer(&parts, &fam_dir, Some(&facade)).unwrap();
        assert_eq!(canon(&from_facade), canon(&leaf), "facade must reach the leaf, got {from_facade:?}");

        let from_sibling = resolve_module_path_for_importer(&parts, &fam_dir, Some(&sibling)).unwrap();
        assert_eq!(canon(&from_sibling), canon(&facade), "a sibling keeps the family facade");
        assert_eq!(canon(&resolve_module_path(&parts, &fam_dir).unwrap()), canon(&facade), "shared cache untouched");
    }

    /// A genuine self-import (no other candidate) still resolves to the
    /// importer so the loader reports it as circular.
    #[test]
    fn family_self_import_without_leaf_still_resolves_to_importer() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        fs::create_dir_all(root.join(".git")).unwrap();
        fs::create_dir_all(root.join("src/lib/nogc_sync_mut/zzself")).unwrap();
        let only = root.join("src/lib/nogc_sync_mut/zzself/m.spl");
        fs::write(&only, "export use std.zzself.m.{f}\n").unwrap();
        let parts = vec!["std".to_string(), "zzself".to_string(), "m".to_string()];
        let resolved =
            resolve_module_path_for_importer(&parts, &root.join("src/lib/nogc_sync_mut/zzself"), Some(&only)).unwrap();
        assert_eq!(fs::canonicalize(&resolved).unwrap(), fs::canonicalize(&only).unwrap());
    }

    /// A checkout living under some `/test/` directory: the project-relative
    /// path of a product file has no `test/` component, while a real test
    /// file of that checkout keeps one
    /// (interpreter_private_fn_test_exemption_relative_importer_2026-12-15).
    #[test]
    fn workspace_relative_path_ignores_directories_above_the_checkout() {
        let temp = tempfile::tempdir().unwrap();
        let repo = temp.path().join("test").join("simple");
        std::fs::create_dir_all(repo.join(".git")).unwrap();
        std::fs::create_dir_all(repo.join("src/lib")).unwrap();
        std::fs::create_dir_all(repo.join("test/unit")).unwrap();
        let product = repo.join("src/lib/a.spl");
        let spec = repo.join("test/unit/a_spec.spl");
        std::fs::write(&product, "").unwrap();
        std::fs::write(&spec, "").unwrap();
        let rel = workspace_relative_path(&product).expect("inside the checkout");
        assert_eq!(rel, Path::new("src/lib/a.spl"));
        assert!(!super::super::module_loader::is_test_caller(&rel.to_string_lossy()));
        assert!(super::super::module_loader::is_test_caller(&product.to_string_lossy()), "absolute path would wrongly match");
        let rel_spec = workspace_relative_path(&spec).expect("inside the checkout");
        assert!(super::super::module_loader::is_test_caller(&rel_spec.to_string_lossy()));
    }
}
