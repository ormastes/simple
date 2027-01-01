//! Module loading and import resolution utilities.

use crate::fs_probe::{p_exists, p_is_dir, p_is_file};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use simple_parser::ast::{
    Argument, Capability, ConstStmt, Effect, Expr, FunctionDef, ImplBlock, ImportTarget, Module, Node, Type, UseStmt,
    Visibility,
};
use simple_parser::error_recovery::{ErrorHint, ErrorHintLevel};
use simple_parser::Parser;

use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::{
    flatten_owner_mangled_name, normalize_path_key, tag_function_module_owner, FLATTEN_GLOBAL_OWNER_MARKER_PREFIX,
    FLATTEN_IMPORT_BINDING_MARKER_PREFIX, FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX, FLATTEN_MODULE_OWNER_ATTR_PREFIX,
    FLATTEN_STATEMENT_OWNER_MARKER_PREFIX,
};
use crate::stdlib_variant::stdlib_root_candidates_present;
use crate::CompileError as _;

fn dotted_dir_from(current: &Path, segment: &str) -> Option<PathBuf> {
    let parent = current.parent()?;
    let current_name = current.file_name()?.to_str()?;
    let dotted_dir = parent.join(format!("{}.{}", current_name, segment));
    if p_is_dir(&dotted_dir) {
        Some(dotted_dir)
    } else {
        None
    }
}

fn domain_to_dir(domain: &str) -> String {
    domain.replace('-', "_")
}

fn normalize_type_parts(parts: &[String]) -> Option<Vec<String>> {
    if parts.is_empty() {
        return None;
    }

    if parts.len() >= 2 && parts[0].contains('-') {
        let mut normalized = vec!["src".to_string(), "type".to_string(), domain_to_dir(&parts[0])];
        normalized.extend(parts[1..].iter().cloned());
        return Some(normalized);
    }

    if parts.len() == 1 {
        return Some(vec![
            "src".to_string(),
            "type".to_string(),
            "simple_lang".to_string(),
            parts[0].clone(),
        ]);
    }

    None
}

fn resolve_parts_from_root_recursive(current: &Path, parts: &[String]) -> Option<PathBuf> {
    if parts.is_empty() {
        return None;
    }

    if parts.len() == 1 {
        let last = &parts[0];
        let dotted_file = current.join(format!("{}.spl", last));
        if p_exists(&dotted_file) && p_is_file(&dotted_file) {
            return Some(dotted_file);
        }

        let dotted_init = current.join(last).join("__init__.spl");
        if p_exists(&dotted_init) && p_is_file(&dotted_init) {
            return Some(dotted_init);
        }

        if let Some(dotted_dir) = dotted_dir_from(current, last) {
            let dotted_dir_init = dotted_dir.join("__init__.spl");
            if p_exists(&dotted_dir_init) && p_is_file(&dotted_dir_init) {
                return Some(dotted_dir_init);
            }
            let nested_file = dotted_dir.join(format!("{}.spl", last));
            if p_exists(&nested_file) && p_is_file(&nested_file) {
                return Some(nested_file);
            }
        }

        return None;
    }

    let part = &parts[0];
    let rest = &parts[1..];

    let direct = current.join(part);
    if p_exists(&direct) && p_is_dir(&direct) {
        if let Some(found) = resolve_parts_from_root_recursive(&direct, rest) {
            return Some(found);
        }
    }

    if let Some(dotted_dir) = dotted_dir_from(current, part) {
        if let Some(found) = resolve_parts_from_root_recursive(&dotted_dir, rest) {
            return Some(found);
        }
    }

    for window in (2..=parts.len()).rev() {
        let dotted = parts[..window].join(".");
        let dotted_dir = current.join(&dotted);
        if !p_is_dir(&dotted_dir) {
            continue;
        }
        if window == parts.len() {
            let init_path = dotted_dir.join("__init__.spl");
            if p_exists(&init_path) && p_is_file(&init_path) {
                return Some(init_path);
            }
        } else if let Some(found) = resolve_parts_from_root_recursive(&dotted_dir, &parts[window..]) {
            return Some(found);
        }
    }

    None
}

fn resolve_parts_from_root(root: &Path, parts: &[String], use_stmt: &UseStmt) -> Option<PathBuf> {
    let mut resolved = root.to_path_buf();
    for part in parts {
        resolved = resolved.join(part);
    }
    resolved.set_extension("spl");
    if p_exists(&resolved) && p_is_file(&resolved) {
        return Some(resolved);
    }

    resolve_parts_from_root_recursive(root, parts)
}

// Thread-local cache for directory listings to avoid repeated `read_dir` on the
// stdlib-variant candidate roots. `stdlib_root_candidates` yields per-tier variant
// dirs (e.g. `src/lib/variants/x86_64_avx2`) that usually do NOT exist, plus real
// dirs (`src/compiler`, its numbered layers) that are re-scanned once per import.
// Without memoization the pipeline loader re-`read_dir`s each of these on every
// `use` — thousands of `openat(..., O_DIRECTORY)` (many ENOENT) for a single load.
// Negatives are cached too (empty vec), so a missing variant dir is probed once.
thread_local! {
    static PIPELINE_DIR_LISTING_CACHE: RefCell<HashMap<PathBuf, Rc<Vec<(String, PathBuf)>>>> =
        RefCell::new(HashMap::new());
}

/// Cached directory listing. Each entry is (file_name, full_path). Mirrors
/// `interpreter_module::path_resolution::cached_read_dir`. Returns an empty vec
/// for missing/unreadable dirs (and caches that), matching the previous
/// `fs::read_dir(dir).ok()` behaviour where any error meant "no entries".
fn cached_read_dir(dir: &Path) -> Rc<Vec<(String, PathBuf)>> {
    record_scan_dir_dep(dir, false);
    if let Some(entries) = PIPELINE_DIR_LISTING_CACHE.with(|cache| cache.borrow().get(dir).cloned()) {
        return entries;
    }

    let mut entries = Vec::new();
    if let Ok(read_dir) = fs::read_dir(dir) {
        for entry in read_dir.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            entries.push((name, entry.path()));
        }
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let entries = Rc::new(entries);

    PIPELINE_DIR_LISTING_CACHE.with(|cache| {
        cache.borrow_mut().insert(dir.to_path_buf(), Rc::clone(&entries));
    });
    entries
}

/// Clear the pipeline directory-listing cache. Mirrors
/// `path_resolution::clear_path_resolution_cache` so long-lived processes
/// (test runner, MCP/LSP servers) that reset module state also drop any
/// negatively-cached dir listings.
pub fn clear_pipeline_dir_listing_cache() {
    PIPELINE_DIR_LISTING_CACHE.with(|cache| cache.borrow_mut().clear());
}

fn resolve_numbered_parts_from_root(root: &Path, parts: &[String], use_stmt: &UseStmt) -> Option<PathBuf> {
    if parts.is_empty() {
        return None;
    }
    let mut current = root.to_path_buf();
    for (idx, part) in parts.iter().enumerate() {
        let is_last = idx + 1 == parts.len();
        if is_last {
            let mut file = current.join(part);
            file.set_extension("spl");
            if p_is_file(&file) {
                return Some(file);
            }
            // A plain package directory as the LAST segment under a numbered
            // layer: `compiler.semantics.any_escape` is
            // `src/compiler/35.semantics/any_escape/__init__.spl`. The
            // non-last branch below already takes the plain `direct` dir
            // first, and both sibling resolvers probe this marker for the last
            // segment (`path_resolution::try_resolve_last_segment`,
            // `module_resolver::resolve_module_in_dir`); this walk did not,
            // so such a facade `use` resolved to nothing in the flattening
            // loader, its `export use` owners were never flattened, and the
            // JIT declared the re-exported fn as an unresolved import
            // (`[jit-fallback] unresolved external symbol 'any_escape_check'`,
            // whole compiler worker dropped to the interpreter). See
            // doc/08_tracking/bug/jit_pipeline_loader_skips_plain_package_init_under_numbered_layer_2026-10-30.md.
            let direct_init = current.join(part).join("__init__.spl");
            if p_is_file(&direct_init) {
                return Some(direct_init);
            }
            if let Some(alias) = layered_alias_child_dir(&current, part) {
                let init = alias.join("__init__.spl");
                if p_is_file(&init) {
                    return Some(init);
                }
                let mut nested_file = alias.join(part);
                nested_file.set_extension("spl");
                if p_is_file(&nested_file) {
                    return Some(nested_file);
                }
            }
            if let Some(alias_file) = layered_alias_child_file(&current, part) {
                return Some(alias_file);
            }
            for (name, path) in cached_read_dir(&current).iter() {
                if !p_is_dir(&path) {
                    continue;
                }
                let Some(dot) = name.find('.') else {
                    continue;
                };
                let prefix = &name[..dot];
                let suffix = &name[dot + 1..];
                if suffix == part
                    && !prefix.is_empty()
                    && prefix.len() <= 3
                    && prefix.chars().all(|c| c.is_ascii_digit())
                {
                    let init = path.join("__init__.spl");
                    if p_is_file(&init) {
                        return Some(init);
                    }
                    let mut nested_file = path.join(part);
                    nested_file.set_extension("spl");
                    if p_is_file(&nested_file) {
                        return Some(nested_file);
                    }
                }
            }
            return None;
        }

        let direct = current.join(part);
        if p_is_dir(&direct) {
            current = direct;
            continue;
        }
        if let Some(alias) = layered_alias_child_dir(&current, part) {
            current = alias;
            continue;
        }

        let mut matched = None;
        let mut nested_match = None;
        for (name, path) in cached_read_dir(&current).iter() {
            if !p_is_dir(&path) {
                continue;
            }
            let Some(dot) = name.find('.') else {
                continue;
            };
            let prefix = &name[..dot];
            let suffix = &name[dot + 1..];
            if prefix.is_empty() || prefix.len() > 3 || !prefix.chars().all(|c| c.is_ascii_digit()) {
                continue;
            }
            if suffix == part {
                matched = Some(path.clone());
                break;
            }
            if nested_match.is_none() {
                let nested = path.join(part);
                if p_is_dir(&nested) {
                    nested_match = Some(nested);
                }
            }
        }
        current = matched.or(nested_match)?;
    }
    None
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

fn layered_alias_child_file(current: &Path, segment: &str) -> Option<PathBuf> {
    let alias_name = layered_dir_alias_name(current)?;
    let mut nested = current.join(alias_name).join(segment);
    nested.set_extension("spl");
    if p_is_file(&nested) {
        Some(nested)
    } else {
        None
    }
}

/// `true` when `dir` is the root of the enclosing repository/workspace.
///
/// An ancestor climb must stop here. Everything above belongs to a different
/// project (a sibling checkout, a scratch tree, the user's home directory) and
/// must never contribute modules to this build. A nested git worktree marks its
/// root with a `.git` **file**, not a directory, so `exists()` is the right test
/// — that is what makes `build/worktrees/x` and `.claude/worktrees/y` their own
/// boundaries rather than a name we have to blacklist.
fn is_workspace_boundary(dir: &Path) -> bool {
    p_exists(&dir.join(".git")) || p_is_dir(&dir.join(".jj"))
}

/// `true` for imports that name the project's own standard library.
///
/// These must resolve from the project's stdlib roots and nowhere else. The
/// importer-relative and ancestor-climbing strategies join the import verbatim
/// onto the importing file's directory and onto every ancestor, so `use std.x`
/// from `test/01_unit/a/b_spec.spl` also tries `test/01_unit/a/std/x.spl`,
/// `test/01_unit/std/x.spl`, `test/std/x.spl`, … Any `std/` folder along that
/// chain silently outranks `src/lib/x.spl`, and editing the real file then has
/// no observable effect at all.
fn is_project_stdlib_import(parts: &[String]) -> bool {
    parts
        .first()
        .map(|p| matches!(p.as_str(), "std" | "std_lib" | "lib"))
        .unwrap_or(false)
}

/// Nearest ancestor of `path` (inclusive) that looks like a project root:
/// it holds a `src/` directory or a `Cargo.toml`. Same rule as
/// `pipeline::execution::find_project_root_hint` and the interpreter's
/// `interpreter_module::path_resolution::find_project_root`.
fn project_root_ancestor(path: &Path) -> Option<PathBuf> {
    let mut current = path.to_path_buf();
    loop {
        if p_is_dir(&current.join("src")) || p_is_file(&current.join("Cargo.toml")) {
            return Some(current);
        }
        if !current.pop() {
            return None;
        }
    }
}

/// Last-resort resolution of a NON-stdlib import against an explicit project
/// root (its `src/` first, then the root itself), for an importer that has no
/// project root of its own. Stdlib imports are never resolved here — they have
/// their own project-rooted search (see `is_project_stdlib_import`).
fn resolve_parts_from_project_root(root: &Path, parts: &[String], use_stmt: &UseStmt) -> Option<PathBuf> {
    if is_project_stdlib_import(parts) {
        return None;
    }
    let src = root.join("src");
    let mut candidates: Vec<PathBuf> = Vec::new();
    if p_is_dir(&src) {
        candidates.push(src);
    }
    candidates.push(root.to_path_buf());
    for candidate in &candidates {
        if let Some(resolved) = resolve_parts_from_root(candidate, parts, use_stmt) {
            return Some(resolved);
        }
        if let Some(resolved) = resolve_numbered_parts_from_root(candidate, parts, use_stmt) {
            return Some(resolved);
        }
    }
    None
}

fn resolve_parts_with_search_roots(base: &Path, parts: &[String], use_stmt: &UseStmt) -> Option<PathBuf> {
    // Stdlib imports never resolve relative to the importing file — see
    // is_project_stdlib_import. The caller falls through to the project-rooted
    // stdlib search.
    if is_project_stdlib_import(parts) {
        return None;
    }
    if let Some(resolved) = resolve_parts_from_root(base, parts, use_stmt) {
        return Some(resolved);
    }
    if let Some(resolved) = resolve_numbered_parts_from_root(base, parts, use_stmt) {
        return Some(resolved);
    }

    let mut init_resolved = base.to_path_buf();
    for part in parts {
        init_resolved = init_resolved.join(part);
    }
    init_resolved = init_resolved.join("__init__");
    init_resolved.set_extension("spl");
    if p_exists(&init_resolved) && p_is_file(&init_resolved) {
        return Some(init_resolved);
    }

    let mut mod_resolved = base.to_path_buf();
    for part in parts {
        mod_resolved = mod_resolved.join(part);
    }
    mod_resolved = mod_resolved.join("mod");
    mod_resolved.set_extension("spl");
    if p_exists(&mod_resolved) && p_is_file(&mod_resolved) {
        return Some(mod_resolved);
    }

    // An importer sitting AT the project root (`./probe.spl` importing
    // `os.crypto.hotp`) must also try its own `src/`: the ancestor climb below
    // only probes `<parent>/src`, so `<base>/src` was never searched, the import
    // stayed unflattened, and the JIT de-JITted on an unresolved Simple import.
    // Bug: os_crypto_jit_unresolved_symbol_rootcause_2026-07-30.
    let base_src = base.join("src");
    if p_is_dir(&base_src) {
        if let Some(resolved) = resolve_parts_from_root(&base_src, parts, use_stmt) {
            return Some(resolved);
        }
        if let Some(resolved) = resolve_numbered_parts_from_root(&base_src, parts, use_stmt) {
            return Some(resolved);
        }
    }

    let mut parent_dir = base.to_path_buf();
    for _ in 0..10 {
        if let Some(parent) = parent_dir.parent() {
            parent_dir = parent.to_path_buf();

            let mut parent_resolved = parent_dir.clone();
            for part in parts {
                parent_resolved = parent_resolved.join(part);
            }
            parent_resolved.set_extension("spl");
            if p_exists(&parent_resolved) && p_is_file(&parent_resolved) {
                return Some(parent_resolved);
            }

            if let Some(parent_resolved) = resolve_parts_from_root(&parent_dir, parts, use_stmt) {
                return Some(parent_resolved);
            }
            if let Some(parent_resolved) = resolve_numbered_parts_from_root(&parent_dir, parts, use_stmt) {
                return Some(parent_resolved);
            }

            let parent_src = parent_dir.join("src");
            if p_is_dir(&parent_src) {
                if let Some(src_resolved) = resolve_parts_from_root(&parent_src, parts, use_stmt) {
                    return Some(src_resolved);
                }
                if let Some(src_resolved) = resolve_numbered_parts_from_root(&parent_src, parts, use_stmt) {
                    return Some(src_resolved);
                }
            }

            let mut parent_init_resolved = parent_dir.clone();
            for part in parts {
                parent_init_resolved = parent_init_resolved.join(part);
            }
            parent_init_resolved = parent_init_resolved.join("__init__");
            parent_init_resolved.set_extension("spl");
            if p_exists(&parent_init_resolved) && p_is_file(&parent_init_resolved) {
                return Some(parent_init_resolved);
            }

            let mut parent_mod_resolved = parent_dir.clone();
            for part in parts {
                parent_mod_resolved = parent_mod_resolved.join(part);
            }
            parent_mod_resolved = parent_mod_resolved.join("mod");
            parent_mod_resolved.set_extension("spl");
            if p_exists(&parent_mod_resolved) && p_is_file(&parent_mod_resolved) {
                return Some(parent_mod_resolved);
            }

            // Never climb out of the enclosing repository.
            if is_workspace_boundary(&parent_dir) {
                break;
            }
        } else {
            break;
        }
    }

    None
}

/// [`resolve_from_stdlib_root_uncached`], memoised per `(root, parts)` while a
/// [`ResolveUseCacheScope`] is open: during the lazy-tree scan and during
/// every whole-program load (`load_module_with_imports_internal` opens the
/// same scope). The resolve-use memo is keyed on the importing directory,
/// but every importer's ancestor climb probes the same stdlib roots for a
/// `std.*` path; this answers each root once. It adds no staleness: the
/// probes it skips read `fs_probe`, which already caches every path for the
/// whole process.
fn resolve_from_stdlib_root(root: &Path, parts: &[String], use_stmt: &UseStmt) -> Option<PathBuf> {
    // The answer does not depend on the import target.
    let key: ResolveUseKey = (root.to_path_buf(), parts.to_vec(), String::new());
    LAZY_SCAN_COUNTERS.with(|c| {
        let mut counters = c.get();
        counters.stdlib_root_calls += 1;
        c.set(counters);
    });
    if let Some((hit, deps)) = STDLIB_ROOT_CACHE.with(|cache| cache.borrow().as_ref().and_then(|map| map.get(&key).cloned())) {
        merge_scan_deps(&deps);
        return hit;
    }
    LAZY_SCAN_COUNTERS.with(|c| {
        let mut counters = c.get();
        counters.stdlib_root_misses += 1;
        c.set(counters);
    });
    let cache_active = STDLIB_ROOT_CACHE.with(|cache| cache.borrow().is_some());
    let (resolved, deps) = if cache_active {
        let _dep_scope = ScanDepScope::enter();
        let resolved = resolve_from_stdlib_root_uncached(root, parts, use_stmt);
        (resolved, Some(Rc::new(_dep_scope.take_deps())))
    } else {
        (resolve_from_stdlib_root_uncached(root, parts, use_stmt), None)
    };
    if let Some(deps) = deps {
        merge_scan_deps(&deps);
        STDLIB_ROOT_CACHE.with(|cache| {
            if let Some(map) = cache.borrow_mut().as_mut() {
                map.insert(key, (resolved.clone(), deps));
            }
        });
    }
    resolved
}

fn resolve_from_stdlib_root_uncached(root: &Path, parts: &[String], use_stmt: &UseStmt) -> Option<PathBuf> {
    for stdlib_subpath in &[
        "src/lib",
        "src/std",
        "src/std/src",
        "src/lib/std/src",
        "lib/std/src",
        "src/compiler_rust/lib/std/src",
        "rust/lib/std/src",
        "simple/std_lib/src",
        "std_lib/src",
    ] {
        let stdlib_candidate = root.join(stdlib_subpath);
        if !p_exists(&stdlib_candidate) {
            continue;
        }

        // `lib.x` is the same stdlib root as `std.x` (module_resolver/resolution.rs
        // and the interpreter's path_resolution.rs both strip it); without this
        // the 109 `use lib.common...` sites resolve to a non-existent
        // `src/lib/lib/...` under `compile` and surface as undefined identifiers.
        let stdlib_parts: Vec<String> =
            if !parts.is_empty() && (parts[0] == "std" || parts[0] == "std_lib" || parts[0] == "lib") {
                parts[1..].to_vec()
            } else {
                parts.to_vec()
            };

        if stdlib_parts.is_empty() {
            continue;
        }

        for stdlib_root in stdlib_root_candidates_present(&stdlib_candidate) {
            if stdlib_parts.len() == 1 && stdlib_parts[0] == "io" {
                let compat_init = stdlib_root.join("nogc_sync_mut").join("io").join("__init__.spl");
                if p_exists(&compat_init) && p_is_file(&compat_init) {
                    return Some(compat_init);
                }
            }

            let mut stdlib_path = stdlib_root.clone();
            for part in &stdlib_parts {
                stdlib_path = stdlib_path.join(part);
            }
            stdlib_path.set_extension("spl");
            if p_exists(&stdlib_path) && p_is_file(&stdlib_path) {
                return Some(stdlib_path);
            }

            let mut stdlib_init_path = stdlib_root.clone();
            for part in &stdlib_parts {
                stdlib_init_path = stdlib_init_path.join(part);
            }
            stdlib_init_path = stdlib_init_path.join("__init__");
            stdlib_init_path.set_extension("spl");
            if p_exists(&stdlib_init_path) && p_is_file(&stdlib_init_path) {
                return Some(stdlib_init_path);
            }

            let mut stdlib_mod_path = stdlib_root.clone();
            for part in &stdlib_parts {
                stdlib_mod_path = stdlib_mod_path.join(part);
            }
            stdlib_mod_path = stdlib_mod_path.join("mod");
            stdlib_mod_path.set_extension("spl");
            if p_exists(&stdlib_mod_path) && p_is_file(&stdlib_mod_path) {
                return Some(stdlib_mod_path);
            }

            if let Some(numbered) = resolve_numbered_parts_from_root(&stdlib_root, &stdlib_parts, use_stmt) {
                return Some(numbered);
            }

            for subdir in crate::module_resolver::STDLIB_FAMILY_SEARCH_ORDER.iter() {
                let mut sub_init_path = stdlib_root.join(subdir);
                for part in &stdlib_parts {
                    sub_init_path = sub_init_path.join(part);
                }
                sub_init_path = sub_init_path.join("__init__");
                sub_init_path.set_extension("spl");
                if p_exists(&sub_init_path) && p_is_file(&sub_init_path) {
                    return Some(sub_init_path);
                }

                let mut sub_path = stdlib_root.join(subdir);
                for part in &stdlib_parts {
                    sub_path = sub_path.join(part);
                }
                sub_path.set_extension("spl");
                if p_exists(&sub_path) && p_is_file(&sub_path) {
                    return Some(sub_path);
                }

                if let Some(numbered) =
                    resolve_numbered_parts_from_root(&stdlib_root.join(subdir), &stdlib_parts, use_stmt)
                {
                    return Some(numbered);
                }
            }
        }
    }

    None
}

/// Resolve the last-resort stdlib search without letting the worktree that
/// built the seed override the worktree invoking it. The source file walk is
/// still authoritative; this helper is reached only for sources outside a
/// repository (for example generated doctest composites).
fn resolve_from_stdlib_fallbacks(
    runtime_root: PathBuf,
    manifest_root: &Path,
    parts: &[String],
    use_stmt: &UseStmt,
) -> Option<PathBuf> {
    let repo_root = manifest_root.join("..").join("..").join("..");
    for fallback_root in [
        runtime_root,
        repo_root,
        manifest_root.join("..").join(".."),
        manifest_root.join(".."),
        manifest_root.to_path_buf(),
    ] {
        if let Some(resolved) = resolve_from_stdlib_root(&fallback_root, parts, use_stmt) {
            return Some(resolved);
        }
    }
    None
}

/// Splices `module`'s items into the caller's flat item list for the
/// `bin/simple run`/`-c` interpreted entry path. This is also the point where
/// each retained free function is tagged with its true owning-module path via a
/// synthetic attribute (name prefix `FLATTEN_MODULE_OWNER_ATTR_PREFIX`) pushed
/// onto `FunctionDef.attributes`. After this splice, the interpreter's single
/// flat registration pass in `evaluate_module_impl` (interpreter_eval.rs) can
/// no longer tell which file a `Node::Function` came from — the root cause of
/// the unqualified same-name/same-arity cross-module overload collision (see
/// doc/08_tracking/bug/interp_cross_module_struct_field_collision_2026-07-04.md).
/// The attribute travels *with* the node value (unlike a span side-table, which
/// collides when two files define a same-named fn at identical line/column), so
/// registration recovers the exact owner per node. See the const's doc comment
/// in `interpreter_state.rs`.
///
/// The `already_tagged` guard keeps the *innermost* owner: a function pulled in
/// through a nested import was already tagged by that deeper flatten pass
/// (nested loads run before this outer strip), so we must not overwrite it.
fn tag_node_function_owners(node: &mut Node, owner: &str) {
    // Empty declarations still need identity: methods cannot carry their owner.
    let declaration = match &mut *node {
        Node::Struct(definition) => Some((&mut definition.attributes, definition.span)),
        // Classes and enums need it too: a methodless declaration has no
        // other carrier, and HIR lowering resolves same-named struct/class
        // layouts per owner, including enum payload types
        // (`hir/lower/module_lowering/flatten_struct_owner.rs`).
        Node::Class(definition) => Some((&mut definition.attributes, definition.span)),
        Node::Enum(definition) => Some((&mut definition.attributes, definition.span)),
        Node::Impl(definition) => Some((&mut definition.attributes, definition.span)),
        // Externs too: co-compiled modules may declare one runtime symbol with
        // different return types, and HIR types each call by its own module's
        // declaration (`Lowerer::flatten_extern_owner_returns`).
        Node::Extern(definition) => Some((&mut definition.attributes, definition.span)),
        // Type aliases too: an alias naming a same-named class of several
        // owners resolves through its declaring module's scope
        // (`hir::lower::module_lowering::flatten_struct_owner`).
        Node::TypeAlias(definition) => Some((&mut definition.attributes, definition.span)),
        _ => None,
    };
    if let Some((attributes, span)) = declaration {
        if !attributes.iter().any(|a| a.name.starts_with(FLATTEN_MODULE_OWNER_ATTR_PREFIX)) {
            attributes.push(simple_parser::ast::Attribute {
                span, name: format!("{FLATTEN_MODULE_OWNER_ATTR_PREFIX}{owner}"),
                value: None, args: None, named_args: None,
            });
        }
    }
    let methods = match node {
        Node::Function(function) => {
            tag_function_module_owner(function, owner);
            return;
        }
        Node::Struct(definition) => &mut definition.methods,
        Node::Class(definition) => &mut definition.methods,
        Node::Enum(definition) => &mut definition.methods,
        Node::Trait(definition) => &mut definition.methods,
        Node::Impl(definition) => &mut definition.methods,
        Node::Mixin(definition) => &mut definition.methods,
        Node::Actor(definition) => &mut definition.methods,
        Node::Extend(definition) => &mut definition.methods,
        Node::ModDecl(module) => {
            if let Some(body) = &mut module.body {
                for item in body {
                    tag_node_function_owners(item, owner);
                }
            }
            return;
        }
        _ => return,
    };
    for method in methods {
        tag_function_module_owner(method, owner);
    }
}

fn import_binding_marker_name(importer: &str, local: &str, source_owner: &str, source_name: &str) -> String {
    format!(
        "{FLATTEN_IMPORT_BINDING_MARKER_PREFIX}{}:{importer}{}:{local}{}:{source_owner}{}:{source_name}",
        importer.len(),
        local.len(),
        source_owner.len(),
        source_name.len()
    )
}

fn append_flattened_import_binding_markers(
    items: &mut Vec<Node>,
    use_stmt: &UseStmt,
    module_path: &Path,
    owner_name: &str,
    reexported: bool,
) {
    let Some((source_path, target_is_symbol)) =
        resolve_use_to_path_and_kind(use_stmt, module_path.parent().unwrap_or(Path::new(".")))
    else {
        return;
    };
    let source_name = normalize_path_key(&source_path).to_string_lossy().into_owned();
    let mut add_marker = |local_name: &str, source_symbol: &str| {
        items.push(Node::Const(ConstStmt {
            span: use_stmt.span,
            name: import_binding_marker_name(owner_name, local_name, &source_name, source_symbol),
            ty: None,
            value: Expr::Nil,
            visibility: if reexported { Visibility::Public } else { Visibility::Private },
            attributes: vec![],
        }));
    };
    match &use_stmt.target {
        ImportTarget::Group(targets) => {
            for target in targets {
                match target {
                    ImportTarget::Single(name) => add_marker(name, name),
                    ImportTarget::Aliased { name, alias } => add_marker(alias, name),
                    _ => {}
                }
            }
        }
        ImportTarget::Glob => add_marker("*", "*"),
        // `use a.b.x` / `use a.b.x as y`: when `x` is not itself a module file
        // the statement imports the SYMBOL `x` from module `a.b`, exactly like
        // `use a.b.{x}`, and must record the same binding. Without it the
        // importer "neither defines nor imports" `x` for the co-compiled
        // ambiguity check. A whole-module import (`use a.b`) binds no symbol.
        ImportTarget::Single(name) if target_is_symbol => add_marker(name, name),
        ImportTarget::Aliased { name, alias } if target_is_symbol => add_marker(alias, name),
        // Whole-module import: no symbol, but HIR lowering needs to know that
        // `ns` in `ns.f()` / `ns.CONST` names this module (the flattened unit
        // has no other record of it). See
        // doc/08_tracking/bug/jit_module_namespace_member_access_unresolved_2026-11-13.md
        ImportTarget::Single(name) | ImportTarget::Aliased { alias: name, .. } => {
            items.push(Node::Const(ConstStmt {
                span: use_stmt.span,
                name: module_namespace_marker_name(owner_name, name, &source_name),
                ty: None,
                value: Expr::Nil,
                visibility: Visibility::Private,
                attributes: vec![],
            }));
        }
    }
}

/// A package `__init__.spl` re-exporting with a bare `export f` declares nothing
/// itself: `f` is defined by a sibling file that `load_matching_package_siblings`
/// splices in under the SIBLING's owner. Record `__init__ -> sibling` for each
/// exported name, so an importer's binding to the `__init__` reaches the one
/// definition the package exports. Only names the `__init__` exports get an
/// edge, and only when exactly one sibling (never `__init__`/`mod_stub`)
/// defines the name; otherwise no edge is recorded (fail-closed: ambiguous).
/// An aliased `export f as g` is skipped (no edge): the importer requests `g`,
/// so `load_matching_package_siblings` never splices the sibling defining `f`.
/// Bug: doc/08_tracking/bug/cuda_available_reexport_ambiguity_drops_jit_2026-11-30.md
fn append_package_bare_export_binding_markers(
    items: &mut Vec<Node>,
    export_use: &simple_parser::ast::ExportUseStmt,
    definers: &HashMap<String, PathBuf>,
    owner_name: &str,
) {
    let mut exported: Vec<String> = Vec::new();
    bare_export_names(&export_use.target, &mut exported);
    for name in exported {
        let Some(definer) = definers.get(&name) else {
            continue;
        };
        let source_owner = normalize_path_key(definer).to_string_lossy().into_owned();
        items.push(Node::Const(ConstStmt {
            span: export_use.span,
            name: import_binding_marker_name(owner_name, &name, &source_owner, &name),
            ty: None,
            value: Expr::Nil,
            visibility: Visibility::Private,
            attributes: vec![],
        }));
    }
}

/// Unaliased names a bare `export` statement publishes.
fn bare_export_names(target: &ImportTarget, out: &mut Vec<String>) {
    match target {
        ImportTarget::Glob => {}
        ImportTarget::Single(name) => out.push(name.clone()),
        // Skipped on purpose, see `append_package_bare_export_binding_markers`.
        ImportTarget::Aliased { .. } => {}
        ImportTarget::Group(targets) => {
            for nested in targets {
                bare_export_names(nested, out);
            }
        }
    }
}

thread_local! {
    /// `name -> sole defining sibling` per package `__init__.spl`, computed once
    /// for ALL of its bare exports: per-statement scanning re-read every sibling
    /// once per `export` line (`nogc_sync_mut/io`: ~300 lines x ~270 files).
    /// Cleared with `clear_module_source_text_cache`.
    static PACKAGE_BARE_EXPORT_DEFINERS: RefCell<HashMap<PathBuf, Rc<HashMap<String, PathBuf>>>> =
        RefCell::new(HashMap::new());
}

/// The sole defining sibling of each bare-exported name of `module_path` when
/// it is a package `__init__.spl`; `None` for any other module or when it has
/// no bare export. Each sibling is read and line-scanned once (see below).
fn package_bare_export_definers(module_path: &Path, items: &[Node]) -> Option<Rc<HashMap<String, PathBuf>>> {
    if module_path.file_name().is_none_or(|name| name != "__init__.spl") {
        return None;
    }
    let mut names: Vec<String> = Vec::new();
    for item in items {
        if let Node::ExportUseStmt(export_use) = item {
            if export_use.path.segments.is_empty() {
                bare_export_names(&export_use.target, &mut names);
            }
        }
    }
    if names.is_empty() {
        return None;
    }
    if let Some(hit) = PACKAGE_BARE_EXPORT_DEFINERS.with(|c| c.borrow().get(module_path).cloned()) {
        return Some(hit);
    }
    let package_dir = module_path.parent()?;
    let wanted: HashSet<&str> = names.iter().map(String::as_str).collect();
    let mut siblings: Vec<PathBuf> = fs::read_dir(package_dir)
        .map(|entries| {
            entries
                .filter_map(|entry| entry.ok().map(|e| e.path()))
                .filter(|path| {
                    path.extension().is_some_and(|ext| ext == "spl")
                        && path
                            .file_name()
                            .is_some_and(|name| name != "__init__.spl" && name != "mod_stub.spl")
                        && p_is_file(path)
                })
                .collect()
        })
        .unwrap_or_default();
    siblings.sort();
    // One cheap pass per sibling: the exported names it mentions on a
    // column-0 line that is not a `use`/`import` or comment (where a top-level
    // definition or re-export must sit). Only a name with several such
    // candidates pays for `source_might_define_requested_symbol`, per file.
    // Precision only decides fail-closed-ness: an edge to a file that does not
    // define the name is ignored by `flatten_reexport_definer`'s defines check.
    let mut sources: Vec<Option<String>> = Vec::with_capacity(siblings.len());
    let mut candidates: HashMap<&str, Vec<usize>> = HashMap::new();
    let mut matches_any: Vec<usize> = Vec::new();
    // Glob-re-exporting sibling -> the sources its `pub use m.*` /
    // `export use m.*` lines name (`None`: unparsed or unresolvable).
    let mut glob_reexport_sources: HashMap<usize, Option<Vec<String>>> = HashMap::new();
    for (index, path) in siblings.iter().enumerate() {
        let Ok(source) = fs::read_to_string(path) else {
            sources.push(None);
            continue;
        };
        // A glob re-export line makes the heuristic accept any name; such a
        // sibling is still scanned below, so its OWN definitions count.
        if source.contains(".*") && source_might_define_requested_symbol(&source, &["\u{1}".to_string()]) {
            matches_any.push(index);
            glob_reexport_sources.insert(index, glob_reexport_target_sources(path, &source));
        }
        {
            let mut seen: HashSet<&str> = HashSet::new();
            let mut in_triple_quote = false;
            let mut in_reexport_braces = false;
            let mut in_reexport_comma = false;
            for line in source.lines() {
                let quote_runs = line.matches("\"\"\"").count();
                let was_in_triple_quote = in_triple_quote;
                if quote_runs % 2 == 1 {
                    in_triple_quote = !in_triple_quote;
                }
                if was_in_triple_quote {
                    continue;
                }
                let code = line.split('#').next().unwrap_or("");
                let trimmed = code.trim();
                let is_reexport_continuation = in_reexport_braces || in_reexport_comma;
                let starts_reexport = !line.starts_with([' ', '\t', '#'])
                    && (line.starts_with("export ") || line.starts_with("pub use "));
                let skip = !is_reexport_continuation
                    && (line.starts_with([' ', '\t', '#'])
                        || line.starts_with("use ")
                        || line.starts_with("import "));
                if starts_reexport {
                    if trimmed.contains('{') && !trimmed.contains('}') {
                        in_reexport_braces = true;
                    } else if trimmed.ends_with(',') {
                        in_reexport_comma = true;
                    }
                } else if in_reexport_braces {
                    if trimmed.contains('}') {
                        in_reexport_braces = false;
                    }
                } else if in_reexport_comma {
                    in_reexport_comma = trimmed.ends_with(',');
                }
                if skip {
                    continue;
                }
                for word in code.split(|ch: char| !is_simple_ident_char(ch)) {
                    if let Some(name) = wanted.get(word) {
                        if seen.insert(name) {
                            candidates.entry(name).or_default().push(index);
                        }
                    }
                }
            }
        }
        sources.push(Some(source));
    }
    let mut definers: HashMap<String, PathBuf> = HashMap::new();
    for name in &names {
        let mut all: Vec<usize> = candidates.get(name.as_str()).cloned().unwrap_or_default();
        if all.len() > 1 {
            let wanted_one = [name.clone()];
            all.retain(|index| {
                sources[*index]
                    .as_deref()
                    .is_some_and(|source| source_might_define_requested_symbol(source, &wanted_one))
            });
        }
        // A glob-re-exporting sibling is a candidate only when one of the
        // modules it globs might define `name`. It used to be a candidate for
        // EVERY name, so one `pub use abi.*` sibling made the package's bare
        // `export file_exists` resolve to nothing (fail-closed: ambiguous).
        // Unknown targets stay candidates for every name. A sibling that
        // defines `name` itself is already in `all` from the line scan.
        let wanted_one = [name.clone()];
        let own = all.clone();
        all.extend(matches_any.iter().copied().filter(|index| !own.contains(index)).filter(|index| {
            match glob_reexport_sources.get(index) {
                Some(Some(targets)) => targets
                    .iter()
                    .any(|target| source_might_define_requested_symbol(target, &wanted_one)),
                _ => true,
            }
        }));
        if let [only] = all.as_slice() {
            definers.insert(name.clone(), siblings[*only].clone());
        }
    }
    let definers = Rc::new(definers);
    PACKAGE_BARE_EXPORT_DEFINERS.with(|c| c.borrow_mut().insert(module_path.to_path_buf(), Rc::clone(&definers)));
    Some(definers)
}

/// Sources of the modules a package sibling re-exports wholesale
/// (`pub use m.*` / `export use m.*`), for `package_bare_export_definers`.
/// `None` when the sibling does not parse or a target does not resolve: the
/// caller then keeps the sibling a candidate for every name (fail-closed).
/// A target that itself glob-re-exports matches any name in
/// `source_might_define_requested_symbol`, so nesting stays conservative.
fn glob_reexport_target_sources(sibling: &Path, source: &str) -> Option<Vec<String>> {
    let module = Parser::new(source).parse().ok()?;
    let base = sibling.parent().unwrap_or(Path::new("."));
    let mut targets = Vec::new();
    for item in &module.items {
        let Node::ExportUseStmt(export_use) = item else {
            continue;
        };
        if export_use.path.segments.is_empty() || !matches!(export_use.target, ImportTarget::Glob) {
            continue;
        }
        let as_use = UseStmt {
            span: export_use.span,
            path: export_use.path.clone(),
            target: ImportTarget::Glob,
            is_type_only: false,
            is_lazy: false,
            attributes: Vec::new(),
        };
        let resolved = resolve_use_to_path(&as_use, base)?;
        targets.push(fs::read_to_string(&resolved).ok()?);
    }
    if targets.is_empty() {
        // The `.*` the caller saw is not a parsed glob re-export: unknown.
        return None;
    }
    Some(targets)
}

fn module_namespace_marker_name(importer: &str, local: &str, source_owner: &str) -> String {
    format!(
        "{FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX}{}:{importer}{}:{local}{}:{source_owner}",
        importer.len(),
        local.len(),
        source_owner.len()
    )
}

/// In an IMPORTED module, a bare top-level `NAME = value` whose name the module
/// has not declared, assigned or `use`-imported earlier is an implicit
/// DECLARATION owned by that module. Rewrite it to a `Let` (ALL_CAPS immutable,
/// else mutable) on the module's own items, before any import is flattened in,
/// so the flattener tags it with its owner like a `val`/`var`. Left as an
/// `Assignment` it ran as a write into the flat namespace and hit whatever
/// same-named global an earlier-flattened module put there ("cannot assign to
/// const" in the interpreter, the foreign value on the JIT lane). See
/// doc/08_tracking/bug/interpreter_bare_module_const_assign_resolves_foreign_const_2026-11-30.md
pub(crate) fn is_all_caps_ident(name: &str) -> bool {
    !name.ends_with('_')
        && name.chars().all(|c| c.is_uppercase() || c.is_numeric() || c == '_')
        && name.chars().any(|c| c.is_alphabetic())
}

fn collect_explicit_local_bindings(items: &[Node], out: &mut HashSet<String>) {
    for item in items {
        match item {
            Node::UseStmt(use_stmt) => {
                collect_local_import_bindings(&use_stmt.target, out);
            }
            Node::ExportUseStmt(export_use) if !export_use.path.segments.is_empty() => {
                collect_local_import_bindings(&export_use.target, out);
            }
            Node::CommonUseStmt(common_use) => {
                collect_local_import_bindings(&common_use.target, out);
            }
            Node::MultiUse(multi_use) => {
                for (_, target) in &multi_use.imports {
                    collect_local_import_bindings(target, out);
                }
            }
            _ => {}
        }
    }
}

/// True when `items` contains a bare top-level assignment that could be
/// rewritten by `declare_bare_top_level_assignments_with_options` (so glob
/// export collection only runs when a candidate binding actually exists).
fn has_candidate_bare_top_level_assignment(items: &[Node], entry_immutable_pattern: bool) -> bool {
    let mut bound_names: HashSet<String> = HashSet::new();
    collect_explicit_local_bindings(items, &mut bound_names);
    for item in items {
        match item {
            Node::Assignment(assign) => {
                if let (simple_parser::ast::AssignOp::Assign, Expr::Identifier(name)) = (&assign.op, &assign.target) {
                    if !bound_names.contains(name)
                        && (!entry_immutable_pattern || is_all_caps_ident(name) || name.ends_with('_'))
                    {
                        return true;
                    }
                }
            }
            Node::Let(stmt) => {
                crate::interpreter::visit_pattern_binding_names(&stmt.pattern, &mut |n| {
                    bound_names.insert(n.to_string());
                });
            }
            Node::Const(stmt) => {
                bound_names.insert(stmt.name.clone());
            }
            Node::Static(stmt) => {
                bound_names.insert(stmt.name.clone());
            }
            _ => {}
        }
    }
    false
}

fn synthetic_glob_use(span: simple_parser::token::Span, path: &simple_parser::ast::ModulePath) -> UseStmt {
    UseStmt {
        span,
        path: path.clone(),
        target: ImportTarget::Glob,
        is_type_only: false,
        is_lazy: false,
        attributes: Vec::new(),
    }
}

/// Collect exported top-level value/const/static/re-export names from modules
/// targeted by `ImportTarget::Glob` imports in `items`. Cycle-safe via
/// `visited`, lightweight (reuses cached text/AST when available, ignores
/// unresolvable/unparseable files without failing module load).
fn collect_glob_import_bindings(items: &[Node], base_dir: &Path, current_path: &Path) -> HashSet<String> {
    let mut out = HashSet::new();
    let mut visited = HashSet::new();
    visited.insert(normalize_path_key(current_path));

    let mut targets: Vec<PathBuf> = Vec::new();
    for item in items {
        match item {
            Node::UseStmt(use_stmt) if matches!(use_stmt.target, ImportTarget::Glob) => {
                if let Some(resolved) = resolve_use_to_path(use_stmt, base_dir) {
                    targets.push(resolved);
                }
            }
            Node::ExportUseStmt(export_use)
                if !export_use.path.segments.is_empty() && matches!(export_use.target, ImportTarget::Glob) =>
            {
                let as_use = synthetic_glob_use(export_use.span, &export_use.path);
                if let Some(resolved) = resolve_use_to_path(&as_use, base_dir) {
                    targets.push(resolved);
                }
            }
            Node::CommonUseStmt(common_use) if matches!(common_use.target, ImportTarget::Glob) => {
                let as_use = synthetic_glob_use(common_use.span, &common_use.path);
                if let Some(resolved) = resolve_use_to_path(&as_use, base_dir) {
                    targets.push(resolved);
                }
            }
            Node::MultiUse(multi_use) => {
                for (path, target) in &multi_use.imports {
                    if matches!(target, ImportTarget::Glob) {
                        let as_use = synthetic_glob_use(multi_use.span, path);
                        if let Some(resolved) = resolve_use_to_path(&as_use, base_dir) {
                            targets.push(resolved);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    for target in targets {
        collect_exported_global_names_from_path(&target, &mut visited, &mut out);
    }
    out
}

fn collect_exported_global_names_from_path(path: &Path, visited: &mut HashSet<PathBuf>, out: &mut HashSet<String>) {
    let key = normalize_path_key(path);
    if !visited.insert(key) {
        return;
    }
    let Ok(raw) = peek_module_source_text(path) else {
        return;
    };
    let target = crate::pipeline::cfg_strip::cfg_target();
    let parsed_text =
        crate::pipeline::cfg_strip::strip_os_when_blocks(&raw, &target).unwrap_or_else(|_| raw.to_string());
    let Some(module) = crate::interpreter::shared_source_reuse(path, &raw, &parsed_text)
        .or_else(|| Parser::new(&parsed_text).parse().ok())
    else {
        return;
    };
    let base_dir = path.parent().unwrap_or(Path::new("."));
    for item in &module.items {
        match item {
            Node::Let(stmt) => {
                crate::interpreter::visit_pattern_binding_names(&stmt.pattern, &mut |n| {
                    out.insert(n.to_string());
                });
            }
            Node::Const(stmt) => {
                out.insert(stmt.name.clone());
            }
            Node::Static(stmt) => {
                out.insert(stmt.name.clone());
            }
            Node::Assignment(assign) => {
                if let (simple_parser::ast::AssignOp::Assign, Expr::Identifier(name)) = (&assign.op, &assign.target) {
                    out.insert(name.clone());
                }
            }
            Node::ExportUseStmt(export_use) => {
                if export_use.path.segments.is_empty() {
                    collect_local_import_bindings(&export_use.target, out);
                } else if matches!(export_use.target, ImportTarget::Glob) {
                    let as_use = synthetic_glob_use(export_use.span, &export_use.path);
                    if let Some(resolved) = resolve_use_to_path(&as_use, base_dir) {
                        collect_exported_global_names_from_path(&resolved, visited, out);
                    }
                } else {
                    collect_local_import_bindings(&export_use.target, out);
                }
            }
            _ => {}
        }
    }
}

fn declare_bare_top_level_assignments(items: &mut [Node]) {
    let empty = HashSet::new();
    declare_bare_top_level_assignments_with_options(items, &empty, false);
}

fn declare_bare_top_level_assignments_with_options(
    items: &mut [Node],
    extra_bound: &HashSet<String>,
    entry_immutable_pattern: bool,
) {
    let mut bound_names: HashSet<String> = extra_bound.clone();
    collect_explicit_local_bindings(items, &mut bound_names);
    for item in items.iter_mut() {
        let declared = match &*item {
            Node::Assignment(assign) => match (&assign.op, &assign.target) {
                (simple_parser::ast::AssignOp::Assign, Expr::Identifier(name)) if !bound_names.contains(name) => {
                    if entry_immutable_pattern && !is_all_caps_ident(name) && !name.ends_with('_') {
                        bound_names.insert(name.clone());
                        None
                    } else {
                        Some(name.clone())
                    }
                }
                _ => None,
            },
            Node::Let(stmt) => {
                crate::interpreter::visit_pattern_binding_names(&stmt.pattern, &mut |n| {
                    bound_names.insert(n.to_string());
                });
                None
            }
            Node::Const(stmt) => {
                bound_names.insert(stmt.name.clone());
                None
            }
            Node::Static(stmt) => {
                bound_names.insert(stmt.name.clone());
                None
            }
            _ => None,
        };
        let Some(name) = declared else { continue };
        let Node::Assignment(assign) = &*item else { continue };
        let mutability = if is_all_caps_ident(&name) {
            simple_parser::ast::Mutability::Immutable
        } else {
            simple_parser::ast::Mutability::Mutable
        };
        let declaration = Node::Let(simple_parser::ast::LetStmt {
            span: assign.span,
            pattern: simple_parser::ast::Pattern::Identifier(name.clone()),
            ty: None,
            value: Some(assign.value.clone()),
            mutability,
            storage_class: Default::default(),
            is_ghost: false,
            is_suspend: false,
        });
        bound_names.insert(name);
        *item = declaration;
    }
}

fn collect_local_import_bindings(target: &ImportTarget, out: &mut HashSet<String>) {
    match target {
        ImportTarget::Single(name) => {
            out.insert(name.clone());
        }
        ImportTarget::Aliased { alias, .. } => {
            out.insert(alias.clone());
        }
        ImportTarget::Group(targets) => {
            for nested in targets {
                collect_local_import_bindings(nested, out);
            }
        }
        ImportTarget::Glob => {}
    }
}

struct StripContext<'a> {
    owner_name: &'a str,
    owner_marker_name: &'a str,
    statement_marker_name: &'a str,
}

fn push_stripped_own_node(
    items: &mut Vec<Node>,
    mut item: Node,
    ctx: &StripContext<'_>,
    next_global_already_tagged: &mut bool,
    next_statement_already_tagged: &mut bool,
) {
    tag_node_function_owners(&mut item, ctx.owner_name);
    match item {
        Node::Function(mut function) => {
            if function.name == "main" {
                function.name = flatten_owner_mangled_name(ctx.owner_name, "main");
            }
            items.push(Node::Function(function));
            *next_global_already_tagged = false;
            *next_statement_already_tagged = false;
        }
        declaration @ (Node::Let(_) | Node::Const(_) | Node::Static(_)) => {
            if !*next_global_already_tagged {
                let span = match &declaration {
                    Node::Let(stmt) => stmt.span,
                    Node::Const(stmt) => stmt.span,
                    Node::Static(stmt) => stmt.span,
                    _ => unreachable!(),
                };
                items.push(Node::Const(ConstStmt {
                    span,
                    name: ctx.owner_marker_name.to_string(),
                    ty: None,
                    value: Expr::Nil,
                    visibility: Visibility::Private,
                    attributes: vec![],
                }));
            }
            items.push(declaration);
            *next_global_already_tagged = false;
            *next_statement_already_tagged = false;
        }
        Node::ModDecl(mut mod_decl) => {
            if mod_decl.body.is_some()
                && !mod_decl
                    .attributes
                    .iter()
                    .any(|attribute| attribute.name.starts_with(FLATTEN_MODULE_OWNER_ATTR_PREFIX))
            {
                mod_decl.attributes.push(simple_parser::ast::Attribute {
                    span: mod_decl.span,
                    name: format!("{FLATTEN_MODULE_OWNER_ATTR_PREFIX}{}", ctx.owner_name),
                    value: None,
                    args: None,
                    named_args: None,
                });
            }
            items.push(Node::ModDecl(mod_decl));
            *next_global_already_tagged = false;
            *next_statement_already_tagged = false;
        }
        other => {
            if matches!(
                other,
                Node::UseStmt(_)
                    | Node::MultiUse(_)
                    | Node::CommonUseStmt(_)
                    | Node::ExportUseStmt(_)
                    | Node::StructuredExportStmt(_)
                    | Node::AutoImportStmt(_)
                    | Node::FriendDecl(_)
                    | Node::InternalExportDecl(_)
                    | Node::LayerDecl(_)
            ) {
                *next_global_already_tagged = false;
            } else {
                if is_flattened_owned_statement(&other) && !*next_statement_already_tagged {
                    let span = other.span().unwrap_or(simple_parser::token::Span::new(0, 0, 0, 0));
                    items.push(Node::Const(ConstStmt {
                        span,
                        name: ctx.statement_marker_name.to_string(),
                        ty: None,
                        value: Expr::Nil,
                        visibility: Visibility::Private,
                        attributes: vec![],
                    }));
                }
                items.push(other);
                *next_global_already_tagged = false;
            }
            *next_statement_already_tagged = false;
        }
    }
}

fn strip_flattened_import_nodes(module: Module, module_path: &Path) -> Module {
    let owner_path = normalize_path_key(module_path);
    let owner_name = owner_path.to_string_lossy();
    let owner_marker_name = format!("{FLATTEN_GLOBAL_OWNER_MARKER_PREFIX}{}", owner_name);
    let statement_marker_name = format!("{FLATTEN_STATEMENT_OWNER_MARKER_PREFIX}{}", owner_name);
    let ctx = StripContext {
        owner_name: &owner_name,
        owner_marker_name: &owner_marker_name,
        statement_marker_name: &statement_marker_name,
    };
    let mut items = Vec::with_capacity(module.items.len());
    let mut next_global_already_tagged = false;
    let mut next_statement_already_tagged = false;
    let bare_export_definers = package_bare_export_definers(module_path, &module.items);
    for mut item in module.items {
        tag_node_function_owners(&mut item, &owner_name);
        if let Node::Const(marker) = &item {
            if marker.name.starts_with(FLATTEN_GLOBAL_OWNER_MARKER_PREFIX) {
                next_global_already_tagged = true;
                items.push(item);
                continue;
            }
            if marker.name.starts_with(FLATTEN_STATEMENT_OWNER_MARKER_PREFIX) {
                next_statement_already_tagged = true;
                items.push(item);
                continue;
            }
            if marker.name.starts_with(FLATTEN_IMPORT_BINDING_MARKER_PREFIX)
                || marker.name.starts_with(FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX)
            {
                items.push(item);
                continue;
            }
        }

        match item {
            Node::UseStmt(use_stmt) => {
                if !defer_lazy_import(&use_stmt, module_path) {
                    append_flattened_import_binding_markers(&mut items, &use_stmt, module_path, &owner_name, false);
                }
                next_global_already_tagged = false;
                next_statement_already_tagged = false;
            }
            Node::ExportUseStmt(export_use) => {
                if !export_use.path.segments.is_empty() {
                    let reexport_as_use = UseStmt {
                        span: export_use.span,
                        path: export_use.path,
                        target: export_use.target,
                        is_type_only: false,
                        is_lazy: false,
                        attributes: export_use.attributes,
                    };
                    append_flattened_import_binding_markers(&mut items, &reexport_as_use, module_path, &owner_name, true);
                } else if let Some(definers) = &bare_export_definers {
                    append_package_bare_export_binding_markers(&mut items, &export_use, definers, &owner_name);
                }
                next_global_already_tagged = false;
                next_statement_already_tagged = false;
            }
            other => {
                push_stripped_own_node(
                    &mut items,
                    other,
                    &ctx,
                    &mut next_global_already_tagged,
                    &mut next_statement_already_tagged,
                );
            }
        }
    }
    Module {
        name: module.name,
        items,
    }
}

/// Executable top-level statements that read or write globals: the items the
/// interpreter's flattened global views treat as code of their owner.
fn is_flattened_owned_statement(node: &Node) -> bool {
    match node {
        Node::Expression(Expr::String(_)) => false,
        Node::Assignment(_)
        | Node::AopAdvice(_)
        | Node::If(_)
        | Node::For(_)
        | Node::While(_)
        | Node::Loop(_)
        | Node::Match(_)
        | Node::Context(_)
        | Node::With(_)
        | Node::Return(_)
        | Node::Expression(_) => true,
        _ => false,
    }
}

fn requested_import_names(target: &ImportTarget, out: &mut Vec<String>) {
    match target {
        ImportTarget::Glob => {}
        ImportTarget::Single(name) => out.push(name.clone()),
        ImportTarget::Aliased { name, .. } => out.push(name.clone()),
        ImportTarget::Group(targets) => {
            for nested in targets {
                requested_import_names(nested, out);
            }
        }
    }
}

fn should_flatten_transitively(target: &ImportTarget) -> bool {
    matches!(target, ImportTarget::Group(_) | ImportTarget::Glob)
}

fn source_snippet_for_span(source: &str, span: simple_parser::token::Span) -> Option<&str> {
    source.get(span.start..span.end)
}

fn should_flatten_nested_import(use_stmt: &UseStmt, source: &str) -> bool {
    if !should_flatten_transitively(&use_stmt.target) {
        return false;
    }

    match &use_stmt.target {
        ImportTarget::Group(_) => true,
        ImportTarget::Glob => {
            source_snippet_for_span(source, use_stmt.span).is_some_and(|snippet| snippet.contains('*'))
        }
        ImportTarget::Single(_) | ImportTarget::Aliased { .. } => false,
    }
}

thread_local! {
    static FLATTEN_PACKAGE_SYMBOL_IMPORTS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// While alive, an unbraced symbol import into a package aggregator
/// (`use pkg.sym` where `pkg` resolves to `__init__.spl`) is flattened exactly
/// like `use pkg.{sym}`. Entered only by the JIT lane, which links nothing it
/// did not flatten; interpreter lanes resolve `sym` lazily through the module
/// exports cache and keep doing so. Thread-local, restored on drop.
pub struct FlattenPackageSymbolImportsScope {
    previous: bool,
}

impl FlattenPackageSymbolImportsScope {
    pub fn enter() -> Self {
        let previous = FLATTEN_PACKAGE_SYMBOL_IMPORTS.with(|flag| flag.replace(true));
        Self { previous }
    }
}

impl Drop for FlattenPackageSymbolImportsScope {
    fn drop(&mut self) {
        let previous = self.previous;
        FLATTEN_PACKAGE_SYMBOL_IMPORTS.with(|flag| flag.set(previous));
    }
}

/// The one flatten decision for every import form (`use`, `pub use`/`export
/// use`, `common use`, comma multi-use). `pub use a.b.f` used to skip the
/// module-file arm, so a function reachable only through such a re-export never
/// reached the JIT unit (caret: `smux_runtime_binding_bind_v3`, "unresolved
/// external symbol ... cross-module Simple function").
fn should_flatten_import(use_stmt: &UseStmt, source: &str, resolved: &Path, base: &Path) -> bool {
    should_flatten_nested_import(use_stmt, source)
        || single_import_targets_module_file(&use_stmt.target, resolved)
        || single_import_targets_package_symbol(use_stmt, resolved, base)
}

/// Under [`FlattenPackageSymbolImportsScope`] only: `use pkg.sym` where `pkg`
/// is a package `__init__.spl` and `sym` is a SYMBOL of it (not a submodule
/// file) flattens the package exactly like `use pkg.{sym}` — `Group` imports
/// already take that path, including the requested-name sibling filter.
/// A whole-package `use pkg` (`sym` names the package itself) stays lazy.
fn single_import_targets_package_symbol(use_stmt: &UseStmt, resolved: &Path, base: &Path) -> bool {
    matches!(use_stmt.target, ImportTarget::Single(_) | ImportTarget::Aliased { .. })
        && FLATTEN_PACKAGE_SYMBOL_IMPORTS.with(|flag| flag.get())
        && resolved.file_name().is_some_and(|name| name == "__init__.spl")
        && resolve_use_to_path_and_kind(use_stmt, base).is_some_and(|(_, target_is_symbol)| target_is_symbol)
}

/// True when a `Single`/`Aliased` import resolves to a standalone module file,
/// either by naming the file or one of its symbols. Package aggregators stay
/// lazy because their requested symbol may belong to a sibling provider.
///
/// `should_flatten_nested_import` only flattens `Group`/`Glob` forms, so a
/// whole-module `use a.b.c` brings the module's *type* into scope (via the
/// exports cache) but never compiles its `impl` method bodies into the codegen
/// unit — imported class methods then fail to link (undefined `Type_dot_m`) and
/// degrade to the interpreter. When the import targets a module file directly,
/// flattening that one file's definitions is the same operation `Group`/`Glob`
/// already perform, just keyed on the resolved path instead of the syntax.
fn single_import_targets_module_file(target: &ImportTarget, resolved: &Path) -> bool {
    matches!(target, ImportTarget::Single(_) | ImportTarget::Aliased { .. })
        && resolved.file_name().is_none_or(|name| name != "__init__.spl")
}

fn is_simple_ident_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_'
}

fn contains_requested_ident(text: &str, requested_names: &[String]) -> bool {
    let mut token_start: Option<usize> = None;
    for (idx, ch) in text.char_indices() {
        if is_simple_ident_char(ch) {
            if token_start.is_none() {
                token_start = Some(idx);
            }
        } else if let Some(start) = token_start.take() {
            let ident = &text[start..idx];
            if requested_names.iter().any(|req| req == ident) {
                return true;
            }
        }
    }
    if let Some(start) = token_start {
        let ident = &text[start..];
        if requested_names.iter().any(|req| req == ident) {
            return true;
        }
    }
    false
}

fn strip_comment_outside_quotes<'a>(line: &'a str, in_docstring: &mut bool) -> &'a str {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;

    while i < bytes.len() {
        if *in_docstring {
            if i + 2 < bytes.len() && &bytes[i..i + 3] == b"\"\"\"" {
                *in_docstring = false;
                i += 3;
            } else {
                i += 1;
            }
            continue;
        }
        if escaped {
            escaped = false;
            i += 1;
            continue;
        }
        if in_single {
            if bytes[i] == b'\\' {
                escaped = true;
            } else if bytes[i] == b'\'' {
                in_single = false;
            }
            i += 1;
            continue;
        }
        if in_double {
            if bytes[i] == b'\\' {
                escaped = true;
            } else if bytes[i] == b'"' {
                in_double = false;
            }
            i += 1;
            continue;
        }
        if i + 2 < bytes.len() && &bytes[i..i + 3] == b"\"\"\"" {
            *in_docstring = true;
            i += 3;
            continue;
        }
        match bytes[i] {
            b'\'' => in_single = true,
            b'"' => in_double = true,
            b'#' => return &line[..i],
            _ => {}
        }
        i += 1;
    }
    line
}

fn next_word(s: &str) -> Option<(&str, &str)> {
    let s = s.trim_start();
    if s.is_empty() {
        return None;
    }
    let first = s.chars().next()?;
    if !(first.is_ascii_alphabetic() || first == '_') {
        return None;
    }
    let end = s
        .char_indices()
        .find(|&(_, ch)| !is_simple_ident_char(ch))
        .map(|(idx, _)| idx)
        .unwrap_or(s.len());
    Some((&s[..end], &s[end..]))
}

fn skip_balanced_parens(s: &str) -> &str {
    let trimmed = s.trim_start();
    let Some(mut rest) = trimmed.strip_prefix('(') else {
        return s;
    };
    let mut depth = 1usize;
    for (idx, ch) in rest.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    rest = &rest[idx + 1..];
                    return rest;
                }
            }
            _ => {}
        }
    }
    ""
}

fn update_reexport_state(segment: &str, brace_depth: &mut i32, requested_names: &[String]) -> (bool, bool) {
    if segment.contains('*') {
        return (true, false);
    }
    if contains_requested_ident(segment, requested_names) {
        return (true, false);
    }
    for ch in segment.chars() {
        match ch {
            '{' => *brace_depth += 1,
            '}' => *brace_depth -= 1,
            _ => {}
        }
    }
    let trimmed = segment.trim_end();
    let continues = *brace_depth > 0 || trimmed.ends_with(',') || trimmed.ends_with('\\');
    (false, continues)
}

/// Fast conservative pre-filter for package sibling discovery: matches top-level
/// definitions and `export`/`pub use` re-exports while ignoring comments,
/// docstrings, indented members/locals, and plain `use`/`import` statements.
pub(crate) fn source_might_define_requested_symbol(source: &str, requested_names: &[String]) -> bool {
    if requested_names.is_empty() {
        return true;
    }

    let stripped: std::borrow::Cow<'_, str> = if source.contains("@when") {
        match crate::pipeline::cfg_strip::strip_os_when_blocks(
            source,
            &crate::pipeline::cfg_strip::cfg_target(),
        ) {
            Ok(filtered) => std::borrow::Cow::Owned(filtered),
            Err(_) => std::borrow::Cow::Borrowed(source),
        }
    } else {
        std::borrow::Cow::Borrowed(source)
    };

    let mut in_docstring = false;
    let mut in_reexport = false;
    let mut reexport_brace_depth = 0i32;

    for raw_line in stripped.lines() {
        let was_in_docstring = in_docstring;
        let code = strip_comment_outside_quotes(raw_line, &mut in_docstring);
        if was_in_docstring {
            continue;
        }
        let trimmed = code.trim();
        if trimmed.is_empty() {
            continue;
        }

        if in_reexport {
            let (matched, continues) =
                update_reexport_state(trimmed, &mut reexport_brace_depth, requested_names);
            if matched {
                return true;
            }
            in_reexport = continues;
            if !in_reexport {
                reexport_brace_depth = 0;
            }
            continue;
        }

        // Only column-0 items can define or re-export module-level symbols;
        // indented lines are class/struct fields, methods, or function locals.
        if raw_line.starts_with([' ', '\t']) {
            continue;
        }

        let mut rest = trimmed;
        let mut saw_pub = false;
        let mut saw_export = false;
        while let Some((word, after)) = next_word(rest) {
            match word {
                "pub" => {
                    saw_pub = true;
                    rest = skip_balanced_parens(after);
                }
                "priv" | "internal" | "static" | "async" | "extern" | "unsafe" | "mut" => {
                    rest = after;
                }
                "export" => {
                    saw_export = true;
                    rest = after;
                    break;
                }
                _ => break,
            }
        }

        if saw_export {
            let next = next_word(rest).map(|(w, _)| w);
            let is_decl = matches!(
                next,
                Some(
                    "fn" | "me"
                        | "type"
                        | "alias"
                        | "class"
                        | "struct"
                        | "enum"
                        | "trait"
                        | "bitfield"
                        | "actor"
                        | "unit"
                        | "macro"
                        | "mixin"
                        | "let"
                        | "val"
                        | "var"
                        | "const"
                )
            );
            if !is_decl {
                let reexport_rest = if next == Some("use") {
                    next_word(rest).map(|(_, a)| a).unwrap_or(rest)
                } else {
                    rest
                };
                reexport_brace_depth = 0;
                let (matched, continues) =
                    update_reexport_state(reexport_rest, &mut reexport_brace_depth, requested_names);
                if matched {
                    return true;
                }
                in_reexport = continues;
                continue;
            }
            // `export fn foo` / `export struct Foo` falls through to declaration check.
            while let Some((word, after)) = next_word(rest) {
                if matches!(word, "static" | "async" | "extern" | "unsafe" | "mut") {
                    rest = after;
                } else {
                    break;
                }
            }
        }

        let Some((kw, after_kw)) = next_word(rest) else {
            continue;
        };
        if saw_pub && kw == "use" {
            reexport_brace_depth = 0;
            let (matched, continues) =
                update_reexport_state(after_kw, &mut reexport_brace_depth, requested_names);
            if matched {
                return true;
            }
            in_reexport = continues;
            continue;
        }
        match kw {
            "fn" | "me" | "type" | "alias" | "class" | "struct" | "enum" | "trait" | "bitfield"
            | "actor" | "unit" | "macro" | "mixin" => {
                if let Some((decl_name, _)) = next_word(after_kw) {
                    if requested_names.iter().any(|req| req == decl_name) {
                        return true;
                    }
                }
            }
            "let" | "val" | "var" | "const" => {
                let lhs = after_kw.split(['=', ':']).next().unwrap_or(after_kw).trim_start();
                if lhs.starts_with('(') {
                    if contains_requested_ident(lhs, requested_names) {
                        return true;
                    }
                } else if let Some((decl_name, _)) = next_word(lhs) {
                    if requested_names.iter().any(|req| req == decl_name) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }

    false
}

fn file_might_define_requested_symbol(path: &Path, requested_names: &[String]) -> bool {
    if requested_names.is_empty() {
        return true;
    }

    let Ok(source) = peek_module_source_text(path) else {
        return false;
    };

    source_might_define_requested_symbol(&source, requested_names)
}

fn load_matching_package_siblings(
    package_init_path: &Path,
    use_stmt: &UseStmt,
    visited: &mut HashSet<PathBuf>,
    importing_capabilities: Option<&[Capability]>,
    target_arch: simple_common::target::TargetArch,
) -> Result<Vec<Node>, CompileError> {
    let Some(package_dir) = package_init_path.parent() else {
        return Ok(Vec::new());
    };

    let mut requested_names = Vec::new();
    requested_import_names(&use_stmt.target, &mut requested_names);

    let mut sibling_files: Vec<PathBuf> = match fs::read_dir(package_dir) {
        Ok(entries) => entries
            .filter_map(|entry| entry.ok().map(|e| e.path()))
            .filter(|path| {
                path.extension().is_some_and(|ext| ext == "spl")
                    && path
                        .file_name()
                        .is_some_and(|name| name != "__init__.spl" && name != "mod_stub.spl")
                    && p_is_file(&path)
                    && file_might_define_requested_symbol(path, &requested_names)
            })
            .collect(),
        Err(_) => return Ok(Vec::new()),
    };

    sibling_files.sort();

    let mut collected = Vec::new();
    for sibling_path in sibling_files {
        let imported =
            load_module_with_imports_internal_opt(&sibling_path, visited, importing_capabilities, true, target_arch, true)?;
        // These items are already stripped and owner-tagged under `sibling_path`
        // (strip_self=true), avoiding re-walking already-flattened child items.
        collected.extend(imported.items);
    }

    Ok(collected)
}

/// Parser warning budget for one file execution, including recursive imports.
struct ParserWarningRun {
    entry: PathBuf,
    package: Option<PathBuf>,
    packages: HashMap<PathBuf, Option<PathBuf>>,
    reported: HashSet<PathBuf>,
    printed: usize,
    hidden: usize,
}

fn parser_package(path: &Path) -> Option<PathBuf> {
    path.parent()?.ancestors().find(|dir| dir.join("simple.sdn").is_file()).map(Path::to_path_buf)
}

thread_local! {
    static PARSER_WARNING_RUN: RefCell<Option<ParserWarningRun>> = const { RefCell::new(None) };
}

/// Keeps nested runner calls scoped and prints one overflow summary when the run ends.
pub struct ParserWarningScope {
    previous: Option<ParserWarningRun>,
    active: bool,
}

pub fn begin_parser_warning_scope(entry: &Path) -> ParserWarningScope {
    let entry = normalize_path_key(entry);
    PARSER_WARNING_RUN.with(|current| {
        let mut current = current.borrow_mut();
        if current.as_ref().is_some_and(|run| run.entry == entry) {
            return ParserWarningScope { previous: None, active: false };
        }
        let previous = current.replace(ParserWarningRun {
            package: parser_package(&entry),
            entry,
            packages: HashMap::new(),
            reported: HashSet::new(),
            printed: 0,
            hidden: 0,
        });
        ParserWarningScope { previous, active: true }
    })
}

impl Drop for ParserWarningScope {
    fn drop(&mut self) {
        if self.active {
            let finished = PARSER_WARNING_RUN.with(|current| current.replace(self.previous.take()));
            if let Some(run) = finished.filter(|run| run.hidden > 0) {
                eprintln!("warning: {} more parser warnings", run.hidden);
            }
        }
    }
}

/// Display parser error hints (warnings, etc.) to stderr
fn display_parser_hints(parser: &Parser, source: &str, path: &Path) {
    let hints = parser.error_hints();
    if hints.is_empty() {
        return;
    }

    // Check if non-fatal parser hints should be suppressed. Bootstrap native
    // rebuilds parse hundreds of modules under the interpreter; formatting
    // every warning dominates the run and hides the first real failure.
    let suppress_non_errors =
        std::env::var("SIMPLE_ALLOW_DEPRECATED").is_ok() || std::env::var("SIMPLE_NO_DEPRECATED_WARNINGS").is_ok();

    let include_warnings = !suppress_non_errors && PARSER_WARNING_RUN.with(|current| {
        let mut current = current.borrow_mut();
        let Some(run) = current.as_mut() else { return true };
        let dir = path.parent().unwrap_or(path);
        let owner = run.packages.entry(dir.to_path_buf()).or_insert_with(|| parser_package(path));
        *owner == run.package && run.reported.insert(path.to_path_buf())
    });

    // Index the source lines ONCE. `source.lines().nth(n)` re-walks the file
    // from byte 0 for every hint, making the printer O(hints x file lines).
    let source_lines: Vec<&str> = source.lines().collect();

    // Display hints to stderr
    for hint in hints {
        if suppress_non_errors && !matches!(hint.level, ErrorHintLevel::Error) {
            continue;
        }

        if matches!(hint.level, ErrorHintLevel::Warning) {
            if !include_warnings || PARSER_WARNING_RUN.with(|current| {
                let mut current = current.borrow_mut();
                let Some(run) = current.as_mut() else { return false };
                if run.printed < 20 {
                    run.printed += 1;
                    false
                } else {
                    run.hidden += 1;
                    true
                }
            }) {
                continue;
            }
        }

        let level_str = match hint.level {
            ErrorHintLevel::Error => "\x1b[31merror\x1b[0m",     // red
            ErrorHintLevel::Warning => "\x1b[33mwarning\x1b[0m", // yellow
            ErrorHintLevel::Info => "\x1b[36minfo\x1b[0m",       // cyan
            ErrorHintLevel::Hint => "\x1b[32mhint\x1b[0m",       // green
        };

        eprintln!("{}: {}", level_str, hint.message);
        eprintln!("  --> {}:{}:{}", crate::display_path::display_path(path), hint.span.line, hint.span.column);

        // Show source line with caret
        if let Some(line) = hint.span.line.checked_sub(1).and_then(|i| source_lines.get(i)) {
            eprintln!("   |");
            eprintln!("{:3} | {}", hint.span.line, line);
            eprintln!("   | {}^", " ".repeat(hint.span.column - 1));
        }

        if let Some(ref suggestion) = hint.suggestion {
            eprintln!("\n{}", suggestion);
        }

        if let Some(ref help) = hint.help {
            eprintln!("\n{}", help);
        }

        eprintln!(); // blank line between hints
    }
}

/// Application type for startup optimization (#1979)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum StartupAppType {
    /// Command-line tool (minimal resources)
    #[default]
    Cli,
    /// Terminal UI application (terminal mode, buffers)
    Tui,
    /// Graphical application (window, GPU context)
    Gui,
    /// Background service/daemon (IPC, signal handlers)
    Service,
    /// Interactive REPL (history, line editor)
    Repl,
}

impl StartupAppType {
    /// Parse from string
    #[allow(clippy::should_implement_trait)] // reason: standard trait signature does not match this fallible or extended variant
    pub fn from_str(s: &str) -> Option<Self> {
        match s.to_lowercase().as_str() {
            "cli" => Some(Self::Cli),
            "tui" => Some(Self::Tui),
            "gui" => Some(Self::Gui),
            "service" => Some(Self::Service),
            "repl" => Some(Self::Repl),
            _ => None,
        }
    }

    /// Convert to u8 for SMF header
    pub fn to_smf_byte(self) -> u8 {
        match self {
            Self::Cli => 0,
            Self::Tui => 1,
            Self::Gui => 2,
            Self::Service => 3,
            Self::Repl => 4,
        }
    }
}

/// Window hints for GUI applications (#1986)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StartupWindowHints {
    pub width: u16,
    pub height: u16,
    pub title: String,
}

impl Default for StartupWindowHints {
    fn default() -> Self {
        Self {
            width: 1280,
            height: 720,
            title: "Simple Application".to_string(),
        }
    }
}

/// Startup configuration extracted from module decorators (#1979, #1986)
#[derive(Debug, Clone, Default)]
pub struct StartupConfig {
    /// Application type from @app_type decorator
    pub app_type: StartupAppType,
    /// Window hints from @window_hints decorator
    pub window_hints: StartupWindowHints,
    /// Whether @app_type was explicitly set
    pub has_app_type: bool,
    /// Whether @window_hints was explicitly set
    pub has_window_hints: bool,
}

/// Extract startup configuration from a module's main function decorators.
///
/// Looks for:
/// - `@app_type("gui")` - application type
/// - `@window_hints(width=1920, height=1080, title="My App")` - window configuration
///
/// Returns None if no main function found.
pub fn extract_startup_config(module: &Module) -> Option<StartupConfig> {
    // Find the main function
    for item in &module.items {
        if let Node::Function(func) = item {
            if func.name == "main" {
                return Some(extract_startup_config_from_decorators(&func.decorators));
            }
        }
    }
    None
}

/// Protect `?` characters inside string literals from being altered by
/// `strip_optionals`.  Replaces them with a sentinel that is restored later.
pub(crate) fn protect_question_marks_in_strings(s: &str) -> String {
    let bytes = s.as_bytes();
    let len = bytes.len();
    let mut out = Vec::with_capacity(len + 512);
    let mut i = 0;
    const SENTINEL: &[u8] = b"\x00QMARK\x00";

    while i < len {
        // Line comment — pass through unchanged
        if bytes[i] == b'#' {
            while i < len && bytes[i] != b'\n' {
                out.push(bytes[i]);
                i += 1;
            }
            continue;
        }

        // Triple-quoted string """..."""
        if i + 2 < len && bytes[i] == b'"' && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
            out.push(b'"');
            out.push(b'"');
            out.push(b'"');
            i += 3;
            while i < len {
                if i + 2 < len && bytes[i] == b'"' && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
                    out.push(b'"');
                    out.push(b'"');
                    out.push(b'"');
                    i += 3;
                    break;
                }
                if bytes[i] == b'\\' && i + 1 < len {
                    out.push(bytes[i]);
                    out.push(bytes[i + 1]);
                    i += 2;
                    continue;
                }
                if bytes[i] == b'?' {
                    out.extend_from_slice(SENTINEL);
                } else {
                    out.push(bytes[i]);
                }
                i += 1;
            }
            continue;
        }

        // Double-quoted string "..."
        if bytes[i] == b'"' {
            out.push(b'"');
            i += 1;
            while i < len && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < len {
                    out.push(bytes[i]);
                    out.push(bytes[i + 1]);
                    i += 2;
                    continue;
                }
                if bytes[i] == b'?' {
                    out.extend_from_slice(SENTINEL);
                } else {
                    out.push(bytes[i]);
                }
                i += 1;
            }
            if i < len {
                out.push(b'"');
                i += 1;
            }
            continue;
        }

        out.push(bytes[i]);
        i += 1;
    }

    String::from_utf8(out).unwrap_or_else(|_| s.to_string())
}

/// Bootstrap-only: strip optional type suffix (`?`) and convert `.?` existence
/// checks, while preserving `??` (null coalescing) and `?.` (optional chaining).
fn strip_optionals(mut s: String) -> String {
    // Step 0: Protect `?` inside string literals
    s = protect_question_marks_in_strings(&s);

    // Step 1: Protect `??` and `?.` operators by replacing with placeholders
    s = s.replace("??", "\x00NULLCOAL\x00");
    s = s.replace("?.", "\x00OPTCHAIN\x00");

    // Step 2: Convert `.?` existence checks to `!= nil`
    s = s.replace(".?:", " != nil:");
    s = s.replace(".? ", " != nil ");
    s = s.replace(".?\n", " != nil\n");
    s = s.replace(".?\r\n", " != nil\r\n");
    s = s.replace(".?)", " != nil)");
    s = s.replace(".?,", " != nil,");

    // Step 3: Strip remaining `?` (type suffixes like `Type?`)
    for pat in ["? ", "?\n", "?\r\n", "?\t", "?,", "?)", "?]", "?>", "?:", "?=", "?;"] {
        while s.contains(pat) {
            s = s.replace(pat, &pat[1..]); // drop leading '?'
        }
    }
    // Trailing ? at EOF
    if s.ends_with('?') {
        s.pop();
    }

    // Step 4: Restore `??` and `?.` operators
    s = s.replace("\x00NULLCOAL\x00", "??");
    s = s.replace("\x00OPTCHAIN\x00", "?.");

    // Step 5: Restore `?` inside string literals
    s = s.replace("\x00QMARK\x00", "?");
    s
}

/// Extract startup configuration from a list of decorators.
fn extract_startup_config_from_decorators(decorators: &[simple_parser::ast::Decorator]) -> StartupConfig {
    let mut config = StartupConfig::default();

    for decorator in decorators {
        // Check decorator name - can be Identifier or Call
        let (name, args) = match &decorator.name {
            Expr::Identifier(name) => (name.as_str(), decorator.args.as_ref()),
            Expr::Call { callee, args } => {
                // @app_type("gui") is parsed as Call { callee: Identifier("app_type"), args: [...] }
                if let Expr::Identifier(name) = callee.as_ref() {
                    (name.as_str(), Some(args))
                } else {
                    continue;
                }
            }
            _ => continue,
        };

        match name {
            "app_type" => {
                // @app_type("gui") - first positional argument is the type
                if let Some(args) = args {
                    if let Some(first_arg) = args.first() {
                        if let Some(type_str) = extract_string_from_arg(first_arg) {
                            if let Some(app_type) = StartupAppType::from_str(&type_str) {
                                config.app_type = app_type;
                                config.has_app_type = true;
                            }
                        }
                    }
                }
            }
            "window_hints" => {
                // @window_hints(width=1920, height=1080, title="My App")
                if let Some(args) = args {
                    for arg in args {
                        // Argument is a struct with name: Option<String> and value: Expr
                        if let Some(arg_name) = &arg.name {
                            match arg_name.as_str() {
                                "width" => {
                                    if let Some(w) = extract_integer_from_expr(&arg.value) {
                                        config.window_hints.width = w as u16;
                                        config.has_window_hints = true;
                                    }
                                }
                                "height" => {
                                    if let Some(h) = extract_integer_from_expr(&arg.value) {
                                        config.window_hints.height = h as u16;
                                        config.has_window_hints = true;
                                    }
                                }
                                "title" => {
                                    if let Some(t) = extract_string_from_expr(&arg.value) {
                                        config.window_hints.title = t;
                                        config.has_window_hints = true;
                                    }
                                }
                                _ => {}
                            }
                        }
                        // Ignore positional args for window_hints
                    }
                }
            }
            _ => {}
        }
    }

    config
}

/// Extract string value from an argument
fn extract_string_from_arg(arg: &Argument) -> Option<String> {
    extract_string_from_expr(&arg.value)
}

/// Extract string value from an expression
fn extract_string_from_expr(expr: &Expr) -> Option<String> {
    match expr {
        Expr::String(s) => Some(s.clone()),
        Expr::TypedString(s, _) => Some(s.clone()),
        // Handle FString (interpolated strings) - extract if it's just a literal
        Expr::FString { parts, .. } => {
            if parts.len() == 1 {
                if let simple_parser::ast::FStringPart::Literal(s) = &parts[0] {
                    return Some(s.clone());
                }
            }
            None
        }
        _ => None,
    }
}

/// Extract integer value from an expression
fn extract_integer_from_expr(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Integer(n) => Some(*n),
        Expr::TypedInteger(n, _) => Some(*n),
        _ => None,
    }
}

/// Extract capabilities from a module's `requires [...]` statement.
/// Returns None if no requires statement found (unrestricted module).
pub fn extract_module_capabilities(module: &Module) -> Option<Vec<Capability>> {
    for item in &module.items {
        if let Node::RequiresCapabilities(stmt) = item {
            return Some(stmt.capabilities.clone());
        }
    }
    None
}

/// Extract function effects from a module.
/// Returns a list of (function_name, effects) pairs.
pub fn extract_function_effects(module: &Module) -> Vec<(String, Vec<Effect>)> {
    let mut results = Vec::new();
    for item in &module.items {
        if let Node::Function(func) = item {
            if !func.effects.is_empty() {
                results.push((func.name.clone(), func.effects.clone()));
            }
        }
    }
    results
}

/// Check if a function's effects are compatible with a module's capabilities.
/// Returns an error message if incompatible, None if compatible.
pub fn check_import_compatibility(
    func_name: &str,
    func_effects: &[Effect],
    importing_capabilities: &[Capability],
) -> Option<String> {
    // If importing module is unrestricted, all imports are allowed
    if importing_capabilities.is_empty() {
        return None;
    }

    for effect in func_effects {
        let required_cap = match effect {
            Effect::Pure => Some(Capability::Pure),
            Effect::Io => Some(Capability::Io),
            Effect::Net => Some(Capability::Net),
            Effect::Fs => Some(Capability::Fs),
            Effect::Unsafe => Some(Capability::Unsafe),
            Effect::Async => None,       // Async is always allowed
            Effect::Verify => None,      // Verification mode marker, no capability
            Effect::Trusted => None,     // Trusted boundary marker, no capability
            Effect::Ghost => None,       // Ghost is compile-time only, no capability
            Effect::AutoLean(_) => None, // AutoLean is compile-time only, no capability
        };

        if let Some(cap) = required_cap {
            if !importing_capabilities.contains(&cap) {
                return Some(format!(
                    "cannot import function '{}' with @{} effect into module with capabilities [{}]",
                    func_name,
                    effect.decorator_name(),
                    importing_capabilities
                        .iter()
                        .map(|c| c.name())
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
        }
    }

    None
}

/// Naive resolver for `use foo` when running single-file programs from the CLI.
///
/// Recursively loads sibling modules and flattens their items into the root module.
/// Fail a module that assigns a captured enclosing local from a nested fn or
/// lambda (see `simple_parser::capture_write_check`). The message is shared
/// verbatim with the pure-Simple twin in
/// `src/compiler/10.frontend/core/interpreter/resolve.spl`.
pub fn reject_captured_local_writes(module: &Module, path: &Path) -> Result<(), CompileError> {
    simple_parser::nil_outside_unsafe::report_nil_outside_unsafe(path, None);
    // W-CAPTURE-MUTATION (staged warning): a receiver-mutating call on a
    // captured local is dropped with the by-value snapshot.
    // W-MUT-PARAM-REPLACE: the self-hosted compiler loses `r = v` on a `mut` parameter of some types.
    for line in simple_parser::capture_write_check::warnings(module) {
        eprintln!("{}: {line}", crate::display_path::display_path(path));
    }
    match simple_parser::capture_write_check::find_captured_local_writes(module).into_iter().next() {
        Some(write) => Err(CompileError::semantic(
            write.located_message(&crate::display_path::display_path(path).to_string()),
        )),
        None => Ok(()),
    }
}

pub fn load_module_with_imports(path: &Path, visited: &mut HashSet<PathBuf>) -> Result<Module, CompileError> {
    load_module_with_imports_for_target(path, visited, simple_common::target::TargetArch::host())
}

thread_local! {
    /// Set while the interpreter lane, or the JIT lane's first attempt,
    /// flattens its entry closure. Compile and native lanes need the whole
    /// closure up front, so they keep loading `use lazy` imports eagerly.
    static DEFER_LAZY_IMPORTS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// JIT lane: defer only a `use lazy` its importer never names; a named one
    /// is loaded in place, exactly as the eager load does.
    static DEFER_ONLY_UNNAMED_LAZY_IMPORTS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// JIT lane: the names bound by every `use lazy` the current deferring
    /// load left unloaded (aliases and their source names), from the entry
    /// and from nested modules (a nested module's bare `UseStmt` does not
    /// survive flattening, so the JIT lane can only see it here). A glob adds
    /// none; the JIT lane never defers one.
    static DEFERRED_LAZY_NAMES: RefCell<HashSet<String>> = RefCell::new(HashSet::new());
    /// JIT lane: every `use lazy` the current deferring load left unloaded,
    /// with its key and importer's directory. On demand, the part of their
    /// trees the closure lacks is scanned for its top-level names and for items
    /// with an effect no name shows ([`DeferredLazyLoad::deferred_names`]).
    static DEFERRED_LAZY_TARGETS: RefCell<Vec<DeferredLazyEntry>> = const { RefCell::new(Vec::new()) };
    /// JIT lane: deferred `use lazy` imports that must be loaded eagerly
    /// during [`load_module_with_imports_reloading_lazy`] (#916).
    static DEFERRED_FORCE_EAGER: RefCell<HashSet<DeferredLazyKey>> = RefCell::new(HashSet::new());
    /// JIT lane: modules the current deferring load parsed.
    static DEFERRED_PASS_PARSES: RefCell<HashSet<PathBuf>> = RefCell::new(HashSet::new());
    /// Set during `load_module_with_imports_reusing_parses`: these modules
    /// take their already-printed parse from the cross-lane cache.
    static REUSE_DEFERRED_PASS_PARSES: RefCell<HashSet<PathBuf>> = RefCell::new(HashSet::new());
}

/// Identifies a specific `use lazy` statement in a specific importer file so
/// selective reload (#916) can promote only the imports that need loading.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DeferredLazyKey {
    importer: PathBuf,
    span_start: usize,
    span_end: usize,
    path_segments: Vec<String>,
    target_key: String,
}

#[derive(Clone)]
struct DeferredLazyEntry {
    key: DeferredLazyKey,
    use_stmt: UseStmt,
    dir: PathBuf,
    binding_names: Vec<String>,
}

fn format_import_target_key(target: &ImportTarget) -> String {
    match target {
        ImportTarget::Glob => "*".to_string(),
        ImportTarget::Single(name) => format!("S({name})"),
        ImportTarget::Aliased { name, alias } => format!("A({name}->{alias})"),
        ImportTarget::Group(items) => {
            let inner: Vec<String> = items.iter().map(format_import_target_key).collect();
            format!("G({})", inner.join(","))
        }
    }
}

fn deferred_lazy_key(importer: &Path, use_stmt: &UseStmt) -> DeferredLazyKey {
    DeferredLazyKey {
        importer: importer.to_path_buf(),
        span_start: use_stmt.span.start,
        span_end: use_stmt.span.end,
        path_segments: use_stmt.path.segments.clone(),
        target_key: format_import_target_key(&use_stmt.target),
    }
}

fn defer_lazy_import(use_stmt: &UseStmt, importer: &Path) -> bool {
    use_stmt.is_lazy
        && DEFER_LAZY_IMPORTS.with(std::cell::Cell::get)
        && !(DEFER_ONLY_UNNAMED_LAZY_IMPORTS.with(std::cell::Cell::get)
            && (DEFERRED_FORCE_EAGER.with(|set| !set.borrow().is_empty() && set.borrow().contains(&deferred_lazy_key(importer, use_stmt)))
                || importer_names_lazy_binding(use_stmt, importer)))
}

/// Does the importer's own text name a name this `use lazy` brings in (an
/// alias or its source name), outside its `use` lines? Errs toward yes: a
/// glob, an unreadable file, and a comment, string or continuation line
/// mentioning the name all count.
fn importer_names_lazy_binding(use_stmt: &UseStmt, importer: &Path) -> bool {
    let Ok(source) = read_module_source_text_cached(importer) else {
        return true;
    };
    let Some(names) = lazy_binding_names(use_stmt) else {
        return true;
    };
    let is_ident = |c: char| c.is_alphanumeric() || c == '_';
    source
        .lines()
        .filter(|line| {
            let line = line.trim_start();
            !(line.starts_with("use ") || line.starts_with("export use "))
        })
        .any(|line| {
            line.split(|c: char| !is_ident(c))
                .any(|word| names.contains(&word))
        })
}

/// The names a `use` makes reachable in a flattened closure: each group item,
/// its alias AND its source name (flattening exposes the source name too),
/// plus the module's namespace name; or the single item and its alias.
/// `None` for a glob, whose names are unknown until its target is parsed.
fn lazy_binding_names(use_stmt: &UseStmt) -> Option<Vec<&str>> {
    let mut names: Vec<&str> = Vec::new();
    match &use_stmt.target {
        ImportTarget::Glob => return None,
        ImportTarget::Single(name) => names.push(name),
        ImportTarget::Aliased { name, alias } => names.extend([name.as_str(), alias.as_str()]),
        ImportTarget::Group(items) => {
            for item in items {
                match item {
                    ImportTarget::Single(name) => names.push(name),
                    ImportTarget::Aliased { name, alias } => names.extend([name.as_str(), alias.as_str()]),
                    ImportTarget::Glob | ImportTarget::Group(_) => return None,
                }
            }
            names.extend(use_stmt.path.segments.last().map(String::as_str));
        }
    }
    Some(names)
}

/// `SIMPLE_LAZY_SCAN`, read once: `full` (the default) scans the deferred
/// trees ([`scan_deferred_lazy_trees`]); `fast` skips that scan and guards
/// only the binding names, as #13923 did, giving up every guarantee the scan
/// gives. Any other value warns once and means `full`.
fn lazy_scan_full() -> bool {
    static FULL: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FULL.get_or_init(|| match std::env::var("SIMPLE_LAZY_SCAN").ok().as_deref() {
        None | Some("full") => true,
        Some("fast") => false,
        Some(other) => {
            eprintln!("warning: SIMPLE_LAZY_SCAN={other:?} is not `full` or `fast`; using `full`");
            true
        }
    })
}

/// Why a deferred `use lazy` tree must be loaded after all: `(file, at)`
/// pairs, `file` a display path and `at` its `file:line` (or an import).
pub type LazyEagerCauses = Vec<(String, String)>;

#[derive(Clone, Default)]
struct ScanDeps {
    dirs: HashMap<PathBuf, bool>,
    used_cwd: bool,
}

thread_local! {
    static SCAN_DEP_STACK: RefCell<Vec<ScanDeps>> = const { RefCell::new(Vec::new()) };
    static BATCH_FLUSH_ACTIVE: Cell<bool> = const { Cell::new(false) };
}

struct ScanDepScope {
    taken: bool,
}

impl ScanDepScope {
    fn enter() -> Self {
        crate::fs_probe::push_probe_parent_scope();
        SCAN_DEP_STACK.with(|stack| stack.borrow_mut().push(ScanDeps::default()));
        Self { taken: false }
    }

    fn take_deps(mut self) -> ScanDeps {
        self.taken = true;
        let probed = crate::fs_probe::pop_probe_parent_scope();
        let mut deps = SCAN_DEP_STACK.with(|stack| stack.borrow_mut().pop().unwrap_or_default());
        for dir in probed {
            deps.dirs.entry(dir).or_insert(false);
        }
        deps
    }
}

impl Drop for ScanDepScope {
    fn drop(&mut self) {
        if !self.taken {
            let _ = crate::fs_probe::pop_probe_parent_scope();
            SCAN_DEP_STACK.with(|stack| {
                let _ = stack.borrow_mut().pop();
            });
        }
    }
}

fn record_scan_dir_dep(dir: &Path, include_spl_stamps: bool) {
    SCAN_DEP_STACK.with(|stack| {
        let mut stack = stack.borrow_mut();
        let Some(top) = stack.last_mut() else {
            return;
        };
        if dir.as_os_str().is_empty() {
            return;
        }
        top.dirs
            .entry(dir.to_path_buf())
            .and_modify(|v| *v |= include_spl_stamps)
            .or_insert(include_spl_stamps);
    });
}

fn record_scan_used_cwd() {
    SCAN_DEP_STACK.with(|stack| {
        let mut stack = stack.borrow_mut();
        if let Some(top) = stack.last_mut() {
            top.used_cwd = true;
        }
    });
}

fn merge_scan_deps(deps: &ScanDeps) {
    SCAN_DEP_STACK.with(|stack| {
        let mut stack = stack.borrow_mut();
        let Some(top) = stack.last_mut() else {
            return;
        };
        for (dir, include_spl) in &deps.dirs {
            top.dirs
                .entry(dir.clone())
                .and_modify(|v| *v |= *include_spl)
                .or_insert(*include_spl);
        }
        top.used_cwd |= deps.used_cwd;
    });
}

fn fnv1a_hash_bytes(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    fnv1a_hash_bytes(0xcbf29ce484222325, bytes)
}

fn system_time_parts(t: std::time::SystemTime) -> Option<(i64, u32)> {
    match t.duration_since(std::time::UNIX_EPOCH) {
        Ok(d) => Some((d.as_secs() as i64, d.subsec_nanos())),
        Err(e) => {
            let d = e.duration();
            Some((-(d.as_secs() as i64), d.subsec_nanos()))
        }
    }
}

fn dir_listing_hash(dir: &Path, include_spl_stamps: bool) -> u64 {
    let key = (dir.to_path_buf(), include_spl_stamps);
    if let Some(hit) = DIR_HASH_CACHE.with(|c| c.borrow().as_ref().and_then(|m| m.get(&key).copied())) {
        return hit;
    }
    let hash = match fs::read_dir(dir) {
        Err(_) => 0x9e37_79b9_7f4a_7c15 ^ (include_spl_stamps as u64),
        Ok(entries) => {
            let mut items: Vec<(Vec<u8>, u8, Option<(i64, u32, u64, u64)>)> = Vec::new();
            let now = std::time::SystemTime::now();
            for entry in entries.flatten() {
                let name = entry.file_name();
                let name_bytes = name.to_string_lossy().into_owned().into_bytes();
                let tag = match entry.file_type() {
                    Ok(ft) if ft.is_dir() => 0,
                    Ok(ft) if ft.is_file() => 1,
                    Ok(ft) if ft.is_symlink() => 2,
                    _ => 3,
                };
                let stamp = if include_spl_stamps
                    && tag == 1
                    && name_bytes.ends_with(b".spl")
                    && name_bytes.as_slice() != b"__init__.spl"
                    && name_bytes.as_slice() != b"mod_stub.spl"
                {
                    let ep = entry.path();
                    fs::metadata(&ep)
                        .ok()
                        .and_then(|m| {
                            let modified = m.modified().ok()?;
                            let (s, ns) = system_time_parts(modified)?;
                            let racy = now
                                .duration_since(modified)
                                .map_or(true, |age| age < std::time::Duration::from_secs(2));
                            let ch = if racy {
                                fs::read(&ep).ok().map_or(0, |b| fnv1a_64(&b))
                            } else {
                                0
                            };
                            Some((s, ns, m.len(), ch))
                        })
                } else {
                    None
                };
                items.push((name_bytes, tag, stamp));
            }
            items.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            let mut h = 0xcbf29ce484222325u64;
            h = fnv1a_hash_bytes(h, &(items.len() as u64).to_le_bytes());
            for (name, tag, stamp) in items {
                h = fnv1a_hash_bytes(h, &(name.len() as u32).to_le_bytes());
                h = fnv1a_hash_bytes(h, &name);
                h = fnv1a_hash_bytes(h, &[tag]);
                if let Some((s, ns, len, ch)) = stamp {
                    h = fnv1a_hash_bytes(h, &[1]);
                    h = fnv1a_hash_bytes(h, &s.to_le_bytes());
                    h = fnv1a_hash_bytes(h, &ns.to_le_bytes());
                    h = fnv1a_hash_bytes(h, &len.to_le_bytes());
                    h = fnv1a_hash_bytes(h, &ch.to_le_bytes());
                } else {
                    h = fnv1a_hash_bytes(h, &[0]);
                }
            }
            h
        }
    };
    DIR_HASH_CACHE.with(|c| {
        if let Some(map) = c.borrow_mut().as_mut() {
            map.insert(key, hash);
        }
    });
    hash
}

fn compiler_scan_fingerprint() -> u64 {
    static BASE: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    let base = *BASE.get_or_init(|| {
        let mut h = 0xcbf29ce484222325u64;
        h = fnv1a_hash_bytes(h, env!("CARGO_PKG_VERSION").as_bytes());
        let cfg = format!("{:?}", crate::pipeline::cfg_strip::cfg_target());
        h = fnv1a_hash_bytes(h, cfg.as_bytes());
        let mut rt_names: Vec<&str> = runtime_function_names().iter().copied().collect();
        rt_names.sort_unstable();
        for name in rt_names {
            h = fnv1a_hash_bytes(h, name.as_bytes());
            h = fnv1a_hash_bytes(h, b"\0");
        }
        for name in crate::mir::ast_reachability::IMPLICIT_METHODS {
            h = fnv1a_hash_bytes(h, name.as_bytes());
            h = fnv1a_hash_bytes(h, b"\0");
        }
        h
    });
    base ^ fnv1a_64(crate::stdlib_variant::active_simd_tier_name().as_bytes())
}

const LAZY_SCAN_CACHE_MAGIC: &[u8; 8] = b"SLZSCAN1";
const LAZY_SCAN_CACHE_MAX_ENTRIES: usize = 4096;

#[derive(Clone)]
struct CachedScanEntry {
    mtime_secs: i64,
    mtime_nanos: u32,
    len: u64,
    content_hash: u64,
    used_cwd: Option<String>,
    names: Vec<String>,
    imports: Vec<String>,
    eager: bool,
    eager_line: Option<usize>,
    unclosed: bool,
    dir_deps: Vec<(String, bool, u64)>,
    last_used: u64,
}

#[derive(Default)]
struct LazyScanDiskCache {
    loaded_path: Option<PathBuf>,
    loaded_fingerprint: u64,
    entries: HashMap<String, CachedScanEntry>,
    dirty: bool,
    seq: u64,
}

static LAZY_SCAN_DISK_CACHE: std::sync::OnceLock<std::sync::Mutex<LazyScanDiskCache>> = std::sync::OnceLock::new();

#[cfg(test)]
thread_local! {
    static TEST_LAZY_SCAN_CACHE_DIR: RefCell<Option<PathBuf>> = const { RefCell::new(None) };
}

fn lazy_scan_cache_file_path() -> Option<PathBuf> {
    #[cfg(test)]
    if let Some(dir) = TEST_LAZY_SCAN_CACHE_DIR.with(|d| d.borrow().clone()) {
        return Some(dir.join("lazy_tree_scan_v1.bin"));
    }
    if let Ok(val) = std::env::var("SIMPLE_LAZY_SCAN_CACHE") {
        if matches!(val.as_str(), "0" | "false" | "off") {
            return None;
        }
    }
    if let Ok(dir) = std::env::var("SIMPLE_LAZY_SCAN_CACHE_DIR") {
        if !dir.is_empty() {
            return Some(PathBuf::from(dir).join("lazy_tree_scan_v1.bin"));
        }
    }
    if let Ok(xdg) = std::env::var("XDG_CACHE_HOME") {
        if !xdg.is_empty() {
            return Some(PathBuf::from(xdg).join("simple").join("lazy_tree_scan_v1.bin"));
        }
    }
    if let Some(home) = std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE")) {
        if !home.is_empty() {
            return Some(PathBuf::from(home).join(".cache").join("simple").join("lazy_tree_scan_v1.bin"));
        }
    }
    Some(std::env::temp_dir().join("simple_cache").join("lazy_tree_scan_v1.bin"))
}

fn read_u8(buf: &[u8], cur: &mut usize) -> Option<u8> {
    let b = *buf.get(*cur)?;
    *cur += 1;
    Some(b)
}

fn read_u32(buf: &[u8], cur: &mut usize) -> Option<u32> {
    let slice: [u8; 4] = buf.get(*cur..*cur + 4)?.try_into().ok()?;
    *cur += 4;
    Some(u32::from_le_bytes(slice))
}

fn read_u64(buf: &[u8], cur: &mut usize) -> Option<u64> {
    let slice: [u8; 8] = buf.get(*cur..*cur + 8)?.try_into().ok()?;
    *cur += 8;
    Some(u64::from_le_bytes(slice))
}

fn read_i64(buf: &[u8], cur: &mut usize) -> Option<i64> {
    let slice: [u8; 8] = buf.get(*cur..*cur + 8)?.try_into().ok()?;
    *cur += 8;
    Some(i64::from_le_bytes(slice))
}

fn read_str(buf: &[u8], cur: &mut usize) -> Option<String> {
    let len = read_u32(buf, cur)? as usize;
    let slice = buf.get(*cur..*cur + len)?;
    *cur += len;
    std::str::from_utf8(slice).ok().map(str::to_string)
}

fn read_str_vec(buf: &[u8], cur: &mut usize) -> Option<Vec<String>> {
    let count = read_u32(buf, cur)? as usize;
    let mut out = Vec::with_capacity(count.min(4096));
    for _ in 0..count {
        out.push(read_str(buf, cur)?);
    }
    Some(out)
}

fn write_str(out: &mut Vec<u8>, s: &str) {
    let bytes = s.as_bytes();
    out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(bytes);
}

fn write_str_vec(out: &mut Vec<u8>, items: &[String]) {
    out.extend_from_slice(&(items.len() as u32).to_le_bytes());
    for s in items {
        write_str(out, s);
    }
}

fn decode_lazy_scan_cache(bytes: &[u8], expected_fp: u64) -> Option<HashMap<String, CachedScanEntry>> {
    if bytes.len() < 20 || &bytes[..8] != LAZY_SCAN_CACHE_MAGIC {
        return None;
    }
    let mut cur = 8usize;
    let fp = read_u64(bytes, &mut cur)?;
    if fp != expected_fp {
        return None;
    }
    let count = read_u32(bytes, &mut cur)? as usize;
    let mut entries = HashMap::with_capacity(count.min(LAZY_SCAN_CACHE_MAX_ENTRIES));
    for _ in 0..count {
        let path = read_str(bytes, &mut cur)?;
        let mtime_secs = read_i64(bytes, &mut cur)?;
        let mtime_nanos = read_u32(bytes, &mut cur)?;
        let len = read_u64(bytes, &mut cur)?;
        let content_hash = read_u64(bytes, &mut cur)?;
        let used_cwd = match read_u8(bytes, &mut cur)? {
            0 => None,
            _ => Some(read_str(bytes, &mut cur)?),
        };
        let eager = read_u8(bytes, &mut cur)? != 0;
        let eager_line = match read_u32(bytes, &mut cur)? {
            u32::MAX => None,
            n => Some(n as usize),
        };
        let unclosed = read_u8(bytes, &mut cur)? != 0;
        let names = read_str_vec(bytes, &mut cur)?;
        let imports = read_str_vec(bytes, &mut cur)?;
        let dep_count = read_u32(bytes, &mut cur)? as usize;
        let mut dir_deps = Vec::with_capacity(dep_count.min(256));
        for _ in 0..dep_count {
            let dir = read_str(bytes, &mut cur)?;
            let spl = read_u8(bytes, &mut cur)? != 0;
            let h = read_u64(bytes, &mut cur)?;
            dir_deps.push((dir, spl, h));
        }
        let last_used = read_u64(bytes, &mut cur)?;
        entries.insert(
            path,
            CachedScanEntry {
                mtime_secs,
                mtime_nanos,
                len,
                content_hash,
                used_cwd,
                names,
                imports,
                eager,
                eager_line,
                unclosed,
                dir_deps,
                last_used,
            },
        );
    }
    Some(entries)
}

fn encode_lazy_scan_cache(fp: u64, entries: &HashMap<String, CachedScanEntry>) -> Vec<u8> {
    let mut out = Vec::with_capacity(entries.len() * 256 + 32);
    out.extend_from_slice(LAZY_SCAN_CACHE_MAGIC);
    out.extend_from_slice(&fp.to_le_bytes());
    out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for (path, entry) in entries {
        write_str(&mut out, path);
        out.extend_from_slice(&entry.mtime_secs.to_le_bytes());
        out.extend_from_slice(&entry.mtime_nanos.to_le_bytes());
        out.extend_from_slice(&entry.len.to_le_bytes());
        out.extend_from_slice(&entry.content_hash.to_le_bytes());
        match &entry.used_cwd {
            None => out.push(0),
            Some(cwd) => {
                out.push(1);
                write_str(&mut out, cwd);
            }
        }
        out.push(u8::from(entry.eager));
        out.extend_from_slice(&entry.eager_line.map_or(u32::MAX, |n| n as u32).to_le_bytes());
        out.push(u8::from(entry.unclosed));
        write_str_vec(&mut out, &entry.names);
        write_str_vec(&mut out, &entry.imports);
        out.extend_from_slice(&(entry.dir_deps.len() as u32).to_le_bytes());
        for (dir, spl, h) in &entry.dir_deps {
            write_str(&mut out, dir);
            out.push(u8::from(*spl));
            out.extend_from_slice(&h.to_le_bytes());
        }
        out.extend_from_slice(&entry.last_used.to_le_bytes());
    }
    out
}

fn ensure_lazy_scan_cache_loaded(state: &mut LazyScanDiskCache, cache_path: &Path, fp: u64) {
    if state.loaded_path.as_deref() == Some(cache_path) && state.loaded_fingerprint == fp {
        return;
    }
    state.loaded_path = Some(cache_path.to_path_buf());
    state.loaded_fingerprint = fp;
    state.dirty = false;
    state.entries = fs::read(cache_path)
        .ok()
        .and_then(|bytes| decode_lazy_scan_cache(&bytes, fp))
        .unwrap_or_default();
    state.seq = state.entries.values().map(|e| e.last_used).max().unwrap_or(0);
}

fn flush_lazy_scan_disk_cache() {
    let Some(cache_path) = lazy_scan_cache_file_path() else {
        return;
    };
    let Some(lock) = LAZY_SCAN_DISK_CACHE.get() else {
        return;
    };
    let Ok(mut state) = lock.lock() else {
        return;
    };
    if !state.dirty || state.loaded_path.as_deref() != Some(cache_path.as_path()) {
        return;
    }
    if state.entries.len() > LAZY_SCAN_CACHE_MAX_ENTRIES {
        let mut by_age: Vec<(u64, String)> = state
            .entries
            .iter()
            .map(|(k, v)| (v.last_used, k.clone()))
            .collect();
        by_age.sort_unstable_by_key(|(used, _)| *used);
        let drop_count = state.entries.len().saturating_sub(LAZY_SCAN_CACHE_MAX_ENTRIES * 3 / 4);
        for (_, key) in by_age.into_iter().take(drop_count) {
            state.entries.remove(&key);
        }
    }
    let bytes = encode_lazy_scan_cache(state.loaded_fingerprint, &state.entries);
    state.dirty = false;
    drop(state);
    if let Some(parent) = cache_path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let seq = LAZY_SCAN_DISK_CACHE
        .get()
        .and_then(|l| l.lock().ok().map(|mut s| { s.seq += 1; s.seq }))
        .unwrap_or(0);
    let tmp = cache_path.with_extension(format!("tmp.{}.{}", std::process::id(), seq));
    if fs::write(&tmp, &bytes).is_ok() {
        if fs::rename(&tmp, &cache_path).is_err() {
            let _ = fs::remove_file(&tmp);
        }
    }
}

/// What [`scan_deferred_lazy_trees_per_import`] found across the deferred
/// `use lazy` statements, preserving per-import ownership for selective reload
/// (#916).
pub struct DeferredLazyScan {
    pub tree_names_by_import: Vec<(DeferredLazyKey, HashSet<String>)>,
    pub deferred_names: HashSet<String>,
    pub eager_keys: Vec<DeferredLazyKey>,
    pub causes: LazyEagerCauses,
    pub all_names: HashSet<String>,
}

/// The top-level names of the part of the deferred `use lazy` trees that
/// `closure` (the modules the load flattened) lacks, tracked per deferred
/// import so selective reload (#916) only promotes the imports that need it.
fn scan_deferred_lazy_trees_per_import(
    imports: &[DeferredLazyEntry],
    closure: &HashSet<PathBuf>,
) -> DeferredLazyScan {
    // Files in one directory share most imports: resolve each once.
    let _resolve_scope = ResolveUseCacheScope::enter();
    struct FlushOnDrop(bool);
    impl Drop for FlushOnDrop {
        fn drop(&mut self) {
            BATCH_FLUSH_ACTIVE.with(|f| f.set(self.0));
            flush_lazy_scan_disk_cache();
        }
    }
    let _flush_guard = FlushOnDrop(BATCH_FLUSH_ACTIVE.with(|f| f.replace(true)));
    let trace = std::env::var("SIMPLE_NATIVE_BUILD_RUST_TRACE").ok().as_deref() == Some("1");
    let started = std::time::Instant::now();
    let stat_misses = crate::fs_probe::STAT_MISSES.load(std::sync::atomic::Ordering::Relaxed);
    LAZY_SCAN_COUNTERS.with(|c| c.set(LazyScanCounters::default()));
    let mut canonicalize_time = std::time::Duration::ZERO;
    let mut files = 0usize;
    let mut scanned_cache: HashMap<PathBuf, Option<Rc<ScannedFile>>> = HashMap::new();
    let mut tree_names_by_import: Vec<(DeferredLazyKey, HashSet<String>)> = Vec::new();
    let mut deferred_names = HashSet::new();
    let mut eager_keys = Vec::new();
    let mut causes: Vec<(String, String)> = Vec::new();
    let mut seen_causes: HashSet<(String, String)> = HashSet::new();
    let mut all_names = HashSet::new();

    for entry in imports {
        let mut import_names: HashSet<String> = entry.binding_names.iter().cloned().collect();
        let mut import_eager = false;
        let mut work = Vec::new();
        match lazy_use_target_files(&entry.use_stmt, &entry.dir) {
            Some(targets) => work.extend(targets),
            None => {
                import_eager = true;
                let dir = crate::display_path::display_path(&entry.dir);
                let cause = (dir.clone(), format!("an unresolved `use lazy` in {dir}"));
                if seen_causes.insert(cause.clone()) {
                    causes.push(cause);
                }
            }
        }
        let mut seen_spelled: HashSet<PathBuf> = HashSet::new();
        let mut seen: HashSet<PathBuf> = HashSet::new();
        while let Some(path) = work.pop() {
            if !seen_spelled.insert(path.clone()) {
                continue;
            }
            let canonicalizing = std::time::Instant::now();
            let path = path.canonicalize().unwrap_or(path);
            canonicalize_time += canonicalizing.elapsed();
            if closure.contains(&path) || !seen.insert(path.clone()) {
                continue;
            }
            let scanned = if let Some(cached) = scanned_cache.get(&path) {
                cached.clone()
            } else {
                files += 1;
                let res = scan_lazy_tree_file(&path).map(Rc::new);
                scanned_cache.insert(path.clone(), res.clone());
                res
            };
            let file = crate::display_path::display_path(&path);
            let Some(scanned) = scanned else {
                import_eager = true;
                let cause = (file.clone(), format!("{file} (unreadable)"));
                if seen_causes.insert(cause.clone()) {
                    causes.push(cause);
                }
                continue;
            };
            if scanned.eager {
                import_eager = true;
                let at = format!("{file}:{}", scanned.eager_line.map_or("impl or use".to_string(), |line| line.to_string()));
                let cause = (file, at);
                if seen_causes.insert(cause.clone()) {
                    if trace {
                        eprintln!("[rust-jit] use lazy scan eager: {}", cause.1);
                    }
                    causes.push(cause);
                }
            } else if scanned.unclosed && trace {
                eprintln!("[rust-jit] use lazy scan broken (bracket open at the end): {file}");
            }
            import_names.extend(scanned.names.iter().cloned());
            work.extend(scanned.imports.iter().cloned());
        }
        all_names.extend(import_names.iter().cloned());
        if import_eager {
            eager_keys.push(entry.key.clone());
        } else {
            deferred_names.extend(import_names.iter().cloned());
        }
        tree_names_by_import.push((entry.key.clone(), import_names));
    }
    if trace {
        let complete = causes.is_empty();
        let counters = LAZY_SCAN_COUNTERS.with(Cell::get);
        let total = started.elapsed();
        eprintln!(
            "[rust-jit] use lazy scan files={files} complete={complete} total_ms={:.1} resolve_ms={:.1} resolves={} \
             stdlib_root_calls={} stdlib_root_misses={} stat_misses={} canonicalize_ms={:.1} read_and_lines_ms={:.1} \
             cache_hits={} cache_misses={}",
            total.as_secs_f64() * 1e3,
            counters.resolve_time.as_secs_f64() * 1e3,
            counters.resolves,
            counters.stdlib_root_calls,
            counters.stdlib_root_misses,
            crate::fs_probe::STAT_MISSES.load(std::sync::atomic::Ordering::Relaxed) - stat_misses,
            canonicalize_time.as_secs_f64() * 1e3,
            total.saturating_sub(counters.resolve_time + canonicalize_time).as_secs_f64() * 1e3,
            counters.cache_hits,
            counters.cache_misses,
        );
    }
    DeferredLazyScan {
        tree_names_by_import,
        deferred_names,
        eager_keys,
        causes,
        all_names,
    }
}

/// Where the lazy-tree scan spends its time, for its trace line.
#[derive(Clone, Copy, Default)]
struct LazyScanCounters {
    resolve_time: std::time::Duration,
    resolves: u32,
    stdlib_root_calls: u32,
    stdlib_root_misses: u32,
    cache_hits: u32,
    cache_misses: u32,
}

thread_local! {
    static LAZY_SCAN_COUNTERS: Cell<LazyScanCounters> = Cell::new(LazyScanCounters::default());
}

/// The runtime SFFI function names (`runtime_sffi::spec_for`, as a set): a
/// local body named like one is a root of the JIT prune.
fn runtime_function_names() -> &'static HashSet<&'static str> {
    static NAMES: std::sync::OnceLock<HashSet<&'static str>> = std::sync::OnceLock::new();
    NAMES.get_or_init(|| crate::codegen::runtime_sffi::RUNTIME_FUNCS.iter().map(|spec| spec.name).collect())
}

/// A `trait` / `impl` / `extend` block read by [`scan_lazy_tree_file`].
struct ScannedBlock {
    /// The implemented type; `None` for a `trait` declaration.
    target: Option<String>,
    /// The implemented trait, or the declared one.
    trait_name: Option<String>,
    /// Its `fn` / `me` members (for a trait: required and default methods).
    methods: Vec<String>,
    /// An impl member that is not a plain `fn` / `me` method, or a decorated
    /// trait method.
    opaque: bool,
}

/// What a literal global initializer leans on that is declared elsewhere in
/// its module, checked once the whole module is read (it may come later).
#[derive(Default)]
struct InitializerNeeds {
    /// `T(...)`: `T` must be a plain struct or class of this module.
    constructors: Vec<String>,
    /// A bare name as a constructor argument: a function of this module.
    functions: Vec<String>,
}

/// Whether a global initializer (or one of its continuation lines) is only
/// literals: numbers, strings without interpolation, `true` / `false` /
/// `None` / `nil`, a unary minus, list / tuple / dict brackets, names in
/// `literal_globals`, and `T(...)` constructors whose arguments are these,
/// labels, or bare function names (recorded in `needs`). Any other text may
/// run code at load (a call with or without parentheses, a pipe, a method, a
/// lambda, an operator), so the scan loads the module eagerly: an
/// allowlist, as call shapes have no end.
fn initializer_is_literal(text: &str, literal_globals: &HashSet<String>, needs: &mut InitializerNeeds) -> bool {
    let bytes = text.as_bytes();
    let mut i = 0;
    // After a value, `(` or `.` would call or project it.
    let mut after_value = false;
    // Open brackets; `C` is a constructor's argument list.
    let mut open: Vec<u8> = Vec::new();
    while i < bytes.len() {
        let c = bytes[i];
        match c {
            b' ' | b'\t' => i += 1,
            b'(' | b'.' if after_value => return false,
            b'(' | b'[' | b'{' => {
                open.push(c);
                after_value = false;
                i += 1;
            }
            b')' | b']' | b'}' => {
                open.pop();
                after_value = true;
                i += 1;
            }
            b',' | b':' => {
                after_value = false;
                i += 1;
            }
            b'-' if !after_value => i += 1,
            // A line continuation; the next line is checked on its own.
            b'\\' if text[i + 1..].trim().is_empty() => i = bytes.len(),
            b'"' | b'\'' => {
                let mut end = i + 1;
                while end < bytes.len() && bytes[end] != c {
                    end += if bytes[end] == b'\\' { 2 } else { 1 };
                }
                if end >= bytes.len() || (c == b'"' && text[i + 1..end].contains('{')) {
                    return false;
                }
                i = end + 1;
                after_value = true;
            }
            b'0'..=b'9' => {
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric()
                        || bytes[i] == b'_'
                        || (bytes[i] == b'.' && bytes.get(i + 1).is_some_and(u8::is_ascii_digit)))
                {
                    i += 1;
                }
                after_value = true;
            }
            _ if is_simple_ident_char(c as char) => {
                let start = i;
                while i < bytes.len() && is_simple_ident_char(bytes[i] as char) {
                    i += 1;
                }
                let word = &text[start..i];
                let next = text[i..].trim_start();
                let in_constructor = open.last() == Some(&b'C');
                if next.starts_with('(') && word.starts_with(|c: char| c.is_ascii_uppercase()) {
                    needs.constructors.push(word.to_string());
                    i += text[i..].find('(').map_or(0, |at| at + 1);
                    open.push(b'C');
                    after_value = false;
                    continue;
                }
                if in_constructor && next.starts_with(':') && !next.starts_with("::") {
                    // A named argument's label.
                } else if matches!(word, "true" | "false" | "True" | "False" | "None" | "nil")
                    || literal_globals.contains(word)
                {
                    after_value = true;
                } else if in_constructor {
                    needs.functions.push(word.to_string());
                    after_value = true;
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// The member names that make `T(...)` run code: the interpreter calls a
/// class's `new` or `__init__` when constructing it
/// (`interpreter_call/core/class_instantiation.rs`); `init` and
/// `constructor` are the root attributes' names (`mir/reachability.rs`).
const CONSTRUCTION_HOOKS: &[&str] = &["new", "__init__", "init", "constructor"];

/// [`initializer_is_literal`] for the initializer text on `line`, keeping
/// what it needs from the rest of the module.
fn check_initializer(
    text: &str,
    literal_globals: &HashSet<String>,
    line: usize,
    needs: &mut Vec<(usize, InitializerNeeds)>,
) -> bool {
    let mut line_needs = InitializerNeeds::default();
    let literal = initializer_is_literal(text, literal_globals, &mut line_needs);
    if !line_needs.constructors.is_empty() || !line_needs.functions.is_empty() {
        needs.push((line, line_needs));
    }
    literal
}

/// Whether every constructor `needs` names is a hook-free struct or class
/// of the module and every bare name a function of it.
fn initializer_needs_met(
    needs: &InitializerNeeds,
    plain_types: &HashSet<String>,
    hooked_types: &HashSet<String>,
    functions: &HashSet<String>,
) -> bool {
    needs.constructors.iter().all(|name| plain_types.contains(name) && !hooked_types.contains(name))
        && needs.functions.iter().all(|name| functions.contains(name))
}

/// What [`scan_lazy_tree_file`] reads from one module.
struct ScannedFile {
    names: Vec<String>,
    imports: Vec<PathBuf>,
    /// The module must be loaded although nothing names it.
    eager: bool,
    /// The first line that forced it (`None`: an impl or the `use` lines).
    eager_line: Option<usize>,
    /// A bracket is still open at the end: the file does not parse, so it is
    /// read as broken (its names count), not as an effect to load.
    unclosed: bool,
}

/// One module of a deferred `use lazy` tree, read as text: its column-0
/// declared names, the method names of each `impl` / trait impl / `extend`
/// of a type it does not declare (with the default methods of a trait the
/// module declares), and the files its `use` / `export` / `common use` lines
/// resolve to (package siblings included, as the eager load takes them). A
/// top-level statement other than a bare `NAME = value` global, a decorator
/// or a root attribute is skipped: on the JIT lane none of them runs at load.
/// `eager` (load eagerly; the names are still read) when the module has
/// an item with an effect no name shows -- a function body named like a
/// runtime function (codegen-emitted calls bind to it), a foreign impl of a
/// trait it does not declare or with
/// a method the runtime calls by convention (`__*`, `iter`, `eq`,
/// `to_string`, ...; allowed for its own trait on a builtin type), a `literal
/// fn`, a global initializer that is not only literals -- or when the scan cannot
/// tell: an unreadable file, `use` lines that do not parse, a foreign impl
/// member that is not a plain method, an inline `mod` body, or a column-0
/// line it does not recognise. `None` only for an unreadable file.
fn scan_lazy_tree_file(path: &Path) -> Option<ScannedFile> {
    let canon_path = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let meta = fs::metadata(&canon_path).ok()?;
    if !meta.is_file() {
        return None;
    }
    let len = meta.len();
    let modified = meta.modified().ok();
    let mtime = modified.and_then(system_time_parts);
    let cache_info = lazy_scan_cache_file_path().zip(canon_path.to_str().map(str::to_string));

    if let (Some((cache_path, path_key)), Some((mtime_secs, mtime_nanos)), Some(modified_time)) =
        (&cache_info, mtime, modified)
    {
        let fp = compiler_scan_fingerprint();
        let lock = LAZY_SCAN_DISK_CACHE.get_or_init(|| std::sync::Mutex::new(LazyScanDiskCache::default()));
        let cached = lock.lock().ok().and_then(|mut state| {
            ensure_lazy_scan_cache_loaded(&mut state, cache_path, fp);
            let entry = state.entries.get(path_key).cloned()?;
            if entry.mtime_secs == mtime_secs && entry.mtime_nanos == mtime_nanos && entry.len == len {
                state.seq += 1;
                let seq = state.seq;
                if let Some(slot) = state.entries.get_mut(path_key) {
                    slot.last_used = seq;
                }
                Some(entry)
            } else {
                None
            }
        });
        if let Some(entry) = cached {
            let cwd_ok = entry.used_cwd.as_deref().is_none_or(|expected| {
                std::env::current_dir()
                    .ok()
                    .and_then(|cwd| cwd.to_str().map(|s| s == expected))
                    .unwrap_or(false)
            });
            let racy_mtime = std::time::SystemTime::now()
                .duration_since(modified_time)
                .map_or(true, |age| age < std::time::Duration::from_secs(2));
            let content_ok = !racy_mtime
                || peek_module_source_text(&canon_path)
                    .ok()
                    .is_some_and(|raw| fnv1a_64(raw.as_bytes()) == entry.content_hash);
            if cwd_ok
                && content_ok
                && entry
                    .dir_deps
                    .iter()
                    .all(|(dir, spl, hash)| dir_listing_hash(Path::new(dir), *spl) == *hash)
            {
                LAZY_SCAN_COUNTERS.with(|c| {
                    let mut counters = c.get();
                    counters.cache_hits += 1;
                    c.set(counters);
                });
                return Some(ScannedFile {
                    names: entry.names,
                    imports: entry.imports.into_iter().map(PathBuf::from).collect(),
                    eager: entry.eager,
                    eager_line: entry.eager_line,
                    unclosed: entry.unclosed,
                });
            }
        }
    }

    LAZY_SCAN_COUNTERS.with(|c| {
        let mut counters = c.get();
        counters.cache_misses += 1;
        c.set(counters);
    });
    let raw = peek_module_source_text(&canon_path).ok()?;
    let content_hash = fnv1a_64(raw.as_bytes());
    let dep_scope = ScanDepScope::enter();
    let scanned = scan_lazy_tree_file_uncached(&canon_path, &raw)?;
    let deps = dep_scope.take_deps();

    if let (Some((cache_path, path_key)), Some((mtime_secs, mtime_nanos))) = (cache_info, mtime) {
        let used_cwd = if deps.used_cwd {
            std::env::current_dir().ok().and_then(|p| p.to_str().map(str::to_string))
        } else {
            None
        };
        let mut dir_deps: Vec<(String, bool, u64)> = Vec::with_capacity(deps.dirs.len());
        let mut all_utf8 = !deps.used_cwd || used_cwd.is_some();
        for (dir, spl) in deps.dirs {
            let Some(dir_str) = dir.to_str() else {
                all_utf8 = false;
                break;
            };
            let h = dir_listing_hash(&dir, spl);
            dir_deps.push((dir_str.to_string(), spl, h));
        }
        let mut import_strs: Vec<String> = Vec::with_capacity(scanned.imports.len());
        if all_utf8 {
            for imp in &scanned.imports {
                let Some(s) = imp.to_str() else {
                    all_utf8 = false;
                    break;
                };
                import_strs.push(s.to_string());
            }
        }
        if all_utf8 {
            dir_deps.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            let fp = compiler_scan_fingerprint();
            let lock = LAZY_SCAN_DISK_CACHE.get_or_init(|| std::sync::Mutex::new(LazyScanDiskCache::default()));
            if let Ok(mut state) = lock.lock() {
                ensure_lazy_scan_cache_loaded(&mut state, &cache_path, fp);
                state.seq += 1;
                let seq = state.seq;
                state.entries.insert(
                    path_key,
                    CachedScanEntry {
                        mtime_secs,
                        mtime_nanos,
                        len,
                        content_hash,
                        used_cwd,
                        names: scanned.names.clone(),
                        imports: import_strs,
                        eager: scanned.eager,
                        eager_line: scanned.eager_line,
                        unclosed: scanned.unclosed,
                        dir_deps,
                        last_used: seq,
                    },
                );
                state.dirty = true;
            }
            if !BATCH_FLUSH_ACTIVE.with(Cell::get) {
                flush_lazy_scan_disk_cache();
            }
        }
    }

    Some(scanned)
}

fn scan_lazy_tree_file_uncached(path: &Path, raw: &str) -> Option<ScannedFile> {
    let stripped;
    let source: &str = if raw.contains("@when") {
        stripped = crate::pipeline::cfg_strip::strip_os_when_blocks(raw, &crate::pipeline::cfg_strip::cfg_target()).ok()?;
        &stripped
    } else {
        raw
    };
    // Globals of this module whose initializer is a literal: naming one keeps
    // an initializer literal.
    let mut literal_globals: HashSet<String> = HashSet::new();
    // What those initializers need from the rest of the module, by line.
    let mut initializer_needs: Vec<(usize, InitializerNeeds)> = Vec::new();
    // This module's functions, and its structs and classes with no
    // construction hook (`new`, `__init__`, `init`, `constructor`, a
    // decorator, a field default that is not a literal): `T(...)` of one
    // builds a record and runs nothing.
    let mut functions: HashSet<String> = HashSet::new();
    let mut plain_types: HashSet<String> = HashSet::new();
    let mut hooked_types: HashSet<String> = HashSet::new();
    // The struct or class whose body is being read.
    let mut type_body: Option<String> = None;
    // Inside its body: a field default still open on the next lines.
    let mut field_default_open = false;
    // What a type's literal field defaults need (a hook if unmet).
    let mut type_needs: Vec<(String, InitializerNeeds)> = Vec::new();
    let mut decorator_pending = false;
    let mut names: Vec<String> = Vec::new();
    // Set by an item with an effect no name shows; the scan goes on, so that
    // the names are complete if the eager reload then fails.
    let mut eager = false;
    let mut blocks: Vec<ScannedBlock> = Vec::new();
    // The `trait` / `impl` / `extend` block being read, and its member indentation.
    let mut block: Option<ScannedBlock> = None;
    let mut member_indent: Option<usize> = None;
    // The module's import lines, one statement per line, parsed at the end.
    let mut use_src = String::new();
    let mut use_depth = 0i32;
    // Append one line of an import statement; true while it continues.
    let push_use_line = |line: &str, use_src: &mut String, use_depth: &mut i32| {
        use_src.push_str(line.trim_end_matches('\\'));
        use_src.push(' ');
        *use_depth += bracket_delta(line);
        let open = *use_depth > 0 || line.ends_with([',', '\\']);
        if !open {
            use_src.push('\n');
            *use_depth = 0;
        }
        open
    };
    let mut in_use = false;
    let mut in_global_init = false;
    // Open `(` / `[` / `{` nesting after the previous line: while it is above
    // 0 a line continues the item before it, whatever its column.
    let mut depth = 0i32;
    let mut in_docstring = false;
    // The first line that forced `eager` (1-based), for the trace.
    let mut eager_line = None;
    let mut last_line = 0;
    for (index, raw_line) in source.lines().enumerate() {
        if eager && eager_line.is_none() {
            eager_line = Some(index);
        }
        last_line = index + 1;
        let was_in_docstring = in_docstring;
        let code = strip_comment_outside_quotes(raw_line, &mut in_docstring);
        if was_in_docstring {
            // Brackets after the closing `"""` still count.
            if let Some((_, after)) = raw_line.split_once("\"\"\"").filter(|_| !in_docstring) {
                depth = (depth + bracket_delta(after)).max(0);
            }
            continue;
        }
        let trimmed = code.trim();
        if trimmed.is_empty() {
            continue;
        }
        let mut continuing = depth > 0;
        if continuing && !raw_line.starts_with([' ', '\t']) && starts_top_level_item(trimmed) {
            // A declaration under a bracket still open: the text above was not
            // read as written, but this item's names still count.
            eager = true;
            continuing = false;
            depth = 0;
        }
        depth = (depth + bracket_delta(trimmed)).max(0);
        if in_use {
            in_use = push_use_line(trimmed, &mut use_src, &mut use_depth);
            continue;
        }
        if continuing || raw_line.starts_with([' ', '\t']) || trimmed.starts_with([')', ']', '}']) {
            // A body or continuation line; under a global initializer it is
            // part of the value; in a `trait` / `impl` block, a member line
            // declares a method (anything else in an impl: load eagerly).
            if let Some(type_name) = type_body.as_ref().filter(|_| continuing || raw_line.starts_with([' ', '\t'])) {
                let indent = raw_line.len() - raw_line.trim_start().len();
                // A field default is evaluated when the type is constructed:
                // one that is not a literal makes `T(...)` run code.
                let mut default = None;
                if !continuing && indent == *member_indent.get_or_insert(indent) {
                    field_default_open = false;
                    let mut member = trimmed;
                    let mut method = false;
                    while let Some((word, after)) = next_word(member) {
                        match word {
                            "pub" | "priv" | "internal" | "static" | "async" | "unsafe" | "mut" | "val" | "var"
                            | "const" => member = after,
                            "fn" | "me" => {
                                method = true;
                                member = after;
                            }
                            _ => break,
                        }
                    }
                    if trimmed.starts_with('@')
                        || next_word(member).is_some_and(|(name, _)| CONSTRUCTION_HOOKS.contains(&name))
                    {
                        hooked_types.insert(type_name.clone());
                    }
                    if !method {
                        default = member
                            .char_indices()
                            .find(|&(at, c)| {
                                c == '='
                                    && !member[at + 1..].starts_with(['=', '>'])
                                    && !member[..at].ends_with(['<', '>', '!', '='])
                            })
                            .map(|(at, _)| &member[at + 1..]);
                        field_default_open = default.is_some();
                    }
                } else if field_default_open {
                    default = Some(trimmed);
                }
                if let Some(value) = default {
                    let mut needs = InitializerNeeds::default();
                    if !initializer_is_literal(value, &literal_globals, &mut needs) {
                        hooked_types.insert(type_name.clone());
                    } else if !needs.constructors.is_empty() || !needs.functions.is_empty() {
                        type_needs.push((type_name.clone(), needs));
                    }
                }
            }
            if let Some(current) = block.as_mut().filter(|_| raw_line.starts_with([' ', '\t'])) {
                let indent = raw_line.len() - raw_line.trim_start().len();
                if !continuing && indent == *member_indent.get_or_insert(indent) && !trimmed.starts_with('"') {
                    let mut rest = trimmed;
                    while let Some((word, after)) = next_word(rest) {
                        match word {
                            "pub" => rest = skip_balanced_parens(after),
                            "priv" | "internal" | "async" | "static" | "unsafe" | "mut" => rest = after,
                            _ => break,
                        }
                    }
                    match next_word(rest) {
                        Some(("fn" | "me", after_kw)) => match next_word(after_kw) {
                            Some((name, _)) => current.methods.push(name.to_string()),
                            None => current.opaque = true,
                        },
                        // A decorator, associated item, or unknown member; in
                        // a trait only a decorator counts.
                        _ => current.opaque |= current.target.is_some() || rest.starts_with('@'),
                    }
                }
            }
            eager |= in_global_init && !check_initializer(trimmed, &literal_globals, index + 1, &mut initializer_needs);
            continue;
        }
        in_global_init = false;
        blocks.extend(block.take());
        type_body = None;
        field_default_open = false;
        member_indent = None;
        if trimmed.starts_with('"') {
            // A module docstring.
            continue;
        }
        // Decorators and `@name` attributes, on their own line or before the
        // item. The JIT prune keeps a decorated or root-attributed function
        // as a root, but on the JIT lane neither the decorator nor an
        // `@init` / `@constructor` / `@export` / `@entry` body runs at load
        // (nor a `__module_init*` one), so it shows no effect.
        let mut rest = trimmed;
        while let Some(after_at) = rest.strip_prefix('@') {
            let Some((_, after)) = next_word(after_at) else {
                eager = true;
                rest = "";
                break;
            };
            rest = skip_balanced_parens(after).trim_start();
        }
        // (A decorator line applies to the next item.)
        let decorated = rest.len() != trimmed.len() || std::mem::take(&mut decorator_pending);
        if rest.is_empty() {
            decorator_pending = true;
            continue;
        }
        let mut saw_export = false;
        let mut saw_extern = false;
        while let Some((word, after)) = next_word(rest) {
            match word {
                "pub" => rest = skip_balanced_parens(after),
                "extern" => {
                    saw_extern = true;
                    rest = after;
                }
                "priv" | "internal" | "async" | "unsafe" | "mut" => rest = after,
                "export" => {
                    saw_export = true;
                    rest = after;
                }
                _ => break,
            }
        }
        let Some((kw, after_kw)) = next_word(rest) else {
            if saw_export && rest.trim_start().starts_with(['*', '{']) {
                // `export * from m` / `export {A, B} from m`: an import edge.
                in_use = push_use_line(trimmed, &mut use_src, &mut use_depth);
            } else {
                eager |= !saw_export;
            }
            continue;
        };
        match kw {
            "fn" | "me" => {
                if let Some((name, _)) = next_word(after_kw) {
                    // A body named like a runtime function takes the calls
                    // codegen emits to it (a root of the JIT prune too).
                    eager |= !saw_extern && runtime_function_names().contains(name);
                    functions.insert(name.to_string());
                    names.push(name.to_string());
                }
            }
            "class" | "struct" => {
                if let Some((name, _)) = next_word(after_kw) {
                    if decorated {
                        hooked_types.insert(name.to_string());
                    }
                    plain_types.insert(name.to_string());
                    type_body = Some(name.to_string());
                    names.push(name.to_string());
                }
            }
            "type" | "alias" | "enum" | "bitfield" | "actor" | "unit" | "macro" | "mixin" | "newtype" => {
                names.extend(next_word(after_kw).map(|(name, _)| name.to_string()))
            }
            "trait" => {
                let name = next_word(after_kw).map(|(name, _)| name.to_string());
                names.extend(name.clone());
                block = Some(ScannedBlock { target: None, trait_name: name, methods: Vec::new(), opaque: false });
            }
            "let" | "val" | "var" | "const" | "static" => {
                let (lhs, rhs) = after_kw.split_once('=').unwrap_or((after_kw, ""));
                let lhs = lhs.split(':').next().unwrap_or(lhs);
                let declared = lhs.split(|c: char| !is_simple_ident_char(c)).filter(|w| !w.is_empty()).map(str::to_string);
                let declared: Vec<String> = declared.collect();
                if check_initializer(rhs, &literal_globals, index + 1, &mut initializer_needs) {
                    literal_globals.extend(declared.iter().cloned());
                } else {
                    eager = true;
                }
                names.extend(declared);
                in_global_init = true;
            }
            "impl" | "extend" => {
                let header = after_kw.trim_end().trim_end_matches(':');
                let header = header.trim_start().strip_prefix('<').map_or(header, |generic| {
                    generic.split_once('>').map_or("", |(_, after)| after)
                });
                // `None` for an empty trait or target part: a header not read here.
                let trait_name = match header.rsplit_once(" for ") {
                    Some((trait_part, _)) => next_word(trait_part).map(|(name, _)| Some(name.to_string())),
                    None => Some(None),
                };
                let target = header.rsplit_once(" for ").map_or(header, |(_, target)| target);
                let target = match target.trim_start().chars().next() {
                    Some('[') => Some("[]".to_string()),
                    Some('(') => Some("()".to_string()),
                    _ => next_word(target).map(|(name, _)| name.to_string()),
                };
                match (trait_name, target) {
                    (Some(trait_name), Some(target)) => {
                        block = Some(ScannedBlock { target: Some(target), trait_name, methods: Vec::new(), opaque: false })
                    }
                    _ => eager = true,
                }
            }
            // `mod a.b` names a submodule the flattening load does not open;
            // an inline `mod a:` body is not read here.
            "mod" if !after_kw.trim_end().ends_with(':') => {
                names.extend(after_kw.trim().rsplit('.').next().filter(|name| !name.is_empty()).map(str::to_string))
            }
            // `export a, b` / `export a from m` is a (re-)export, no declaration.
            "use" | "common" => in_use = push_use_line(trimmed, &mut use_src, &mut use_depth),
            // A bare (or `export`ed) `NAME = value` binds a module global whose
            // initializer runs at load, as a `val` one does (measured on the
            // JIT lane).
            _ if after_kw.trim_start().strip_prefix('=').is_some_and(|rhs| !rhs.starts_with('=')) => {
                let rhs = after_kw.trim_start().trim_start_matches('=');
                if check_initializer(rhs, &literal_globals, index + 1, &mut initializer_needs) {
                    literal_globals.insert(kw.to_string());
                } else {
                    eager = true;
                }
                names.push(kw.to_string());
                in_global_init = true;
            }
            _ if saw_export => in_use = push_use_line(trimmed, &mut use_src, &mut use_depth),
            // Any other top-level statement (a call, `print`, `if`, a
            // compound assignment, ...): the JIT lane never runs one.
            "print" | "if" | "elif" | "else" | "for" | "while" | "match" | "loop" | "return" | "assert" | "pass" => {}
            // (A statement's leading name joins the names, in case it binds one.)
            _ if after_kw.trim_start().starts_with(['(', '.', '[', '='])
                || ["+=", "-=", "*=", "/="].iter().any(|op| after_kw.trim_start().starts_with(op)) =>
            {
                names.push(kw.to_string())
            }
            // A `literal fn`, or a form not known here.
            _ => eager = true,
        }
    }
    let unclosed = depth > 0;
    if eager && eager_line.is_none() {
        eager_line = Some(last_line);
    }
    blocks.extend(block);
    // A construction hook may also sit in an `impl` or `extend` of the type.
    for scanned in &blocks {
        if let Some(target) = scanned.target.as_ref().filter(|target| plain_types.contains(*target)) {
            if scanned.opaque || scanned.methods.iter().any(|method| CONSTRUCTION_HOOKS.contains(&method.as_str())) {
                hooked_types.insert(target.clone());
            }
        }
    }
    // A field default that constructs a hooked type is a hook too.
    loop {
        let hooked_before = hooked_types.len();
        for (type_name, needs) in &type_needs {
            if !initializer_needs_met(needs, &plain_types, &hooked_types, &functions) {
                hooked_types.insert(type_name.clone());
            }
        }
        if hooked_types.len() == hooked_before {
            break;
        }
    }
    for (line, needs) in &initializer_needs {
        let met = initializer_needs_met(needs, &plain_types, &hooked_types, &functions);
        if !met {
            eager = true;
            eager_line.get_or_insert(*line);
        }
    }
    // An impl of a type this module declares is reached through that type's
    // name. A foreign one is reached only through the names of its methods
    // and, for a trait the module declares, the trait's default methods: the
    // guard's assumption (the JIT prune itself keeps every trait-impl
    // method). It is loaded eagerly when a member is not a plain method, when
    // its trait is declared elsewhere (it may be a runtime protocol), or when
    // the runtime may call a method without its name (`__*`, `iter`, `eq`,
    // `to_string`, ...) -- except a module-declared trait on a builtin type
    // (primitive, `Option`, `Result`, array, tuple), whose values the runtime
    // handles natively.
    const BUILTINS: &[&str] = &[
        "text", "str", "char", "bool", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "isize",
        "usize", "Option", "Result", "[]", "()",
    ];
    let declared_traits: HashMap<&str, &ScannedBlock> = blocks
        .iter()
        .filter(|scanned| scanned.target.is_none())
        .filter_map(|scanned| Some((scanned.trait_name.as_deref()?, scanned)))
        .collect();
    let declared: HashSet<&str> = names.iter().map(String::as_str).collect();
    let mut method_names = Vec::new();
    for scanned in &blocks {
        let Some(target) = scanned.target.as_ref().filter(|target| !declared.contains(target.as_str())) else {
            continue;
        };
        let own_trait = scanned.trait_name.as_ref().map(|name| declared.contains(name.as_str()));
        let trait_block = scanned.trait_name.as_deref().and_then(|name| declared_traits.get(name));
        let methods: Vec<&String> =
            scanned.methods.iter().chain(trait_block.into_iter().flat_map(|declared| &declared.methods)).collect();
        let convention_safe = own_trait == Some(true) && BUILTINS.contains(&target.as_str());
        eager |= scanned.opaque
            || trait_block.is_some_and(|declared| declared.opaque)
            || own_trait == Some(false)
            || (!convention_safe
                && methods.iter().any(|method| {
                    method.starts_with("__") || crate::mir::ast_reachability::IMPLICIT_METHODS.contains(&method.as_str())
                }));
        method_names.extend(methods.into_iter().cloned());
    }
    names.extend(method_names);
    let dir = path.parent().unwrap_or(Path::new("."));
    let mut use_stmts = Vec::new();
    let parsed_uses = simple_parser::Parser::new(&use_src).parse().ok();
    eager |= parsed_uses.is_none();
    for item in parsed_uses.into_iter().flat_map(|module| module.items) {
        match item {
            Node::UseStmt(use_stmt) => use_stmts.push(use_stmt),
            Node::ExportUseStmt(export_use) if !export_use.path.segments.is_empty() => use_stmts.push(UseStmt {
                span: export_use.span,
                path: export_use.path,
                target: export_use.target,
                is_type_only: false,
                is_lazy: false,
                attributes: export_use.attributes,
            }),
            Node::CommonUseStmt(common_use) => use_stmts.push(UseStmt {
                span: common_use.span,
                path: common_use.path,
                target: common_use.target,
                is_type_only: false,
                is_lazy: false,
                attributes: vec![],
            }),
            // `use a.B, c.D`, as the eager loader expands it.
            Node::MultiUse(multi_use) => {
                use_stmts.extend(multi_use.imports.into_iter().map(|(path, target)| UseStmt {
                    span: multi_use.span,
                    path,
                    target,
                    is_type_only: multi_use.is_type_only,
                    is_lazy: false,
                    attributes: multi_use.attributes.clone(),
                }))
            }
            _ => {}
        }
    }
    let mut imports = Vec::new();
    for use_stmt in &use_stmts {
        match lazy_use_target_files(use_stmt, dir) {
            Some(files) => imports.extend(files),
            None => eager = true,
        }
    }
    Some(ScannedFile { names, imports, eager, eager_line, unclosed })
}

/// The files the eager load of `use_stmt` (in a module under `dir`) reads:
/// its resolved target and, for a package `__init__.spl`, the package module
/// and the siblings that may define a requested name
/// (`load_matching_package_siblings`). Empty when it does not resolve (the
/// eager load skips it too). `None` when the scan cannot follow it without a
/// side effect or at all: a deprecated `std.ffi` path, whose resolution
/// prints and may exit, or an unlistable package directory.
fn lazy_use_target_files(use_stmt: &UseStmt, dir: &Path) -> Option<Vec<PathBuf>> {
    let mut segments = use_stmt.path.segments.iter().filter(|s| !matches!(s.as_str(), "crate" | "self" | "."));
    if segments.next().is_some_and(|s| s == "std") && segments.next().is_some_and(|s| s == "ffi") {
        return None;
    }
    let resolving = std::time::Instant::now();
    let resolved = resolve_use_to_path(use_stmt, dir);
    LAZY_SCAN_COUNTERS.with(|c| {
        let mut counters = c.get();
        counters.resolve_time += resolving.elapsed();
        counters.resolves += 1;
        c.set(counters);
    });
    let Some(resolved) = resolved else {
        return Some(Vec::new());
    };
    let mut files = Vec::new();
    if resolved.file_name().is_some_and(|name| name == "__init__.spl") {
        files.extend(sibling_package_module_path(&resolved));
        files.extend(collect_matching_package_sibling_paths(&resolved, use_stmt).ok()?);
    }
    files.push(resolved);
    Some(files)
}

/// Whether a column-0 line starts a declaration, a decorator or a bare
/// `NAME = value` global rather than continuing a bracketed value.
fn starts_top_level_item(line: &str) -> bool {
    const KEYWORDS: &[&str] = &[
        "fn", "struct", "class", "enum", "trait", "impl", "extend", "val", "var", "let", "const", "static", "pub",
        "export", "use", "mod", "type", "extern", "literal", "async",
    ];
    line.starts_with('@')
        || next_word(line).is_some_and(|(word, after)| {
            KEYWORDS.contains(&word)
                || after.trim_start().strip_prefix('=').is_some_and(|rhs| !rhs.starts_with('='))
        })
}

/// Net `(`/`[`/`{` nesting a line opens, outside `"..."` / `'...'` quotes.
fn bracket_delta(line: &str) -> i32 {
    let mut quote = None;
    let mut escaped = false;
    let mut delta = 0;
    for c in line.chars() {
        match quote {
            Some(_) if escaped => escaped = false,
            Some(_) if c == '\\' => escaped = true,
            Some(open) if c == open => quote = None,
            Some(_) => {}
            None => match c {
                '"' | '\'' => quote = Some(c),
                '(' | '[' | '{' => delta += 1,
                ')' | ']' | '}' => delta -= 1,
                _ => {}
            },
        }
    }
    delta
}

/// `load_module_with_imports` for the interpreter lane: a `use lazy` import is
/// left in the module as a bare `UseStmt` -- its target file is not opened,
/// parsed or flattened -- and the interpreter loads it on first use of a name
/// it binds (interpreter_module/lazy_imports.rs).
/// Bug: doc/08_tracking/bug/seed_use_lazy_loads_eagerly_2026-11-29.md
pub fn load_module_with_imports_deferring_lazy(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
) -> Result<Module, CompileError> {
    load_deferring_lazy(path, visited, false).map(|load| load.module)
}

/// Result of [`load_module_with_imports_deferring_unnamed_lazy`].
pub struct DeferredLazyLoad {
    pub module: Module,
    /// The names bound by the `use lazy` imports left unloaded (entry and
    /// nested modules): aliases and their source names.
    pub binding_names: HashSet<String>,
    /// Those imports, each with its key, importer's directory, and binding names.
    deferred: Vec<DeferredLazyEntry>,
    /// The modules the load flattened (only kept when `deferred` is not empty).
    closure: HashSet<PathBuf>,
    /// Every module parsed; hand it to
    /// [`load_module_with_imports_reusing_parses`] or
    /// [`load_module_with_imports_reloading_lazy`] for reload.
    pub parsed: HashSet<PathBuf>,
}

impl DeferredLazyLoad {
    /// Whether any `use lazy` was left unloaded.
    pub fn defers_any(&self) -> bool {
        !self.deferred.is_empty()
    }

    /// Scan every deferred `use lazy` import's tree, tracking per-import
    /// names and eager causes so selective reload (#916) only promotes the
    /// imports that need it.
    pub fn scan_deferred_imports(&self) -> DeferredLazyScan {
        if !lazy_scan_full() {
            if std::env::var("SIMPLE_NATIVE_BUILD_RUST_TRACE").ok().as_deref() == Some("1") {
                eprintln!("[rust-jit] use lazy scan skipped (SIMPLE_LAZY_SCAN=fast)");
            }
            let tree_names_by_import = self
                .deferred
                .iter()
                .map(|entry| (entry.key.clone(), entry.binding_names.iter().cloned().collect()))
                .collect();
            return DeferredLazyScan {
                tree_names_by_import,
                deferred_names: self.binding_names.clone(),
                eager_keys: Vec::new(),
                causes: Vec::new(),
                all_names: self.binding_names.clone(),
            };
        }
        scan_deferred_lazy_trees_per_import(&self.deferred, &self.closure)
    }

    /// Every name the unloaded imports would have brought in: the binding
    /// names and each top-level name of the part of their trees the closure
    /// lacks (read as text). `Err` (with the names it could read) when that
    /// part holds an item with an effect no name shows (a foreign `impl` the
    /// guard cannot follow, a root function, ...), or one the scan cannot
    /// read: the caller must reload eagerly. The `Err` also lists every
    /// `(file, file:line)` (or import) that needs it.
    pub fn deferred_names(&self) -> Result<HashSet<String>, (HashSet<String>, LazyEagerCauses)> {
        let scan = self.scan_deferred_imports();
        if scan.causes.is_empty() {
            Ok(scan.all_names)
        } else {
            Err((scan.all_names, scan.causes))
        }
    }
}

/// JIT lane load. A `use lazy` whose importer names a name it binds is loaded
/// in place, as the eager load does; one its importer never names is left
/// unloaded and reported, with every module parsed, so the caller can reload
/// eagerly if some other module turns out to name it.
pub fn load_module_with_imports_deferring_unnamed_lazy(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
) -> Result<DeferredLazyLoad, CompileError> {
    load_deferring_lazy(path, visited, true)
}

fn load_deferring_lazy(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    only_unnamed: bool,
) -> Result<DeferredLazyLoad, CompileError> {
    struct Restore(bool, bool, HashSet<String>, Vec<DeferredLazyEntry>, HashSet<PathBuf>);
    impl Drop for Restore {
        fn drop(&mut self) {
            DEFER_LAZY_IMPORTS.with(|flag| flag.set(self.0));
            DEFER_ONLY_UNNAMED_LAZY_IMPORTS.with(|flag| flag.set(self.1));
            DEFERRED_LAZY_NAMES.with(|log| *log.borrow_mut() = std::mem::take(&mut self.2));
            DEFERRED_LAZY_TARGETS.with(|log| *log.borrow_mut() = std::mem::take(&mut self.3));
            DEFERRED_PASS_PARSES.with(|set| *set.borrow_mut() = std::mem::take(&mut self.4));
        }
    }
    let _restore = Restore(
        DEFER_LAZY_IMPORTS.with(|flag| flag.replace(true)),
        DEFER_ONLY_UNNAMED_LAZY_IMPORTS.with(|flag| flag.replace(only_unnamed)),
        DEFERRED_LAZY_NAMES.with(|log| std::mem::take(&mut *log.borrow_mut())),
        DEFERRED_LAZY_TARGETS.with(|log| std::mem::take(&mut *log.borrow_mut())),
        DEFERRED_PASS_PARSES.with(|set| std::mem::take(&mut *set.borrow_mut())),
    );
    let module = load_module_with_imports(path, visited)?;
    let deferred = DEFERRED_LAZY_TARGETS.with(|log| std::mem::take(&mut *log.borrow_mut()));
    Ok(DeferredLazyLoad {
        module,
        binding_names: DEFERRED_LAZY_NAMES.with(|log| std::mem::take(&mut *log.borrow_mut())),
        // Only the tree scan reads it (`SIMPLE_LAZY_SCAN=full`).
        closure: if deferred.is_empty() || !lazy_scan_full() { HashSet::new() } else { visited.clone() },
        deferred,
        parsed: DEFERRED_PASS_PARSES.with(|set| std::mem::take(&mut *set.borrow_mut())),
    })
}

/// Selective reload of `path` (#916): promotes only the deferred `use lazy`
/// imports in `force_eager` to eager loads while keeping all other unnamed
/// `use lazy` imports deferred, reusing `parsed` from prior passes.
pub fn load_module_with_imports_reloading_lazy(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    parsed: HashSet<PathBuf>,
    force_eager: &HashSet<DeferredLazyKey>,
) -> Result<DeferredLazyLoad, CompileError> {
    struct Restore(HashSet<PathBuf>, HashSet<DeferredLazyKey>);
    impl Drop for Restore {
        fn drop(&mut self) {
            REUSE_DEFERRED_PASS_PARSES.with(|set| *set.borrow_mut() = std::mem::take(&mut self.0));
            DEFERRED_FORCE_EAGER.with(|set| *set.borrow_mut() = std::mem::take(&mut self.1));
        }
    }
    let _restore = Restore(
        REUSE_DEFERRED_PASS_PARSES.with(|set| set.replace(parsed)),
        DEFERRED_FORCE_EAGER.with(|set| set.replace(force_eager.clone())),
    );
    load_deferring_lazy(path, visited, true)
}

/// Plain eager `load_module_with_imports`, after a deferring load of the same
/// entry: each module in `parsed` reuses that pass's parse when the cross-lane
/// cache still holds it for the same text, so it is neither parsed nor has
/// its parser hints printed a second time. The result is the eager AST.
pub fn load_module_with_imports_reusing_parses(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    parsed: HashSet<PathBuf>,
) -> Result<Module, CompileError> {
    struct Restore(HashSet<PathBuf>);
    impl Drop for Restore {
        fn drop(&mut self) {
            REUSE_DEFERRED_PASS_PARSES.with(|set| *set.borrow_mut() = std::mem::take(&mut self.0));
        }
    }
    let _restore = Restore(REUSE_DEFERRED_PASS_PARSES.with(|set| set.replace(parsed)));
    load_module_with_imports(path, visited)
}

/// Collect same-named struct/class field-layout variants from a flattened
/// module, keyed by bare type name.
///
/// The run/JIT lane (`run_file_jit`) has no import-collection pass of its
/// own: it lowers the flattened module directly, so the HIR lowerer's global
/// struct registries stay empty and a field read that only exists on a
/// non-registered variant (three `GlyphBitmap` classes; only spl_fonts' has
/// `gbm_*` fields) fails closed with "Cannot infer field type" and de-JITs
/// the whole module (~100-1000x slowdown). The lowerer's duplicate-variant
/// consensus fallback fixes exactly this — but only when this map is
/// populated. Only names with two or more DISTINCT layouts are kept, matching
/// native_project's `record_struct_fields` semantics (identical re-imports of
/// the same layout are not collisions).
pub fn collect_duplicate_struct_defs(module: &Module) -> HashMap<String, Vec<Vec<(String, Type)>>> {
    let mut by_name: HashMap<String, Vec<Vec<(String, Type)>>> = HashMap::new();
    for item in &module.items {
        let (name, fields) = match item {
            Node::Struct(s) if !s.fields.is_empty() => (
                &s.name,
                s.fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect::<Vec<_>>(),
            ),
            Node::Class(c) if !c.fields.is_empty() => (
                &c.name,
                c.fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect::<Vec<_>>(),
            ),
            _ => continue,
        };
        let variants = by_name.entry(name.clone()).or_default();
        if !variants.iter().any(|candidate| candidate == &fields) {
            variants.push(fields);
        }
    }
    by_name.into_iter().filter(|(_, v)| v.len() > 1).collect()
}

/// Two explicit imports (or two re-exports in an imported module) naming
/// different definitions of one function under the same local name are an error
/// (Decision 31). Check the original owner edges before either engine collapses
/// them into a single binding. Glob imports, distinct aliases, repeated imports
/// of the same definition (including diamond re-exports), and plain `use` over
/// an entry-file re-export stay valid.
/// Bug: `seed_two_explicit_imports_of_one_name_last_wins_silently_2026-12-24`
fn reject_return_only_imports(module: &Module) -> Result<(), CompileError> {
    let mut definitions: HashMap<(&str, &str), Vec<&FunctionDef>> = HashMap::new();
    for item in &module.items {
        if let Node::Function(f) = item {
            definitions
                .entry((function_owner_module(f), f.name.as_str()))
                .or_default()
                .push(f);
        }
    }
    if definitions.is_empty() {
        return Ok(());
    }

    let mut explicit_reexports: HashMap<(&str, &str), Vec<(&str, &str)>> = HashMap::new();
    let mut glob_reexports: HashMap<&str, Vec<&str>> = HashMap::new();
    let mut imports: HashMap<(&str, bool, &str), (&str, &str)> = HashMap::new();
    let mut conflicts: HashMap<(&str, bool, &str), Vec<(&str, &str)>> = HashMap::new();

    for item in &module.items {
        let Node::Const(marker) = item else { continue };
        let Some((scope, local, owner, name)) = crate::interpreter::decode_import_binding_marker(&marker.name) else {
            continue;
        };
        let is_reexport = marker.visibility == Visibility::Public;
        let is_package_init = scope.ends_with("/__init__.spl") || scope.ends_with("\\__init__.spl");
        if local == "*" {
            if is_reexport {
                glob_reexports.entry(scope).or_default().push(owner);
            }
            continue;
        }
        if is_reexport || is_package_init {
            explicit_reexports.entry((scope, local)).or_default().push((owner, name));
        }
        let key = (scope, is_reexport, local);
        let first = *imports.entry(key).or_insert((owner, name));
        if first != (owner, name) {
            let providers = conflicts.entry(key).or_insert_with(|| vec![first]);
            if !providers.contains(&(owner, name)) {
                providers.push((owner, name));
            }
        }
    }
    if conflicts.is_empty() {
        return Ok(());
    }

    fn resolve_function_defs<'a>(
        owner: &'a str,
        name: &'a str,
        definitions: &HashMap<(&'a str, &'a str), Vec<&'a FunctionDef>>,
        explicit_reexports: &HashMap<(&'a str, &'a str), Vec<(&'a str, &'a str)>>,
        glob_reexports: &HashMap<&'a str, Vec<&'a str>>,
        visited: &mut HashSet<(&'a str, &'a str)>,
        out: &mut Vec<(&'a str, &'a str)>,
    ) {
        if !visited.insert((owner, name)) {
            return;
        }
        if definitions.contains_key(&(owner, name)) {
            if !out.contains(&(owner, name)) {
                out.push((owner, name));
            }
            return;
        }
        if let Some(targets) = explicit_reexports.get(&(owner, name)) {
            for &(next_owner, next_name) in targets {
                resolve_function_defs(
                    next_owner,
                    next_name,
                    definitions,
                    explicit_reexports,
                    glob_reexports,
                    visited,
                    out,
                );
            }
            return;
        }
        if let Some(next_owners) = glob_reexports.get(owner) {
            for &next_owner in next_owners {
                resolve_function_defs(
                    next_owner,
                    name,
                    definitions,
                    explicit_reexports,
                    glob_reexports,
                    visited,
                    out,
                );
            }
        }
    }

    let mut conflict_keys: Vec<_> = conflicts.into_iter().collect();
    conflict_keys.sort_by(|a, b| a.0.cmp(&b.0));

    for ((scope, _is_reexport, local), providers) in conflict_keys {
        let mut resolved_targets: Vec<(&str, &str)> = Vec::new();
        for (owner, name) in providers {
            let mut visited = HashSet::new();
            resolve_function_defs(
                owner,
                name,
                &definitions,
                &explicit_reexports,
                &glob_reexports,
                &mut visited,
                &mut resolved_targets,
            );
        }
        if resolved_targets.len() < 2 {
            continue;
        }
        for (i, first) in resolved_targets.iter().enumerate() {
            let Some(left) = definitions.get(first) else { continue };
            for second in &resolved_targets[i + 1..] {
                let Some(right) = definitions.get(second) else { continue };
                let differs_only_in_return = left.iter().any(|a| {
                    a.return_type.is_some()
                        && a.generic_params.is_empty()
                        && a.params.iter().all(|p| p.ty.is_some())
                        && right.iter().any(|b| {
                            b.return_type.is_some()
                                && b.generic_params.is_empty()
                                && b.params.iter().all(|p| p.ty.is_some())
                                && a.return_type != b.return_type
                                && a.params.iter().map(|p| &p.ty).eq(b.params.iter().map(|p| &p.ty))
                        })
                });
                if differs_only_in_return {
                    return Err(CompileError::semantic(format!(
                        "ambiguous import of `{local}` in {scope}: {} and {} differ only in return type; use distinct aliases",
                        first.0, second.0
                    )));
                }
                return Err(CompileError::semantic(format!(
                    "ambiguous import of `{local}` in {scope}: {} and {} define different functions; use distinct aliases",
                    first.0, second.0
                )));
            }
        }
    }
    Ok(())
}

pub fn load_module_with_imports_for_target(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    target_arch: simple_common::target::TargetArch,
) -> Result<Module, CompileError> {
    let mut module = load_module_with_imports_internal(path, visited, None, true, target_arch)?;
    append_root_import_binding_markers(&mut module, path);
    reject_return_only_imports(&module)?;
    // Advisory collision reports describe the loaded closure. For `lint|fix|fmt`
    // that closure is the linter itself, not the linted file: stay quiet.
    if !simple_common::tool_closure_quiet::tool_closure_quiet() {
        warn_duplicate_private_signatures(&module);
        warn_method_arity_collisions(&module);
        warn_cross_impl_method_collisions(&module);
    }
    Ok(module)
}

/// Emit import-binding markers for the ROOT module's own `use` and re-export statements.
///
/// `strip_flattened_import_nodes` emits markers only while flattening
/// *imported* modules; the entry module's `use state.{values}` never got one,
/// so entry-frame envs carried imported globals with NO owner binding. A
/// lambda (or any frame) writing such an alias then had no owner to sync to
/// and the write silently missed the defining module's global store — the
/// stage-4 stale-global class. Root-defined functions register under the
/// `"<entry>"` owner sentinel (see interpreter_eval), so the markers use that
/// importer key.
fn append_root_import_binding_markers(module: &mut Module, path: &Path) {
    let mut markers = Vec::new();
    let mut reexports = Vec::new();
    for item in &module.items {
        match item {
            Node::UseStmt(use_stmt) => {
                if !defer_lazy_import(use_stmt, path) {
                    append_flattened_import_binding_markers(&mut markers, use_stmt, path, "<entry>", false);
                }
            }
            Node::MultiUse(multi_use) => {
                for (module_path, target) in &multi_use.imports {
                    let temp_use = UseStmt {
                        span: multi_use.span,
                        path: module_path.clone(),
                        target: target.clone(),
                        is_type_only: multi_use.is_type_only,
                        is_lazy: false,
                        attributes: multi_use.attributes.clone(),
                    };
                    append_flattened_import_binding_markers(&mut markers, &temp_use, path, "<entry>", false);
                }
            }
            // `export use m.{f}` / `pub use` / `export f from m` make `f` visible
            // in the entry file itself, as they do in an imported module.
            // Recorded first, so that a `use` of the same name still wins.
            // Bug: entry_file_reexported_name_not_visible_to_own_calls_2026-12-24
            Node::ExportUseStmt(export_use) if !export_use.path.segments.is_empty() => {
                let reexport_as_use = UseStmt {
                    span: export_use.span,
                    path: export_use.path.clone(),
                    target: export_use.target.clone(),
                    is_type_only: false,
                    is_lazy: false,
                    attributes: export_use.attributes.clone(),
                };
                append_flattened_import_binding_markers(&mut reexports, &reexport_as_use, path, "<entry>", true);
            }
            _ => {}
        }
    }
    // Two re-exports of one name from different modules: record neither, so that
    // a call of the name stays an error instead of taking the last one.
    // ponytail: compares module files; following facades to one definition
    // needs the owner bindings that HIR lowering collects later.
    let mut sources: HashMap<String, HashSet<(String, String)>> = HashMap::new();
    for marker in &reexports {
        if let Some((local, owner, symbol)) = reexport_marker_source(marker) {
            sources.entry(local).or_default().insert((owner, symbol));
        }
    }
    reexports.retain(|marker| {
        reexport_marker_source(marker).is_none_or(|(local, ..)| local == "*" || sources[&local].len() == 1)
    });
    module.items.splice(0..0, reexports.into_iter().chain(markers));
}

/// `(local name, source module, source name)` of an import-binding marker.
fn reexport_marker_source(marker: &Node) -> Option<(String, String, String)> {
    let Node::Const(marker) = marker else { return None };
    let (_, local, owner, symbol) = crate::interpreter::decode_import_binding_marker(&marker.name)?;
    Some((local.to_string(), owner.to_string(), symbol.to_string()))
}

/// Diagnostic: warn when two or more co-compiled top-level functions share a
/// registry key but have differing signatures.
///
/// Once import flattening merges two same-named definitions, a call may silently
/// dispatch to the wrong one — nil / garbage in the interpreter, NULL-deref SIGSEGV
/// under Cranelift (the `aes_gcm`/`hkdf` `_append_bytes` case).
///
/// **Resolution policy, measured 2026-08-01 — the previous description here was
/// wrong on both halves.** This comment used to read "Functions resolve by bare name
/// (interpreter `HashMap<String, FunctionDef>`; codegen `func_ids`, last-write-wins)".
/// Neither clause survives a two-module experiment (`a.spl` and `b.spl` each defining
/// `fn who() -> text`, plus a third file importing both):
///
/// - The **interpreter does not resolve by bare name alone.** A call made from
///   *inside* a defining module is resolved against that module's owner tag (see
///   `FLATTEN_MODULE_OWNER_ATTR_PREFIX` and `FUNCTION_MODULE_OWNER`), so `a.call_a()`
///   keeps reaching `a.who` and `b.call_b()` keeps reaching `b.who`, in either import
///   order. It is only the bare-name *fallback* — a call from a third module that
///   defines neither — that collapses.
///
///   **RE-CONFIRMED 2026-08-17, and a correction to a retraction that briefly stood
///   here.** A lane "retracted" this bullet as false after seeing `call_a()` and
///   `call_b()` both print `from_A` under a plain `bin/simple run`. That retraction
///   was itself wrong: plain `run` uses the **JIT**, not the interpreter. Re-run with
///   the engine pinned explicitly, on `fixtures/probe_xmod_collision.spl`:
///
///   ```text
///   SIMPLE_EXECUTION_MODE=interpreter -> XMOD_COLLISION PROBE: ALL PASS
///   SIMPLE_EXECUTION_MODE=jit         -> FAIL b_private / b_public / b_arity
///   ```
///
///   So this bullet is accurate **for the interpreter** and the owner-tag machinery
///   does work there. The paragraph below ("Do not restate a registry policy here from
///   reading one engine") is not boilerplate — it caught a real error, and the error
///   was made by reading the DEFAULT engine without checking which engine that is.
///
/// - **NEW 2026-08-17 — the in-module call is NOT protected under the JIT.** The
///   bullets here previously described codegen as first-import-wins only for the
///   *third-module* caller. It is also first-import-wins for a call made from inside a
///   defining module: `b.call_b()` reaches `a`'s body. Two further measurements:
///   * Not specific to the `_` private-helper convention — a public `who()` collides
///     identically under the JIT.
///   * Not limited to identical signatures. With A's `shared_arity()` taking no
///     parameters and B's taking one, B's own wrapper calls `shared_arity(7)` and
///     reaches A's zero-parameter body: the argument is silently DISCARDED and **no
///     arity error fires**. This is the strongest available proof that the JIT keeps
///     only one definition rather than choosing badly between two.
///
///   Regression fixtures + specs (interpreter arm GREEN, JIT arm RED by design):
///   `test/01_unit/compiler/pipeline/cross_module_symbol_collision_spec.spl`,
///   `test/01_unit/compiler/pipeline/cross_module_collision_detection_spec.spl`,
///   `test/01_unit/compiler/pipeline/fixtures/probe_xmod_collision.spl`.
/// - **Codegen is first-import-wins, not last-write-wins.** Flip the two `use` lines
///   and the surviving definition flips with them, under both the Cranelift JIT and
///   `compile --native` (the two native artifacts differ byte-wise, so the winner is
///   baked in at compile time).
/// - For the third-module caller, **every** engine — interpreter fallback, JIT and
///   native alike — is first-import-wins. That is the shape a spec has: it imports
///   its subject and something else, and defines neither.
///
/// Do not restate a registry policy here from reading one engine. Four divergent
/// policies exist in this tree; the only reliable method is the two-module
/// experiment above, run per engine, with the import order swapped.
///
/// **Scope widened 2026-08-01.** This check used to skip every name that did not
/// start with `_`, and every qualified (`Type.method`) name, on the assumption that
/// only the private per-file helper convention could collide and that "methods are
/// qualified and cannot collide on a bare name". Both halves of that assumption are
/// wrong in the same way:
///
/// - Public free functions live in the *same* flat last-write-wins table as private
///   ones. Nothing about a leading `_` changes how the registry is keyed.
/// - A qualified `Type.method` key is only unique per *type*, not per *module*. Two
///   modules that both define `impl Type` with the same method name produce the same
///   key and clobber each other exactly like the free-function case (the sibling
///   check `find_method_arity_collisions` only sees collisions *within one* impl
///   block, so the cross-module case had no detector at all).
/// - Two same-name overloads in one file (e.g. `expect(value: bool)` alongside
///   `expect(value)`) are the same hazard and are now reported too.
///
/// The consequence of the old narrow scope was that "no collision warning was
/// printed" was routinely read as "nothing collided", when in fact the entire
/// public and method half of the family was unwarned. See
/// `doc/08_tracking/bug/diag_stage_facet_cross_module_collision_under_test_2026-07-06.md`
/// ("Why 'no collision warning was printed' proves nothing").
///
/// **Scope widened again 2026-08-01 (same-signature arm).** The check used to bail
/// out whenever all the colliding definitions had *identical* signatures, under the
/// comment "all identical → harmless under last-write-wins". That reasoning is
/// inverted. Identical signatures are the *most* dangerous case, not the harmless
/// one: one definition silently wins and the others are discarded, and because the
/// signatures agree there is no type error, no arity error and no ambiguity fallback
/// to surface it. The call site is indistinguishable from a correct one. That made
/// the single collision shape undetectable by any other means the single shape that
/// was never reported.
///
/// The concrete damage is a vacuity class, not just a wrong answer: a spec that
/// correctly imports its subject, and whose local copy has already been removed, can
/// still be served by an unrelated module's same-named function and stay green
/// through a sabotage of the file it imports. See
/// `doc/08_tracking/bug/vacuous_spec_census_2026-07-30.md`
/// ("A FOURTH vacuity shape: name-collision hijack").
///
/// The same-signature arm is **warn-only and default-off**, behind
/// `SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1`, because that family is much larger than
/// the differing-signature family and would otherwise bury the original warning.
///
/// Non-breaking diagnostic only. The real fix is to key the registry on
/// (module path, name) rather than on the name alone; until then the workaround is
/// to rename one of the colliding definitions. See bug
/// `compiler_cross_module_private_symbol_collision_2026-06-16`.
/// Render a function signature for collision comparison. `Debug` output is stable
/// within a build; the common `Type` Debug forms are simplified for readability.
fn render_signature(f: &FunctionDef) -> String {
    let render = |t: &Type| -> String {
        format!("{t:?}")
            .replace("Array { element: ", "[")
            .replace(", size: None }", "]")
            .replace("Simple(\"", "")
            .replace("\")", "")
    };
    let params: Vec<String> = f
        .params
        .iter()
        .map(|p| p.ty.as_ref().map(&render).unwrap_or_else(|| "?".to_string()))
        .collect();
    let ret = f.return_type.as_ref().map(&render).unwrap_or_else(|| "()".to_string());
    format!("({})->{ret}", params.join(","))
}

/// Best-effort source-module attribution for a function in the *flattened* module.
///
/// `strip_flattened_import_nodes` stamps every retained imported free function with
/// a synthetic `FLATTEN_MODULE_OWNER_ATTR_PREFIX` attribute carrying its true owning
/// file (see the doc comment on that function). Functions belonging to the entry file
/// itself never pass through that splice and so carry no tag.
fn function_owner_module(f: &FunctionDef) -> &str {
    f.attributes
        .iter()
        .find_map(|a| a.name.strip_prefix(FLATTEN_MODULE_OWNER_ATTR_PREFIX))
        .unwrap_or("<entry file>")
}

/// Env gate for the same-signature half of the collision diagnostic.
///
/// Default: summary only. The same-signature family is far larger than the differing-signature
/// family (every module pair that re-declares an identically-typed helper trips it),
/// so turning it on unconditionally would bury the existing warning under noise on a
/// full test/bootstrap run. Default is therefore a compact one-line summary
/// (`render_same_signature_summary`); `SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1` lists each symbol.
fn same_signature_diag_enabled() -> bool {
    use std::sync::OnceLock;
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var("SIMPLE_DIAG_SAME_SIGNATURE_COLLISION")
            .map(|v| v != "0" && !v.is_empty())
            .unwrap_or(false)
    })
}

/// One-line default report for same-signature cross-module collisions.
///
/// These are the shape no other tool can detect (one definition silently wins,
/// no type/arity error), so they must not be silent by default; but the family is
/// large (hundreds in a full run), so the default is a single compact summary
/// naming up to `LIMIT` symbols. `SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1` prints
/// the full per-symbol listing with owner modules instead.
fn render_same_signature_summary(names: &[String]) -> Option<String> {
    const LIMIT: usize = 12;
    if names.is_empty() {
        return None;
    }
    let shown: Vec<String> = names.iter().take(LIMIT).map(|n| format!("`{n}`")).collect();
    let more = names.len().saturating_sub(LIMIT);
    let tail = if more > 0 { format!(", ... and {more} more") } else { String::new() };
    Some(format!(
        "warning: {} function name(s) have co-compiled definitions across modules with the SAME \
         signature: {}{}; one silently wins and the rest are discarded, so a call may run a \
         different module's body than the one it imported (set \
         SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1 for per-symbol owners). \
         [compiler_cross_module_private_symbol_collision]",
        names.len(),
        shown.join(", "),
        tail,
    ))
}

fn warn_duplicate_private_signatures(module: &Module) {
    use std::collections::HashMap;
    use std::sync::{Mutex, OnceLock};

    let mut by_name: HashMap<&str, Vec<(String, &str)>> = HashMap::new();
    for item in &module.items {
        if let Node::Function(f) = item {
            // Every top-level function participates in the flat registry: private
            // helpers, public free functions, and qualified `Type.method` entries
            // alike. Do NOT reintroduce a `starts_with('_')` / `contains('.')` skip
            // here — that is precisely the blind spot documented above.
            by_name
                .entry(f.name.as_str())
                .or_default()
                .push((render_signature(f), function_owner_module(f)));
        }
    }

    // Warn once per (name, signature-set) per process so a full test/bootstrap run
    // that re-loads the same stdlib does not repeat the same warning thousands of times.
    static WARNED: OnceLock<Mutex<HashSet<String>>> = OnceLock::new();
    let warned = WARNED.get_or_init(|| Mutex::new(HashSet::new()));

    // Same-signature collisions found in this module, listed compactly in ONE summary
    // warning unless `SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1` asks for per-symbol detail.
    let mut samesig_compact: Vec<String> = Vec::new();
    let mut names: Vec<&str> = by_name.keys().copied().collect();
    names.sort();
    for name in names {
        let entries = &by_name[name];
        if entries.len() < 2 {
            continue;
        }
        let sigs: Vec<&String> = entries.iter().map(|(sig, _)| sig).collect();
        let mut distinct: Vec<&String> = sigs.clone();
        distinct.sort();
        distinct.dedup();
        let kind = if name.contains('.') {
            "method"
        } else if name.starts_with('_') {
            "private helper"
        } else {
            "public function"
        };
        if distinct.len() < 2 {
            // ------------------------------------------------------------------
            // SAME-SIGNATURE COLLISION.
            //
            // This arm used to be `continue` with the comment "all identical →
            // harmless under last-write-wins". That is exactly backwards, and it
            // made the *only* collision shape that no other tool can detect the
            // *one* shape that was never reported.
            //
            // Two co-compiled definitions with identical signatures are not
            // harmless: one of them silently wins and the other is discarded.
            // Because the signatures agree, no type error, no arity error and no
            // ambiguity fallback ever fires — the call simply runs a different
            // module's body than the one the caller imported. That is a silent
            // wrong answer, and it is undetectable from the call site.
            //
            // It is also the mechanism behind a whole vacuity class: a spec can
            // correctly import its subject, be green, and still be testing some
            // other module's same-named function. See
            // doc/08_tracking/bug/vacuous_spec_census_2026-07-30.md
            // ("A FOURTH vacuity shape: name-collision hijack").
            //
            // Warn-only and default-off (see `same_signature_diag_enabled`); this
            // is deliberately NOT promoted to an error here.
            // ------------------------------------------------------------------
            let mut owners: Vec<&str> = entries.iter().map(|(_, owner)| *owner).collect();
            owners.sort();
            owners.dedup();
            if owners.len() < 2 {
                // Same file declaring the same signature twice is a plain local
                // redefinition, not a cross-module hijack. Left to the existing
                // same-file overload checks so this diagnostic stays about the
                // cross-module case it was added for.
                continue;
            }
            let key = format!("samesig|{name}|{}|{}", distinct[0], owners.join("|"));
            if let Ok(mut set) = warned.lock() {
                if !set.insert(key) {
                    continue;
                }
            }
            if !same_signature_diag_enabled() {
                samesig_compact.push(name.to_string());
                continue;
            }
            eprintln!(
                "warning: {} `{}` has {} co-compiled definitions across {} modules with the \
                 SAME signature ({}) — one silently wins and the rest are discarded. Because the \
                 signatures agree, no type/arity error and no ambiguity fallback can fire, so a \
                 call resolves to a different module's body than the one it imported: a silent \
                 wrong answer, and the shape that makes an importing spec vacuous. Defined in: \
                 {}. Rename one of the definitions to a unique name. \
                 [compiler_cross_module_private_symbol_collision]",
                kind,
                name,
                entries.len(),
                owners.len(),
                distinct[0],
                owners.join(", "),
            );
            continue;
        }
        let key = format!(
            "{name}|{}",
            distinct.iter().map(|s| s.as_str()).collect::<Vec<_>>().join("|")
        );
        if let Ok(mut set) = warned.lock() {
            if !set.insert(key) {
                continue;
            }
        }
        eprintln!(
            "warning: {} `{}` has {} co-compiled definitions with {} differing \
             signatures ({}); call sites resolve by the caller's import path, else by exact \
             arg-type match (mangled `$dupN` variants), and a call that neither selects is a \
             compile error (owner decision 2026-11-09, no last-definition fallback). Rename the \
             conflicting helper(s) to a unique name. [compiler_cross_module_private_symbol_collision]",
            kind,
            name,
            sigs.len(),
            distinct.len(),
            distinct.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" vs "),
        );
    }

    if let Some(summary) = render_same_signature_summary(&samesig_compact) {
        eprintln!("{summary}");
    }
}

/// Diagnostic: warn when a single `impl` block defines two or more methods that
/// share a bare name but differ in parameter count (arity).
///
/// `warn_duplicate_private_signatures` above used to check only bare top-level
/// free functions, on the documented assumption that "methods are qualified
/// (`Type.method`) and cannot collide". That assumption is false: a real
/// defect (`BeDomNode` with two `static fn element` definitions differing only
/// in arity) showed that same-name methods *within one impl block* collide
/// exactly like the free-function case once dispatch resolves by name — JIT
/// codegen field reads on instances built through the "wrong" arity came back
/// silently empty, while the interpreter was correct. The bug wore four masks
/// (blank pixels, wrong font, unpopulated computed style, unparsed HTML
/// attribute) before the actual cause — two `element` overloads differing
/// only in arity — was found. A 15-line repro reproduces it; renaming one
/// overload fixes it.
///
/// This is a structural AST check over `ImplBlock.methods` (already parsed,
/// impl-block-scoped), not a text/indentation heuristic — it cannot confuse an
/// impl-block-level method with an `extern fn` declared locally inside a
/// method body, because such nested declarations live in the method's `body`
/// statements, never in `ImplBlock.methods`.
///
/// Non-breaking diagnostic only. The fix is to rename one of the colliding
/// overloads to a unique name.
fn warn_method_arity_collisions(module: &Module) {
    for finding in find_method_arity_collisions(module) {
        eprintln!("{}", finding.render());
    }
}

/// Diagnostic: warn when the same `Type.method` key is defined by two or more
/// *different* co-compiled `impl` blocks with differing signatures.
///
/// `find_method_arity_collisions` only looks *inside one* impl block, so the
/// cross-module case — two modules that each write `impl Foo` with a method of the
/// same name — had no detector at all. That key is unique per *type*, not per
/// *module*, so those two definitions land on the same registry slot and clobber
/// each other exactly like the free-function case. This was the method half of the
/// blind spot documented in
/// `doc/08_tracking/bug/diag_stage_facet_cross_module_collision_under_test_2026-07-06.md`.
///
/// Same-arity-but-different-types overloads are included here (the arity check
/// cannot see them). Non-breaking diagnostic only.
fn warn_cross_impl_method_collisions(module: &Module) {
    use std::collections::HashMap;
    use std::sync::{Mutex, OnceLock};

    // (class, method) -> distinct signatures, and how many impl blocks contributed.
    let mut by_key: HashMap<String, Vec<String>> = HashMap::new();
    let mut blocks_for_key: HashMap<String, usize> = HashMap::new();
    for item in &module.items {
        if let Node::Impl(impl_block) = item {
            let class_name = render_target_type(&impl_block.target_type);
            let mut seen_here: HashSet<String> = HashSet::new();
            for method in &impl_block.methods {
                let key = format!("{class_name}.{}", method.name);
                by_key.entry(key.clone()).or_default().push(render_signature(method));
                if seen_here.insert(key.clone()) {
                    *blocks_for_key.entry(key).or_default() += 1;
                }
            }
        }
    }

    static WARNED: OnceLock<Mutex<HashSet<String>>> = OnceLock::new();
    let warned = WARNED.get_or_init(|| Mutex::new(HashSet::new()));

    let mut keys: Vec<&String> = by_key.keys().collect();
    keys.sort();
    for key in keys {
        // Only the cross-impl-block case; same-block overloads are the arity
        // check's territory and would double-report here.
        if blocks_for_key.get(key).copied().unwrap_or(0) < 2 {
            continue;
        }
        let mut distinct: Vec<&String> = by_key[key].iter().collect();
        distinct.sort();
        distinct.dedup();
        if distinct.len() < 2 {
            continue; // identical redefinitions → harmless under last-write-wins
        }
        let sigs = distinct.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" vs ");
        let dedup_key = format!("{key}|{sigs}");
        if let Ok(mut set) = warned.lock() {
            if !set.insert(dedup_key) {
                continue;
            }
        }
        eprintln!(
            "warning: method `{key}` is defined by {} separate co-compiled impl blocks with \
             {} differing signatures ({sigs}); a `Type.method` key is unique per type, not per \
             module, so these share one last-write-wins registry slot and a call may silently \
             dispatch to the wrong body. Rename the conflicting definition(s) or give the types \
             distinct names. [compiler_cross_module_method_collision]",
            blocks_for_key[key],
            distinct.len(),
        );
    }
}

/// One `impl` block method-name whose definitions disagree on arity.
#[derive(Debug, Clone, PartialEq, Eq)]
struct MethodArityCollision {
    class_name: String,
    method_name: String,
    /// Distinct parameter counts seen for this name, ascending.
    arities: Vec<usize>,
}

impl MethodArityCollision {
    fn render(&self) -> String {
        let arities_text = self
            .arities
            .iter()
            .map(|a| a.to_string())
            .collect::<Vec<_>>()
            .join(" vs ");
        format!(
            "warning: class `{}` defines method `{}` {} times in the same impl block with \
             differing arities ({arities_text} parameters); methods resolve by bare name within \
             an impl block, so JIT dispatch may silently resolve a call to the wrong overload — \
             field reads on instances built through the wrong arity can come back empty/corrupt \
             with no error. Rename the conflicting overload(s) to a unique name. \
             [compiler_impl_block_method_arity_collision]",
            self.class_name,
            self.method_name,
            self.arities.len(),
        )
    }
}

fn render_target_type(ty: &Type) -> String {
    match ty {
        Type::Simple(name) => name.clone(),
        Type::Generic { name, .. } => name.clone(),
        other => format!("{other:?}"),
    }
}

/// Scan every `impl` block in `module` for same-name methods that differ in arity.
/// Pure/testable core of `warn_method_arity_collisions` — see that function's doc
/// comment for the motivating defect and the rationale for checking
/// `ImplBlock.methods` structurally rather than via text scanning.
fn find_method_arity_collisions(module: &Module) -> Vec<MethodArityCollision> {
    let mut findings = Vec::new();
    for item in &module.items {
        if let Node::Impl(impl_block) = item {
            findings.extend(find_method_arity_collisions_in_impl(impl_block));
        }
    }
    findings
}

fn find_method_arity_collisions_in_impl(impl_block: &ImplBlock) -> Vec<MethodArityCollision> {
    use std::collections::HashMap;

    let class_name = render_target_type(&impl_block.target_type);

    // name -> distinct arities seen, in first-seen order.
    let mut arities_by_name: HashMap<&str, Vec<usize>> = HashMap::new();
    for method in &impl_block.methods {
        let arity = method.params.len();
        let seen = arities_by_name.entry(method.name.as_str()).or_default();
        if !seen.contains(&arity) {
            seen.push(arity);
        }
    }

    let mut names: Vec<&str> = arities_by_name.keys().copied().collect();
    names.sort();

    let mut findings = Vec::new();
    for name in names {
        let arities = &arities_by_name[name];
        if arities.len() < 2 {
            continue; // only one arity present -> not the collision this check targets
        }
        let mut sorted_arities = arities.clone();
        sorted_arities.sort_unstable();
        findings.push(MethodArityCollision {
            class_name: class_name.clone(),
            method_name: name.to_string(),
            arities: sorted_arities,
        });
    }
    findings
}

/// Load module with imports and validate imported function effects against capabilities.
///
/// If `importing_capabilities` is Some, validates that imported functions have effects
/// compatible with the importing module's capabilities.
pub fn load_module_with_imports_validated(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    importing_capabilities: Option<&[Capability]>,
) -> Result<Module, CompileError> {
    load_module_with_imports_internal(
        path,
        visited,
        importing_capabilities,
        true,
        simple_common::target::TargetArch::host(),
    )
}

/// Collect resolved imported module file paths in dependency-first order.
///
/// This is used by SMF execution paths that must preload imported modules before
/// loading the entry artifact. The returned paths exclude the entry file itself.
pub fn collect_imported_module_paths(path: &Path) -> Result<Vec<PathBuf>, CompileError> {
    let mut visited = HashSet::new();
    let mut collected = Vec::new();
    collect_imported_module_paths_internal(path, &mut visited, &mut collected)?;
    Ok(collected)
}

pub fn collect_direct_imported_module_paths(path: &Path) -> Result<Vec<PathBuf>, CompileError> {
    let path = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let mut source = fs::read_to_string(&path).map_err(|e| CompileError::Io(format!("Cannot read {:?}: {e}", path)))?;
    if source.contains('\r') {
        source = source.replace('\r', "");
    }

    source =
        crate::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(&source, simple_common::target::TargetArch::host());
    let mut parser = simple_parser::Parser::new(&source);
    let mut module = parser
        .parse()
        .map_err(|e| CompileError::Parse(format!("in {}: {e}", crate::display_path::display_path(&path))))?;
    crate::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(&mut module);
    display_parser_hints(&parser, &source, &path);

    let base_dir = path.parent().unwrap_or(Path::new("."));
    let mut collected = Vec::new();

    for item in module.items {
        match item {
            Node::UseStmt(use_stmt) => {
                collect_use_stmt_direct_paths(&use_stmt, base_dir, &mut collected)?;
            }
            Node::ExportUseStmt(export_use) => {
                if export_use.path.segments.is_empty() {
                    continue;
                }
                let temp_use = UseStmt {
                    span: export_use.span,
                    path: export_use.path,
                    target: export_use.target,
                    is_type_only: false,
                    is_lazy: false,
                    attributes: export_use.attributes,
                };
                collect_use_stmt_direct_paths(&temp_use, base_dir, &mut collected)?;
            }
            _ => {}
        }
    }

    Ok(collected)
}

fn collect_imported_module_paths_internal(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    collected: &mut Vec<PathBuf>,
) -> Result<(), CompileError> {
    let path = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    if !visited.insert(path.clone()) {
        return Ok(());
    }

    let mut source = fs::read_to_string(&path).map_err(|e| CompileError::Io(format!("Cannot read {:?}: {e}", path)))?;
    if source.contains('\r') {
        source = source.replace('\r', "");
    }

    source =
        crate::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(&source, simple_common::target::TargetArch::host());
    let mut parser = simple_parser::Parser::new(&source);
    let mut module = parser
        .parse()
        .map_err(|e| CompileError::Parse(format!("in {}: {e}", crate::display_path::display_path(&path))))?;
    crate::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(&mut module);
    display_parser_hints(&parser, &source, &path);

    let base_dir = path.parent().unwrap_or(Path::new("."));

    for item in module.items {
        match item {
            Node::UseStmt(use_stmt) => {
                collect_use_stmt_paths(&use_stmt, base_dir, visited, collected)?;
            }
            Node::ExportUseStmt(export_use) => {
                if export_use.path.segments.is_empty() {
                    continue;
                }
                let temp_use = UseStmt {
                    span: export_use.span,
                    path: export_use.path,
                    target: export_use.target,
                    is_type_only: false,
                    is_lazy: false,
                    attributes: export_use.attributes,
                };
                collect_use_stmt_paths(&temp_use, base_dir, visited, collected)?;
            }
            _ => {}
        }
    }

    Ok(())
}

fn collect_use_stmt_paths(
    use_stmt: &UseStmt,
    base_dir: &Path,
    visited: &mut HashSet<PathBuf>,
    collected: &mut Vec<PathBuf>,
) -> Result<(), CompileError> {
    let Some(resolved) = resolve_use_to_path(use_stmt, base_dir) else {
        return Ok(());
    };

    let mut preload_path = resolved.clone();
    if let Some(package_module) = sibling_package_module_path(&resolved) {
        preload_path = package_module;
    }

    collect_imported_module_paths_internal(&preload_path, visited, collected)?;
    if !collected.contains(&preload_path) {
        collected.push(preload_path.clone());
    }

    if resolved.file_name().is_some_and(|name| name == "__init__.spl") {
        for sibling in collect_matching_package_sibling_paths(&resolved, use_stmt)? {
            collect_imported_module_paths_internal(&sibling, visited, collected)?;
            if !collected.contains(&sibling) {
                collected.push(sibling);
            }
        }
    }

    Ok(())
}

fn collect_use_stmt_direct_paths(
    use_stmt: &UseStmt,
    base_dir: &Path,
    collected: &mut Vec<PathBuf>,
) -> Result<(), CompileError> {
    let Some(resolved) = resolve_use_to_path(use_stmt, base_dir) else {
        return Ok(());
    };

    let mut preload_path = resolved.clone();
    if let Some(package_module) = sibling_package_module_path(&resolved) {
        preload_path = package_module;
    }

    if !collected.contains(&preload_path) {
        collected.push(preload_path);
    }

    if resolved.file_name().is_some_and(|name| name == "__init__.spl") {
        for sibling in collect_matching_package_sibling_paths(&resolved, use_stmt)? {
            if !collected.contains(&sibling) {
                collected.push(sibling);
            }
        }
    }

    Ok(())
}

fn sibling_package_module_path(resolved: &Path) -> Option<PathBuf> {
    if resolved.file_name().is_none_or(|name| name != "__init__.spl") {
        return None;
    }
    let package_dir = resolved.parent()?;
    let package_name = package_dir.file_name()?.to_str()?;
    let candidate = package_dir.with_file_name(format!("{package_name}.spl"));
    if p_exists(&candidate) && p_is_file(&candidate) {
        Some(candidate)
    } else {
        None
    }
}

thread_local! {
    /// [`collect_matching_package_sibling_paths`] per package `__init__.spl`
    /// and requested names: the JIT lane's `use lazy` scan and the eager load
    /// both ask, each listing the directory and reading every sibling. Per
    /// process, dropped by [`clear_module_source_text_cache`].
    static PACKAGE_SIBLING_PATHS: RefCell<HashMap<(PathBuf, Vec<String>), Vec<PathBuf>>> = RefCell::new(HashMap::new());
}

fn collect_matching_package_sibling_paths(
    package_init_path: &Path,
    use_stmt: &UseStmt,
) -> Result<Vec<PathBuf>, CompileError> {
    let Some(package_dir) = package_init_path.parent() else {
        return Ok(Vec::new());
    };
    record_scan_dir_dep(package_dir, true);

    let mut requested_names = Vec::new();
    requested_import_names(&use_stmt.target, &mut requested_names);
    let key = (package_init_path.to_path_buf(), requested_names);
    if let Some(hit) = PACKAGE_SIBLING_PATHS.with(|c| c.borrow().get(&key).cloned()) {
        return Ok(hit);
    }
    let requested_names = &key.1;

    let mut sibling_files: Vec<PathBuf> = match fs::read_dir(package_dir) {
        Ok(entries) => entries
            .filter_map(|entry| entry.ok().map(|e| e.path()))
            .filter(|path| {
                path.extension().is_some_and(|ext| ext == "spl")
                    && path
                        .file_name()
                        .is_some_and(|name| name != "__init__.spl" && name != "mod_stub.spl")
                    && p_is_file(&path)
                    && file_might_define_requested_symbol(path, requested_names)
            })
            .collect(),
        Err(e) => {
            return Err(CompileError::Io(format!(
                "Cannot read package directory {:?}: {}",
                package_dir, e
            )))
        }
    };

    sibling_files.sort();
    PACKAGE_SIBLING_PATHS.with(|c| c.borrow_mut().insert(key, sibling_files.clone()));
    Ok(sibling_files)
}

thread_local! {
    /// Physical-file source cache for `load_module_with_imports_internal`,
    /// keyed by the canonicalized path -- the same key this function already
    /// computes for `visited`.
    ///
    /// The `visited`-based de-dup a few lines below only short-circuits when
    /// `flatten_imports` is true; for a non-flattened `use` (the common case
    /// for a plain member import, not a glob/nested-flatten) every call falls
    /// straight through to a fresh `fs::read_to_string`, with no memo at all.
    /// A package `__init__.spl` imported by many sibling submodules is
    /// therefore re-read from disk once per submodule that imports it, not
    /// once per process. Measured on `simple lint <2-line file>`
    /// (SIMPLE_EXECUTION_MODE=interpret): `fix/rules/impl_/__init__.spl`
    /// opened 28 times through THIS call site (28 -> 2 after this fix -- the
    /// residual 2 is a DIFFERENT, cross-lane duplication: one open per path
    /// SPELLING of a symlinked directory, `src/compiler/90.tools/...` via
    /// this function vs `src/compiler/tools/...` -- `tools` is a symlink to
    /// `90.tools` -- via `module_cache::shared_source`'s independent
    /// cross-lane cache; not fixed here, see the bug record below).
    /// `variants/__init__.spl` opened 76 times via an entirely different,
    /// unrelated call site (`var_overlay::compute_var_roots`, in the
    /// interpreter's own module resolver) that already has its own
    /// process-level memo (`VAR_ROOTS_CACHE`) on `origin/main` -- the
    /// DEPLOYED seed binary measured against simply predates that memo; see
    /// doc/08_tracking/bug/deployed_seed_binary_missing_var_roots_cache_fix_2026-09-13.md.
    /// Full attribution, including the residual-2 backtrace:
    /// doc/08_tracking/bug/pipeline_module_loader_reads_unflattened_import_source_every_call_2026-09-13.md.
    ///
    /// This cache only replaces the disk READ (CRLF-normalized raw text,
    /// before the per-call `target_arch` cfg-strip and the `SIMPLE_BOOTSTRAP`
    /// textual leniency rewrite below, both of which stay per-call so a
    /// process that loads the same file for two different `target_arch`
    /// values still gets a correct, per-arch-stripped result). It does not
    /// cache the parsed `Module` or the capability-validated return value, so
    /// behaviour for `flatten_imports=false` revisits is unchanged: a real,
    /// non-empty `Module` is still parsed and returned every call.
    ///
    /// Stamp policy: none, per process -- the same policy `VAR_ROOTS_CACHE`
    /// (`module_resolver/var_overlay.rs`) and `PARSED_SOURCE_CACHE`
    /// (`module_cache.rs`) already use. Dropped by `clear_module_cache()` /
    /// `clear_module_cache_selective()` (`module_cache.rs`), right next to
    /// `clear_parsed_source_cache()`, so a caller that already resets module
    /// state for a fresh file also drops this memo. As of this change the
    /// only callers found (`grep -rn clear_module_cache`) are `#[cfg(test)]`
    /// fixtures within this crate's own test suite -- `mem_trace.rs` records
    /// that `lint` and `native-build` never reach `clear_module_cache` today,
    /// so this wiring currently protects the test harness, not a live
    /// MCP/LSP staleness path. It is still the right boundary to hook: any
    /// future long-lived caller (a `Compiler` reused across a multi-file
    /// `native-build`, an MCP/LSP session) that adopts the existing
    /// `clear_module_cache*` convention gets this cache invalidated for free,
    /// the same way it already gets `PARSED_SOURCE_CACHE` and
    /// `PROBE_SOURCE_CACHE` invalidated. A short-lived one-shot process
    /// (`simple lint <file>`, `simple run <file>`) never calls
    /// `clear_module_cache` and behaves exactly as if this cache did not
    /// exist.
    static MODULE_SOURCE_TEXT_CACHE: RefCell<HashMap<PathBuf, Rc<str>>> = RefCell::new(HashMap::new());
}

/// Clear the module-source-text cache. Mirrors
/// `clear_pipeline_dir_listing_cache` above: long-lived processes that reset
/// module state must also drop this memo so an edited file is re-read, not
/// served stale.
pub fn clear_module_source_text_cache() {
    MODULE_SOURCE_TEXT_CACHE.with(|c| c.borrow_mut().clear());
    PACKAGE_BARE_EXPORT_DEFINERS.with(|c| c.borrow_mut().clear());
    PACKAGE_SIBLING_PATHS.with(|c| c.borrow_mut().clear());
}

/// Read `path` (already canonicalized by the caller) once per process,
/// CRLF-normalized. See `MODULE_SOURCE_TEXT_CACHE`.
fn read_module_source_text_cached(path: &Path) -> Result<String, CompileError> {
    if let Some(hit) = MODULE_SOURCE_TEXT_CACHE.with(|c| c.borrow().get(path).cloned()) {
        return Ok(hit.to_string());
    }
    let source = read_module_source_text_uncached(path)?;
    let cached: Rc<str> = Rc::from(source.as_str());
    MODULE_SOURCE_TEXT_CACHE.with(|c| {
        c.borrow_mut().insert(path.to_path_buf(), cached);
    });
    Ok(source)
}

/// The cached text of `path`, or a fresh read that is not cached: for readers
/// (the lazy-tree scan, symbol sniffing) whose files may never be loaded, so
/// that they do not pin text for the rest of the process.
fn peek_module_source_text(path: &Path) -> Result<Rc<str>, CompileError> {
    match MODULE_SOURCE_TEXT_CACHE.with(|c| c.borrow().get(path).cloned()) {
        Some(hit) => Ok(hit),
        None => read_module_source_text_uncached(path).map(Rc::from),
    }
}

/// `path`'s text, CRLF-normalized.
fn read_module_source_text_uncached(path: &Path) -> Result<String, CompileError> {
    let mut source = fs::read_to_string(path).map_err(|e| CompileError::Io(format!("Cannot read {:?}: {e}", path)))?;
    // Normalize CRLF → LF so indentation-sensitive parsing works on all platforms
    if source.contains('\r') {
        source = source.replace('\r', "");
    }
    Ok(source)
}

fn load_module_with_imports_internal(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    importing_capabilities: Option<&[Capability]>,
    flatten_imports: bool,
    target_arch: simple_common::target::TargetArch,
) -> Result<Module, CompileError> {
    load_module_with_imports_internal_opt(path, visited, importing_capabilities, flatten_imports, target_arch, false)
}

fn load_module_with_imports_internal_opt(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    importing_capabilities: Option<&[Capability]>,
    flatten_imports: bool,
    target_arch: simple_common::target::TargetArch,
    strip_self: bool,
) -> Result<Module, CompileError> {
    let _resolve_scope = ResolveUseCacheScope::enter();
    let path = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    if flatten_imports && !visited.insert(path.clone()) {
        return Ok(Module {
            name: None,
            items: Vec::new(),
        });
    }

    let mut source = read_module_source_text_cached(&path)?;
    let raw_source = (target_arch == simple_common::target::TargetArch::host()).then(|| source.clone());

    // Bootstrap leniency: older sources use optional `text?` types which the
    // current parser treats as a bare identifier. During early bootstrap we
    // normalize them to `text` so type checking succeeds. Guarded by env to
    // avoid affecting normal builds.
    //
    // FALLBACK-ONLY (2026-07-30): the normalization is TEXTUAL — its
    // `strip_optionals` step deletes `?` before whitespace/delimiters, which
    // also deleted every try-operator from VALID modern sources
    // (`val h = f(x)?` matches the `"?\n"` pattern), silently turning `?`
    // into a no-op whenever SIMPLE_BOOTSTRAP=1 was set. That env var is
    // routinely set just to suppress the seed banner, so the corruption was
    // widespread and engine-independent (the JIT then did arithmetic on the
    // un-unwrapped enum pointer; the interpreter mis-typed it). Parse the
    // pristine source FIRST and only fall back to the legacy normalization
    // when the pristine parse fails — a source that parses cleanly is never
    // rewritten.
    source = crate::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(&source, target_arch);
    if std::env::var("SIMPLE_BOOTSTRAP").as_deref() == Ok("1") {
        // Probe-parse the pristine source (throwaway parser); only a source
        // the current parser genuinely cannot handle gets the legacy
        // rewrite. The extra parse only happens in bootstrap mode.
        if simple_parser::Parser::new(&source).parse().is_err() {
            let mut lenient = source.replace("text?", "text");
            lenient = strip_optionals(lenient);
            source = lenient;
        }
    }
    // The JIT lane's eager reload after a deferring pass reuses the parse that
    // pass made of this module (its hints were printed then).
    let reused = raw_source
        .as_deref()
        .filter(|_| REUSE_DEFERRED_PASS_PARSES.with(|set| set.borrow().contains(&path)))
        .and_then(|raw| crate::interpreter::shared_source_reuse(&path, raw, &source));
    let mut parser = None;
    let mut module = match reused {
        Some(module) => module,
        None => {
            let module = parser
                .insert(simple_parser::Parser::new(&source))
                .parse()
                .map_err(|e| CompileError::Parse(format!("in {}: {e}", crate::display_path::display_path(&path))))?;
            // Hand this parse to the cross-lane cache so HIR import loading does not
            // parse the same file again (375 second parses on the web renderer).
            if let Some(raw) = raw_source {
                crate::interpreter::shared_source_seed(&path, raw, &source, &module);
            }
            module
        }
    };
    if DEFER_ONLY_UNNAMED_LAZY_IMPORTS.with(std::cell::Cell::get) {
        DEFERRED_PASS_PARSES.with(|set| set.borrow_mut().insert(path.clone()));
    }
    crate::pipeline::cfg_strip::strip_inactive_cfg_arch_fns(&mut module, target_arch);
    // Private fn names must be known before any importer's flattened top-level
    // initializer runs, and to the JIT lane, which never runs the interpreter
    // loader at all.
    crate::interpreter::interpreter_module::register_module_private_fns(&path, &module.items);

    // Closures capture enclosing locals by value and are read-only
    // (.claude/rules/language.md:22, owner ruling 2026-09-27): a nested fn or
    // lambda assigning an enclosing local used to lose the write silently.
    // Reject it for every loaded module (entry and imports) so the loss is loud.
    reject_captured_local_writes(&module, &path)?;
    // One file, before its imports are flattened into it: here every item of
    // the list belongs to this module.
    if let Some(message) = crate::impl_duplicate_check::find_duplicate_top_level_decl(&module.items) {
        return Err(CompileError::semantic(format!(
            "{}: {message}",
            crate::display_path::display_path(&path)
        )));
    }
    if parser.is_some() {
        super::inexact_array_literal::report(&module, &source, &path);
    }

    // Auto-import std.shell.* for .shs files before bare-assignment / glob analysis
    if path.extension().and_then(|e| e.to_str()) == Some("shs") {
        use simple_parser::ast::{UseStmt, ModulePath, ImportTarget};
        use simple_parser::token::Span;
        let shell_import = Node::UseStmt(UseStmt {
            span: Span::new(0, 0, 0, 0),
            path: ModulePath::new(vec!["std".to_string(), "shell".to_string()]),
            target: ImportTarget::Glob,
            is_type_only: false,
            is_lazy: false,
            attributes: vec![],
        });
        module.items.insert(0, shell_import);
    }

    let entry_immutable_pattern = importing_capabilities.is_none();
    if has_candidate_bare_top_level_assignment(&module.items, entry_immutable_pattern) {
        let glob_bound =
            collect_glob_import_bindings(&module.items, path.parent().unwrap_or(Path::new(".")), &path);
        declare_bare_top_level_assignments_with_options(&mut module.items, &glob_bound, entry_immutable_pattern);
    }

    // Display error hints (warnings, etc.) from parser
    if let Some(parser) = &parser {
        display_parser_hints(parser, &source, &path);
    }

    // Auto-import `Set` (`std.nogc_sync_mut.src.set.{Set}`) when a module
    // uses `s{...}` (lowered at parse time to `Set.from([...])`) or `Set`
    // without declaring or explicitly importing `Set`.
    if source.contains("Set") || source.contains("s{") {
        maybe_inject_auto_set_import(&mut module, path.parent().unwrap_or(Path::new(".")), Some(&path));
    }

    // Extract this module's capabilities for passing to child imports
    let this_caps = extract_module_capabilities(&module);
    let effective_caps = importing_capabilities.or(this_caps.as_deref()).unwrap_or(&[]);

    let strip_owner_path = strip_self.then(|| normalize_path_key(&path));
    let strip_owner_name = strip_owner_path
        .as_ref()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_default();
    let strip_owner_marker = strip_self
        .then(|| format!("{FLATTEN_GLOBAL_OWNER_MARKER_PREFIX}{strip_owner_name}"))
        .unwrap_or_default();
    let strip_stmt_marker = strip_self
        .then(|| format!("{FLATTEN_STATEMENT_OWNER_MARKER_PREFIX}{strip_owner_name}"))
        .unwrap_or_default();
    let strip_bare_export_definers = if strip_self {
        package_bare_export_definers(&path, &module.items)
    } else {
        None
    };

    let mut items = Vec::new();
    for item in module.items {
        if let Node::UseStmt(use_stmt) = &item {
            if defer_lazy_import(use_stmt, &path) {
                // Interpreter lane: keep the bare `use lazy`; the target is
                // neither resolved nor parsed until first use. JIT lane: log
                // what it would have brought in, for the reload guard.
                if DEFER_ONLY_UNNAMED_LAZY_IMPORTS.with(std::cell::Cell::get) {
                    let binding_names: Vec<String> = lazy_binding_names(use_stmt)
                        .map(|names| names.into_iter().map(str::to_string).collect())
                        .unwrap_or_default();
                    if !binding_names.is_empty() {
                        DEFERRED_LAZY_NAMES.with(|log| log.borrow_mut().extend(binding_names.iter().cloned()));
                    }
                    let dir = path.parent().unwrap_or(Path::new(".")).to_path_buf();
                    let key = deferred_lazy_key(&path, use_stmt);
                    DEFERRED_LAZY_TARGETS.with(|log| {
                        log.borrow_mut().push(DeferredLazyEntry {
                            key,
                            use_stmt: use_stmt.clone(),
                            dir,
                            binding_names,
                        })
                    });
                }
                if !strip_self {
                    items.push(item);
                }
                continue;
            }
            if let Some(resolved) = resolve_use_to_path(use_stmt, path.parent().unwrap_or(Path::new("."))) {
                if !flatten_imports {
                    crate::interpreter::interpreter_module::check_unprovided_use_in_resolved_module(use_stmt, &path, &resolved)?;
                }
                if flatten_imports {
                    let flatten_this_import = should_flatten_import(use_stmt, &source, &resolved, path.parent().unwrap_or(Path::new(".")));
                    let mut imported = load_module_with_imports_internal_opt(
                        &resolved,
                        visited,
                        Some(effective_caps),
                        flatten_this_import,
                        target_arch,
                        flatten_this_import,
                    )?;
                    crate::interpreter::interpreter_module::check_unprovided_use_in_resolved_module(use_stmt, &path, &resolved)?;
                    if flatten_this_import && resolved.file_name().is_some_and(|name| name == "__init__.spl") {
                        imported.items.extend(load_matching_package_siblings(
                            &resolved,
                            use_stmt,
                            visited,
                            Some(effective_caps),
                            target_arch,
                        )?);
                    }

                    // Validate imported functions against our capabilities
                    if !effective_caps.is_empty() {
                        let func_effects = extract_function_effects(&imported);
                        for (func_name, effects) in func_effects {
                            if let Some(err) = check_import_compatibility(&func_name, &effects, effective_caps) {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::UNSUPPORTED_FEATURE)
                                    .with_help(format!(
                                        "Function `{}` uses effects not allowed by module capabilities",
                                        func_name
                                    ));
                                return Err(CompileError::semantic_with_context(err, ctx));
                            }
                        }
                    }

                    // Add imported items for flattened access (already stripped when flatten_this_import)
                    if flatten_this_import {
                        items.extend(imported.items);
                    }
                }
                if strip_self {
                    append_flattened_import_binding_markers(&mut items, use_stmt, &path, &strip_owner_name, false);
                } else {
                    // ALSO keep the UseStmt so evaluate_module can create the module binding
                    items.push(item);
                }
                continue;
            }
        } else if let Node::ExportUseStmt(export_use) = &item {
            if export_use.path.segments.is_empty() {
                if strip_self {
                    if let Some(definers) = &strip_bare_export_definers {
                        append_package_bare_export_binding_markers(&mut items, export_use, definers, &strip_owner_name);
                    }
                } else {
                    items.push(item);
                }
                continue;
            }
            let temp_use = UseStmt {
                span: export_use.span,
                path: export_use.path.clone(),
                target: export_use.target.clone(),
                is_type_only: false,
                is_lazy: false,
                attributes: export_use.attributes.clone(),
            };
            if let Some(resolved) = resolve_use_to_path(&temp_use, path.parent().unwrap_or(Path::new("."))) {
                if flatten_imports {
                    let flatten_this_import = should_flatten_import(&temp_use, &source, &resolved, path.parent().unwrap_or(Path::new(".")));
                    let mut imported = load_module_with_imports_internal_opt(
                        &resolved,
                        visited,
                        Some(effective_caps),
                        flatten_this_import,
                        target_arch,
                        flatten_this_import,
                    )?;
                    if flatten_this_import && resolved.file_name().is_some_and(|name| name == "__init__.spl") {
                        imported.items.extend(load_matching_package_siblings(
                            &resolved,
                            &temp_use,
                            visited,
                            Some(effective_caps),
                            target_arch,
                        )?);
                    }

                    if !effective_caps.is_empty() {
                        let func_effects = extract_function_effects(&imported);
                        for (func_name, effects) in func_effects {
                            if let Some(err) = check_import_compatibility(&func_name, &effects, effective_caps) {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::UNSUPPORTED_FEATURE)
                                    .with_help(format!(
                                        "Function `{}` uses effects not allowed by module capabilities",
                                        func_name
                                    ));
                                return Err(CompileError::semantic_with_context(err, ctx));
                            }
                        }
                    }

                    if flatten_this_import {
                        items.extend(imported.items);
                    }
                }
                if strip_self {
                    append_flattened_import_binding_markers(&mut items, &temp_use, &path, &strip_owner_name, true);
                } else {
                    items.push(item);
                }
                continue;
            }
        } else if let Node::CommonUseStmt(common_use) = &item {
            let temp_use = UseStmt {
                span: common_use.span,
                path: common_use.path.clone(),
                target: common_use.target.clone(),
                is_type_only: false,
                is_lazy: false,
                attributes: vec![],
            };
            if let Some(resolved) = resolve_use_to_path(&temp_use, path.parent().unwrap_or(Path::new("."))) {
                if flatten_imports {
                    let flatten_this_import = should_flatten_import(&temp_use, &source, &resolved, path.parent().unwrap_or(Path::new(".")));
                    let mut imported = load_module_with_imports_internal_opt(
                        &resolved,
                        visited,
                        Some(effective_caps),
                        flatten_this_import,
                        target_arch,
                        flatten_this_import,
                    )?;
                    if flatten_this_import && resolved.file_name().is_some_and(|name| name == "__init__.spl") {
                        imported.items.extend(load_matching_package_siblings(
                            &resolved,
                            &temp_use,
                            visited,
                            Some(effective_caps),
                            target_arch,
                        )?);
                    }

                    if !effective_caps.is_empty() {
                        let func_effects = extract_function_effects(&imported);
                        for (func_name, effects) in func_effects {
                            if let Some(err) = check_import_compatibility(&func_name, &effects, effective_caps) {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::UNSUPPORTED_FEATURE)
                                    .with_help(format!(
                                        "Function `{}` uses effects not allowed by module capabilities",
                                        func_name
                                    ));
                                return Err(CompileError::semantic_with_context(err, ctx));
                            }
                        }
                    }

                    if flatten_this_import {
                        items.extend(imported.items);
                    }
                }
                if !strip_self {
                    items.push(item);
                }
                continue;
            }
        } else if let Node::MultiUse(multi_use) = &item {
            for (module_path, target) in &multi_use.imports {
                let temp_use = UseStmt {
                    span: multi_use.span,
                    path: module_path.clone(),
                    target: target.clone(),
                    is_type_only: multi_use.is_type_only,
                    is_lazy: false,
                    attributes: multi_use.attributes.clone(),
                };
                if let Some(resolved) = resolve_use_to_path(&temp_use, path.parent().unwrap_or(Path::new("."))) {
                    if flatten_imports {
                        let flatten_this_import = should_flatten_import(&temp_use, &source, &resolved, path.parent().unwrap_or(Path::new(".")));
                        let mut imported = load_module_with_imports_internal_opt(
                            &resolved,
                            visited,
                            Some(effective_caps),
                            flatten_this_import,
                            target_arch,
                            flatten_this_import,
                        )?;
                        if flatten_this_import && resolved.file_name().is_some_and(|name| name == "__init__.spl") {
                            imported.items.extend(load_matching_package_siblings(
                                &resolved,
                                &temp_use,
                                visited,
                                Some(effective_caps),
                                target_arch,
                            )?);
                        }

                        if !effective_caps.is_empty() {
                            let func_effects = extract_function_effects(&imported);
                            for (func_name, effects) in func_effects {
                                if let Some(err) = check_import_compatibility(&func_name, &effects, effective_caps) {
                                    let ctx =
                                        ErrorContext::new()
                                            .with_code(codes::UNSUPPORTED_FEATURE)
                                            .with_help(format!(
                                                "Function `{}` uses effects not allowed by module capabilities",
                                                func_name
                                            ));
                                    return Err(CompileError::semantic_with_context(err, ctx));
                                }
                            }
                        }

                        if flatten_this_import {
                            items.extend(imported.items);
                        }
                    }
                }
            }
            if !strip_self {
                items.push(item);
            }
            continue;
        }
        if strip_self {
            let ctx = StripContext {
                owner_name: &strip_owner_name,
                owner_marker_name: &strip_owner_marker,
                statement_marker_name: &strip_stmt_marker,
            };
            let mut next_global = false;
            let mut next_stmt = false;
            match item {
                Node::UseStmt(use_stmt) => {
                    if !defer_lazy_import(&use_stmt, &path) {
                        append_flattened_import_binding_markers(&mut items, &use_stmt, &path, &strip_owner_name, false);
                    }
                }
                Node::ExportUseStmt(export_use) => {
                    if !export_use.path.segments.is_empty() {
                        let reexport_as_use = UseStmt {
                            span: export_use.span,
                            path: export_use.path,
                            target: export_use.target,
                            is_type_only: false,
                            is_lazy: false,
                            attributes: export_use.attributes,
                        };
                        append_flattened_import_binding_markers(&mut items, &reexport_as_use, &path, &strip_owner_name, true);
                    }
                }
                other => push_stripped_own_node(&mut items, other, &ctx, &mut next_global, &mut next_stmt),
            }
        } else {
            items.push(item);
        }
    }

    Ok(Module {
        name: module.name,
        items,
    })
}

/// Resolve a simple `use` path to a sibling `.spl` file.
/// Also checks stdlib location if sibling resolution fails.
// Per-load memo for `resolve_use_to_path`.
//
// One `load_module_with_imports*` call resolves the same `use` from the same
// directory many times: once while flattening, again in
// `strip_flattened_import_nodes` for the binding markers, and again for every
// importer in that directory. Each resolution walks search roots, numbered
// layer dirs and stdlib fallbacks (~9% of an interpreted `simple test` startup
// in `sample`). The memo lives only while the OUTERMOST load call runs: no
// Simple code executes during flattening, so cwd, env and the filesystem the
// resolver reads cannot change under it, and the answer is the one the
// uncached resolver would give. `use std.ffi...` is never memoized, so its
// deprecation warning still prints on every resolution.
type ResolveUseKey = (PathBuf, Vec<String>, String);

thread_local! {
    static RESOLVE_USE_CACHE: RefCell<Option<HashMap<ResolveUseKey, (Option<(PathBuf, bool)>, Rc<ScanDeps>)>>> =
        const { RefCell::new(None) };
    static RESOLVE_USE_CACHE_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// See [`resolve_from_stdlib_root`]; lives exactly as long as `RESOLVE_USE_CACHE`.
    static STDLIB_ROOT_CACHE: RefCell<Option<HashMap<ResolveUseKey, (Option<PathBuf>, Rc<ScanDeps>)>>> =
        const { RefCell::new(None) };
    /// Per-scan directory listing hash memo (#915); lives as long as `RESOLVE_USE_CACHE`.
    static DIR_HASH_CACHE: RefCell<Option<HashMap<(PathBuf, bool), u64>>> = const { RefCell::new(None) };
}

struct ResolveUseCacheScope;

impl ResolveUseCacheScope {
    fn enter() -> Self {
        RESOLVE_USE_CACHE_DEPTH.with(|depth| {
            if depth.get() == 0 {
                RESOLVE_USE_CACHE.with(|cache| *cache.borrow_mut() = Some(HashMap::new()));
                STDLIB_ROOT_CACHE.with(|cache| *cache.borrow_mut() = Some(HashMap::new()));
                DIR_HASH_CACHE.with(|cache| *cache.borrow_mut() = Some(HashMap::new()));
            }
            depth.set(depth.get() + 1);
        });
        ResolveUseCacheScope
    }
}

impl Drop for ResolveUseCacheScope {
    fn drop(&mut self) {
        RESOLVE_USE_CACHE_DEPTH.with(|depth| {
            depth.set(depth.get() - 1);
            if depth.get() == 0 {
                RESOLVE_USE_CACHE.with(|cache| *cache.borrow_mut() = None);
                STDLIB_ROOT_CACHE.with(|cache| *cache.borrow_mut() = None);
                DIR_HASH_CACHE.with(|cache| *cache.borrow_mut() = None);
            }
        });
    }
}

fn resolve_use_to_path(use_stmt: &UseStmt, base: &Path) -> Option<PathBuf> {
    resolve_use_to_path_and_kind(use_stmt, base).map(|(path, _)| path)
}

/// `resolve_use_to_path` plus whether a `Single`/`Aliased` target names a
/// SYMBOL of the resolved module (`use a.b.x`, `x` declared in `a/b.spl`)
/// rather than a module file (`use a.b`). Always `false` for `Group`/`Glob`.
fn resolve_use_to_path_and_kind(use_stmt: &UseStmt, base: &Path) -> Option<(PathBuf, bool)> {
    let segments = &use_stmt.path.segments;
    let deprecated_ffi = segments.iter().filter(|s| s.as_str() != "crate" && s.as_str() != "self" && s.as_str() != ".").take(2).map(|s| s.as_str()).eq(["std", "ffi"]);
    if deprecated_ffi {
        return resolve_use_to_path_and_kind_uncached(use_stmt, base);
    }
    // Only a `Single` / `Aliased` target's name enters the resolution; a
    // group's names, a glob and an alias do not.
    let target = match &use_stmt.target {
        ImportTarget::Single(name) | ImportTarget::Aliased { name, .. } => name.clone(),
        ImportTarget::Group(_) | ImportTarget::Glob => String::new(),
    };
    let key: ResolveUseKey = (base.to_path_buf(), segments.clone(), target);
    if let Some((hit, deps)) = RESOLVE_USE_CACHE.with(|cache| cache.borrow().as_ref().and_then(|map| map.get(&key).cloned())) {
        merge_scan_deps(&deps);
        return hit;
    }
    let cache_active = RESOLVE_USE_CACHE.with(|cache| cache.borrow().is_some());
    let track_deps = cache_active
        && (DEFER_ONLY_UNNAMED_LAZY_IMPORTS.with(std::cell::Cell::get)
            || SCAN_DEP_STACK.with(|stack| !stack.borrow().is_empty()));
    let (resolved, deps) = if track_deps {
        let _dep_scope = ScanDepScope::enter();
        let resolved = resolve_use_to_path_and_kind_uncached(use_stmt, base);
        (resolved, Some(Rc::new(_dep_scope.take_deps())))
    } else {
        (resolve_use_to_path_and_kind_uncached(use_stmt, base), None)
    };
    if cache_active {
        let deps = if let Some(deps) = deps {
            merge_scan_deps(&deps);
            deps
        } else {
            Rc::new(ScanDeps::default())
        };
        RESOLVE_USE_CACHE.with(|cache| {
            if let Some(map) = cache.borrow_mut().as_mut() {
                map.insert(key, (resolved.clone(), deps));
            }
        });
    }
    resolved
}

#[cfg(test)]
fn resolve_use_to_path_uncached(use_stmt: &UseStmt, base: &Path) -> Option<PathBuf> {
    resolve_use_to_path_and_kind_uncached(use_stmt, base).map(|(path, _)| path)
}

fn resolve_use_to_path_and_kind_uncached(use_stmt: &UseStmt, base: &Path) -> Option<(PathBuf, bool)> {
    let mut parts: Vec<String> = use_stmt
        .path
        .segments
        .iter()
        .filter(|s| s.as_str() != "crate" && s.as_str() != "self" && s.as_str() != ".")
        .cloned()
        .collect();

    // Reject deprecated `std.ffi` — must use `std.sffi` instead
    if parts.len() >= 2 && parts[0] == "std" && parts[1] == "ffi" {
        eprintln!("\x1b[31merror\x1b[0m: `use std.ffi` is deprecated — use `use std.sffi` instead");
        eprintln!(
            "  hint: rename `std.ffi.{}` → `std.sffi.{}`",
            parts[2..].join("."),
            parts[2..].join(".")
        );
        if std::env::var("SIMPLE_STRICT_SFFI").is_ok() {
            std::process::exit(1);
        }
        parts[1] = "sffi".to_string();
    }

    // For Single/Aliased imports, the target name may be a module file (not a symbol).
    // Append it to the path so we try resolving `std.mcp.main_lazy_json` as
    // `mcp/main_lazy_json.spl` first, matching the interpreter's behavior.
    // If the file doesn't exist, resolve_use_to_path returns None and the
    // interpreter handles the UseStmt directly (treating target as a symbol).
    match &use_stmt.target {
        ImportTarget::Single(name) | ImportTarget::Aliased { name, .. } => {
            parts.push(name.clone());
        }
        ImportTarget::Group(_) | ImportTarget::Glob => {
            // For Group/Glob imports, path segments already contain the full module path
        }
    }

    let resolve_parts = |parts: &[String]| {
        if let Some(resolved) = resolve_parts_with_search_roots(base, parts, use_stmt) {
            return Some(resolved);
        }

        if let Some(type_parts) = normalize_type_parts(parts) {
            if let Some(resolved) = resolve_parts_with_search_roots(base, &type_parts, use_stmt) {
                return Some(resolved);
            }
        }

        let mut current = base.to_path_buf();
        for _ in 0..10 {
            if let Some(resolved) = resolve_from_stdlib_root(&current, parts, use_stmt) {
                return Some(resolved);
            }
            // Never climb out of the enclosing repository.
            if is_workspace_boundary(&current) {
                break;
            }
            let Some(parent) = current.parent() else {
                break;
            };
            current = parent.to_path_buf();
        }

        record_scan_used_cwd();
        if let Some(resolved) = resolve_from_stdlib_fallbacks(
            std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            Path::new(env!("CARGO_MANIFEST_DIR")),
            parts,
            use_stmt,
        ) {
            return Some(resolved);
        }

        // Importer outside any project tree (a test-runner wrapper written to
        // $TMPDIR is the live case): every strategy above is importer-relative
        // or stdlib-only, so a project import such as `compiler.x.y` had no
        // root to resolve against at all. The interpreter already falls back to
        // the cwd's project root for exactly this (interpreter_module/
        // path_resolution.rs); mirror it so `compile` and `run` agree.
        if let Some(root) = project_root_ancestor(base) {
            if let Some(resolved) = resolve_parts_from_project_root(&root, parts, use_stmt) {
                return Some(resolved);
            }
        } else {
            record_scan_used_cwd();
            if let Some(cwd_root) = std::env::current_dir().ok().and_then(|cwd| project_root_ancestor(&cwd)) {
                return resolve_parts_from_project_root(&cwd_root, parts, use_stmt);
            }
        }
        None
    };

    if let Some(resolved) = resolve_parts(&parts) {
        return Some((resolved, false));
    }

    if matches!(use_stmt.target, ImportTarget::Single(_) | ImportTarget::Aliased { .. }) {
        // The target is not a module file: it names a symbol of the module the
        // remaining path resolves to (if any path remains).
        parts.pop();
        let target_is_symbol = !parts.is_empty();
        return resolve_parts(&parts).map(|resolved| (resolved, target_is_symbol));
    }

    None
}

fn auto_set_import_stmt() -> UseStmt {
    UseStmt {
        span: simple_parser::token::Span::new(0, 0, 0, 0),
        path: simple_parser::ast::ModulePath::new(vec![
            "std".to_string(),
            "nogc_async_mut".to_string(),
            "src".to_string(),
            "set".to_string(),
        ]),
        target: ImportTarget::Group(vec![ImportTarget::Single("Set".to_string())]),
        is_type_only: false,
        is_lazy: false,
        attributes: vec![],
    }
}

fn import_target_binds_set(target: &ImportTarget, path: &simple_parser::ast::ModulePath) -> bool {
    match target {
        ImportTarget::Single(name) => name == "Set",
        ImportTarget::Aliased { alias, .. } => alias == "Set",
        ImportTarget::Group(items) => items.iter().any(|item| import_target_binds_set(item, path)),
        ImportTarget::Glob => path.segments.last().is_some_and(|s| s == "set"),
    }
}

fn type_references_set(ty: &simple_parser::ast::Type) -> bool {
    use simple_parser::ast::Type;
    match ty {
        Type::Simple(name) => name == "Set",
        Type::Generic { name, args } => name == "Set" || args.iter().any(type_references_set),
        Type::Array { element, .. } | Type::Optional(element) => type_references_set(element),
        Type::Tuple(items) | Type::Union(items) => items.iter().any(type_references_set),
        Type::Function { params, ret } => {
            params.iter().any(type_references_set) || ret.as_deref().is_some_and(type_references_set)
        }
        Type::Capability { inner, .. } => type_references_set(inner),
        Type::Pointer { inner, .. } => type_references_set(inner),
        Type::Constructor { target, args } => {
            type_references_set(target) || args.as_deref().is_some_and(|a| a.iter().any(type_references_set))
        }
        Type::Simd { element, .. } => type_references_set(element),
        _ => false,
    }
}

fn expr_references_set(expr: &simple_parser::ast::Expr) -> bool {
    use simple_parser::ast::{Expr, FStringPart};
    match expr {
        Expr::Identifier(name) => name == "Set",
        Expr::Path(segs) => segs.first().is_some_and(|s| s == "Set"),
        Expr::MethodCall { receiver, args, generic_args, .. } => {
            expr_references_set(receiver)
                || args.iter().any(|a| expr_references_set(&a.value))
                || generic_args.iter().any(type_references_set)
        }
        Expr::OptionalMethodCall { receiver, args, .. } => {
            expr_references_set(receiver) || args.iter().any(|a| expr_references_set(&a.value))
        }
        Expr::Call { callee, args } => {
            expr_references_set(callee) || args.iter().any(|a| expr_references_set(&a.value))
        }
        Expr::GenericInst { expr, type_args } => {
            expr_references_set(expr) || type_args.iter().any(type_references_set)
        }
        Expr::FString { parts, .. } => parts.iter().any(|p| match p {
            FStringPart::Expr(e) | FStringPart::DebugExpr(e) => expr_references_set(e),
            FStringPart::Literal(_) => false,
        }),
        Expr::I18nTemplate { parts, args, .. } => {
            parts.iter().any(|p| match p {
                FStringPart::Expr(e) | FStringPart::DebugExpr(e) => expr_references_set(e),
                FStringPart::Literal(_) => false,
            }) || args.iter().any(|(_, e)| expr_references_set(e))
        }
        Expr::Binary { left, right, .. } => expr_references_set(left) || expr_references_set(right),
        Expr::Unary { operand, .. } => expr_references_set(operand),
        Expr::Index { receiver, index } => expr_references_set(receiver) || expr_references_set(index),
        Expr::FieldAccess { receiver, .. } | Expr::TupleIndex { receiver, .. } => expr_references_set(receiver),
        Expr::Tuple(items) | Expr::Array(items) | Expr::VecLiteral(items) => items.iter().any(expr_references_set),
        Expr::LabeledTuple(items) => items.iter().any(|item| expr_references_set(&item.value)),
        Expr::ArrayRepeat { value, count } => expr_references_set(value) || expr_references_set(count),
        Expr::Dict(items) => items.iter().any(|(k, v)| expr_references_set(k) || expr_references_set(v)),
        Expr::Lambda { body, params, .. } => {
            expr_references_set(body)
                || params.iter().any(|p| {
                    p.ty.as_ref().is_some_and(type_references_set) || p.default.as_ref().is_some_and(expr_references_set)
                })
        }
        Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => nodes.iter().any(node_references_set),
        Expr::If { condition, then_branch, else_branch, .. } => {
            expr_references_set(condition)
                || expr_references_set(then_branch)
                || else_branch.as_deref().is_some_and(expr_references_set)
        }
        Expr::Match { subject, arms } => {
            expr_references_set(subject)
                || arms.iter().any(|arm| {
                    arm.guard.as_ref().is_some_and(expr_references_set)
                        || arm.body.statements.iter().any(node_references_set)
                })
        }
        Expr::StructInit { name, fields, spread } => {
            name == "Set"
                || fields.iter().any(|(_, v)| expr_references_set(v))
                || spread.as_deref().is_some_and(expr_references_set)
        }
        Expr::Slice { receiver, start, end, step } => {
            expr_references_set(receiver)
                || start.as_deref().is_some_and(expr_references_set)
                || end.as_deref().is_some_and(expr_references_set)
                || step.as_deref().is_some_and(expr_references_set)
        }
        Expr::ListComprehension { expr, iterable, condition, .. } => {
            expr_references_set(expr)
                || expr_references_set(iterable)
                || condition.as_deref().is_some_and(expr_references_set)
        }
        Expr::DictComprehension { key, value, iterable, condition, .. } => {
            expr_references_set(key)
                || expr_references_set(value)
                || expr_references_set(iterable)
                || condition.as_deref().is_some_and(expr_references_set)
        }
        Expr::Spread(e) | Expr::DictSpread(e) | Expr::StructSpread(e) | Expr::Try(e) => expr_references_set(e),
        Expr::Cast { expr, target_type } => expr_references_set(expr) || type_references_set(target_type),
        Expr::Range { start, end, .. } => {
            start.as_deref().is_some_and(expr_references_set) || end.as_deref().is_some_and(expr_references_set)
        }
        Expr::KernelLaunch {
            kernel,
            grid,
            block,
            stream,
            shared,
            args,
        } => {
            expr_references_set(kernel)
                || expr_references_set(grid)
                || expr_references_set(block)
                || stream.as_deref().is_some_and(expr_references_set)
                || shared.as_deref().is_some_and(expr_references_set)
                || args.iter().any(|a| expr_references_set(&a.value))
        }
        Expr::Spawn(e) | Expr::Await(e) | Expr::Yield(Some(e)) | Expr::ExistsCheck(e) => expr_references_set(e),
        _ => false,
    }
}

fn fn_references_set(f: &simple_parser::ast::FunctionDef) -> bool {
    f.params
        .iter()
        .any(|p| p.ty.as_ref().is_some_and(type_references_set) || p.default.as_ref().is_some_and(expr_references_set))
        || f.return_type.as_ref().is_some_and(type_references_set)
        || f.body.statements.iter().any(node_references_set)
}

fn node_references_set(node: &Node) -> bool {
    match node {
        Node::Expression(e) => expr_references_set(e),
        Node::Let(l) => {
            l.ty.as_ref().is_some_and(type_references_set) || l.value.as_ref().is_some_and(expr_references_set)
        }
        Node::Const(c) => c.ty.as_ref().is_some_and(type_references_set) || expr_references_set(&c.value),
        Node::Static(s) => s.ty.as_ref().is_some_and(type_references_set) || expr_references_set(&s.value),
        Node::Assignment(a) => expr_references_set(&a.target) || expr_references_set(&a.value),
        Node::Return(r) => r.value.as_ref().is_some_and(expr_references_set),
        Node::Assert(a) => expr_references_set(&a.condition),
        Node::Function(f) => fn_references_set(f),
        Node::Class(c) => {
            c.fields.iter().any(|f| type_references_set(&f.ty) || f.default.as_ref().is_some_and(expr_references_set))
                || c.methods.iter().any(fn_references_set)
        }
        Node::Struct(s) => {
            s.fields.iter().any(|f| type_references_set(&f.ty) || f.default.as_ref().is_some_and(expr_references_set))
                || s.methods.iter().any(fn_references_set)
        }
        Node::Enum(e) => e.methods.iter().any(fn_references_set),
        Node::Impl(i) => i.methods.iter().any(fn_references_set),
        Node::If(s) => {
            expr_references_set(&s.condition)
                || s.then_block.statements.iter().any(node_references_set)
                || s.elif_branches.iter().any(|(_, c, b)| {
                    expr_references_set(c) || b.statements.iter().any(node_references_set)
                })
                || s.else_block
                    .as_ref()
                    .is_some_and(|b| b.statements.iter().any(node_references_set))
        }
        Node::While(w) => expr_references_set(&w.condition) || w.body.statements.iter().any(node_references_set),
        Node::For(f) => expr_references_set(&f.iterable) || f.body.statements.iter().any(node_references_set),
        Node::Loop(l) => l.body.statements.iter().any(node_references_set),
        Node::With(w) => expr_references_set(&w.resource) || w.body.statements.iter().any(node_references_set),
        Node::Match(m) => {
            expr_references_set(&m.subject)
                || m.arms.iter().any(|arm| {
                    arm.guard.as_ref().is_some_and(expr_references_set)
                        || arm.body.statements.iter().any(node_references_set)
                })
        }
        Node::Defer(d) => match &d.body {
            simple_parser::ast::DeferBody::Expr(e) => expr_references_set(e),
            simple_parser::ast::DeferBody::Block(b) => b.statements.iter().any(node_references_set),
        },
        Node::ErrDefer(d) => match &d.body {
            simple_parser::ast::DeferBody::Expr(e) => expr_references_set(e),
            simple_parser::ast::DeferBody::Block(b) => b.statements.iter().any(node_references_set),
        },
        _ => false,
    }
}

fn module_declares_or_imports_set(module: &Module) -> bool {
    module.items.iter().any(|item| match item {
        Node::Struct(s) => s.name == "Set",
        Node::Class(c) => c.name == "Set",
        Node::Enum(e) => e.name == "Set",
        Node::TypeAlias(t) => t.name == "Set",
        Node::ClassAlias(c) => c.name == "Set",
        Node::Trait(t) => t.name == "Set",
        Node::Mixin(m) => m.name == "Set",
        Node::Actor(a) => a.name == "Set",
        Node::Unit(u) => u.name == "Set",
        Node::Newtype(n) => n.name == "Set",
        Node::Bitfield(b) => b.name == "Set",
        Node::Function(f) => f.name == "Set",
        Node::UseStmt(u) => import_target_binds_set(&u.target, &u.path),
        Node::ExportUseStmt(u) => import_target_binds_set(&u.target, &u.path),
        _ => false,
    })
}

fn module_needs_auto_set_import(module: &Module) -> bool {
    !module_declares_or_imports_set(module) && module.items.iter().any(node_references_set)
}

fn maybe_inject_auto_set_import(module: &mut Module, base: &Path, current_file: Option<&Path>) -> bool {
    if !module_needs_auto_set_import(module) {
        return false;
    }
    let set_use = auto_set_import_stmt();
    let Some(resolved) = resolve_use_to_path(&set_use, base) else {
        return false;
    };
    let resolved_canon = resolved.canonicalize().unwrap_or(resolved);
    if current_file.is_some_and(|p| p == resolved_canon) {
        return false;
    }
    module.items.insert(0, Node::UseStmt(set_use));
    true
}

/// For in-memory compilation/execution (`compile_source_to_memory_native`,
/// `run_source_in_memory_native`), flatten `std.nogc_sync_mut.src.set.{Set}`
/// into `module` when it uses `s{...}` / `Set` without an explicit import or
/// local `Set` declaration.
pub fn flatten_auto_set_import_if_needed(
    module: &mut Module,
    base: &Path,
    target_arch: simple_common::target::TargetArch,
) -> Result<(), CompileError> {
    if !module_needs_auto_set_import(module) {
        return Ok(());
    }
    let set_use = auto_set_import_stmt();
    let Some(resolved) = resolve_use_to_path(&set_use, base) else {
        return Ok(());
    };
    let mut visited = HashSet::new();
    let imported = load_module_with_imports_internal(&resolved, &mut visited, None, true, target_arch)?;
    let mut prepended = strip_flattened_import_nodes(imported, &resolved).items;
    prepended.push(Node::UseStmt(set_use));
    prepended.append(&mut module.items);
    module.items = prepended;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use simple_simd::{host_cpu_config, reset_host_cpu_config_cache_for_tests, HostCpuConfig, SimdTier};
    use simple_parser::ast::{ExportUseStmt, ImportTarget, ModulePath, UseStmt};
    use simple_parser::token::Span;
    use std::collections::HashSet;
    use std::path::Path;
    use std::sync::{Mutex, OnceLock};

    #[test]
    fn module_source_text_is_read_from_disk_once_per_process() {
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().join("pkg_init.spl");
        fs::write(&path, "val a = 1\n").unwrap();
        let canonical = path.canonicalize().unwrap();
        clear_module_source_text_cache();

        let first = read_module_source_text_cached(&canonical).unwrap();
        assert_eq!(first, "val a = 1\n");

        // Rewriting the file must NOT change the answer within the process:
        // the memo is the documented per-process policy (same as
        // `VAR_ROOTS_CACHE`), and proving it here is what keeps a re-read
        // from silently coming back once this cache exists.
        fs::write(&path, "val a = 2\n").unwrap();
        assert_eq!(read_module_source_text_cached(&canonical).unwrap(), first);

        clear_module_source_text_cache();
        assert_eq!(read_module_source_text_cached(&canonical).unwrap(), "val a = 2\n");
    }

    #[test]
    fn module_source_text_cache_is_keyed_by_path_not_shared_across_files() {
        let temp = tempfile::tempdir().unwrap();
        let a = temp.path().join("a.spl");
        let b = temp.path().join("b.spl");
        fs::write(&a, "val a = 1\n").unwrap();
        fs::write(&b, "val b = 2\n").unwrap();
        clear_module_source_text_cache();

        assert_eq!(
            read_module_source_text_cached(&a.canonicalize().unwrap()).unwrap(),
            "val a = 1\n"
        );
        assert_eq!(
            read_module_source_text_cached(&b.canonicalize().unwrap()).unwrap(),
            "val b = 2\n"
        );
    }

    #[test]
    fn unflattened_repeat_import_of_the_same_package_init_reads_disk_once() {
        // Replays the shape measured on `simple lint <2-line file>`:
        // `fix/rules/impl_/__init__.spl`, a real package imported by many
        // sibling submodules, was re-read from disk once per submodule
        // because `load_module_with_imports_internal`'s `visited`-based
        // de-dup only fires when `flatten_imports` is true, and a plain
        // (non-glob, non-nested-flatten) member import passes
        // `flatten_imports=false` for the recursive call that loads the
        // imported package. Two independent, unflattened loads of the SAME
        // physical `__init__.spl` (as two different sibling submodules would
        // each trigger) must both still return a real, non-empty, correctly
        // parsed `Module` -- the fix must not change that -- while the
        // second load must come from the cache, not a second disk read.
        let temp = tempfile::tempdir().unwrap();
        let init_path = temp.path().join("__init__.spl");
        fs::write(&init_path, "val marker = 1\n").unwrap();
        clear_module_source_text_cache();

        let arch = simple_common::target::TargetArch::host();
        let mut visited_one = HashSet::new();
        let first = load_module_with_imports_internal(&init_path, &mut visited_one, None, false, arch).unwrap();
        assert!(!first.items.is_empty(), "first load must return real content, not the flatten-revisit empty Module");

        // Overwrite the file between loads -- if the second call still hit
        // disk, it would observe this new content instead of the cached one.
        fs::write(&init_path, "val marker = 2\nval extra = 3\n").unwrap();

        let mut visited_two = HashSet::new();
        let second = load_module_with_imports_internal(&init_path, &mut visited_two, None, false, arch).unwrap();
        assert!(!second.items.is_empty(), "second load must also return real content (non-flatten semantics preserved)");
        assert_eq!(
            second.items.len(),
            first.items.len(),
            "second load must be byte-identical to the first: it came from the source-text cache, not the rewritten file"
        );
    }

    /// Regression for
    /// doc/08_tracking/bug/jit_pipeline_loader_skips_plain_package_init_under_numbered_layer_2026-10-30.md:
    /// a facade `__init__.spl` whose LAST path segment is a plain package dir
    /// under a numbered layer dir (`src/35.sem/pkg_a/__init__.spl`, the shape
    /// of `src/compiler/35.semantics/any_escape/__init__.spl`) must resolve in
    /// the flattening loader so the fn it re-exports from its owner submodule
    /// is a `Node::Function` of the flattened unit. Before the fix
    /// `resolve_use_to_path` returned `None` for `use sem.pkg_a.{facade_f}`
    /// (only `<dir>/pkg_a.spl`, layered aliases and `NN.pkg_a/` were probed),
    /// nothing was flattened, and the JIT reported
    /// `unresolved external symbol 'facade_f'`.
    #[test]
    fn numbered_layer_plain_package_init_resolves_and_flattens_facade_reexport() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        let pkg = src.join("35.sem").join("pkg_a");
        fs::create_dir_all(&pkg).unwrap();
        fs::write(pkg.join("__init__.spl"), "export use sem.pkg_a.inner.{facade_f}\n").unwrap();
        fs::write(
            pkg.join("inner.spl"),
            "pub fn facade_f(x: i64) -> i64:\n    x * 2 + 1\n\nexport facade_f\n",
        )
        .unwrap();
        let entry = src.join("main.spl");
        fs::write(&entry, "use sem.pkg_a.{facade_f}\n\nfn main():\n    print(\"{facade_f(20)}\")\n").unwrap();
        clear_module_source_text_cache();

        let use_stmt = UseStmt {
            span: Span::new(0, 0, 1, 1),
            path: ModulePath::new(vec!["sem".to_string(), "pkg_a".to_string()]),
            target: ImportTarget::Group(vec![ImportTarget::Single("facade_f".to_string())]),
            is_type_only: false,
            is_lazy: false,
            attributes: vec![],
        };
        let resolved = resolve_use_to_path(&use_stmt, &src).expect("facade import must resolve to a path");
        assert_eq!(
            resolved.canonicalize().unwrap(),
            pkg.join("__init__.spl").canonicalize().unwrap(),
            "the plain package marker under the numbered layer is the facade"
        );

        let module = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        let has_fn = module
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(f) if f.name == "facade_f"));
        assert!(
            has_fn,
            "the re-exported owner fn must be flattened into the entry unit; items: {:?}",
            module
                .items
                .iter()
                .filter_map(|item| match item {
                    Node::Function(f) => Some(f.name.clone()),
                    _ => None,
                })
                .collect::<Vec<_>>()
        );
    }

    /// `use pkg.sym` (unbraced) where `pkg` is a package `__init__.spl` that
    /// only RE-EXPORTS `sym` must flatten like `use pkg.{sym}` on the JIT lane.
    /// The package aggregator used to stay lazy for every `Single` import, so
    /// the JIT unit carried the import binding but no `sym` body and refused
    /// with `unresolved external symbol` (`use std.spec.step`, 10.8k specs).
    /// Interpreter lanes keep the lazy load (they resolve `sym` through the
    /// exports cache, and flattening costs them warnings and RSS), and a
    /// whole-package `use pkg` stays lazy everywhere.
    /// See doc/08_tracking/bug/seed_jit_spec_entry_demoted_by_entry_reparse_2026-11-14.md.
    #[test]
    fn unbraced_package_symbol_import_flattens_reexport_only_under_jit_scope() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        let pkg = src.join("35.sem").join("pkg_c");
        fs::create_dir_all(&pkg).unwrap();
        fs::write(pkg.join("__init__.spl"), "export use sem.pkg_c.inner.{facade_g}\n").unwrap();
        fs::write(
            pkg.join("inner.spl"),
            "pub fn facade_g(x: i64) -> i64:\n    x * 3\n\nexport facade_g\n",
        )
        .unwrap();
        let entry = src.join("main.spl");
        fs::write(&entry, "use sem.pkg_c.facade_g\n\nfn main():\n    print(\"{facade_g(2)}\")\n").unwrap();
        let whole = src.join("whole.spl");
        fs::write(&whole, "use sem.pkg_c\n\nfn main():\n    print(\"x\")\n").unwrap();
        let has_facade = |module: &Module| {
            module
                .items
                .iter()
                .any(|item| matches!(item, Node::Function(f) if f.name == "facade_g"))
        };
        clear_module_source_text_cache();

        let lazy = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        assert!(!has_facade(&lazy), "outside the JIT scope the package stays lazy");

        let _scope = FlattenPackageSymbolImportsScope::enter();
        let jit = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        assert!(has_facade(&jit), "under the JIT scope `use pkg.sym` must flatten the re-exported body");
        let whole_pkg = load_module_with_imports(&whole, &mut HashSet::new()).unwrap();
        assert!(!has_facade(&whole_pkg), "a whole-package `use pkg` stays lazy even under the JIT scope");
        let aliased = src.join("aliased.spl");
        fs::write(&aliased, "use sem.pkg_c.facade_g as g3\n\nfn main():\n    print(\"{g3(2)}\")\n").unwrap();
        let aliased_jit = load_module_with_imports(&aliased, &mut HashSet::new()).unwrap();
        assert!(has_facade(&aliased_jit), "`use pkg.sym as alias` flattens like `use pkg.{{sym as alias}}`");
    }

    /// The interpreter lane leaves a `use lazy` target unopened (a broken file
    /// is never parsed) and keeps the bare `UseStmt` for the interpreter to
    /// register; every other lane still flattens it eagerly.
    /// See doc/08_tracking/bug/seed_use_lazy_loads_eagerly_2026-11-29.md.
    #[test]
    fn use_lazy_target_is_not_parsed_on_the_interpreter_lane() {
        let temp = tempfile::tempdir().unwrap();
        fs::write(temp.path().join("lazy_broken.spl"), "fn broken(:\n    nope (\n").unwrap();
        fs::write(temp.path().join("lazy_ok.spl"), "pub fn lazy_f() -> i64:\n    1\n").unwrap();
        let entry = temp.path().join("main.spl");
        fs::write(
            &entry,
            "use lazy lazy_broken.{broken}\nuse lazy lazy_ok.{lazy_f}\n\nfn main() -> i64:\n    0\n",
        )
        .unwrap();
        clear_module_source_text_cache();

        let deferred = load_module_with_imports_deferring_lazy(&entry, &mut HashSet::new())
            .expect("a lazy target must not be parsed on the interpreter lane");
        assert!(
            !deferred.items.iter().any(|i| matches!(i, Node::Function(f) if f.name == "lazy_f")),
            "lazy target must not be flattened"
        );
        let kept = deferred
            .items
            .iter()
            .filter(|i| matches!(i, Node::UseStmt(u) if u.is_lazy))
            .count();
        assert_eq!(kept, 2, "both bare `use lazy` statements stay for the interpreter");

        assert!(
            load_module_with_imports(&entry, &mut HashSet::new()).is_err(),
            "the compile lane still loads `use lazy` eagerly"
        );
    }

    /// A deferred tree that must load eagerly still reports every name it
    /// read: if the eager reload then fails, the guard keeps them.
    #[test]
    fn deferred_names_keep_tree_names_when_a_reload_is_needed() {
        let temp = tempfile::tempdir().unwrap();
        fs::write(temp.path().join("broken.spl"), "this is ((( garbage ]]\nfn y() -> i64:\n    1\nfn z() -> i64:\n    2\n").unwrap();
        let entry = temp.path().join("main.spl");
        fs::write(&entry, "use lazy broken.{y as why}\n\nfn main() -> i64:\n    0\n").unwrap();
        clear_module_source_text_cache();

        let load = load_module_with_imports_deferring_unnamed_lazy(&entry, &mut HashSet::new()).expect("deferring load");
        let (names, causes) = load.deferred_names().expect_err("the unreadable line forces a reload");
        assert!(
            matches!(causes.as_slice(), [(file, at)] if file.ends_with("broken.spl") && at.ends_with("broken.spl:1")),
            "the cause names the file and line: {causes:?}"
        );
        let mut names: Vec<_> = names.into_iter().collect();
        names.sort();
        assert_eq!(names, ["broken", "why", "y", "z"], "binding names and the tree's own `z`");
    }

    /// The JIT lane sees every deferred `use lazy`, including a nested
    /// module's, whose bare `UseStmt` does not survive flattening.
    #[test]
    fn deferring_load_logs_entry_and_nested_lazy_imports() {
        let temp = tempfile::tempdir().unwrap();
        fs::write(temp.path().join("lazy_broken.spl"), "fn broken(:\n    nope (\n").unwrap();
        fs::write(
            temp.path().join("mid.spl"),
            "use lazy lazy_broken.{broken}\n\npub fn mid_ok() -> i64:\n    5\n",
        )
        .unwrap();
        let entry = temp.path().join("main.spl");
        fs::write(&entry, "use mid.{mid_ok}\nuse lazy lazy_broken.{broken as b2}\n\nfn main() -> i64:\n    mid_ok()\n").unwrap();
        clear_module_source_text_cache();

        let load = load_module_with_imports_deferring_unnamed_lazy(&entry, &mut HashSet::new())
            .expect("a lazy target must not be parsed while deferring");
        let mut names: Vec<_> = load.deferred_names().expect("the lazy target has no unnamed effect").into_iter().collect();
        let module = load.module;
        assert_eq!(load.parsed.len(), 2, "entry and mid were parsed, the lazy target was not");
        names.sort();
        assert_eq!(names, ["b2", "broken", "lazy_broken"], "entry and nested `use lazy` names are both logged");
        assert_eq!(
            module.items.iter().filter(|i| matches!(i, Node::UseStmt(u) if u.is_lazy)).count(),
            1,
            "only the entry's bare `use lazy` survives flattening"
        );
        let plain = temp.path().join("plain.spl");
        fs::write(&plain, "fn main() -> i64:\n    0\n").unwrap();
        let again = load_module_with_imports_deferring_unnamed_lazy(&plain, &mut HashSet::new()).unwrap();
        assert!(again.deferred_names().is_ok_and(|names| names.is_empty()), "each load starts from an empty log");
    }

    /// The JIT `use lazy` tree scan: each form with an effect no name shows,
    /// or that the scan cannot read, makes it answer `None` (load eagerly);
    /// declarations alone yield their names. Text only, no side effects.
    #[test]
    fn lazy_tree_scan_flags_unnamed_effects() {
        let temp = tempfile::tempdir().unwrap();
        fs::write(temp.path().join("a.spl"), "pub fn a_fn() -> i64:\n    1\n").unwrap();
        fs::write(temp.path().join("b.spl"), "pub fn b_fn() -> i64:\n    2\n").unwrap();
        let scan = |name: &str, src: &str| {
            let file = temp.path().join(name);
            fs::write(&file, src).unwrap();
            scan_lazy_tree_file(&file).filter(|scanned| !scanned.eager).map(|scanned| (scanned.names, scanned.imports))
        };
        let decls = "\"\"\"doc\"\"\"\n@inline\npub fn f() -> i64:\n    g(1)\nstruct Pt:\n    x: i64\nimpl Pt:\n    fn dbl(self) -> i64:\n        self.x * 2\nimpl Show for Pt:\n    fn show(self) -> text:\n        \"p\"\nval LIMIT = 5\nval TABLE = [\n    1,\n]\nexport f\n";
        let (names, imports) = scan("decls.spl", decls).expect("declarations only");
        assert_eq!(names, ["f", "Pt", "LIMIT", "TABLE"]);
        assert!(imports.is_empty());
        // A foreign impl is reached only through its methods' names, which
        // join the guard set.
        for (label, src, want) in [
            ("foreign impl", "impl Pt:\n    \"\"\"doc\"\"\"\n    fn dbl(self) -> i64:\n        self.x * 2\n\n    me bump():\n        pass\n", vec!["dbl", "bump"]),
            ("foreign trait impl", "trait Show:\n    fn show(self) -> text\nimpl Show for Pt:\n    fn show(self) -> text:\n        \"p\"\n", vec!["Show", "show", "show"]),
            ("foreign extend", "extend Pt:\n    pub static fn twice(v: i64) -> i64:\n        v * 2\n", vec!["twice"]),
            ("own trait on a primitive", "trait Hash:\n    fn hash() -> i64\nimpl Hash for text:\n    fn hash() -> i64:\n        0\n", vec!["Hash", "hash", "hash"]),
            (
                "own trait on builtin generics, arrays and tuples",
                "trait Hash:\n    fn hash() -> i64\nimpl<T> Hash for Option<T> where T: Hash:\n    fn hash() -> i64:\n        0\nimpl<T, E> Hash for Result<T, E> where T: Hash:\n    fn hash() -> i64:\n        0\nimpl<T> Hash for [T] where T: Hash:\n    fn hash() -> i64:\n        0\nimpl<A, B> Hash for (A, B) where A: Hash, B: Hash:\n    fn hash() -> i64:\n        0\n",
                vec!["Hash", "hash", "hash", "hash", "hash", "hash", "hash", "hash", "hash"],
            ),
            (
                "own trait's default methods on a foreign type",
                "trait Sized2:\n    fn base(self) -> i64\n    fn twice(self) -> i64:\n        self.base() * 2\nimpl Sized2 for Pt:\n    fn base(self) -> i64:\n        self.x\n",
                vec!["Sized2", "base", "base", "twice"],
            ),
            ("top-level statements (never run on the JIT)", "print \"loaded\"\nsetup()\nG += 1\n", vec!["setup", "G"]),
            ("bare global with a plain value", "G = 5\nH = [\n    1,\n]\n", vec!["G", "H"]),
            (
                "constructor of a plain struct of this module (declared later), with literals, literal globals and functions",
                "val A = 2\nvar G = H(side, A)\nvar N = H(op: side, x: -1)\nstruct H:\n    op: fn() -> i64\n    x: i64\nfn side() -> i64:\n    1\n",
                vec!["A", "G", "N", "H", "side"],
            ),
            ("nested constructors", "struct P:\n    x: i64\nstruct W:\n    p: P\nval G = W(p: P(1))\n", vec!["P", "W", "G"]),
            (
                "constructors of types with literal field defaults and a method body",
                "struct P:\n    x: i64 = 0\nclass W:\n    p: P = P()\n    fn go(self) -> i64:\n        val y = side()\n        y\nval G = W()\n",
                vec!["P", "W", "G"],
            ),
            (
                "literal initializers in every declaration form",
                "val A = -1\nexport B = \"s\\\"q\"\npub val C = [1.5, (2, 'x'), {\"k\": None}]\nconst D: i64 = 0x1F\nE = A\nvar F = [\n    true,\n    nil,\n]\n",
                vec!["A", "B", "C", "D", "E", "F"],
            ),
            ("multi-line use then a declaration", "use a.{\n    a_fn,\n}\nfn f() -> i64:\n    1\n", vec!["f"]),
            ("column-0 literal continuation","G = [\n1,\n]\nfn f() -> i64:\n    1\n", vec!["G", "f"]),
            ("bracket inside quotes", "val A = \"(\"\nval B = ')'\nfn f() -> i64:\n    1\n", vec!["A", "B", "f"]),
            // Measured: the JIT does not evaluate a class-level static at load.
            (
                "static member with a calling default",
                "fn side() -> i64:\n    1\nclass C:\n    x: i64\n    static val X = side()\n",
                vec!["side", "C"],
            ),
            ("effect decorator and plain attribute", "@unsafe\n@inline\nfn f() -> i64:\n    1\n", vec!["f"]),
            ("decorated class", "@my_hook\nclass K:\n    x: i64\n", vec!["K"]),
            (
                "decorated, root-attributed and extern fns (none runs at load on the JIT)",
                "@my_hook\nfn on_load():\n    pass\n@init\nfn setup():\n    pass\n#[export]\nfn exported() -> i64:\n    1\n@my_hook fn same_line():\n    pass\nfn __module_init_x():\n    pass\nextern fn rt_arena_new() -> i64\n",
                vec!["on_load", "setup", "exported", "same_line", "__module_init_x", "rt_arena_new"],
            ),
            ("local impl with a decorated method", "class Pt:\n    x: i64\nimpl Pt:\n    @inline\n    fn close():\n        pass\n", vec!["Pt"]),
            ("submodule declaration", "mod math.special\n", vec!["special"]),
        ] {
            let (names, _) = scan(&format!("{}.spl", label.replace(' ', "_")), src).expect(label);
            assert_eq!(names, want, "{label}");
        }
        for (label, src) in [
            ("foreign impl of an undeclared trait", "impl Show for Pt:\n    fn show(self) -> text:\n        \"p\"\n"),
            ("foreign impl of a runtime-called method", "impl Pt:\n    fn to_string(self) -> text:\n        \"p\"\n"),
            ("foreign impl of a dunder method", "impl Pt:\n    fn __add__(self, o: Pt) -> Pt:\n        self\n"),
            ("foreign impl with a decorated method", "impl Pt:\n    @inline\n    fn dbl(self) -> i64:\n        2\n"),
            ("foreign impl with a non-method member", "impl Pt:\n    val SCALE = 2\n"),
            ("own trait with a runtime-called method on a non-primitive", "trait Hash:\n    fn hash() -> i64\nimpl Hash for Pt:\n    fn hash() -> i64:\n        0\n"),
            ("inline module body", "mod inner:\n    fn f() -> i64:\n        1\n"),
            ("runtime SFFI name", "fn rt_arena_new() -> i64:\n    0\n"),
            ("own trait with a decorated default on a foreign type", "trait T2:\n    @my_hook\n    fn go(self):\n        pass\nimpl T2 for Pt:\n    fn base(self) -> i64:\n        1\n"),
            ("own trait whose default the runtime calls, on a foreign type", "trait T3:\n    fn to_string(self) -> text:\n        \"t\"\nimpl T3 for Pt:\n    fn base(self) -> i64:\n        1\n"),
            ("a line that is not Simple", "this is not ( valid simple\n"),
            ("calling initializer", "val REG = register_all()\n"),
            ("calling initializer continuation", "val REG = [\n    register_all(),\n]\n"),
            ("bare global calling initializer", "G = side()\n"),
            ("bare global calling initializer continuation", "G = [\n    side(),\n]\n"),
            ("constructor of an imported type", "val G = Imported(1)\n"),
            (
                "nested constructor of a struct with a calling field default",
                "struct A:\n    x: i64 = side()\nstruct H:\n    a: A\nG = H(a: A())\n",
            ),
            ("constructor in a list, of a struct with a calling field default", "struct H:\n    x: i64 = side()\nA = 3\nG = [A, H()]\n"),
            ("constructor on a continuation line", "struct H:\n    x: i64 = side()\nG = [1,\n    H()]\n"),
            ("constructor of a class with a calling field default", "class A:\n    x: i64 = side()\nG = [A()]\n"),
            ("field default continuing onto a calling line", "struct H:\n    x: [i64] = [\n        side(),\n    ]\nG = H()\n"),
            ("calling global continued at column 0", "fn side() -> i64:\n    1\nG = [\nside(),\n]\n"),
            ("calling field default continued at member indent", "struct H:\n    x: [i64] = [\n    side(),\n    ]\nG = H()\n"),
            ("calling field default continued at column 0", "struct H:\n    x: [i64] = [\nside(),\n]\nG = H()\n"),
            ("declaration under a bracket still open", "G = [\n1,\nfn f() -> i64:\n    1\n"),
            (
                "field default constructing a hooked type",
                "struct A:\n    x: i64 = side()\nstruct H:\n    a: A = A()\nG = H()\n",
            ),
            ("constructor of a class with a `new` hook", "class H:\n    x: i64\n    fn new(x: i64) -> H:\n        H(x: x)\nval G = H(1)\n"),
            ("constructor of a struct with an impl `__init__`", "struct H:\n    x: i64\nimpl H:\n    fn __init__(self):\n        pass\nval G = H(1)\n"),
            ("constructor of a decorated struct", "@my_hook\nstruct H:\n    x: i64\nval G = H(1)\n"),
            ("constructor with a call argument", "struct H:\n    x: i64\nfn side() -> i64:\n    1\nval G = H(side())\n"),
            ("nested constructor of an imported type", "struct H:\n    x: i64\nval G = H(Imported(1))\n"),
            ("constructor with a function from elsewhere", "struct H:\n    x: i64\nval G = H(elsewhere)\n"),
            ("exported global calling initializer", "export G = side()\n"),
            ("exported global calling initializer continuation", "export G = [\n    side(),\n]\n"),
            ("paren-less static call", "G = Holder.make\n"),
            ("paren-less static call in a val", "val G = Holder.make\n"),
            ("pipe", "G = 3 |> sidep\n"),
            ("paren-less call", "G = side\n"),
            ("operator", "val MB = 1 << 20\n"),
            ("interpolated string", "val S = \"n={side()}\"\n"),
            ("method on a literal", "G = \"x\".len()\n"),
            ("lambda", "G = \\x: side()\n"),
            ("if expression", "G = if true: side() else: 0\n"),
            ("value on the next line", "G =\n    side()\n"),
            ("backslash continuation", "G = 1 + \\\n    side()\n"),
            ("literal fn", "literal fn _km(s: text) -> i64:\n    0\n"),
            ("unparsable use", "use a.{a_fn,\n"),
            ("deprecated std.ffi", "use std.ffi.libc.{puts}\n"),
        ] {
            assert!(scan(&format!("{}.spl", label.replace(' ', "_")), src).is_none(), "{label}");
        }
        assert!(scan_lazy_tree_file(&temp.path().join("missing.spl")).is_none(), "unreadable file");
        // A module that must load eagerly still yields its names (the guard
        // keeps them if that reload fails).
        fs::write(temp.path().join("broken.spl"), "this is ((( garbage ]]\nfn y() -> i64:\n    1\n").unwrap();
        let broken = scan_lazy_tree_file(&temp.path().join("broken.spl")).expect("readable");
        assert!(broken.eager);
        assert_eq!(broken.names, ["y"]);

        let (_, imports) = scan("multi.spl", "use a.a_fn, b.b_fn\n").expect("comma import");
        let mut imported: Vec<_> = imports.iter().filter_map(|p| p.file_name()?.to_str()).collect();
        imported.sort();
        assert_eq!(imported, ["a.spl", "b.spl"], "both halves of `use a.X, b.Y` are followed");
        // A re-export is an import edge too.
        for (label, src) in [
            ("export glob from", "export * from a\n"),
            ("export group from", "export {a_fn} from a\n"),
            ("multi-line export group from", "export {\n    a_fn,\n} from a\n"),
        ] {
            let (_, imports) = scan(&format!("{}.spl", label.replace(' ', "_")), src).expect(label);
            let imported: Vec<_> = imports.iter().filter_map(|p| p.file_name()?.to_str()).collect();
            assert_eq!(imported, ["a.spl"], "{label}");
        }
        // A bracket still open at the end: broken, not an effect. Brackets
        // after a closing `"""` count.
        for (label, src, unclosed) in [
            ("open at the end", "G = [\n1,\n", true),
            ("opened after a docstring closes", "\"\"\"doc\nend\"\"\" (\n", true),
            ("closed after a docstring closes", "\"\"\"doc\nend\"\"\" ()\nfn f() -> i64:\n    1\n", false),
        ] {
            let file = temp.path().join(format!("{}.spl", label.replace(' ', "_")));
            fs::write(&file, src).unwrap();
            let scanned = scan_lazy_tree_file(&file).expect("readable");
            assert_eq!((scanned.unclosed, scanned.eager), (unclosed, false), "{label}");
        }
    }

    /// The JIT lane's eager reload after a deferring pass reuses that pass's
    /// parses and must still produce exactly the plain eager AST.
    #[test]
    fn reload_reusing_deferred_parses_equals_eager_load() {
        let temp = tempfile::tempdir().unwrap();
        fs::write(temp.path().join("heavy.spl"), "pub fn heavy_value() -> i64:\n    7\n").unwrap();
        fs::write(
            temp.path().join("mid.spl"),
            "use lazy heavy.{heavy_value}\n\npub fn mid_on() -> i64:\n    heavy_value()\n",
        )
        .unwrap();
        let entry = temp.path().join("main.spl");
        fs::write(&entry, "use mid.{mid_on}\nuse lazy heavy.{heavy_value as hv}\n\nfn main() -> i64:\n    mid_on()\n").unwrap();
        clear_module_source_text_cache();

        let eager = load_module_with_imports(&entry, &mut HashSet::new()).expect("eager load");
        let first = load_module_with_imports_deferring_unnamed_lazy(&entry, &mut HashSet::new()).expect("deferring load");
        let deferred = first.deferred_names().as_ref().ok().map(HashSet::len);
        assert_eq!(deferred, Some(3), "`hv` and its source `heavy_value` + `heavy`; mid names heavy_value, so its tree is in the closure");
        let reloaded =
            load_module_with_imports_reusing_parses(&entry, &mut HashSet::new(), first.parsed).expect("reload");
        assert_eq!(format!("{reloaded:?}"), format!("{eager:?}"));

        // A closure whose every `use lazy` is named by its importer loads in
        // one pass, exactly as the eager load does.
        let named = temp.path().join("named.spl");
        fs::write(&named, "use mid.{mid_on}\n\nfn main() -> i64:\n    mid_on()\n").unwrap();
        let eager = load_module_with_imports(&named, &mut HashSet::new()).expect("eager load");
        let split = load_module_with_imports_deferring_unnamed_lazy(&named, &mut HashSet::new()).expect("split load");
        assert!(split.deferred_names().is_ok_and(|names| names.is_empty()));
        assert_eq!(format!("{:?}", split.module), format!("{eager:?}"));
    }

    /// #915: `scan_lazy_tree_file` caches results across runs on disk and
    /// invalidates when the file changes, a probed directory listing changes,
    /// or a lazy package's sibling file changes.
    #[test]
    fn lazy_tree_scan_disk_cache_hits_and_invalidates_on_file_and_dir_changes() {
        let temp = tempfile::tempdir().unwrap();
        let cache_dir = tempfile::tempdir().unwrap();
        let src_dir = temp.path().join("src");
        let pkg_dir = src_dir.join("pkg");
        fs::create_dir_all(&pkg_dir).unwrap();
        fs::write(src_dir.join("a.spl"), "pub fn a_fn() -> i64:\n    1\n").unwrap();
        fs::write(pkg_dir.join("__init__.spl"), "export sym_x\n").unwrap();
        let sib = pkg_dir.join("sib.spl");
        fs::write(&sib, "pub fn other() -> i64:\n    1\n").unwrap();
        let target = src_dir.join("target.spl");
        fs::write(&target, "use a.{a_fn}\nuse pkg.{sym_x}\n\npub fn t_fn() -> i64:\n    1\n").unwrap();
        clear_module_source_text_cache();
        clear_pipeline_dir_listing_cache();
        crate::fs_probe::clear_fs_probe_cache();

        struct ResetTestCacheDir;
        impl Drop for ResetTestCacheDir {
            fn drop(&mut self) {
                TEST_LAZY_SCAN_CACHE_DIR.with(|d| *d.borrow_mut() = None);
            }
        }
        TEST_LAZY_SCAN_CACHE_DIR.with(|d| *d.borrow_mut() = Some(cache_dir.path().to_path_buf()));
        let _reset_dir = ResetTestCacheDir;

        // 1. Cold scan -> cache miss, persists to disk.
        LAZY_SCAN_COUNTERS.with(|c| c.set(LazyScanCounters::default()));
        let first = scan_lazy_tree_file(&target).expect("first scan");
        assert!(!first.eager);
        assert_eq!(first.names, ["t_fn"]);
        let counters1 = LAZY_SCAN_COUNTERS.with(Cell::get);
        assert_eq!(counters1.cache_misses, 1);
        assert_eq!(counters1.cache_hits, 0);
        assert!(cache_dir.path().join("lazy_tree_scan_v1.bin").is_file());

        // 2. Simulate a fresh run (force reload from disk by dropping in-memory cache).
        {
            let lock = LAZY_SCAN_DISK_CACHE.get().expect("disk cache initialized");
            let mut state = lock.lock().unwrap();
            state.loaded_path = None;
            state.entries.clear();
        }
        LAZY_SCAN_COUNTERS.with(|c| c.set(LazyScanCounters::default()));
        let second = scan_lazy_tree_file(&target).expect("second scan");
        let counters2 = LAZY_SCAN_COUNTERS.with(Cell::get);
        assert_eq!(counters2.cache_hits, 1, "reloaded from disk cache");
        assert_eq!(counters2.cache_misses, 0);
        assert_eq!(second.names, first.names);
        assert_eq!(second.imports, first.imports);
        assert_eq!(second.eager, first.eager);

        // 3. Same-length overwrite of target.spl invalidates via racy-mtime content hash.
        let prev_len = fs::read(&target).unwrap().len();
        let next_src = "use a.{a_fn}\nuse pkg.{sym_x}\n\npub fn u_fn() -> i64:\n    1\n";
        assert_eq!(next_src.len(), prev_len);
        fs::write(&target, next_src).unwrap();
        clear_module_source_text_cache();
        LAZY_SCAN_COUNTERS.with(|c| c.set(LazyScanCounters::default()));
        let third = scan_lazy_tree_file(&target).expect("third scan");
        assert_eq!(LAZY_SCAN_COUNTERS.with(Cell::get).cache_misses, 1);
        assert_eq!(third.names, ["u_fn"]);

        // 4. Editing pkg/sib.spl so it now defines `sym_x` invalidates via package dir stamp.
        fs::write(&sib, "pub fn sym_x() -> i64:\n    2\n").unwrap();
        clear_module_source_text_cache();
        LAZY_SCAN_COUNTERS.with(|c| c.set(LazyScanCounters::default()));
        let fourth = scan_lazy_tree_file(&target).expect("fourth scan");
        assert_eq!(LAZY_SCAN_COUNTERS.with(Cell::get).cache_misses, 1);
        assert!(
            fourth.imports.iter().any(|p| p.ends_with("sib.spl")),
            "updated sibling must appear in imports: {:?}",
            fourth.imports
        );

        // 5. Creating a new shadowing file `pkg.spl` next to `pkg/` invalidates via dir listing hash.
        let pkg_file = src_dir.join("pkg.spl");
        fs::write(&pkg_file, "pub fn sym_x() -> i64:\n    3\n").unwrap();
        clear_pipeline_dir_listing_cache();
        crate::fs_probe::clear_fs_probe_cache();
        LAZY_SCAN_COUNTERS.with(|c| c.set(LazyScanCounters::default()));
        let fifth = scan_lazy_tree_file(&target).expect("fifth scan");
        assert_eq!(LAZY_SCAN_COUNTERS.with(Cell::get).cache_misses, 1);
        assert!(
            fifth.imports.iter().any(|p| p.ends_with("pkg.spl")),
            "newly created shadowing file must be picked up: {:?}",
            fifth.imports
        );
    }

    /// #916: `scan_deferred_imports` isolates eager causes per import and
    /// `load_module_with_imports_reloading_lazy` promotes only the requested
    /// imports while keeping unrelated broken lazy imports deferred.
    #[test]
    fn selective_lazy_reload_promotes_only_needed_imports() {
        let temp = tempfile::tempdir().unwrap();
        fs::write(
            temp.path().join("eff.spl"),
            "fn side() -> i64:\n    1\n\nG = side()\n\npub fn eff_fn() -> i64:\n    0\n",
        )
        .unwrap();
        fs::write(temp.path().join("used_m.spl"), "pub fn used_fn() -> i64:\n    42\n").unwrap();
        fs::write(temp.path().join("brk.spl"), "pub fn brk_fn() -> i64:\n    let = = 3\n").unwrap();
        let entry = temp.path().join("entry.spl");
        fs::write(
            &entry,
            "use lazy eff.{eff_fn}\nuse lazy used_m.{used_fn}\nuse lazy brk.{brk_fn}\n\nfn main() -> i64:\n    0\n",
        )
        .unwrap();
        clear_module_source_text_cache();

        let first = load_module_with_imports_deferring_unnamed_lazy(&entry, &mut HashSet::new()).expect("first load");
        let scan = first.scan_deferred_imports();
        assert_eq!(scan.eager_keys.len(), 1, "only eff has an eager cause");
        assert!(scan.causes.iter().any(|(f, _)| f.ends_with("eff.spl")));
        assert!(!scan.deferred_names.contains("eff_fn"), "eff is scheduled for reload, not deferred");
        assert!(scan.deferred_names.contains("used_fn"));
        assert!(scan.deferred_names.contains("brk_fn"));

        let mut force_eager: HashSet<DeferredLazyKey> = scan.eager_keys.into_iter().collect();
        let reloaded = load_module_with_imports_reloading_lazy(&entry, &mut HashSet::new(), first.parsed, &force_eager)
            .expect("selective reload of eff succeeds without parsing brk");
        assert!(
            reloaded.module.items.iter().any(|i| matches!(i, Node::Function(f) if f.name == "eff_fn")),
            "eff_fn was flattened"
        );
        assert!(
            !reloaded.module.items.iter().any(|i| matches!(i, Node::Function(f) if f.name == "brk_fn")),
            "brk_fn stayed deferred"
        );
        let scan2 = reloaded.scan_deferred_imports();
        assert!(scan2.eager_keys.is_empty());

        // Also promote `used_m` selectively while keeping `brk` deferred.
        for (k, names) in &scan2.tree_names_by_import {
            if names.contains("used_fn") {
                force_eager.insert(k.clone());
            }
        }
        let reloaded2 =
            load_module_with_imports_reloading_lazy(&entry, &mut HashSet::new(), reloaded.parsed, &force_eager)
                .expect("selective reload of eff + used_m still keeps brk unparsed");
        assert!(
            reloaded2.module.items.iter().any(|i| matches!(i, Node::Function(f) if f.name == "used_fn")),
            "used_fn was flattened"
        );
        assert_eq!(reloaded2.deferred.len(), 1, "only brk remains deferred");
    }

    /// Ordering pin for the fix above: a same-named `<pkg>.spl` file next to a
    /// `<pkg>/__init__.spl` directory still wins for a `Single` import (the
    /// file check runs first; only lookups that returned `None` before may
    /// now return the package marker).
    #[test]
    fn numbered_layer_same_named_file_still_outranks_plain_package_init() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        let layer = src.join("35.sem");
        fs::create_dir_all(layer.join("pkg_b")).unwrap();
        fs::write(layer.join("pkg_b.spl"), "pub fn from_file() -> i64:\n    1\n").unwrap();
        fs::write(layer.join("pkg_b").join("__init__.spl"), "pub fn from_init() -> i64:\n    2\n").unwrap();
        clear_module_source_text_cache();

        let use_stmt = UseStmt {
            span: Span::new(0, 0, 1, 1),
            path: ModulePath::new(vec!["sem".to_string(), "pkg_b".to_string()]),
            target: ImportTarget::Single("pkg_b".to_string()),
            is_type_only: false,
            is_lazy: false,
            attributes: vec![],
        };
        let resolved = resolve_use_to_path(&use_stmt, &src).expect("import must resolve");
        assert_eq!(
            resolved.canonicalize().unwrap(),
            layer.join("pkg_b.spl").canonicalize().unwrap(),
            "same-named file keeps winning over the package marker"
        );
    }

    /// `use a.b.x` (unbraced, `x` a symbol of module `a.b`) must record the same
    /// import binding as `use a.b.{x}`; a whole-module `use a.b` records none.
    #[test]
    fn unbraced_single_symbol_use_emits_import_binding_marker() {
        let temp = tempfile::tempdir().unwrap();
        let consumer_path = temp.path().join("unbraced_consumer_mod.spl");
        let leaf_path = temp.path().join("unbraced_leaf_mod.spl");
        let pkg_leaf_path = temp.path().join("unbraced_pkg_dir").join("unbraced_inner_mod.spl");
        fs::create_dir_all(pkg_leaf_path.parent().unwrap()).unwrap();
        let leaf_src = "fn unbraced_helper_fn() -> i64:\n    1\n\nstruct UnbracedType:\n    v: i64\n";
        fs::write(&leaf_path, leaf_src).unwrap();
        fs::write(&pkg_leaf_path, "fn inner_fn() -> i64:\n    2\n").unwrap();
        clear_module_source_text_cache();

        let source = "use unbraced_leaf_mod.unbraced_helper_fn\n\
                      use unbraced_leaf_mod.unbraced_helper_fn as unbraced_alias_fn\n\
                      use unbraced_leaf_mod.UnbracedType\n\
                      use unbraced_leaf_mod\n\
                      use unbraced_pkg_dir.unbraced_inner_mod\n\
                      use unbraced_pkg_dir.unbraced_inner_mod as unbraced_inner_alias\n";
        let module = Parser::new(source).parse().expect("consumer must parse");
        let use_count = module.items.iter().filter(|item| matches!(item, Node::UseStmt(_))).count();
        assert_eq!(use_count, 6, "every line must parse as a use statement");

        let flattened = strip_flattened_import_nodes(module, &consumer_path);
        let importer = normalize_path_key(&consumer_path).to_string_lossy().into_owned();
        let leaf = normalize_path_key(&leaf_path).to_string_lossy().into_owned();
        let markers: Vec<String> = flattened
            .items
            .iter()
            .filter_map(|item| match item {
                Node::Const(marker) if marker.name.starts_with(FLATTEN_IMPORT_BINDING_MARKER_PREFIX) => {
                    Some(marker.name.clone())
                }
                _ => None,
            })
            .collect();

        let mut expected = vec![
            import_binding_marker_name(&importer, "unbraced_helper_fn", &leaf, "unbraced_helper_fn"),
            import_binding_marker_name(&importer, "unbraced_alias_fn", &leaf, "unbraced_helper_fn"),
            import_binding_marker_name(&importer, "UnbracedType", &leaf, "UnbracedType"),
            // A bare `use m` parses as a glob of `m` (pre-existing behaviour).
            import_binding_marker_name(&importer, "*", &leaf, "*"),
        ];
        expected.sort();
        let mut actual = markers.clone();
        actual.sort();
        // Exactly the three symbol imports plus the bare-module glob; the
        // whole-module imports `use pkg.m` / `use pkg.m as a` bind no symbol.
        assert_eq!(actual, expected);
    }

    #[test]
    fn flattened_export_use_emits_global_binding_markers_for_reexport_facades() {
        let temp = tempfile::tempdir().unwrap();
        let facade_path = temp.path().join("facade.spl");
        let leaf_path = temp.path().join("leaf.spl");
        fs::write(&leaf_path, "var value: i32 = 0\n").unwrap();

        let span = Span::new(0, 0, 0, 0);
        let module = Module {
            name: None,
            items: vec![
                Node::ExportUseStmt(ExportUseStmt {
                    span,
                    path: ModulePath::new(vec!["leaf".to_string()]),
                    target: ImportTarget::Group(vec![
                        ImportTarget::Single("value".to_string()),
                        ImportTarget::Aliased {
                            name: "other_value".to_string(),
                            alias: "aliased_value".to_string(),
                        },
                    ]),
                    attributes: vec![],
                }),
                Node::ExportUseStmt(ExportUseStmt {
                    span,
                    path: ModulePath::new(vec!["leaf".to_string()]),
                    target: ImportTarget::Glob,
                    attributes: vec![],
                }),
                Node::ExportUseStmt(ExportUseStmt {
                    span,
                    path: ModulePath::new(vec![]),
                    target: ImportTarget::Single("bare_value".to_string()),
                    attributes: vec![],
                }),
            ],
        };

        let flattened = strip_flattened_import_nodes(module, &facade_path);
        let importer = normalize_path_key(&facade_path).to_string_lossy().into_owned();
        let source = normalize_path_key(&leaf_path).to_string_lossy().into_owned();
        let marker_names: Vec<String> = flattened
            .items
            .iter()
            .filter_map(|item| match item {
                Node::Const(marker) if marker.name.starts_with(FLATTEN_IMPORT_BINDING_MARKER_PREFIX) => {
                    Some(marker.name.clone())
                }
                _ => None,
            })
            .collect();

        assert!(marker_names.contains(&import_binding_marker_name(&importer, "value", &source, "value")));
        assert!(marker_names.contains(&import_binding_marker_name(
            &importer,
            "aliased_value",
            &source,
            "other_value"
        )));
        assert!(marker_names.contains(&import_binding_marker_name(&importer, "*", &source, "*")));
        assert!(!marker_names.iter().any(|marker| marker.contains("bare_value")));
        assert!(!flattened
            .items
            .iter()
            .any(|item| matches!(item, Node::ExportUseStmt(_))));
    }

    fn simd_tier_env_lock() -> &'static Mutex<()> {
        static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
        LOCK.get_or_init(|| Mutex::new(()))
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
    fn test_startup_app_type_parsing() {
        assert_eq!(StartupAppType::from_str("cli"), Some(StartupAppType::Cli));
        assert_eq!(StartupAppType::from_str("tui"), Some(StartupAppType::Tui));
        assert_eq!(StartupAppType::from_str("gui"), Some(StartupAppType::Gui));
        assert_eq!(StartupAppType::from_str("service"), Some(StartupAppType::Service));
        assert_eq!(StartupAppType::from_str("repl"), Some(StartupAppType::Repl));
        assert_eq!(StartupAppType::from_str("GUI"), Some(StartupAppType::Gui)); // Case insensitive
        assert_eq!(StartupAppType::from_str("invalid"), None);
    }

    #[test]
    fn test_startup_app_type_to_smf_byte() {
        assert_eq!(StartupAppType::Cli.to_smf_byte(), 0);
        assert_eq!(StartupAppType::Tui.to_smf_byte(), 1);
        assert_eq!(StartupAppType::Gui.to_smf_byte(), 2);
        assert_eq!(StartupAppType::Service.to_smf_byte(), 3);
        assert_eq!(StartupAppType::Repl.to_smf_byte(), 4);
    }

    #[test]
    fn test_startup_window_hints_default() {
        let hints = StartupWindowHints::default();
        assert_eq!(hints.width, 1280);
        assert_eq!(hints.height, 720);
        assert_eq!(hints.title, "Simple Application");
    }

    #[test]
    fn test_startup_config_default() {
        let config = StartupConfig::default();
        assert_eq!(config.app_type, StartupAppType::Cli);
        assert!(!config.has_app_type);
        assert!(!config.has_window_hints);
    }

    fn use_stmt(path: &[&str], target: ImportTarget) -> UseStmt {
        UseStmt {
            span: Span::new(0, 0, 0, 0),
            path: ModulePath::new(path.iter().map(|s| s.to_string()).collect()),
            target,
            is_type_only: false,
            is_lazy: false,
            attributes: vec![],
        }
    }

    /// Replays the MC/DC test lane: the runner writes a wrapped spec to $TMPDIR
    /// (no `src/` ancestor) whose `use compiler.common.diagnostics.span.{Span}`
    /// must resolve against the cwd project, including a numbered layer dir.
    #[test]
    fn project_import_from_importer_outside_any_project_resolves_via_cwd_project_root() {
        let temp = tempfile::tempdir().unwrap();
        let _scope = crate::fs_probe::isolate_project_fixture(temp.path());
        let project = temp.path().join("proj");
        let span_file = project.join("src/compiler/00.common/diagnostics/span.spl");
        fs::create_dir_all(span_file.parent().unwrap()).unwrap();
        fs::write(&span_file, "struct Span:\n    line: i64\n").unwrap();
        let scratch = temp.path().join("scratch/tmp");
        fs::create_dir_all(&scratch).unwrap();

        // The importer's own tree has no project root at all.
        assert_eq!(project_root_ancestor(&scratch), None);
        assert_eq!(
            project_root_ancestor(&project.join("src/compiler")),
            Some(project.clone())
        );

        let parts: Vec<String> = ["compiler", "common", "diagnostics", "span"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let import = use_stmt(
            &["compiler", "common", "diagnostics", "span"],
            ImportTarget::Group(vec![ImportTarget::Single("Span".to_string())]),
        );
        assert_eq!(
            resolve_parts_from_project_root(&project, &parts, &import),
            Some(span_file)
        );

        // Stdlib imports keep their own project-rooted search; never served here.
        let std_parts: Vec<String> = ["std", "io"].iter().map(|s| s.to_string()).collect();
        let std_import = use_stmt(&["std", "io"], ImportTarget::Glob);
        fs::create_dir_all(project.join("src/std")).unwrap();
        fs::write(project.join("src/std/io.spl"), "fn x():\n    1\n").unwrap();
        assert_eq!(resolve_parts_from_project_root(&project, &std_parts, &std_import), None);
    }

    /// Bug os_crypto_jit_unresolved_symbol_rootcause_2026-07-30: an importer at
    /// the project root (`proj/probe.spl` with `use os.crypto.hotp.{f}`) must
    /// resolve `proj/src/os/crypto/hotp.spl`; the ancestor climb only probes
    /// `<parent>/src`, so the importer's own `src/` used to be skipped.
    #[test]
    fn root_level_importer_resolves_from_own_src() {
        let temp = tempfile::tempdir().unwrap();
        let project = temp.path().join("proj");
        let hotp = project.join("src/os/crypto/hotp.spl");
        fs::create_dir_all(hotp.parent().unwrap()).unwrap();
        fs::write(&hotp, "fn hotp_f() -> i64:\n    42\n").unwrap();
        let parts: Vec<String> = ["os", "crypto", "hotp"].iter().map(|s| s.to_string()).collect();
        let import = use_stmt(
            &["os", "crypto", "hotp"],
            ImportTarget::Group(vec![ImportTarget::Single("hotp_f".to_string())]),
        );
        assert_eq!(resolve_parts_with_search_roots(&project, &parts, &import), Some(hotp));
        // Sibling shape: a nested importer still resolves via the ancestor climb.
        let nested = project.join("test/zz");
        fs::create_dir_all(&nested).unwrap();
        assert_eq!(
            resolve_parts_with_search_roots(&nested, &parts, &import),
            Some(project.join("src/os/crypto/hotp.spl"))
        );
    }

    /// `use lib.common.env_access.model.{...}` (109 sites in src/) names the
    /// same stdlib root as `std.`; the loader used to keep the `lib` segment
    /// and probe `src/lib/lib/common/...`, so the import silently vanished.
    #[test]
    fn lib_prefixed_import_resolves_from_stdlib_root_like_std() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("proj");
        let model = root.join("src/lib/common/env_access/model.spl");
        fs::create_dir_all(model.parent().unwrap()).unwrap();
        fs::write(&model, "fn env_scenario_selection_error() -> i64:\n    1\n").unwrap();

        let lib_parts: Vec<String> = ["lib", "common", "env_access", "model"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let lib_import = use_stmt(
            &["lib", "common", "env_access", "model"],
            ImportTarget::Group(vec![ImportTarget::Single("env_scenario_selection_error".to_string())]),
        );
        assert_eq!(
            resolve_from_stdlib_root(&root, &lib_parts, &lib_import),
            Some(model.clone())
        );

        let std_parts: Vec<String> = ["std", "common", "env_access", "model"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let std_import = use_stmt(&["std", "common", "env_access", "model"], ImportTarget::Glob);
        assert_eq!(resolve_from_stdlib_root(&root, &std_parts, &std_import), Some(model));
    }

    #[test]
    fn stdlib_fallback_prefers_runtime_worktree_over_seed_build_worktree() {
        let temp = tempfile::tempdir().unwrap();
        let runtime_root = temp.path().join("runtime-worktree");
        let seed_manifest = temp.path().join("seed-worktree/src/compiler_rust/compiler");
        let seed_root = temp.path().join("seed-worktree");
        let relative_module = Path::new("src/lib/common/probe.spl");
        let runtime_module = runtime_root.join(relative_module);
        let seed_module = seed_root.join(relative_module);
        let runtime_marker = "# runtime cwd worktree marker\n";
        let seed_marker = "# seed build worktree marker\n";
        fs::create_dir_all(runtime_module.parent().unwrap()).unwrap();
        fs::create_dir_all(seed_module.parent().unwrap()).unwrap();
        fs::create_dir_all(&seed_manifest).unwrap();
        fs::write(&runtime_module, runtime_marker).unwrap();
        fs::write(&seed_module, seed_marker).unwrap();

        let parts = ["std".to_string(), "probe".to_string()];
        let import = use_stmt(&["std", "probe"], ImportTarget::Glob);
        assert_eq!(
            resolve_from_stdlib_root(&runtime_root, &parts, &import),
            Some(runtime_module.clone())
        );
        assert_eq!(resolve_from_stdlib_root(&seed_root, &parts, &import), Some(seed_module));

        let resolved = resolve_from_stdlib_fallbacks(runtime_root, &seed_manifest, &parts, &import).unwrap();

        assert_eq!(resolved, runtime_module);
        assert_eq!(fs::read_to_string(resolved).unwrap(), runtime_marker);
    }

    #[test]
    fn stdlib_fallback_uses_seed_build_worktree_when_runtime_worktree_lacks_module() {
        let temp = tempfile::tempdir().unwrap();
        let runtime_root = temp.path().join("runtime-worktree");
        let seed_manifest = temp.path().join("seed-worktree/src/compiler_rust/compiler");
        let seed_module = temp.path().join("seed-worktree/src/lib/common/probe.spl");
        let seed_marker = "# seed build worktree fallback marker\n";
        fs::create_dir_all(&runtime_root).unwrap();
        fs::create_dir_all(seed_module.parent().unwrap()).unwrap();
        fs::create_dir_all(&seed_manifest).unwrap();
        fs::write(&seed_module, seed_marker).unwrap();

        let parts = ["std".to_string(), "probe".to_string()];
        let import = use_stmt(&["std", "probe"], ImportTarget::Glob);
        let resolved = resolve_from_stdlib_fallbacks(runtime_root, &seed_manifest, &parts, &import).unwrap();

        assert_eq!(resolved.canonicalize().unwrap(), seed_module.canonicalize().unwrap());
        assert_eq!(fs::read_to_string(resolved).unwrap(), seed_marker);
    }

    #[test]
    fn resolves_std_io_to_package_init_from_src_lib() {
        let resolved = resolve_use_to_path(
            &use_stmt(
                &["std", "io"],
                ImportTarget::Group(vec![ImportTarget::Single("env_get".to_string())]),
            ),
            Path::new("src/lib/nogc_sync_mut/test_runner"),
        )
        .unwrap();

        assert!(resolved.ends_with("src/lib/nogc_sync_mut/io/__init__.spl"));
    }

    #[test]
    fn resolve_use_to_path_uses_configured_variant_stdlib_root_without_override() {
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
        fs::create_dir_all(&base_dir).unwrap();
        fs::create_dir_all(project_root.join("src/lib/std/src/io")).unwrap();
        fs::create_dir_all(project_root.join(format!("src/lib/std/variants/{variant_name}/src/io"))).unwrap();
        fs::write(project_root.join("src/lib/std/src/io/__init__.spl"), "export scalar\n").unwrap();
        fs::write(
            project_root.join(format!("src/lib/std/variants/{variant_name}/src/io/__init__.spl")),
            "export sse2\n",
        )
        .unwrap();
        fs::write(&scalar_config, config_document(&base, SimdTier::Scalar)).unwrap();
        fs::write(&variant_config, config_document(&base, variant_tier)).unwrap();

        let use_stmt = use_stmt(
            &["std", "io"],
            ImportTarget::Group(vec![ImportTarget::Single("env_get".to_string())]),
        );

        let scalar = with_simd_envs(None, Some(&scalar_config), || {
            resolve_use_to_path(&use_stmt, &base_dir).unwrap()
        });
        let variant = with_simd_envs(None, Some(&variant_config), || {
            resolve_use_to_path(&use_stmt, &base_dir).unwrap()
        });

        assert_eq!(scalar, project_root.join("src/lib/std/src/io/__init__.spl"));
        assert_eq!(
            variant,
            project_root.join(format!("src/lib/std/variants/{variant_name}/src/io/__init__.spl"))
        );
    }

    #[test]
    fn flattens_std_io_group_imports_into_module_items() {
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("main.spl");
        fs::write(
            &entry,
            "use std.io.{env_get}\nfn main() -> int:\n    env_get(\"HOME\").len()\n",
        )
        .unwrap();

        let loaded = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        let has_env_get = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "env_get"));

        assert!(has_env_get);
    }

    #[test]
    fn resolves_dotted_backend_imports_from_source_tree() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        let app_ui = src.join("app").join("ui");
        let app_ui_web = src.join("app").join("ui.web");
        fs::create_dir_all(&app_ui).unwrap();
        fs::create_dir_all(&app_ui_web).unwrap();

        let entry = src.join("main.spl");
        fs::write(
            &entry,
            "use app.ui.web.server.{run_web}\nfn main() -> int:\n    run_web()\n",
        )
        .unwrap();
        fs::write(app_ui.join("__init__.spl"), "mod ui\n").unwrap();
        fs::write(app_ui_web.join("server.spl"), "fn run_web() -> int:\n    0\n").unwrap();

        let loaded = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        let has_run_web = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "run_web"));

        assert!(has_run_web);
    }

    #[test]
    fn flat_ast_bridge_parser_group_import_keeps_parser_body() {
        let entry = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("..")
            .join("src")
            .join("compiler")
            .join("10.frontend")
            .join("_FlatAstBridge")
            .join("module_assembly.spl")
            .canonicalize()
            .unwrap();
        let parser_use = use_stmt(
            &["compiler", "core", "parser"],
            ImportTarget::Group(vec![ImportTarget::Single("parser_init_with_path".to_string())]),
        );
        let resolved = resolve_use_to_path(&parser_use, entry.parent().unwrap()).unwrap();

        assert!(resolved.ends_with("src/compiler/10.frontend/core/parser.spl"));

        let loaded = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        let has_parser_init = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "parser_init_with_path"));

        assert!(has_parser_init);
    }

    #[test]
    fn compiler_blocks_nested_layer_import_resolves_to_blocks_child_dir() {
        let registry = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("..")
            .join("src")
            .join("compiler")
            .join("15.blocks")
            .join("blocks")
            .join("registry.spl")
            .canonicalize()
            .unwrap();
        let use_stmt = use_stmt(
            &["compiler", "blocks", "builtin_blocks_math"],
            ImportTarget::Group(vec![ImportTarget::Single("MathBlockDef".to_string())]),
        );
        let resolved = resolve_use_to_path(&use_stmt, registry.parent().unwrap()).unwrap();

        assert!(
            resolved.ends_with("compiler/blocks/blocks/builtin_blocks_math.spl")
                || resolved.ends_with("compiler/15.blocks/blocks/builtin_blocks_math.spl"),
            "resolved to {}",
            resolved.display()
        );
    }

    #[test]
    fn resolves_dotted_backend_imports_from_examples_tree_via_src_root() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        let examples = temp.path().join("examples").join("ui");
        let app_ui = src.join("app").join("ui");
        let app_ui_web = src.join("app").join("ui.web");
        fs::create_dir_all(&examples).unwrap();
        fs::create_dir_all(&app_ui).unwrap();
        fs::create_dir_all(&app_ui_web).unwrap();

        let entry = examples.join("hello_web.spl");
        fs::write(
            &entry,
            "use app.ui.web.server.{run_web}\nfn main() -> int:\n    run_web()\n",
        )
        .unwrap();
        fs::write(app_ui.join("__init__.spl"), "mod ui\n").unwrap();
        fs::write(app_ui_web.join("server.spl"), "fn run_web() -> int:\n    0\n").unwrap();

        let loaded = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        let has_run_web = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "run_web"));

        assert!(has_run_web);
    }

    #[test]
    fn resolves_numbered_stdlib_imports_from_examples_tree() {
        let temp = tempfile::tempdir().unwrap();
        let examples = temp.path().join("examples").join("ide");
        let backend = temp.path().join("src").join("lib").join("editor").join("70.backend");
        fs::create_dir_all(&examples).unwrap();
        fs::create_dir_all(&backend).unwrap();

        let entry = examples.join("main.spl");
        fs::write(
            &entry,
            "use std.editor.backend.helper.*\nfn main() -> text:\n    probe_text()\n",
        )
        .unwrap();
        fs::write(backend.join("helper.spl"), "fn probe_text() -> text:\n    \"ok\"\n").unwrap();

        let loaded = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        let has_probe_text = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "probe_text"));

        assert!(has_probe_text);
    }

    fn resolve_cache_len() -> Option<usize> {
        RESOLVE_USE_CACHE.with(|cache| cache.borrow().as_ref().map(|map| map.len()))
    }

    /// Inside a load scope, repeated resolutions agree with the uncached
    /// resolver (hits and misses alike), and the memo is gone when the
    /// outermost scope ends.
    #[test]
    fn resolve_use_cache_matches_uncached_and_is_scoped_to_one_load() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        let nested = src.join("app");
        let type_dir = src.join("type").join("simple_lang");
        fs::create_dir_all(&nested).unwrap();
        fs::create_dir_all(&type_dir).unwrap();
        fs::write(type_dir.join("I64.spl"), "type I64 = i64\nexport I64\n").unwrap();
        let hit = use_stmt(&["I64"], ImportTarget::Glob);
        let miss = use_stmt(&["NoSuchModule"], ImportTarget::Glob);

        assert_eq!(resolve_cache_len(), None);
        {
            let _outer = ResolveUseCacheScope::enter();
            {
                let _inner = ResolveUseCacheScope::enter();
                for _ in 0..3 {
                    assert_eq!(resolve_use_to_path(&hit, &nested), resolve_use_to_path_uncached(&hit, &nested));
                    assert_eq!(resolve_use_to_path(&miss, &nested), resolve_use_to_path_uncached(&miss, &nested));
                }
                assert_eq!(resolve_use_to_path(&hit, &nested), Some(type_dir.join("I64.spl")));
                assert_eq!(resolve_use_to_path(&miss, &nested), None);
            }
            // Nested scope exit keeps the outer load's memo.
            assert_eq!(resolve_cache_len(), Some(2));
        }
        assert_eq!(resolve_cache_len(), None);
    }

    /// `use std.ffi...` is never memoized, so its deprecation warning is
    /// emitted on every resolution exactly as before.
    #[test]
    fn resolve_use_cache_never_memoizes_deprecated_std_ffi() {
        let temp = tempfile::tempdir().unwrap();
        let base = temp.path().join("src").join("app");
        fs::create_dir_all(&base).unwrap();
        let _scope = ResolveUseCacheScope::enter();
        let ffi = use_stmt(&["std", "ffi", "io"], ImportTarget::Glob);
        let _ = resolve_use_to_path(&ffi, &base);
        let _ = resolve_use_to_path(&ffi, &base);
        assert_eq!(resolve_cache_len(), Some(0));
    }

    #[test]
    fn resolves_bare_type_imports_from_project_type_root() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        let nested = src.join("app");
        let type_dir = temp.path().join("src").join("type").join("simple_lang");
        fs::create_dir_all(&nested).unwrap();
        fs::create_dir_all(&type_dir).unwrap();
        fs::write(type_dir.join("I64.spl"), "type I64 = i64\nexport I64\n").unwrap();

        let resolved = resolve_use_to_path(&use_stmt(&["I64"], ImportTarget::Glob), &nested).unwrap();

        assert_eq!(resolved, type_dir.join("I64.spl"));
    }

    #[test]
    fn resolves_owned_domain_type_imports_from_project_type_root() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        let nested = src.join("app");
        let type_dir = temp.path().join("src").join("type").join("simple_lang");
        fs::create_dir_all(&nested).unwrap();
        fs::create_dir_all(&type_dir).unwrap();
        fs::write(type_dir.join("I64.spl"), "type I64 = i64\nexport I64\n").unwrap();

        let resolved = resolve_use_to_path(&use_stmt(&["simple-lang", "I64"], ImportTarget::Glob), &nested).unwrap();

        assert_eq!(resolved, type_dir.join("I64.spl"));
    }

    #[test]
    fn nested_whole_module_imports_are_not_flattened_into_group_imports() {
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("main.spl");
        let wrapper = temp.path().join("wrapper.spl");
        let helper = temp.path().join("helper.spl");

        fs::write(
            &entry,
            "use wrapper.{run}\nfn main() -> int:\n    print(\"ok\")\n    0\n",
        )
        .unwrap();
        fs::write(&wrapper, "use helper\n\nfn run() -> int:\n    0\n").unwrap();
        fs::write(&helper, "fn helper_fn() -> int:\n    1\n").unwrap();

        let loaded = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        let has_run = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "run"));
        let has_helper = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "helper_fn"));

        assert!(has_run);
        assert!(!has_helper);
    }

    #[test]
    fn nested_group_imports_flatten_transitively() {
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("main.spl");
        let wrapper = temp.path().join("wrapper.spl");
        let helper = temp.path().join("helper.spl");

        fs::write(&entry, "use wrapper.{run}\nfn main() -> int:\n    run()\n").unwrap();
        fs::write(
            &wrapper,
            "use helper.{helper_fn}\n\nfn run() -> int:\n    helper_fn()\n",
        )
        .unwrap();
        fs::write(&helper, "fn helper_fn() -> int:\n    1\n").unwrap();

        let loaded = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        let has_run = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "run"));
        let has_helper = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "helper_fn"));

        assert!(has_run);
        assert!(has_helper);
    }

    #[test]
    fn nested_direct_symbol_imports_flatten_transitively() {
        let temp = tempfile::tempdir().unwrap();
        let entry = temp.path().join("main.spl");
        let wrapper = temp.path().join("wrapper.spl");
        let pipeline = temp.path().join("pipeline.spl");

        fs::write(&entry, "use wrapper.{run}\nfn main() -> int:\n    run()\n").unwrap();
        fs::write(
            &wrapper,
            "use pipeline.compile_default\nfn run() -> int:\n    compile_default()\n",
        )
        .unwrap();
        fs::write(&pipeline, "fn compile_default() -> int:\n    73\n").unwrap();

        let loaded = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();

        assert!(loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "compile_default")));
    }

    #[test]
    fn symbol_heuristic_matches_val_var_and_exported_names() {
        let temp = tempfile::tempdir().unwrap();
        let val_file = temp.path().join("val_target.spl");
        let var_file = temp.path().join("var_target.spl");
        let export_file = temp.path().join("export_target.spl");

        fs::write(&val_file, "val TARGET_DEVICE: i32 = 1\n").unwrap();
        fs::write(&var_file, "var g_state: i32 = 0\n").unwrap();
        fs::write(
            &export_file,
            "fn helper():\n    pass\n\nexport helper, TARGET_DEVICE, TARGET_HOST_FILE\n",
        )
        .unwrap();

        assert!(file_might_define_requested_symbol(
            &val_file,
            &["TARGET_DEVICE".to_string()]
        ));
        assert!(file_might_define_requested_symbol(&var_file, &["g_state".to_string()]));
        assert!(file_might_define_requested_symbol(
            &export_file,
            &["TARGET_DEVICE".to_string(), "TARGET_HOST_FILE".to_string()]
        ));
    }

    #[test]
    fn web_wm_example_flattens_nested_web_helpers() {
        let entry = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("..")
            .join("examples")
            .join("06_io")
            .join("ui")
            .join("web_wm.spl");

        let loaded = load_module_with_imports(&entry, &mut HashSet::new()).unwrap();
        let has_run_web_wm = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "run_web_wm"));
        let has_parse_ui_to_tree = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "parse_ui_to_tree"));
        let has_generate_wm_html_page = loaded
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(func) if func.name == "generate_wm_html_page"));

        assert!(has_run_web_wm);
        assert!(has_parse_ui_to_tree);
        assert!(has_generate_wm_html_page);
    }

    #[test]
    fn test_extract_startup_config_with_app_type() {
        let source = r#"
@app_type("gui")
fn main():
    pass
"#;
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().expect("parse ok");
        let config = extract_startup_config(&module);

        assert!(config.is_some());
        let config = config.unwrap();
        assert_eq!(config.app_type, StartupAppType::Gui);
        assert!(config.has_app_type);
    }

    #[test]
    fn test_extract_startup_config_with_window_hints() {
        let source = r#"
@window_hints(width=1920, height=1080, title="Test App")
fn main():
    pass
"#;
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().expect("parse ok");
        let config = extract_startup_config(&module);

        assert!(config.is_some());
        let config = config.unwrap();
        assert_eq!(config.window_hints.width, 1920);
        assert_eq!(config.window_hints.height, 1080);
        assert_eq!(config.window_hints.title, "Test App");
        assert!(config.has_window_hints);
    }

    #[test]
    fn test_extract_startup_config_combined() {
        let source = r#"
@app_type("gui")
@window_hints(width=800, height=600, title="My Game")
fn main():
    pass
"#;
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().expect("parse ok");
        let config = extract_startup_config(&module);

        assert!(config.is_some());
        let config = config.unwrap();
        assert_eq!(config.app_type, StartupAppType::Gui);
        assert!(config.has_app_type);
        assert_eq!(config.window_hints.width, 800);
        assert_eq!(config.window_hints.height, 600);
        assert_eq!(config.window_hints.title, "My Game");
        assert!(config.has_window_hints);
    }

    #[test]
    fn test_extract_startup_config_no_main() {
        let source = r#"
fn other():
    pass
"#;
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().expect("parse ok");
        let config = extract_startup_config(&module);

        assert!(config.is_none());
    }

    #[test]
    fn test_extract_startup_config_main_no_decorators() {
        let source = r#"
fn main():
    pass
"#;
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().expect("parse ok");
        let config = extract_startup_config(&module);

        assert!(config.is_some());
        let config = config.unwrap();
        assert_eq!(config.app_type, StartupAppType::Cli); // Default
        assert!(!config.has_app_type);
        assert!(!config.has_window_hints);
    }

    #[test]
    fn test_extract_startup_config_partial_window_hints() {
        let source = r#"
@window_hints(width=1600)
fn main():
    pass
"#;
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().expect("parse ok");
        let config = extract_startup_config(&module);

        assert!(config.is_some());
        let config = config.unwrap();
        assert_eq!(config.window_hints.width, 1600);
        assert_eq!(config.window_hints.height, 720); // Default
        assert_eq!(config.window_hints.title, "Simple Application"); // Default
        assert!(config.has_window_hints);
    }

    #[test]
    fn test_strip_optionals_preserves_question_mark_in_strings() {
        let input = r#"val c = "env_seed[0] ? env_seed : \"seed\""
fn foo(x: Int?) -> text?:
    pass
"#;
        let result = strip_optionals(input.to_string());
        assert!(
            result.contains("env_seed[0] ? env_seed"),
            "? inside string was stripped: {}",
            result
        );
        assert!(!result.contains("Int?"), "Int? in code was NOT stripped: {}", result);
        assert!(
            !result.contains("text?"),
            "text? should have been stripped by caller, but strip_optionals does not strip text?"
        );
    }

    #[test]
    fn test_strip_optionals_c_wrapper_string() {
        let input = r#"    val c_src = "perror(env_seed && env_seed[0] ? env_seed : \"simple bootstrap seed\");\n"
"#;
        let result = strip_optionals(input.to_string());
        assert!(
            result.contains("env_seed[0] ? env_seed"),
            "C ternary ? was stripped! Result: {}",
            result
        );
    }

    #[test]
    fn test_protect_question_marks_in_strings() {
        let input = r#""hello ? world""#;
        let result = protect_question_marks_in_strings(input);
        assert!(!result.contains('?'), "? should be replaced with sentinel");
        assert!(result.contains("QMARK"), "sentinel should be present");
    }

    // --- warn_method_arity_collisions / find_method_arity_collisions ---
    //
    // Non-vacuity proof for the `compiler_impl_block_method_arity_collision`
    // detector: fires on the BeDomNode-shaped repro (two `static fn element`
    // overloads differing only in arity, matching the real defect in
    // `src/lib/gc_async_mut/gpu/browser_engine/dom.spl`), and stays silent on
    // two negative controls that a naive text scanner would misfire on.

    #[test]
    fn method_arity_collision_fires_on_bedomnode_shaped_repro() {
        let source = r#"
class BeDomNode:
    node_id: i64
    tag_name: text

impl BeDomNode:
    static fn element(tag_name: text) -> BeDomNode:
        return BeDomNode(node_id: 0, tag_name: tag_name)

    static fn element(node_id: i64, tag_name: text) -> BeDomNode:
        return BeDomNode(node_id: node_id, tag_name: tag_name)
"#;
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().expect("parse ok");

        let findings = find_method_arity_collisions(&module);
        assert_eq!(findings.len(), 1, "expected exactly one collision, got {:?}", findings);
        let finding = &findings[0];
        assert_eq!(finding.class_name, "BeDomNode");
        assert_eq!(finding.method_name, "element");
        assert_eq!(finding.arities, vec![1, 2]);

        let rendered = finding.render();
        assert!(rendered.contains("BeDomNode"));
        assert!(rendered.contains("element"));
        assert!(rendered.contains('1'));
        assert!(rendered.contains('2'));
        assert!(rendered.contains("JIT dispatch"));
        assert!(rendered.contains("[compiler_impl_block_method_arity_collision]"));
    }

    #[test]
    fn method_arity_collision_silent_when_methods_differ_only_in_type_not_arity() {
        // Same name, same arity (1 param each) but different param types.
        // Not the arity-collision hazard this check targets: must stay silent
        // so the detector isn't a blanket "duplicate method name" scanner.
        let source = r#"
class Wrapper:
    value: i64

impl Wrapper:
    static fn make(value: i64) -> Wrapper:
        return Wrapper(value: value)

    static fn make(value: text) -> Wrapper:
        return Wrapper(value: 0)
"#;
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().expect("parse ok");

        let findings = find_method_arity_collisions(&module);
        assert!(
            findings.is_empty(),
            "same-arity, different-type overloads must not fire the arity-collision check: {:?}",
            findings
        );
    }

    #[test]
    fn method_arity_collision_silent_for_nested_extern_fn_inside_method_body() {
        // A local `extern fn` declared inside a method body must NOT be
        // confused with an impl-block-level method of the same name at a
        // different arity — this is exactly the false-positive class a
        // text/indentation scanner produced. Structurally, nested
        // declarations live in the method's `body`, never in
        // `ImplBlock.methods`, so this must stay silent.
        let source = r#"
class Wrapper:
    value: i64

impl Wrapper:
    static fn make(value: i64) -> Wrapper:
        extern fn make(a: i64, b: i64, c: i64) -> i64
        return Wrapper(value: value)
"#;
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().expect("parse ok");

        let findings = find_method_arity_collisions(&module);
        assert!(
            findings.is_empty(),
            "nested extern fn inside a method body must not be treated as an impl-block method: {:?}",
            findings
        );
    }

    #[test]
    fn method_arity_collision_silent_for_comment_mentioning_a_different_arity() {
        // A comment whose TEXT happens to describe a same-named method at a
        // different arity (exactly the shape of the real explanatory comment
        // above `element_with_id` in dom.spl, e.g. "two `static fn element`
        // co-compiled definitions") must not be mistaken for a second
        // definition. This is a structural AST check over `ImplBlock.methods`
        // — comments never become AST nodes — but this test pins that
        // guarantee explicitly so a future regression (e.g. a parser change
        // that leaks doc-comment text into the item list) is caught here.
        let source = r#"
class Wrapper:
    value: i64

impl Wrapper:
    static fn make(value: i64) -> Wrapper:
        """Construct a Wrapper."""
        Wrapper(value: value)

    # Named distinctly from `make(value)` above rather than overloaded on
    # arity: two `static fn make` co-compiled definitions with differing
    # signatures (e.g. static fn make(a: i64, b: i64, c: i64)) would corrupt
    # struct-field reads under JIT.
    static fn make_pair(value: i64, other: i64) -> Wrapper:
        Wrapper(value: value + other)
"#;
        let mut parser = simple_parser::Parser::new(source);
        let module = parser.parse().expect("parse ok");

        let findings = find_method_arity_collisions(&module);
        assert!(
            findings.is_empty(),
            "a comment describing a differently-named/differently-arity method must not fire: {:?}",
            findings
        );
    }

    /// Not a correctness test — a repo-wide census of real
    /// `compiler_impl_block_method_arity_collision` sites under `src/`.
    /// `#[ignore]`d so normal `cargo test` runs don't pay the walk cost; run
    /// explicitly with `cargo test -p simple-compiler --lib
    /// pipeline::module_loader::tests::scan_repo_for_method_arity_collisions
    /// -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn scan_repo_for_method_arity_collisions() {
        // CARGO_MANIFEST_DIR is <repo>/src/compiler_rust/compiler; two levels
        // up lands on <repo>/src.
        let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let src_root = manifest_dir
            .join("../..")
            .canonicalize()
            .expect("resolve repo src/ root from CARGO_MANIFEST_DIR");
        assert!(
            src_root.ends_with("src"),
            "expected repo src/ root, got {}",
            src_root.display()
        );

        let mut spl_files = Vec::new();
        collect_spl_files(&src_root, &mut spl_files);

        // Dedupe by canonicalized real path: symlinked mirrors of the same
        // tree (e.g. src/std -> src/lib) must not count the same source file
        // twice.
        let mut seen_real_paths = std::collections::HashSet::new();
        spl_files.retain(|p| match p.canonicalize() {
            Ok(real) => seen_real_paths.insert(real),
            Err(_) => true, // keep unreadable paths so read_to_string reports the failure below
        });
        spl_files.sort();

        let mut parse_failures = 0usize;
        let mut total_findings = 0usize;
        let mut sites: Vec<String> = Vec::new();
        for file in &spl_files {
            let Ok(source) = fs::read_to_string(file) else {
                parse_failures += 1;
                continue;
            };
            let mut parser = simple_parser::Parser::new(&source);
            let module = match parser.parse() {
                Ok(m) => m,
                Err(_) => {
                    parse_failures += 1;
                    continue;
                }
            };
            for finding in find_method_arity_collisions(&module) {
                total_findings += 1;
                sites.push(format!(
                    "{}: class `{}` method `{}` arities {:?}",
                    file.display(),
                    finding.class_name,
                    finding.method_name,
                    finding.arities
                ));
            }
        }

        eprintln!(
            "scan_repo_for_method_arity_collisions: {} .spl files scanned, {} failed to parse, \
             {} arity-collision site(s) found",
            spl_files.len(),
            parse_failures,
            total_findings
        );
        for site in &sites {
            eprintln!("  {site}");
        }
    }

    fn collect_spl_files(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                collect_spl_files(&path, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("spl") {
                out.push(path);
            }
        }
    }

    #[test]
    fn same_signature_summary_is_default_visible_compact_and_tagged() {
        assert!(super::render_same_signature_summary(&[]).is_none());
        let two = vec!["_shared_helper".to_string(), "shared_public".to_string()];
        let s = super::render_same_signature_summary(&two).unwrap();
        assert!(s.contains("`_shared_helper`") && s.contains("`shared_public`"));
        assert!(s.contains("[compiler_cross_module_private_symbol_collision]"));
        let many: Vec<String> = (0..40).map(|i| format!("f{i}")).collect();
        let s = super::render_same_signature_summary(&many).unwrap();
        assert!(s.contains("40 function name(s)") && s.contains("and 28 more"));
        assert!(!s.contains("`f20`"), "summary must stay compact");
    }

    #[test]
    fn source_might_define_requested_symbol_ignores_use_imports_locals_and_comments() {
        let posix_path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../lib/nogc_sync_mut/io/stdin_command_posix_v1.spl");
        let posix_source = fs::read_to_string(&posix_path).expect("read stdin_command_posix_v1.spl");

        for unrelated in [
            "file_hash_sha256",
            "file_size_raw",
            "file_is_regular_no_follow",
            "OwnedProcessLease",
            "owner",
            "result",
            "stdout",
            "stderr",
            "error",
            "lease",
        ] {
            assert!(
                !super::source_might_define_requested_symbol(&posix_source, &[unrelated.to_string()]),
                "stdin_command_posix_v1.spl must not falsely match `{unrelated}`"
            );
        }

        for defined in [
            "StdinCommandPlatformOwnerV1",
            "StdinCommandPlatformTurnV1",
            "stdin_command_platform_file_no_follow_v1",
        ] {
            assert!(
                super::source_might_define_requested_symbol(&posix_source, &[defined.to_string()]),
                "stdin_command_posix_v1.spl should match its top-level `{defined}`"
            );
        }
    }

    #[test]
    fn source_might_define_requested_symbol_matches_reexports_and_top_level_decls() {
        let sample = r#"
# fn commented_out():
"""
struct InsideDocstring:
    x: i64
"""
use std.other.{imported_a,
    imported_b}
pub use std.reexported.{
    ReexportAlpha,
    ReexportBeta
}
export exported_gamma,
    exported_delta
val top_val_prefix_only = 1
pub fn top_fn(arg: i64):
    val local_only = 2
"#;
        for absent in ["commented_out", "InsideDocstring", "imported_a", "imported_b", "top_val", "local_only", "arg"] {
            assert!(
                !super::source_might_define_requested_symbol(sample, &[absent.to_string()]),
                "must not match `{absent}`"
            );
        }
        for present in [
            "ReexportAlpha",
            "ReexportBeta",
            "exported_gamma",
            "exported_delta",
            "top_val_prefix_only",
            "top_fn",
        ] {
            assert!(
                super::source_might_define_requested_symbol(sample, &[present.to_string()]),
                "must match `{present}`"
            );
        }
    }

    #[test]
    fn declare_bare_top_level_assignments_entry_rewrites_all_caps_only() {
        let mut module = simple_parser::Parser::new("use pkg.a.{a_get}\nFOO_K = 1\nx = 2\n")
            .parse()
            .unwrap();
        let empty = HashSet::new();
        super::declare_bare_top_level_assignments_with_options(&mut module.items, &empty, true);

        assert!(
            matches!(
                &module.items[1],
                Node::Let(stmt)
                    if matches!(&stmt.pattern, simple_parser::ast::Pattern::Identifier(n) if n == "FOO_K")
                        && stmt.mutability == simple_parser::ast::Mutability::Immutable
            ),
            "entry ALL_CAPS bare assignment FOO_K = 1 must rewrite to Let(Immutable), got {:?}",
            module.items[1]
        );
        assert!(
            matches!(
                &module.items[2],
                Node::Assignment(assign)
                    if matches!(&assign.target, Expr::Identifier(n) if n == "x")
            ),
            "entry lowercase bare assignment x = 2 must stay Assignment to preserve IMMUTABLE_VARS diagnostic, got {:?}",
            module.items[2]
        );
    }

    #[test]
    fn declare_bare_top_level_assignments_entry_keeps_explicit_import_as_assignment() {
        let mut module = simple_parser::Parser::new("use pkg.a.{FOO_K}\nFOO_K = 1\n")
            .parse()
            .unwrap();
        let empty = HashSet::new();
        super::declare_bare_top_level_assignments_with_options(&mut module.items, &empty, true);

        assert!(
            matches!(
                &module.items[1],
                Node::Assignment(assign)
                    if matches!(&assign.target, Expr::Identifier(n) if n == "FOO_K")
            ),
            "entry explicitly imported FOO_K must stay Assignment, got {:?}",
            module.items[1]
        );
    }

    #[test]
    fn declare_bare_top_level_assignments_glob_extra_bound_keeps_assignment() {
        let mut module = simple_parser::Parser::new("use pkg.a.*\nFOO_K = 1\nLOCAL_K = 2\n")
            .parse()
            .unwrap();
        let mut extra = HashSet::new();
        extra.insert("FOO_K".to_string());
        super::declare_bare_top_level_assignments_with_options(&mut module.items, &extra, true);

        assert!(
            matches!(
                &module.items[1],
                Node::Assignment(assign)
                    if matches!(&assign.target, Expr::Identifier(n) if n == "FOO_K")
            ),
            "glob-bound FOO_K must stay Assignment, got {:?}",
            module.items[1]
        );
        assert!(
            matches!(
                &module.items[2],
                Node::Let(stmt)
                    if matches!(&stmt.pattern, simple_parser::ast::Pattern::Identifier(n) if n == "LOCAL_K")
                        && stmt.mutability == simple_parser::ast::Mutability::Immutable
            ),
            "unbound LOCAL_K must rewrite to Let(Immutable), got {:?}",
            module.items[2]
        );
    }

    #[test]
    fn declare_bare_top_level_assignments_trailing_underscore_all_caps_is_mutable() {
        let mut module = simple_parser::Parser::new("FOO_ = 1\nFOO_ = 2\nx_ = 3\nx_ = 4\n")
            .parse()
            .unwrap();
        let empty = HashSet::new();
        super::declare_bare_top_level_assignments_with_options(&mut module.items, &empty, true);

        for (idx, expected_name) in [(0, "FOO_"), (2, "x_")] {
            assert!(
                matches!(
                    &module.items[idx],
                    Node::Let(stmt)
                        if matches!(&stmt.pattern, simple_parser::ast::Pattern::Identifier(n) if n == expected_name)
                            && stmt.mutability == simple_parser::ast::Mutability::Mutable
                ),
                "trailing-underscore `{expected_name}` at item {idx} must rewrite to Let(Mutable), got {:?}",
                module.items[idx]
            );
        }
        for (idx, expected_name) in [(1, "FOO_"), (3, "x_")] {
            assert!(
                matches!(
                    &module.items[idx],
                    Node::Assignment(assign)
                        if matches!(&assign.target, Expr::Identifier(n) if n == expected_name)
                ),
                "reassignment `{expected_name}` at item {idx} must stay Assignment, got {:?}",
                module.items[idx]
            );
        }

        let mut imported = simple_parser::Parser::new("FOO_ = 1\nFOO_ = 2\n")
            .parse()
            .unwrap();
        super::declare_bare_top_level_assignments(&mut imported.items);
        assert!(
            matches!(
                &imported.items[0],
                Node::Let(stmt)
                    if matches!(&stmt.pattern, simple_parser::ast::Pattern::Identifier(n) if n == "FOO_")
                        && stmt.mutability == simple_parser::ast::Mutability::Mutable
            ),
            "imported trailing-underscore FOO_ must rewrite to Let(Mutable), got {:?}",
            imported.items[0]
        );
    }

    #[test]
    fn declare_bare_top_level_assignments_entry_var_then_bare_stays_reassignment() {
        let mut module = simple_parser::Parser::new("var x = 1\nx = 2\nvar FOO_K = 1\nFOO_K = 2\n")
            .parse()
            .unwrap();
        let empty = HashSet::new();
        super::declare_bare_top_level_assignments_with_options(&mut module.items, &empty, true);

        for (idx, expected_name) in [(0, "x"), (2, "FOO_K")] {
            assert!(
                matches!(
                    &module.items[idx],
                    Node::Let(stmt)
                        if matches!(&stmt.pattern, simple_parser::ast::Pattern::Identifier(n) if n == expected_name)
                            && stmt.mutability == simple_parser::ast::Mutability::Mutable
                ),
                "var `{expected_name}` at item {idx} must stay mutable Let, got {:?}",
                module.items[idx]
            );
        }
        for (idx, expected_name) in [(1, "x"), (3, "FOO_K")] {
            assert!(
                matches!(
                    &module.items[idx],
                    Node::Assignment(assign)
                        if matches!(&assign.target, Expr::Identifier(n) if n == expected_name)
                ),
                "`{expected_name}` reassignment at item {idx} must stay Assignment, got {:?}",
                module.items[idx]
            );
        }
    }

    #[test]
    fn collect_glob_import_bindings_includes_bare_top_level_assignments() {
        let temp = tempfile::tempdir().unwrap();
        let pkg = temp.path().join("pkg");
        fs::create_dir_all(&pkg).unwrap();
        let b_path = pkg.join("b.spl");
        let entry_path = temp.path().join("entry.spl");
        fs::write(&b_path, "FOO_K = 10\n").unwrap();
        fs::write(&entry_path, "use pkg.b.*\nFOO_K = 1\n").unwrap();

        let module = simple_parser::Parser::new(&fs::read_to_string(&entry_path).unwrap())
            .parse()
            .unwrap();
        let bound = super::collect_glob_import_bindings(&module.items, temp.path(), &entry_path);
        assert!(bound.contains("FOO_K"), "expected bare-assigned FOO_K in {bound:?}");
    }

    #[test]
    fn collect_glob_import_bindings_handles_transitive_and_cyclic_reexports() {
        let temp = tempfile::tempdir().unwrap();
        let pkg = temp.path().join("pkg");
        fs::create_dir_all(&pkg).unwrap();
        let a_path = pkg.join("a.spl");
        let b_path = pkg.join("b.spl");
        let entry_path = temp.path().join("entry.spl");
        fs::write(&a_path, "val FOO_K = 10\nexport use b.*\n").unwrap();
        fs::write(&b_path, "const BAR_K = 20\nexport use a.*\n").unwrap();
        fs::write(&entry_path, "use pkg.a.*\nFOO_K = 1\nBAR_K = 2\n").unwrap();

        let module = simple_parser::Parser::new(&fs::read_to_string(&entry_path).unwrap())
            .parse()
            .unwrap();
        let bound = super::collect_glob_import_bindings(&module.items, temp.path(), &entry_path);
        assert!(bound.contains("FOO_K"), "expected FOO_K in {bound:?}");
        assert!(bound.contains("BAR_K"), "expected BAR_K in {bound:?}");
    }

    #[test]
    fn declare_bare_top_level_assignments_ignores_bare_local_export() {
        let mut module = simple_parser::Parser::new("export MY_CONST\nMY_CONST = 7\n")
            .parse()
            .unwrap();
        super::declare_bare_top_level_assignments(&mut module.items);

        let let_stmt = module
            .items
            .iter()
            .find_map(|item| match item {
                Node::Let(stmt) => Some(stmt),
                _ => None,
            })
            .expect("bare local export must not prevent rewriting MY_CONST = 7 to Let");
        assert!(matches!(
            &let_stmt.pattern,
            simple_parser::ast::Pattern::Identifier(name) if name == "MY_CONST"
        ));
        assert_eq!(let_stmt.mutability, simple_parser::ast::Mutability::Immutable);
    }

    #[test]
    fn declare_bare_top_level_assignments_uses_alias_not_original_for_aliased_import() {
        let mut module = simple_parser::Parser::new(
            "use val_owner.{BMC_BLOCK_KIND as OTHER_KIND}\nBMC_BLOCK_KIND = 9\nOTHER_KIND = 10\n",
        )
        .parse()
        .unwrap();
        super::declare_bare_top_level_assignments(&mut module.items);

        assert!(
            matches!(
                &module.items[1],
                Node::Let(stmt)
                    if matches!(&stmt.pattern, simple_parser::ast::Pattern::Identifier(n) if n == "BMC_BLOCK_KIND")
                        && stmt.mutability == simple_parser::ast::Mutability::Immutable
            ),
            "unaliased original name BMC_BLOCK_KIND must be declared locally, got {:?}",
            module.items[1]
        );
        assert!(
            matches!(
                &module.items[2],
                Node::Assignment(assign)
                    if matches!(&assign.target, Expr::Identifier(n) if n == "OTHER_KIND")
            ),
            "bound alias OTHER_KIND must stay an Assignment, got {:?}",
            module.items[2]
        );
    }

    #[test]
    fn declare_bare_top_level_assignments_tracks_common_use_and_multi_use_bindings() {
        let mut module = simple_parser::Parser::new(
            "common use pkg.a.{SHARED_VAR}\nuse pkg.a.FIRST_VAR, pkg.b.SECOND_VAR\nSHARED_VAR = 1\nFIRST_VAR = 2\nSECOND_VAR = 3\nLOCAL_ONLY = 4\n",
        )
        .parse()
        .unwrap();
        super::declare_bare_top_level_assignments(&mut module.items);

        for (idx, expected_name) in [(2, "SHARED_VAR"), (3, "FIRST_VAR"), (4, "SECOND_VAR")] {
            assert!(
                matches!(
                    &module.items[idx],
                    Node::Assignment(assign)
                        if matches!(&assign.target, Expr::Identifier(n) if n == expected_name)
                ),
                "imported `{expected_name}` at item {idx} must stay Assignment, got {:?}",
                module.items[idx]
            );
        }
        assert!(
            matches!(
                &module.items[5],
                Node::Let(stmt)
                    if matches!(&stmt.pattern, simple_parser::ast::Pattern::Identifier(n) if n == "LOCAL_ONLY")
            ),
            "unbound LOCAL_ONLY must rewrite to Let, got {:?}",
            module.items[5]
        );
    }

    #[test]
    fn resolve_numbered_parts_prefers_numbered_layer_over_nested_subdir() {
        clear_pipeline_dir_listing_cache();
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        let mold = src.join("compiler/70.backend/linker/mold.spl");
        let driver_foo = src.join("compiler/80.driver/backend/foo.spl");
        let alpha_bar = src.join("compiler/10.alpha/backend/bar.spl");
        fs::create_dir_all(mold.parent().unwrap()).unwrap();
        fs::create_dir_all(driver_foo.parent().unwrap()).unwrap();
        fs::create_dir_all(alpha_bar.parent().unwrap()).unwrap();
        fs::write(&mold, "fn probe():\n    pass\n").unwrap();
        fs::write(&driver_foo, "fn foo():\n    pass\n").unwrap();
        fs::write(&alpha_bar, "fn bar():\n    pass\n").unwrap();

        let mold_parts: Vec<String> = ["compiler", "backend", "linker", "mold"]
            .into_iter()
            .map(str::to_string)
            .collect();
        let mold_import = use_stmt(
            &["compiler", "backend", "linker", "mold"],
            ImportTarget::Group(vec![ImportTarget::Single("probe".to_string())]),
        );
        assert_eq!(
            resolve_numbered_parts_from_root(&src, &mold_parts, &mold_import),
            Some(mold)
        );

        let driver_parts: Vec<String> = ["compiler", "driver", "backend", "foo"]
            .into_iter()
            .map(str::to_string)
            .collect();
        let driver_import = use_stmt(
            &["compiler", "driver", "backend", "foo"],
            ImportTarget::Group(vec![ImportTarget::Single("foo".to_string())]),
        );
        assert_eq!(
            resolve_numbered_parts_from_root(&src, &driver_parts, &driver_import),
            Some(driver_foo)
        );
    }

    #[test]
    fn strip_self_preserves_flattened_module_owner_attrs_once() {
        clear_module_source_text_cache();
        let temp = tempfile::tempdir().unwrap();
        let grand = temp.path().join("grand.spl");
        let child = temp.path().join("child.spl");
        let entry = temp.path().join("entry.spl");
        fs::write(&grand, "fn grand_fn() -> i64:\n    2\n").unwrap();
        fs::write(&child, "use grand.{grand_fn}\n\nfn child_fn() -> i64:\n    grand_fn()\n").unwrap();
        fs::write(&entry, "use child.{child_fn}\n\nfn main() -> i64:\n    child_fn()\n").unwrap();

        let module = load_module_with_imports_deferring_lazy(&entry, &mut HashSet::new())
            .expect("load_module_with_imports_deferring_lazy succeeds");
        let child_fn = module
            .items
            .iter()
            .find_map(|item| match item {
                Node::Function(f) if f.name == "child_fn" => Some(f),
                _ => None,
            })
            .expect("child_fn must be flattened");
        let owner_attrs = child_fn
            .attributes
            .iter()
            .filter(|attr| attr.name.starts_with(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX))
            .count();
        assert_eq!(owner_attrs, 1, "flattened child function must be tagged with owner once");
    }

    #[test]
    fn package_bare_export_definers_finds_multiline_reexports_and_bare_exports() {
        // Bug: std_init_bare_export_of_reexported_name_unbound_2026-12-22.
        clear_pipeline_dir_listing_cache();
        clear_module_source_text_cache();
        let temp = tempfile::tempdir().unwrap();
        let pkg = temp.path().join("pkg");
        fs::create_dir_all(&pkg).unwrap();
        let init_path = pkg.join("__init__.spl");
        let sibling_path = pkg.join("facade.spl");
        fs::write(
            &init_path,
            "export sym_a, sym_b, sym_c, sym_d\n",
        )
        .unwrap();
        fs::write(
            &sibling_path,
            concat!(
                "export use inner.a.{\n",
                "    sym_a,\n",
                "}\n",
                "pub use inner.b.{\n",
                "    sym_b,\n",
                "}\n",
                "use inner.c.{sym_c, sym_d}\n",
                "export sym_c,\n",
                "    sym_d\n",
            ),
        )
        .unwrap();
        let init_mod = simple_parser::Parser::new("export sym_a, sym_b, sym_c, sym_d\n")
            .parse()
            .unwrap();
        let definers = package_bare_export_definers(&init_path, &init_mod.items)
            .expect("package_bare_export_definers should return Some for __init__.spl");
        for sym in ["sym_a", "sym_b", "sym_c", "sym_d"] {
            assert_eq!(
                definers.get(sym),
                Some(&sibling_path),
                "symbol {sym} must resolve to sibling facade.spl"
            );
        }
    }
}
