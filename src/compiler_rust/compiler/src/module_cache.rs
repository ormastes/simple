//! Module caching and loading state management
//!
//! This module provides thread-local caching for loaded modules and tracking
//! of modules currently being loaded (for circular import detection).

use std::cell::RefCell;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use tracing::trace;
use crate::interpreter::{
    FUNCTION_MODULE_OWNER, FUNCTION_OVERLOADS, MODULE_ENV_BY_OWNER, MODULE_GLOBALS, MODULE_GLOBAL_BINDINGS_BY_OWNER,
    MODULE_GLOBALS_BY_OWNER, MODULE_GLOBALS_INITIAL_BY_OWNER,
};

use crate::bounded_cache::{limit_from_env, BoundedCache, CacheStats};
use crate::value::{DictMap, Env, ModuleTable, TableView, Value};
use simple_parser::ast::{ClassDef, EnumDef, FunctionDef};

// ---------------------------------------------------------------------------
// Retention bounds for the loader memos.
//
// The four bounded caches are memos of PURE, recomputable lookups: an evicted
// entry is refilled byte-identically by its owner on the next miss. That is
// what makes them the ones safe to bound.
//
// NOT bounded, deliberately:
//   * the module-DEFINITION caches (`MODULE_EXPORTS_CACHE` and friends) are not
//     memos of a pure function -- a module's exports are the result of RUNNING
//     its top level, so a refill re-executes side effects;
//   * `MODULE_EXPORT_OWNERS` and `FUNCTION_MODULE_OWNER` are side tables keyed
//     by a raw address that they do NOT themselves retain. Their keys are
//     unique only because a *different* cache holds the allocation, and unlike
//     `FILTERED_DICT_CACHE` below they re-check nothing on a hit.
// See `doc/05_design/compiler/interpreter/bounded_seed_interpreter_caches_2026-09-12.md`
// and `doc/08_tracking/bug/pointer_keyed_caches_cannot_be_bounded_2026-09-12.md`.
//
// The defaults are well above the high-water of a full
// `src/app/mcp/main.spl --help` run, so a default-configured process evicts
// nothing and behaves exactly as it did before the bound existed. They are a
// ceiling for a process that walks a much larger import graph.
// ---------------------------------------------------------------------------

/// Retention limit for `PARSED_SOURCE_CACHE`; `SIMPLE_PARSED_SOURCE_CACHE_MAX`
/// overrides, `0` means unbounded.
pub const PARSED_SOURCE_CACHE_MAX_DEFAULT: usize = 4096;
/// Retention limit for `PARSED_SOURCE_CACHE` on persistent native-compile
/// worker threads. `SIMPLE_PARSED_SOURCE_CACHE_MAX` overrides when set; kept
/// small because up to `N_threads` (e.g. 64) rayon workers stay live across
/// the whole build and each entry retains a source string AND its parsed AST.
/// Entries are pure recomputable memos, so eviction only costs a re-read and
/// re-parse on a miss in that worker.
pub const PARSED_SOURCE_CACHE_COMPILE_MAX_DEFAULT: usize = 24;
/// Retention limit for `PROBE_SOURCE_CACHE`; `SIMPLE_PROBE_SOURCE_CACHE_MAX`
/// overrides, `0` means unbounded.
pub const PROBE_SOURCE_CACHE_MAX_DEFAULT: usize = 4096;
/// Retention limit for `PROBE_SOURCE_CACHE` on persistent native-compile
/// worker threads. `SIMPLE_PROBE_SOURCE_CACHE_MAX` overrides when set; kept
/// small because up to `N_threads` workers stay live across the whole build
/// and each entry retains a whole source file string (`Arc<String>`).
pub const PROBE_SOURCE_CACHE_COMPILE_MAX_DEFAULT: usize = 64;
/// Retention limit for `PATH_KEY_CACHE`; `SIMPLE_PATH_KEY_CACHE_MAX`
/// overrides, `0` means unbounded.
pub const PATH_KEY_CACHE_MAX_DEFAULT: usize = 16384;
/// Retention limit for `FILTERED_DICT_CACHE`; `SIMPLE_FILTERED_DICT_CACHE_MAX`
/// overrides, `0` means unbounded. Lower than the others because each entry is
/// a pair of whole export maps, not a path.
pub const FILTERED_DICT_CACHE_MAX_DEFAULT: usize = 2048;

fn parsed_source_cache_max() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| limit_from_env("SIMPLE_PARSED_SOURCE_CACHE_MAX", PARSED_SOURCE_CACHE_MAX_DEFAULT))
}

/// Limit a native-compile worker should set on its thread-local
/// `PARSED_SOURCE_CACHE`: the env override when present, else the modest
/// compile-phase default. Read on the worker thread itself (the cache is
/// thread-local, so setting it anywhere else has no effect on the worker).
pub fn parsed_source_cache_compile_max() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| {
        limit_from_env("SIMPLE_PARSED_SOURCE_CACHE_MAX", PARSED_SOURCE_CACHE_COMPILE_MAX_DEFAULT)
    })
}

/// Limit a native-compile worker should set on its thread-local
/// `PROBE_SOURCE_CACHE`: the env override when present, else the modest
/// compile-phase default.
pub fn probe_source_cache_compile_max() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| {
        limit_from_env("SIMPLE_PROBE_SOURCE_CACHE_MAX", PROBE_SOURCE_CACHE_COMPILE_MAX_DEFAULT)
    })
}

fn probe_source_cache_max() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| limit_from_env("SIMPLE_PROBE_SOURCE_CACHE_MAX", PROBE_SOURCE_CACHE_MAX_DEFAULT))
}

fn path_key_cache_max() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| limit_from_env("SIMPLE_PATH_KEY_CACHE_MAX", PATH_KEY_CACHE_MAX_DEFAULT))
}

fn filtered_dict_cache_max() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| limit_from_env("SIMPLE_FILTERED_DICT_CACHE_MAX", FILTERED_DICT_CACHE_MAX_DEFAULT))
}

/// Still borrowed when either map of the memo is referenced outside the cache.
/// Both arms matter and both are the right call: the source dict is a live
/// module export map, and the filtered dict is handed out as `Value::Dict` and
/// can outlive the cache entry in an importer's env. In both cases the
/// allocation survives eviction anyway, so evicting would free nothing and only
/// cost a rebuild.
fn filtered_dict_pinned(value: &(Arc<DictMap>, Arc<DictMap>)) -> bool {
    Arc::strong_count(&value.0) > 1 || Arc::strong_count(&value.1) > 1
}

/// Mirror one cache's per-insert stats delta into the process counters.
fn mirror_stats(
    delta: CacheStats,
    evictions: &std::sync::atomic::AtomicU64,
    pinned_skips: &std::sync::atomic::AtomicU64,
    retained_max: &std::sync::atomic::AtomicU64,
) {
    if delta.evictions > 0 {
        crate::perf_counters::bump(evictions, delta.evictions);
    }
    if delta.pinned_skips > 0 {
        crate::perf_counters::bump(pinned_skips, delta.pinned_skips);
    }
    crate::perf_counters::set_max(retained_max, delta.retained_max as u64);
}

/// Check if loader tracing/summary is enabled via SIMPLE_LOADER_TRACE env var.
fn loader_stats_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var("SIMPLE_LOADER_TRACE")
            .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
            .unwrap_or(false)
    })
}

/// Diagnostic: report per-cache entry counts alongside RSS.
/// Gated behind SIMPLE_CACHE_SIZE_REPORT=<N> (report every N module loads).
fn cache_size_report_interval() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("SIMPLE_CACHE_SIZE_REPORT")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .unwrap_or(0)
    })
}

fn rss_kb() -> u64 {
    std::fs::read_to_string("/proc/self/statm")
        .ok()
        .and_then(|s| s.split_whitespace().nth(1).and_then(|v| v.parse::<u64>().ok()))
        .map(|pages| pages * 4)
        .unwrap_or(0)
}

/// Still borrowed when the caller's `Option<Arc<String>>` clone is alive.
fn probe_source_pinned(value: &Option<Arc<String>>) -> bool {
    match value {
        Some(source) => Arc::strong_count(source) > 1,
        None => false,
    }
}

thread_local! {
    /// Process-local memo for import-resolution probe source. Retention-bounded:
    /// the value is the WHOLE probe file, so an unbounded one retains every
    /// candidate a resolver ever looked at.
    static PROBE_SOURCE_CACHE: RefCell<BoundedCache<(PathBuf, u64), Option<Arc<String>>>> =
        RefCell::new(BoundedCache::new(probe_source_cache_max(), probe_source_pinned));
}

pub fn probe_source_cached(path: &Path, max_check_bytes: u64) -> Option<Arc<String>> {
    let key = (path.to_path_buf(), max_check_bytes);
    if let Some(hit) = PROBE_SOURCE_CACHE.with(|cache| cache.borrow().get(&key)) {
        crate::perf_counters::bump(&crate::perf_counters::PROBE_SOURCE_HITS, 1);
        return hit;
    }
    crate::perf_counters::bump(&crate::perf_counters::PROBE_SOURCE_READS, 1);
    let value = match std::fs::metadata(path) {
        Ok(metadata) if metadata.len() > max_check_bytes => None,
        _ => crate::read_trace::rts(file!(), line!(), path).ok().map(Arc::new),
    };
    // `value` is alive across the insert, so the entry just filled is pinned and
    // cannot be chosen as its own victim.
    let delta = PROBE_SOURCE_CACHE.with(|cache| cache.borrow_mut().insert(key, value.clone()));
    mirror_stats(
        delta,
        &crate::perf_counters::PROBE_SOURCE_EVICTIONS,
        &crate::perf_counters::PROBE_SOURCE_PINNED_SKIPS,
        &crate::perf_counters::PROBE_SOURCE_RETAINED_MAX,
    );
    value
}

pub fn clear_probe_source_cache() {
    PROBE_SOURCE_CACHE.with(|cache| cache.borrow_mut().clear());
}

/// Test-only retention control: cargo tests cannot use the env overrides,
/// which latch in a process-global `OnceLock` shared by every parallel test.
pub fn probe_source_cache_set_limit(limit: usize) {
    PROBE_SOURCE_CACHE.with(|cache| cache.borrow_mut().set_limit(limit));
}

pub fn probe_source_cache_stats() -> CacheStats {
    PROBE_SOURCE_CACHE.with(|cache| cache.borrow().stats())
}

pub fn probe_source_cache_len() -> usize {
    PROBE_SOURCE_CACHE.with(|cache| cache.borrow().len())
}

thread_local! {
    /// Cross-lane source+AST cache: one read and parse per physical file and OS.
    ///
    /// The HIR lowerer and the interpreter each walked the same import graph
    /// with a private cache that the other could not see, so every file both
    /// lanes reach was read and fully re-parsed twice. Measured on
    /// `src/app/mcp/main.spl --help` (`SIMPLE_READ_TRACE=1`, realpaths):
    /// lowerer 117 physical files, interpreter 128, intersection 117 --
    /// 1,265,979 bytes parsed a second time for nothing.
    ///
    /// Keyed by OS plus `normalize_path_key`, the canonical key the exports cache
    /// uses, so alias spellings of one file (`src/std` -> `lib`,
    /// relative vs absolute) share one entry.
    ///
    /// INVALIDATION: none, per process -- which is exactly the policy BOTH
    /// lanes already had (`IMPORTED_MODULE_AST` and `MODULE_EXPORTS_CACHE` are
    /// both plain per-process memos with no stamp), so the unified cache is no
    /// weaker than either. A `src/lib/**` edit is still picked up by the next
    /// run; nothing is baked into the binary.
    /// RETENTION: bounded (`PARSED_SOURCE_CACHE_MAX_DEFAULT`,
    /// `SIMPLE_PARSED_SOURCE_CACHE_MAX`). This is the memory-dominant loader
    /// cache -- every entry holds a whole source string AND its parsed AST --
    /// so it is the one an unbounded process grows on. An entry still borrowed
    /// by either lane is never evicted; see `shared_source_pinned`.
    static PARSED_SOURCE_CACHE: RefCell<BoundedCache<(PathBuf, crate::pipeline::cfg_strip::CfgTarget), SharedSource>> =
        RefCell::new(BoundedCache::new(parsed_source_cache_max(), shared_source_pinned));

    /// Source text of entries whose AST was handed to the interpreter BY
    /// OWNERSHIP (`take_shared_ast`). Keeping the exact bytes means a later
    /// `shared_source` for the same file re-parses what the first read saw --
    /// never a fresh disk read -- so the result is identical to a cache hit
    /// (the parser is deterministic), only slower. Source text is ~1/17 of
    /// the AST it produced, which is the whole point of releasing the AST.
    static RELEASED_SOURCE_TEXT: RefCell<HashMap<(PathBuf, crate::pipeline::cfg_strip::CfgTarget), Arc<String>>> = RefCell::new(HashMap::new());
}

/// Hand the interpreter an owned AST for `path`, releasing the cache's copy
/// when nobody else borrows it.
///
/// The interpreter consumes a module's items by value, so it used to
/// deep-clone the shared AST (`(*ast).clone()`), leaving TWO full ASTs per
/// module alive for the rest of the run: the cache's and the interpreter's.
/// Measured on `src/app/browser/main.spl` (513 modules, 10 MB source): the
/// cache side alone was ~300 MB of the 1.4 GB peak.
///
/// The entry is released only when the cache and `ast` (the caller's handle)
/// are the sole owners -- i.e. `shared_source_pinned` would allow evicting it
/// once the caller drops its handle. Otherwise (a HIR lowerer still holds the
/// Arc) this falls back to the old deep clone, so a live borrow is never
/// disturbed. Both paths yield a tree equal to the parse of the cached bytes.
pub fn take_shared_ast(path: &Path, ast: Arc<simple_parser::ast::Module>) -> simple_parser::ast::Module {
    let key = (normalize_path_key(path), crate::pipeline::cfg_strip::cfg_target());
    let released = PARSED_SOURCE_CACHE.with(|cache| {
        let mut cache = cache.borrow_mut();
        let source = match cache.get(&key) {
            Some(SharedSource::Parsed {
                source,
                ast: Ok(cached),
            }) if Arc::ptr_eq(&cached, &ast) => {
                // Owners here: cache entry + `cached` (from get) + `ast`.
                if Arc::strong_count(&ast) != 3 {
                    return false;
                }
                source
            }
            _ => return false,
        };
        cache.remove(&key);
        RELEASED_SOURCE_TEXT.with(|r| r.borrow_mut().insert(key, source));
        true
    });
    if released {
        crate::perf_counters::bump(&crate::perf_counters::INTERP_MODULE_AST_TAKEN, 1);
    }
    Arc::try_unwrap(ast).unwrap_or_else(|shared| (*shared).clone())
}

/// Still borrowed when ANY payload `Arc` of the entry is shared outside the
/// cache. Both arms matter: the interpreter holds the `source` while it strips
/// `@cfg` globals, the HIR lowerer holds the `ast` while it registers imported
/// symbols, and the error text is handed out on the failure paths. Checking
/// only one of them would let a live entry be freed.
fn shared_source_pinned(value: &SharedSource) -> bool {
    match value {
        SharedSource::Parsed { source, ast } => {
            Arc::strong_count(source) > 1
                || match ast {
                    Ok(parsed) => Arc::strong_count(parsed) > 1,
                    Err(message) => Arc::strong_count(message) > 1,
                }
        }
        SharedSource::ReadError(message) => Arc::strong_count(message) > 1,
    }
}

/// One physical file, read once and parsed once, borrowed by both lanes.
#[derive(Clone)]
pub enum SharedSource {
    /// Read succeeded. `source` is CRLF-normalized.
    Parsed {
        source: Arc<String>,
        /// The parse of exactly those bytes, or the parse error's `Display` text.
        /// Keeping the TEXT (the error is not `Clone`) is what lets every lane
        /// rebuild its own diagnostic byte-identically from a shared entry.
        ast: Result<Arc<simple_parser::ast::Module>, Arc<str>>,
    },
    /// Read failed. Holds the `std::io::Error`'s `Display` text rather than the
    /// error (which is not `Clone`), so each lane rebuilds its own message
    /// byte-identically instead of inventing a new one.
    ReadError(Arc<str>),
}

impl SharedSource {
    /// The parsed AST, or `None` when unreadable or unparseable. This is what
    /// the HIR lowerer consumes; it treats both failures the same way.
    pub fn ast(&self) -> Option<Arc<simple_parser::ast::Module>> {
        match self {
            SharedSource::Parsed { ast, .. } => ast.clone().ok(),
            SharedSource::ReadError(_) => None,
        }
    }
}

/// Look up a file in the cross-lane cache WITHOUT filling it.
///
/// Split from `shared_source` so a caller can attribute a miss to its own lane
/// (the lowerer's `IMPORT_AST_PARSES` counts the parses that lane caused).
pub fn shared_source_lookup(path: &Path) -> Option<SharedSource> {
    shared_source_lookup_for_target(path, crate::pipeline::cfg_strip::cfg_target())
}

/// Look up only the AST selected for this compilation target OS.
pub fn shared_source_lookup_for_target(path: &Path, target: crate::pipeline::cfg_strip::CfgTarget) -> Option<SharedSource> {
    let key = (normalize_path_key(path), target);
    PARSED_SOURCE_CACHE.with(|cache| cache.borrow().get(&key))
}

/// Read + parse `path` once per process, shared by every lane. See
/// `PARSED_SOURCE_CACHE`.
pub fn shared_source(path: &Path) -> SharedSource {
    shared_source_for_target(path, crate::pipeline::cfg_strip::cfg_target())
}

/// Seed the cross-lane cache with a parse the module loader already did, so
/// the HIR import loader does not parse the same file a second time.
///
/// `raw` is the CRLF-normalized file text, `parsed_text` the exact text the
/// caller parsed into `ast`. The entry is filled only when `parsed_text` is
/// byte-identical to what `shared_source_for_target` would parse for this
/// process's target (`strip_os_when_blocks(raw, cfg_target())`): the same text
/// through the same parser is the same AST, so no lane can observe the
/// difference. Otherwise (an `@cfg(<arch>)` global stripped, bootstrap
/// leniency, a parse-time rewrite) the cache is left to parse its own copy.
/// Never replaces an entry, nor one whose AST was released to the interpreter.
/// doc/08_tracking/bug/hir_import_reparses_loader_modules_2026-11-24.md
pub fn shared_source_seed(path: &Path, raw: String, parsed_text: &str, ast: &simple_parser::ast::Module) {
    let target = crate::pipeline::cfg_strip::cfg_target();
    let key = (normalize_path_key(path), target);
    if PARSED_SOURCE_CACHE.with(|cache| cache.borrow().get(&key).is_some())
        || RELEASED_SOURCE_TEXT.with(|r| r.borrow().contains_key(&key))
    {
        return;
    }
    let same_text = if !raw.contains("@when") && !raw.contains("@cfg") {
        raw == parsed_text
    } else {
        match crate::pipeline::cfg_strip::strip_os_when_blocks(&raw, &key.1) {
            Ok(selected) => selected == parsed_text,
            Err(_) => false,
        }
    };
    if !same_text {
        return;
    }
    crate::perf_counters::bump(&crate::perf_counters::SHARED_SRC_SEEDS, 1);
    let entry = SharedSource::Parsed {
        source: Arc::new(raw),
        ast: Ok(Arc::new(ast.clone())),
    };
    let delta = PARSED_SOURCE_CACHE.with(|cache| cache.borrow_mut().insert(key, entry.clone()));
    mirror_stats(
        delta,
        &crate::perf_counters::PARSED_SOURCE_EVICTIONS,
        &crate::perf_counters::PARSED_SOURCE_PINNED_SKIPS,
        &crate::perf_counters::PARSED_SOURCE_RETAINED_MAX,
    );
}

/// The cached parse of `path`, when it is exactly the parse of `parsed_text`:
/// the cached file text equals `raw` and `parsed_text` is what
/// `shared_source_for_target` parses for that text (the condition
/// [`shared_source_seed`] fills under). Lets the JIT lane's eager reload after
/// a deferring pass skip parsing every module a second time.
pub fn shared_source_reuse(path: &Path, raw: &str, parsed_text: &str) -> Option<simple_parser::ast::Module> {
    let target = crate::pipeline::cfg_strip::cfg_target();
    let key = (normalize_path_key(path), target);
    let hit = PARSED_SOURCE_CACHE.with(|cache| cache.borrow().get(&key))?;
    let SharedSource::Parsed { source, ast: Ok(ast) } = hit else {
        return None;
    };
    let same_text = source.as_str() == raw
        && crate::pipeline::cfg_strip::strip_os_when_blocks(raw, &key.1).is_ok_and(|selected| selected == parsed_text);
    same_text.then(|| (*ast).clone())
}

/// Preserve original source bytes while selecting OS branches before parsing.
/// Callers provide the conditional-compilation target names (`cfg_target()`).
pub fn shared_source_for_target(path: &Path, target: crate::pipeline::cfg_strip::CfgTarget) -> SharedSource {
    let key = (normalize_path_key(path), target.clone());
    if let Some(hit) = PARSED_SOURCE_CACHE.with(|cache| cache.borrow().get(&key)) {
        crate::perf_counters::bump(&crate::perf_counters::SHARED_SRC_HITS, 1);
        return hit;
    }
    // The borrow is dropped before the read/parse: filling is not re-entrant
    // today, and holding it across arbitrary work is how a RefCell panic gets
    // introduced later.
    crate::perf_counters::bump(&crate::perf_counters::SHARED_SRC_PARSES, 1);
    // An entry whose AST was released to the interpreter is re-parsed from the
    // SAME bytes it was first read as, so it can never observe a later edit
    // that a still-cached entry would not have observed either.
    if let Some(source) = RELEASED_SOURCE_TEXT.with(|r| r.borrow_mut().remove(&key)) {
        let ast = parse_shared_source(&source, &target);
        let entry = SharedSource::Parsed { source, ast };
        let delta = PARSED_SOURCE_CACHE.with(|cache| cache.borrow_mut().insert(key, entry.clone()));
        mirror_stats(
            delta,
            &crate::perf_counters::PARSED_SOURCE_EVICTIONS,
            &crate::perf_counters::PARSED_SOURCE_PINNED_SKIPS,
            &crate::perf_counters::PARSED_SOURCE_RETAINED_MAX,
        );
        return entry;
    }
    let entry = match crate::read_trace::rts(file!(), line!(), path) {
        Ok(mut source) => {
            // Normalize CRLF -> LF so indentation-sensitive parsing works on
            // all platforms. Both lanes did this before caching; do it once.
            if source.contains('\r') {
                source = source.replace('\r', "");
            }
            let ast = parse_shared_source(&source, &target);
            SharedSource::Parsed {
                source: Arc::new(source),
                ast,
            }
        }
        Err(e) => SharedSource::ReadError(Arc::from(e.to_string().as_str())),
    };
    // `entry` is alive across the insert, so the entry just filled is pinned
    // and cannot be selected as its own eviction victim.
    let delta = PARSED_SOURCE_CACHE.with(|cache| cache.borrow_mut().insert(key, entry.clone()));
    mirror_stats(
        delta,
        &crate::perf_counters::PARSED_SOURCE_EVICTIONS,
        &crate::perf_counters::PARSED_SOURCE_PINNED_SKIPS,
        &crate::perf_counters::PARSED_SOURCE_RETAINED_MAX,
    );
    entry
}

/// Cache-miss parses of [`shared_source`]. Modules the loader already parsed
/// are seeded, so a regression to re-parsing shows up here on every platform
/// (`[resolve-stats] shared_parses=`).
pub(crate) static SHARED_SOURCE_PARSES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn parse_shared_source(
    source: &str,
    target: &crate::pipeline::cfg_strip::CfgTarget,
) -> Result<Arc<simple_parser::ast::Module>, Arc<str>> {
    SHARED_SOURCE_PARSES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let selected = crate::pipeline::cfg_strip::strip_os_when_blocks(source, target)
        .map_err(|error| Arc::<str>::from(error))?;
    simple_parser::Parser::new(&selected)
        .parse()
        .map(Arc::new)
        .map_err(|error| Arc::from(error.to_string()))
}

/// Drop the cross-lane source+AST cache.
pub fn clear_parsed_source_cache() {
    PARSED_SOURCE_CACHE.with(|cache| cache.borrow_mut().clear());
    RELEASED_SOURCE_TEXT.with(|r| r.borrow_mut().clear());
}

/// Entry count -- for tests that assert "one parse per physical file" without
/// reading process-global perf counters (cargo runs tests in parallel).
pub fn parsed_source_cache_len() -> usize {
    PARSED_SOURCE_CACHE.with(|cache| cache.borrow().len())
}

/// Test-only retention control; see `probe_source_cache_set_limit`.
pub fn parsed_source_cache_set_limit(limit: usize) {
    PARSED_SOURCE_CACHE.with(|cache| cache.borrow_mut().set_limit(limit));
}

pub fn parsed_source_cache_stats() -> CacheStats {
    PARSED_SOURCE_CACHE.with(|cache| cache.borrow().stats())
}

/// Print a one-line breakdown of every never-evicted loader cache.
pub fn report_cache_sizes(tag: &str) {
    let exports = MODULE_EXPORTS_CACHE.with(|c| c.borrow().len());
    let (cls_m, cls_e) =
        MODULE_CLASSES_CACHE.with(|c| (c.borrow().len(), c.borrow().values().map(|m| m.len()).sum::<usize>()));
    let (fn_m, fn_e) =
        MODULE_FUNCTIONS_CACHE.with(|c| (c.borrow().len(), c.borrow().values().map(|m| m.len()).sum::<usize>()));
    let (en_m, en_e) =
        MODULE_ENUMS_CACHE.with(|c| (c.borrow().len(), c.borrow().values().map(|m| m.len()).sum::<usize>()));
    let partial = PARTIAL_MODULE_EXPORTS_CACHE.with(|c| c.borrow().len());
    let (env_m, env_e) =
        MODULE_ENV_BY_OWNER.with(|c| (c.borrow().len(), c.borrow().values().map(|e| e.retained_len()).sum::<usize>()));
    let (ovl_k, ovl_e) =
        FUNCTION_OVERLOADS.with(|c| (c.borrow().len(), c.borrow().values().map(|v| v.len()).sum::<usize>()));
    let parsed = parsed_source_cache_len();
    let parsed_stats = parsed_source_cache_stats();
    let probe = probe_source_cache_len();
    let probe_stats = probe_source_cache_stats();
    let path_key = path_key_cache_len();
    let path_key_stats = path_key_cache_stats();
    let filtered = FILTERED_DICT_CACHE.with(|c| c.borrow().len());
    let filtered_stats = FILTERED_DICT_CACHE.with(|c| c.borrow().stats());
    eprintln!(
        "[cache-size] {} rss_mb={} exports={} classes={}m/{}e functions={}m/{}e enums={}m/{}e partial={} env_by_owner={}m/{}e overloads={}k/{}e parsed_src={}/{} (ev={} skip={} max={}) probe_src={}/{} (ev={} skip={} max={}) path_key={}/{} (ev={} skip={} max={}) filtered_dict={}/{} (ev={} skip={} max={})",
        tag,
        rss_kb() / 1024,
        exports,
        cls_m, cls_e,
        fn_m, fn_e,
        en_m, en_e,
        partial,
        env_m, env_e,
        ovl_k, ovl_e,
        parsed, parsed_source_cache_max(),
        parsed_stats.evictions, parsed_stats.pinned_skips, parsed_stats.retained_max,
        probe, probe_source_cache_max(),
        probe_stats.evictions, probe_stats.pinned_skips, probe_stats.retained_max,
        path_key, path_key_cache_max(),
        path_key_stats.evictions, path_key_stats.pinned_skips, path_key_stats.retained_max,
        filtered, filtered_dict_cache_max(),
        filtered_stats.evictions, filtered_stats.pinned_skips, filtered_stats.retained_max,
    );
}

/// Aggregated loader statistics for diagnosing heavy-path imports.
/// Gated behind SIMPLE_LOADER_TRACE=1.
#[derive(Default)]
struct LoaderStats {
    /// Number of times each module path was visited (including cache hits)
    visit_counts: HashMap<PathBuf, u32>,
    /// Cumulative evaluation time per module in microseconds (excludes cache hits)
    eval_time_us: HashMap<PathBuf, u128>,
    /// Maximum recursion depth seen during this session
    max_depth_seen: usize,
    /// Total unique modules loaded (non-cached)
    total_loaded: usize,
    /// Total sibling preload evaluations
    sibling_preloads: usize,
}

// Thread-local cache for normalize_path_key to avoid repeated canonicalize() syscalls
thread_local! {
    /// RETENTION: bounded (`PATH_KEY_CACHE_MAX_DEFAULT`,
    /// `SIMPLE_PATH_KEY_CACHE_MAX`). A pure memo of `canonicalize`, handed out
    /// by value, so nothing can borrow an entry and the pin predicate is
    /// constant-false.
    static PATH_KEY_CACHE: RefCell<BoundedCache<PathBuf, PathBuf>> =
        RefCell::new(BoundedCache::new(path_key_cache_max(), |_| false));
    /// `module_owner_key` memo: the last (module path, owner key) pair.
    /// RETENTION: one entry; cleared together with `PATH_KEY_CACHE`.
    static LAST_MODULE_OWNER_KEY: RefCell<Option<(PathBuf, Arc<str>)>> = const { RefCell::new(None) };
    /// `filter_functions_from_value` memo: source dict ptr -> (source Arc, filtered Arc).
    ///
    /// RETENTION: bounded (`FILTERED_DICT_CACHE_MAX_DEFAULT`,
    /// `SIMPLE_FILTERED_DICT_CACHE_MAX`). Evicting is safe DESPITE the raw
    /// address key: the lookup below re-checks `Arc::ptr_eq(src, dict)`, so a
    /// recycled address is a miss and a rebuild, never a false hit. An entry
    /// whose source or filtered map is still referenced elsewhere is pinned --
    /// which is also the case where eviction would free nothing, since the
    /// allocation stays alive through the other reference.
    static FILTERED_DICT_CACHE: RefCell<BoundedCache<usize, (Arc<DictMap>, Arc<DictMap>)>> =
        RefCell::new(BoundedCache::new(filtered_dict_cache_max(), filtered_dict_pinned));
    static LOADER_STATS: RefCell<LoaderStats> = RefCell::new(LoaderStats::default());
}

/// Maximum depth for recursive module loading to prevent infinite loops
pub const MAX_MODULE_DEPTH: usize = 50;

// Thread-local cache for module exports to avoid re-parsing modules
// Key: normalized module path, Value: module exports dict
thread_local! {
    pub static MODULE_EXPORTS_CACHE: RefCell<HashMap<PathBuf, Value>> = RefCell::new(HashMap::new());
    pub(crate) static MODULE_EXPORT_OWNERS: RefCell<HashMap<usize, Arc<str>>> = RefCell::new(HashMap::new());
    // Cache for ClassDef objects (Arc-wrapped for cheap sharing)
    pub static MODULE_CLASSES_CACHE: RefCell<HashMap<PathBuf, HashMap<String, Arc<ClassDef>>>> = RefCell::new(HashMap::new());
    // Cache for FunctionDef objects (Arc-wrapped for cheap sharing with Value::Function)
    pub static MODULE_FUNCTIONS_CACHE: RefCell<HashMap<PathBuf, HashMap<String, Arc<FunctionDef>>>> = RefCell::new(HashMap::new());
    // Cache for EnumDef objects (Arc-wrapped for cheap sharing)
    pub static MODULE_ENUMS_CACHE: RefCell<HashMap<PathBuf, HashMap<String, Arc<EnumDef>>>> = RefCell::new(HashMap::new());
    // Track modules currently being loaded to prevent circular import infinite recursion
    pub static MODULES_LOADING: RefCell<std::collections::HashSet<PathBuf>> = RefCell::new(std::collections::HashSet::new());
    // Track current loading depth to prevent infinite recursion
    pub static MODULE_LOAD_DEPTH: RefCell<usize> = const { RefCell::new(0) };
    // Cache for partial exports (type definitions only) - used for circular import resolution
    // This contains exports after register_definitions but before process_imports_and_assignments
    pub static PARTIAL_MODULE_EXPORTS_CACHE: RefCell<HashMap<PathBuf, Value>> = RefCell::new(HashMap::new());
    // Total modules loaded counter - reset between test files to prevent OOM
    pub static TOTAL_MODULES_LOADED: RefCell<usize> = const { RefCell::new(0) };
}

/// Clear the module exports cache (useful between test runs)
pub fn clear_module_cache() {
    bump_registry_generation();
    MODULE_EXPORTS_CACHE.with(|cache| cache.borrow_mut().clear());
    MODULE_EXPORT_OWNERS.with(|cache| cache.borrow_mut().clear());
    MODULE_CLASSES_CACHE.with(|cache| cache.borrow_mut().clear());
    CLASS_NAME_OWNERS.with(|t| t.borrow_mut().clear());
    ENUM_NAME_OWNERS.with(|t| t.borrow_mut().clear());
    SHARED_ENUM_STATICS.with(|names| names.borrow_mut().clear());
    FLATTEN_OWNER_ENUMS.with(|t| t.borrow_mut().clear());
    FLATTEN_OWNER_CLASSES.with(|t| t.borrow_mut().clear());
    MODULE_FUNCTIONS_CACHE.with(|cache| cache.borrow_mut().clear());
    MODULE_ENUMS_CACHE.with(|cache| cache.borrow_mut().clear());
    MODULE_GLOBALS.with(|cache| cache.borrow_mut().clear());
    MODULE_GLOBALS_BY_OWNER.with(|cache| *cache.borrow_mut() = Arc::new(HashMap::new()));
    MODULE_GLOBALS_INITIAL_BY_OWNER.with(|cache| cache.borrow_mut().clear());
    MODULE_ENV_BY_OWNER.with(|cache| cache.borrow_mut().clear());
    MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|cache| cache.borrow_mut().clear());
    FUNCTION_MODULE_OWNER.with(|cache| cache.borrow_mut().clear());
    crate::interpreter::interpreter_call::aop_runtime::clear_advice();
    crate::interpreter::interpreter_call::clear_plain_method_self_writes();
    FUNCTION_OVERLOADS.with(|cache| cache.borrow_mut().clear());
    crate::interpreter::clear_overload_table_tracking();
    MODULES_LOADING.with(|loading| loading.borrow_mut().clear());
    MODULE_LOAD_DEPTH.with(|depth| *depth.borrow_mut() = 0);
    PARTIAL_MODULE_EXPORTS_CACHE.with(|cache| cache.borrow_mut().clear());
    TOTAL_MODULES_LOADED.with(|c| *c.borrow_mut() = 0);
    PATH_KEY_CACHE.with(|cache| cache.borrow_mut().clear());
    LAST_MODULE_OWNER_KEY.with(|last| *last.borrow_mut() = None);
    FILTERED_DICT_CACHE.with(|cache| cache.borrow_mut().clear());
    sweep_module_dict_tables();
    clear_probe_source_cache();
    clear_parsed_source_cache();
    crate::pipeline::module_loader::clear_module_source_text_cache();
    // Print loader summary before clearing (if SIMPLE_LOADER_TRACE=1)
    print_loader_summary();
    crate::mem_trace::report("clear_module_cache");
    crate::memory_guard::print_diagnostics();
    crate::memory_guard::reset_stats();
    // Print resolve stats before clearing (if profiling enabled)
    super::interpreter_module::print_resolve_stats();
    // Also clear path resolution cache
    super::interpreter_module::clear_path_resolution_cache();
    super::interpreter_module::reset_resolve_stats();
    // And the compile-pipeline directory-listing cache
    crate::pipeline::module_loader::clear_pipeline_dir_listing_cache();
    // And the module-resolver numbered-directory memos
    crate::module_resolver::clear_numbered_dir_cache();
}

/// Clear module cache selectively — preserve stdlib modules (src/lib/) between tests.
/// Only clears test-file-specific state while keeping parsed stdlib in cache.
/// This avoids re-parsing std.spec, std.io, etc. for every test file.
pub fn clear_module_cache_selective() {
    bump_registry_generation();
    // Helper: retain only entries whose path contains "src/lib/" (stdlib)
    fn is_stdlib(p: &Path) -> bool {
        let s = p.to_string_lossy();
        s.contains("src/lib/") || s.contains("src\\lib\\")
    }

    MODULE_EXPORTS_CACHE.with(|cache| cache.borrow_mut().retain(|k, _| is_stdlib(k)));
    MODULE_EXPORT_OWNERS.with(|cache| {
        cache
            .borrow_mut()
            .retain(|_, owner| is_stdlib(Path::new(&**owner)));
    });
    MODULE_CLASSES_CACHE.with(|cache| cache.borrow_mut().retain(|k, _| is_stdlib(k)));
    // The owner-keyed class tables follow the same retention, so a class a
    // previous entry file declared (or flattened in) cannot make a bare name
    // look shared -- and therefore ambiguous -- for the next one.
    FLATTEN_OWNER_CLASSES.with(|t| t.borrow_mut().retain(|owner, _| is_stdlib(Path::new(&**owner))));
    retain_class_owners(|owner| is_stdlib(Path::new(owner)));
    retain_enum_owners(|owner| is_stdlib(Path::new(owner)));
    MODULE_FUNCTIONS_CACHE.with(|cache| cache.borrow_mut().retain(|k, _| is_stdlib(k)));
    MODULE_ENUMS_CACHE.with(|cache| cache.borrow_mut().retain(|k, _| is_stdlib(k)));
    MODULE_GLOBALS.with(|cache| cache.borrow_mut().clear());
    FUNCTION_OVERLOADS.with(|cache| cache.borrow_mut().clear());
    crate::interpreter::clear_overload_table_tracking();
    MODULE_GLOBALS_INITIAL_BY_OWNER.with(|cache| {
        cache
            .borrow_mut()
            .retain(|owner, _| is_stdlib(Path::new(&**owner)));
    });
    crate::interpreter::reset_owned_globals_from_initial();
    MODULE_ENV_BY_OWNER.with(|cache| {
        cache
            .borrow_mut()
            .retain(|owner, _| is_stdlib(Path::new(&**owner)));
    });
    MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|cache| {
        cache
            .borrow_mut()
            .retain(|owner, _| is_stdlib(Path::new(&**owner)));
    });
    FUNCTION_MODULE_OWNER.with(|cache| {
        cache
            .borrow_mut()
            .retain(|_, owner| is_stdlib(Path::new(&**owner)));
    });
    // Always clear loading/depth state (transient per-file)
    MODULES_LOADING.with(|loading| loading.borrow_mut().clear());
    MODULE_LOAD_DEPTH.with(|depth| *depth.borrow_mut() = 0);
    PARTIAL_MODULE_EXPORTS_CACHE.with(|cache| cache.borrow_mut().clear());
    // Drop memoised filtered dicts whose source no one else holds any more.
    FILTERED_DICT_CACHE.with(|cache| cache.borrow_mut().retain(|_, (src, _)| Arc::strong_count(src) > 1));
    sweep_module_dict_tables();
    // Source-derived probe/AST memos must not survive a selective boundary:
    // test and IDE callers may edit, delete, or recreate files between runs.
    clear_probe_source_cache();
    clear_parsed_source_cache();
    crate::pipeline::module_loader::clear_module_source_text_cache();
    // Reset module counter but don't clear PATH_KEY_CACHE (path normalization is stable)
    TOTAL_MODULES_LOADED.with(|c| *c.borrow_mut() = 0);
    // Keep path resolution cache (stable across tests)
    super::interpreter_module::reset_resolve_stats();
    crate::memory_guard::reset_stats();
}

/// Increment total modules loaded counter, return new count
pub fn increment_total_modules() -> usize {
    TOTAL_MODULES_LOADED.with(|c| {
        let mut v = c.borrow_mut();
        *v += 1;
        *v
    })
}

/// Undo a failed module-load reservation.
fn decrement_total_modules() {
    TOTAL_MODULES_LOADED.with(|c| {
        let mut v = c.borrow_mut();
        *v = v.checked_sub(1).expect("module-load reservation underflow");
    });
}

/// A module-load budget slot. Dropping an uncommitted reservation rolls it back.
pub struct ModuleLoadReservation {
    committed: bool,
}

impl ModuleLoadReservation {
    pub fn commit(mut self) {
        self.committed = true;
    }
}

impl Drop for ModuleLoadReservation {
    fn drop(&mut self) {
        if !self.committed {
            decrement_total_modules();
        }
    }
}

/// Reserve one module-load budget slot, rejecting without retaining an over-limit attempt.
pub fn reserve_module_load(limit: usize) -> Result<ModuleLoadReservation, usize> {
    let total = increment_total_modules();
    if crate::memory_guard::module_limit_exceeded(total, limit) {
        decrement_total_modules();
        return Err(total);
    }
    Ok(ModuleLoadReservation { committed: false })
}

#[cfg(test)]
pub(crate) fn total_modules_loaded() -> usize {
    TOTAL_MODULES_LOADED.with(|c| *c.borrow())
}

/// Reset total modules loaded counter
pub fn reset_total_modules() {
    TOTAL_MODULES_LOADED.with(|c| *c.borrow_mut() = 0);
}

/// Owner key of a module: `normalize_path_key(path)` as text.
///
/// A module's evaluation asks for its own owner once per imported name and
/// once per global, always with the same path. Each ask re-hashed the PathBuf
/// into `PATH_KEY_CACHE` and allocated a fresh `Arc<str>` -- about 13% of
/// module-loading CPU in a `sample` of `simple test <spec>`. The one-entry
/// memo hits only on a byte-identical path and returns exactly the value
/// computed from `normalize_path_key`, so callers see the same key.
pub fn module_owner_key(path: &Path) -> Arc<str> {
    if let Some(owner) = LAST_MODULE_OWNER_KEY.with(|last| {
        last.borrow()
            .as_ref()
            .filter(|(cached, _)| cached.as_os_str() == path.as_os_str())
            .map(|(_, owner)| owner.clone())
    }) {
        return owner;
    }
    let owner: Arc<str> = Arc::from(normalize_path_key(path).to_string_lossy().as_ref());
    LAST_MODULE_OWNER_KEY.with(|last| *last.borrow_mut() = Some((path.to_path_buf(), owner.clone())));
    owner
}

/// Normalize a path to a consistent key for caching/tracking.
/// Uses canonicalize if the file exists, otherwise normalizes the path string.
/// Results are cached to avoid repeated filesystem syscalls.
pub fn normalize_path_key(path: &Path) -> PathBuf {
    let path_buf = path.to_path_buf();
    if let Some(cached) = PATH_KEY_CACHE.with(|cache| cache.borrow().get(&path_buf)) {
        return cached;
    }

    let result = normalize_path_key_uncached(path);

    let delta = PATH_KEY_CACHE.with(|cache| cache.borrow_mut().insert(path_buf, result.clone()));
    mirror_stats(
        delta,
        &crate::perf_counters::PATH_KEY_EVICTIONS,
        &crate::perf_counters::PATH_KEY_PINNED_SKIPS,
        &crate::perf_counters::PATH_KEY_RETAINED_MAX,
    );

    result
}

/// Test-only retention control; see `probe_source_cache_set_limit`.
pub fn path_key_cache_set_limit(limit: usize) {
    PATH_KEY_CACHE.with(|cache| cache.borrow_mut().set_limit(limit));
}

pub fn path_key_cache_stats() -> CacheStats {
    PATH_KEY_CACHE.with(|cache| cache.borrow().stats())
}

pub fn path_key_cache_len() -> usize {
    PATH_KEY_CACHE.with(|cache| cache.borrow().len())
}

fn normalize_path_key_uncached(path: &Path) -> PathBuf {
    // First try to canonicalize (works if file exists)
    if let Ok(canonical) = path.canonicalize() {
        return canonical;
    }

    // If file doesn't exist yet, normalize the path manually
    // This handles cases like "./foo/../bar" -> "./bar"
    let mut components: Vec<std::path::Component> = Vec::new();
    for component in path.components() {
        match component {
            std::path::Component::ParentDir => {
                // Go up one level if possible
                if !components.is_empty() {
                    if let Some(std::path::Component::Normal(_)) = components.last() {
                        components.pop();
                        continue;
                    }
                }
                components.push(component);
            }
            std::path::Component::CurDir => {
                // Skip "." components
            }
            _ => components.push(component),
        }
    }

    components.iter().collect()
}

/// Check if a module is currently being loaded (circular import detection)
pub fn is_module_loading(path: &Path) -> bool {
    let key = normalize_path_key(path);
    MODULES_LOADING.with(|loading| {
        let result = loading.borrow().contains(&key);
        trace!(path = ?key, is_loading = result, set_size = loading.borrow().len(), "Checking if module is loading");
        result
    })
}

/// Mark a module as currently loading
pub fn mark_module_loading(path: &Path) {
    let key = normalize_path_key(path);
    trace!(path = ?key, "Marking module as loading");
    MODULES_LOADING.with(|loading| {
        loading.borrow_mut().insert(key);
    });
}

/// Unmark a module as loading (finished loading)
pub fn unmark_module_loading(path: &Path) {
    let key = normalize_path_key(path);
    trace!(path = ?key, "Unmarking module as loading");
    MODULES_LOADING.with(|loading| {
        loading.borrow_mut().remove(&key);
    });
}

/// Increment the module load depth and return the new depth
pub fn increment_load_depth() -> usize {
    MODULE_LOAD_DEPTH.with(|depth| {
        let mut d = depth.borrow_mut();
        *d += 1;
        *d
    })
}

/// Decrement the module load depth
pub fn decrement_load_depth() {
    MODULE_LOAD_DEPTH.with(|depth| {
        let mut d = depth.borrow_mut();
        if *d > 0 {
            *d -= 1;
        }
    });
}

/// Get current module load depth
#[allow(dead_code)] // reason: reachable via SFFI or future entry point; not yet wired
pub fn get_load_depth() -> usize {
    MODULE_LOAD_DEPTH.with(|depth| *depth.borrow())
}

/// Get cached module exports for a path, if available
pub fn get_cached_module_exports(path: &Path) -> Option<Value> {
    let key = normalize_path_key(path);
    MODULE_EXPORTS_CACHE.with(|cache| {
        let result = cache.borrow().get(&key).cloned();
        if result.is_some() {
            trace!(path = ?key, "Module cache hit");
        }
        result
    })
}

// ---------------------------------------------------------------------------
// Layered module export dicts.
//
// A module's `Value::Dict` holds only the entries the module itself put in
// its export table; whatever it imported whole lives in the `ModuleTable`
// registered here under the dict's address. Every name lookup THROUGH a
// module value goes via `module_dict_get` / `module_dict_for_each_visible`,
// which see exactly the flat table the module used to carry.
// doc/08_tracking/bug/interpreter_use_unpack_reexports_transitive_closure_2026-10-20.md
//
// The registry holds a clone of the dict `Arc` beside the view, so an address
// can never be recycled while its entry is live (the `FILTERED_DICT_CACHE`
// rule). Process-wide, not thread-local: a module value can cross threads.
// ---------------------------------------------------------------------------

type ModuleDictRegistry = HashMap<usize, (Arc<DictMap>, TableView)>;

fn module_dict_tables() -> &'static parking_lot::RwLock<ModuleDictRegistry> {
    static TABLES: OnceLock<parking_lot::RwLock<ModuleDictRegistry>> = OnceLock::new();
    TABLES.get_or_init(|| parking_lot::RwLock::new(HashMap::new()))
}

/// Lock-free negative filter in front of the registry: one bit per hashed
/// dict address, set on registration and never cleared. Every dict field
/// miss, method call and write asks "is this a module dict?"; for a plain
/// dict this answers no with one relaxed load instead of a lock. A set bit
/// only means "check the registry" (false positives are resolved there).
const REGISTRY_FILTER_WORDS: usize = 1024;
static REGISTRY_FILTER: [std::sync::atomic::AtomicU64; REGISTRY_FILTER_WORDS] =
    [const { std::sync::atomic::AtomicU64::new(0) }; REGISTRY_FILTER_WORDS];

fn registry_filter_bit(addr: usize) -> (usize, u64) {
    // Allocation addresses are 16-byte aligned; mix before indexing.
    // Hash in u64 so 32-bit targets (i686, armv7) compile: the 64-bit constant
    // and the >> 32 overflow usize there. Same result on 64-bit hosts.
    let h = (((addr as u64) >> 4).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize;
    let bit = h % (REGISTRY_FILTER_WORDS * 64);
    (bit / 64, 1u64 << (bit % 64))
}

fn maybe_registered(addr: usize) -> bool {
    let (word, mask) = registry_filter_bit(addr);
    REGISTRY_FILTER[word].load(std::sync::atomic::Ordering::Acquire) & mask != 0
}

fn register_module_dict(dict: &Arc<DictMap>, view: TableView) {
    let (word, mask) = registry_filter_bit(Arc::as_ptr(dict) as usize);
    REGISTRY_FILTER[word].fetch_or(mask, std::sync::atomic::Ordering::Release);
    module_dict_tables()
        .write()
        .insert(Arc::as_ptr(dict) as usize, (Arc::clone(dict), view));
}

/// Drop registry entries no `Value` can reach any more: the dict is held only
/// by the registry and by its own table (`own` / `filtered_own`).
fn sweep_module_dict_tables() {
    module_dict_tables()
        .write()
        .retain(|_, (dict, _)| Arc::strong_count(dict) > 2);
}

/// The registered view of `dict`, if it is a finished module's export dict
/// (or the filtered copy of one).
pub fn module_dict_view(dict: &Arc<DictMap>) -> Option<TableView> {
    if !maybe_registered(Arc::as_ptr(dict) as usize) {
        return None;
    }
    module_dict_tables()
        .read()
        .get(&(Arc::as_ptr(dict) as usize))
        .and_then(|(held, view)| Arc::ptr_eq(held, dict).then(|| view.clone()))
}

/// Whether `dict` is a registered module export table, i.e. a module
/// namespace value rather than a dict built by program code.
pub fn is_module_namespace_dict(dict: &DictMap) -> bool {
    let addr = dict as *const DictMap as usize;
    if !maybe_registered(addr) {
        return false;
    }
    module_dict_tables()
        .read()
        .get(&addr)
        .is_some_and(|(held, _)| Arc::as_ptr(held) as usize == addr)
}

/// The name of the module whose namespace `dict` is (file stem, or the package
/// directory for an `__init__.spl`), also for its filtered copy. For messages.
pub fn module_namespace_name(dict: &Arc<DictMap>) -> Option<String> {
    let own = Value::Dict(Arc::clone(module_dict_view(dict)?.table.own()));
    let owner = module_exports_owner(&own)?;
    let path = Path::new(&*owner);
    let stem = path.file_stem()?;
    let name = if stem == "__init__" { path.parent()?.file_name()? } else { stem };
    Some(name.to_string_lossy().into_owned())
}

/// The registered view of `dict` when it resolves anything beyond `dict`
/// itself; `None` for plain dicts and modules that imported nothing whole.
pub fn layered_view(dict: &Arc<DictMap>) -> Option<TableView> {
    module_dict_view(dict).filter(|view| !view.table.layers().is_empty())
}

/// `dict`'s view for layering into an importer: the registered table, or a
/// leaf table that is exactly `dict` (partial / cycle / empty dicts).
pub fn module_table_for(dict: &Arc<DictMap>) -> TableView {
    match module_dict_view(dict) {
        Some(view) if !view.filtered => view,
        _ => TableView::raw(Arc::new(ModuleTable::leaf(Arc::clone(dict)))),
    }
}

/// `dict[key]` as the module's flat export table would have answered it.
pub fn module_dict_get(dict: &Arc<DictMap>, key: &str) -> Option<Value> {
    if let Some(value) = dict.get(key) {
        return Some(value.clone());
    }
    layered_view(dict).and_then(|view| view.get(key).cloned())
}

pub fn module_dict_contains(dict: &Arc<DictMap>, key: &str) -> bool {
    dict.contains_key(key) || layered_view(dict).is_some_and(|view| view.contains_key(key))
}

/// `Arc::make_mut` for a dict that may be a layered module value: a write
/// first materializes the flat surface, so the written copy still carries
/// every name the module value resolved.
pub fn module_dict_make_mut(dict: &mut Arc<DictMap>) -> &mut DictMap {
    if let Some(flat) = module_dict_flat(dict) {
        *dict = flat;
    }
    Arc::make_mut(dict)
}

/// Every visible (name, value) of `dict`, each name once.
pub fn module_dict_for_each_visible(dict: &Arc<DictMap>, mut f: impl FnMut(&String, &Value)) {
    match layered_view(dict) {
        Some(view) => view.for_each_visible(|name, value| f(name, value)),
        None => {
            for (name, value) in dict.iter() {
                f(name, value);
            }
        }
    }
}

/// The flat map a layered module dict stands for (a fresh copy), or `None`
/// when `dict` is already flat. For collection operations applied to a
/// module value (`len`, `keys`, iteration, ...).
pub fn module_dict_flat(dict: &Arc<DictMap>) -> Option<Arc<DictMap>> {
    let view = layered_view(dict)?;
    let mut flat = DictMap::new();
    view.for_each_visible(|name, value| {
        flat.insert(name.clone(), value.clone());
    });
    Some(Arc::new(flat))
}

/// Number of visible names of `dict`.
pub fn module_dict_len(dict: &Arc<DictMap>) -> usize {
    match layered_view(dict) {
        Some(view) => {
            let mut n = 0;
            view.for_each_visible(|_, _| n += 1);
            n
        }
        None => dict.len(),
    }
}

/// Register a finished module's export table and cache its dict.
pub fn cache_module_export_table(path: &Path, table: Arc<ModuleTable>) {
    // Registered even without layers: importers then share this one table
    // (one id, one set of index entries) instead of minting a leaf per import.
    let dict = Arc::clone(table.own());
    register_module_dict(&dict, TableView::raw(table));
    cache_module_exports(path, Value::Dict(dict));
}

/// Cache module exports for a path
pub fn cache_module_exports(path: &Path, exports: Value) {
    let key = normalize_path_key(path);
    trace!(path = ?key, "Caching module exports");
    if let Value::Dict(dict) = &exports {
        let owner: Arc<str> = Arc::from(key.to_string_lossy().as_ref());
        MODULE_EXPORT_OWNERS.with(|cache| {
            cache.borrow_mut().insert(Arc::as_ptr(dict) as usize, owner);
        });
    }
    MODULE_EXPORTS_CACHE.with(|cache| {
        cache.borrow_mut().insert(key, exports);
    });
}

pub fn module_exports_owner(exports: &Value) -> Option<Arc<str>> {
    let Value::Dict(dict) = exports else {
        return None;
    };
    MODULE_EXPORT_OWNERS.with(|cache| cache.borrow().get(&(Arc::as_ptr(dict) as usize)).cloned())
}

/// Cache module definitions (classes, functions, enums) for a path.
/// Functions are stored as `Arc<FunctionDef>` for cheap sharing with `Value::Function`.
pub fn cache_module_definitions(
    path: &Path,
    classes: &HashMap<String, Arc<ClassDef>>,
    functions: &HashMap<String, Arc<FunctionDef>>,
    enums: &HashMap<String, Arc<EnumDef>>,
    declares_class: impl Fn(&str) -> bool,
) {
    let key = normalize_path_key(path);
    trace!(path = ?key, classes = classes.len(), functions = functions.len(), enums = enums.len(), "Caching module definitions");
    MODULE_CLASSES_CACHE.with(|cache| {
        cache.borrow_mut().insert(key.clone(), classes.clone());
    bump_registry_generation();
    });
    // Only a class this module DECLARES makes it an owner. Its table also
    // carries classes it merely re-exports (an `__init__.spl` bare `export
    // Name` of a sibling); counting those made the declaring sibling, when
    // evaluated later, the "second owner" of its own class and renamed it to
    // an owner-exact symbol no scope table held ("class `__spl_flat_..._Name`
    // not found in this scope").
    let owner = key.to_string_lossy();
    crate::interpreter::note_active_eval_owner(&Arc::from(owner.as_ref()));
    for name in classes.keys().filter(|name| declares_class(name)) {
        note_class_owner(name, &owner);
    }
    MODULE_FUNCTIONS_CACHE.with(|cache| {
        cache.borrow_mut().insert(key.clone(), functions.clone());
    });
    MODULE_ENUMS_CACHE.with(|cache| {
        cache.borrow_mut().insert(key, enums.clone());
    });
    let interval = cache_size_report_interval();
    if interval > 0 {
        let n = MODULE_EXPORTS_CACHE.with(|c| c.borrow().len());
        if n % interval == 0 {
            report_cache_sizes(&format!("modules={}", n));
        }
    }
}

/// Key a module's class `name` is merged into an importer's flat class table
/// under: its owner-exact identity when the declaring module gave it one
/// (a second module declaring that class name), else `name`. The bare slot
/// of the importer is never overwritten by another owner's class.
pub fn class_slot_key(name: &str, class_def: &ClassDef) -> String {
    if class_def.name != name && class_def.name.starts_with(crate::interpreter::FLATTEN_OWNER_SYMBOL_PREFIX) {
        class_def.name.clone()
    } else {
        name.to_string()
    }
}

/// Get cached module definitions and merge them into the provided HashMaps.
/// Functions are `Arc<FunctionDef>` -- cloning is a cheap reference-count bump.
/// Returns true if definitions were found and merged, false otherwise.
pub fn merge_cached_module_definitions(
    path: &Path,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    enums: &mut HashMap<String, Arc<EnumDef>>,
) -> bool {
    let key = normalize_path_key(path);
    let owner_arc: Arc<str> = Arc::from(key.to_string_lossy().as_ref());
    let mut found = false;

    MODULE_CLASSES_CACHE.with(|cache| {
        if let Some(cached_classes) = cache.borrow().get(&key) {
            for (name, class_def) in cached_classes {
                classes.insert(class_slot_key(name, class_def), class_def.clone());
            }
            found = true;
        }
    });

    MODULE_FUNCTIONS_CACHE.with(|cache| {
        if let Some(cached_functions) = cache.borrow().get(&key) {
            found = true;
            FUNCTION_OVERLOADS.with(|cell| {
                let mut overloads = cell.borrow_mut();
                for (name, func_def) in cached_functions {
                    if name != "main" {
                        crate::interpreter::insert_global_fn(functions, name.clone(), Arc::clone(func_def));
                        crate::interpreter::record_overload_in_map(&mut overloads, name, func_def);
                    }
                }
            });
        }
    });

    MODULE_ENUMS_CACHE.with(|cache| {
        if let Some(cached_enums) = cache.borrow().get(&key) {
            for (name, enum_def) in cached_enums {
                enums.insert(name.clone(), enum_def.clone());
            }
        }
    });

    if found {
        crate::interpreter::note_active_eval_owner(&owner_arc);
        trace!(path = ?key, "Merged cached module definitions");
    }
    found
}

/// Get partial module exports (type definitions only) for circular import resolution
pub fn get_partial_module_exports(path: &Path) -> Option<Value> {
    let key = normalize_path_key(path);
    PARTIAL_MODULE_EXPORTS_CACHE.with(|cache| {
        let result = cache.borrow().get(&key).cloned();
        if result.is_some() {
            trace!(path = ?key, "Partial module exports cache hit");
        }
        result
    })
}

/// Cache partial module exports (type definitions only)
/// Called after register_definitions but before process_imports_and_assignments
pub fn cache_partial_module_exports(path: &Path, exports: Value) {
    let key = normalize_path_key(path);
    trace!(path = ?key, "Caching partial module exports");
    PARTIAL_MODULE_EXPORTS_CACHE.with(|cache| {
        cache.borrow_mut().insert(key, exports);
    });
}

/// Clear partial module exports for a path (after full loading completes)
pub fn clear_partial_module_exports(path: &Path) {
    let key = normalize_path_key(path);
    trace!(path = ?key, "Clearing partial module exports");
    PARTIAL_MODULE_EXPORTS_CACHE.with(|cache| {
        cache.borrow_mut().remove(&key);
    });
}

/// Record a module visit (called at entry of load_and_merge_module).
/// Tracks visit count and max depth.
pub fn record_module_visit(path: &Path, depth: usize) {
    if !loader_stats_enabled() {
        return;
    }
    LOADER_STATS.with(|stats| {
        let mut s = stats.borrow_mut();
        *s.visit_counts.entry(path.to_path_buf()).or_insert(0) += 1;
        if depth > s.max_depth_seen {
            s.max_depth_seen = depth;
        }
    });
}

/// Record eval time for a module (called after successful evaluation, not for cache hits).
pub fn record_module_eval_time(path: &Path, elapsed_us: u128) {
    if !loader_stats_enabled() {
        return;
    }
    LOADER_STATS.with(|stats| {
        let mut s = stats.borrow_mut();
        *s.eval_time_us.entry(path.to_path_buf()).or_insert(0) += elapsed_us;
        s.total_loaded += 1;
    });
}

/// Record a sibling preload evaluation.
pub fn record_sibling_preload() {
    if !loader_stats_enabled() {
        return;
    }
    LOADER_STATS.with(|stats| {
        stats.borrow_mut().sibling_preloads += 1;
    });
}

/// Print aggregated loader summary to stderr, then clear stats.
/// Called from clear_module_cache() when SIMPLE_LOADER_TRACE=1.
pub fn print_loader_summary() {
    if !loader_stats_enabled() {
        return;
    }
    LOADER_STATS.with(|stats| {
        let s = stats.borrow();
        if s.visit_counts.is_empty() {
            return;
        }

        eprintln!("[loader-summary] === Module Loader Summary ===");
        eprintln!("[loader-summary] Total unique modules loaded: {}", s.total_loaded);
        eprintln!(
            "[loader-summary] Total module visits (incl. cache): {}",
            s.visit_counts.values().sum::<u32>()
        );
        eprintln!("[loader-summary] Max recursion depth: {}", s.max_depth_seen);
        eprintln!("[loader-summary] Sibling preload evaluations: {}", s.sibling_preloads);

        // Top 10 most-visited modules
        let mut by_visits: Vec<_> = s.visit_counts.iter().collect();
        by_visits.sort_by(|a, b| b.1.cmp(a.1));
        eprintln!("[loader-summary] Top visited modules:");
        for (path, count) in by_visits.iter().take(10) {
            // Show short path: strip common prefix up to src/
            let display = path.to_string_lossy();
            let short = display.find("src/").map(|i| &display[i..]).unwrap_or(&display);
            eprintln!("[loader-summary]   {:>4}x  {}", count, short);
        }

        // Top 10 slowest modules
        let mut by_time: Vec<_> = s.eval_time_us.iter().collect();
        by_time.sort_by(|a, b| b.1.cmp(a.1));
        eprintln!("[loader-summary] Slowest modules:");
        for (path, time_us) in by_time.iter().take(10) {
            let display = path.to_string_lossy();
            let short = display.find("src/").map(|i| &display[i..]).unwrap_or(&display);
            eprintln!("[loader-summary]   {:>6}us  {}", time_us, short);
        }
        eprintln!("[loader-summary] ===========================");
    });
    // Clear stats after printing
    LOADER_STATS.with(|stats| {
        *stats.borrow_mut() = LoaderStats::default();
    });
}

/// Recursively filter Function values from a Value to prevent exponential memory growth.
/// Instead of removing functions entirely (which breaks transitive imports — BUG-002),
/// we preserve the function but strip its inner `captured_env` to prevent O(N*M)
/// cascading memory growth when modules import each other in chains.
/// This way, module B's exported functions retain references to C's imported functions,
/// so when A calls B's function that calls C's function, the lookup succeeds.
pub fn filter_functions_from_value(value: &Value) -> Value {
    match value {
        Value::Function { name, def, .. } => {
            // Preserve the function but with an empty captured_env to prevent
            // exponential memory growth from nested captured environments.
            // The function definition (Arc<FunctionDef>) is cheap to clone (refcount bump).
            Value::Function {
                name: name.clone(),
                def: def.clone(),
                captured_env: Env::shared_empty(),
            }
        }
        Value::Dict(dict) => {
            // A layered module export dict: its filtered view is the table's
            // filtered view, so the filtered dict keeps resolving the layers.
            if let Some(view) = layered_view(dict) {
                if view.filtered {
                    return Value::Dict(Arc::clone(dict));
                }
                let filtered = Arc::clone(view.table.filtered_own(filter_functions_from_value));
                register_module_dict(
                    &filtered,
                    TableView {
                        table: view.table,
                        filtered: true,
                    },
                );
                return Value::Dict(filtered);
            }
            // Recursively process dict values (imported modules) — preserve functions inside.
            //
            // Memoised per SOURCE dict: an imported module's export dict is the
            // same `Arc` in every importer's env, and this filter is a pure
            // function of its contents, so rebuilding a fresh ~1000-entry map
            // (new keys, new Function values) once per importing module was
            // O(importers x exports) retained memory encoding nothing. The
            // cache holds a clone of the source `Arc` alongside the result, so
            // a pointer can never be recycled while its entry is live. Cleared
            // with every other loader cache in `clear_module_cache`.
            let key = Arc::as_ptr(dict) as usize;
            if let Some(hit) = FILTERED_DICT_CACHE.with(|c| {
                c.borrow()
                    .get(&key)
                    .and_then(|(src, out)| Arc::ptr_eq(&src, dict).then(|| Arc::clone(&out)))
            }) {
                crate::perf_counters::bump(&crate::perf_counters::FILTERED_DICT_HITS, 1);
                return Value::Dict(hit);
            }
            crate::perf_counters::bump(&crate::perf_counters::FILTERED_DICT_BUILDS, 1);
            let filtered: Arc<DictMap> = Arc::new(
                dict.iter()
                    .map(|(k, v)| (k.clone(), filter_functions_from_value(v)))
                    .collect(),
            );
            // The filtered copy of a module namespace is still that namespace
            // (`is_module_namespace_dict`). Registered as already filtered, so
            // importers layer it as a leaf exactly as an unregistered dict.
            if let Some(view) = module_dict_view(dict) {
                register_module_dict(
                    &filtered,
                    TableView {
                        table: view.table,
                        filtered: true,
                    },
                );
            }
            let delta = FILTERED_DICT_CACHE
                .with(|c| c.borrow_mut().insert(key, (Arc::clone(dict), Arc::clone(&filtered))));
            mirror_stats(
                delta,
                &crate::perf_counters::FILTERED_DICT_EVICTIONS,
                &crate::perf_counters::FILTERED_DICT_PINNED_SKIPS,
                &crate::perf_counters::FILTERED_DICT_RETAINED_MAX,
            );
            Value::Dict(filtered)
        }
        // For all other values, clone them as-is
        other => other.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        clear_probe_source_cache, probe_source_cached, reserve_module_load, reset_total_modules, total_modules_loaded,
    };
    use super::{
        clear_parsed_source_cache, normalize_path_key, parsed_source_cache_len, parsed_source_cache_set_limit,
        parsed_source_cache_stats, path_key_cache_len, path_key_cache_set_limit, path_key_cache_stats,
        probe_source_cache_len, probe_source_cache_set_limit, probe_source_cache_stats, shared_source,
        shared_source_lookup, SharedSource,
    };

    /// Each cargo test runs on its own thread, so these thread-local caches are
    /// per-test; a unique directory per test additionally keeps the `PathBuf`
    /// keys from colliding.
    fn scratch_dir(tag: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("l4-bounded-{}-{}", tag, std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create scratch dir");
        dir
    }

    /// The one-entry owner memo must return exactly `normalize_path_key` as
    /// text for every path, including when two modules alternate and when a
    /// distinct spelling of the same file is asked for.
    #[test]
    fn module_owner_key_matches_normalize_path_key_across_alternating_paths() {
        let dir = scratch_dir("owner-key");
        let a = write_module(&dir, 1);
        let b = write_module(&dir, 2);
        let a_dotted = dir.join(".").join("m1.spl");
        let missing = dir.join("absent.spl");
        for path in [&a, &a, &b, &a, &a_dotted, &b, &missing, &missing, &a] {
            let expected = normalize_path_key(path).to_string_lossy().into_owned();
            assert_eq!(&*super::module_owner_key(path), expected.as_str(), "{}", path.display());
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    fn write_module(dir: &std::path::Path, i: usize) -> std::path::PathBuf {
        let path = dir.join(format!("m{i}.spl"));
        std::fs::write(&path, format!("pub fn m{i}(): {i}\n")).expect("write module");
        path
    }

    fn body_of(entry: &SharedSource) -> String {
        match entry {
            SharedSource::Parsed { source, .. } => (**source).clone(),
            SharedSource::ReadError(e) => panic!("unexpected read error: {e}"),
        }
    }

    #[test]
    fn parsed_source_cache_evicts_past_its_bound_and_counts_it() {
        clear_parsed_source_cache();
        parsed_source_cache_set_limit(2);
        let dir = scratch_dir("parsed-evict");
        let paths: Vec<_> = (0..8).map(|i| write_module(&dir, i)).collect();

        for path in &paths {
            // The returned entry is dropped before the next fill, so nothing is
            // pinned and the bound can always make progress.
            let _ = shared_source(path);
        }

        assert!(
            parsed_source_cache_len() <= 2,
            "cache held {} entries at limit 2",
            parsed_source_cache_len()
        );
        let stats = parsed_source_cache_stats();
        assert_eq!(stats.evictions, 6, "8 fills at limit 2 must drop 6");
        assert_eq!(stats.pinned_skips, 0, "nothing was borrowed, so nothing blocked a release");
        assert!(stats.retained_max >= 2);

        // Byte-identical after eviction + reload: the entries dropped above are
        // refilled from disk and must match a fresh parse exactly.
        for (i, path) in paths.iter().enumerate() {
            let reloaded = shared_source(path);
            assert_eq!(body_of(&reloaded), format!("pub fn m{i}(): {i}\n"));
            assert!(reloaded.ast().is_some(), "reloaded entry must still parse");
        }

        clear_parsed_source_cache();
        parsed_source_cache_set_limit(super::parsed_source_cache_max());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn parsed_source_cache_never_evicts_a_borrowed_entry() {
        clear_parsed_source_cache();
        let dir = scratch_dir("parsed-pin");
        let held_path = write_module(&dir, 0);
        let second = write_module(&dir, 1);
        let third = write_module(&dir, 2);

        // Hold the first entry the way both lanes hold a `SharedSource` clone.
        let held = shared_source(&held_path);
        parsed_source_cache_set_limit(1);

        let _ = shared_source(&second);
        let _ = shared_source(&third);

        let stats = parsed_source_cache_stats();
        assert!(
            stats.pinned_skips >= 1,
            "a pass that could free nothing must be counted, got {stats:?}"
        );
        assert!(
            shared_source_lookup(&held_path).is_some(),
            "the borrowed entry was evicted while still borrowed"
        );
        assert_eq!(
            body_of(&shared_source_lookup(&held_path).expect("retained")),
            body_of(&held),
            "the retained entry must still be the same bytes, not a dangling refill"
        );

        // Release it: the bound can make progress again.
        let before = parsed_source_cache_stats().evictions;
        drop(held);
        let fourth = write_module(&dir, 3);
        let _ = shared_source(&fourth);
        assert!(
            parsed_source_cache_stats().evictions > before,
            "releasing the borrow must let enforcement evict what it could not before"
        );

        clear_parsed_source_cache();
        parsed_source_cache_set_limit(super::parsed_source_cache_max());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn probe_source_cache_evicts_past_its_bound_and_rereads_identically() {
        clear_probe_source_cache();
        probe_source_cache_set_limit(2);
        let dir = scratch_dir("probe-evict");
        let paths: Vec<_> = (0..6).map(|i| write_module(&dir, i)).collect();

        for path in &paths {
            let _ = probe_source_cached(path, u64::MAX);
        }
        assert!(probe_source_cache_len() <= 2);
        assert_eq!(probe_source_cache_stats().evictions, 4);

        for (i, path) in paths.iter().enumerate() {
            let source = probe_source_cached(path, u64::MAX).expect("reread after eviction");
            assert_eq!(source.as_str(), format!("pub fn m{i}(): {i}\n"));
        }

        clear_probe_source_cache();
        probe_source_cache_set_limit(super::probe_source_cache_max());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn probe_source_cache_never_evicts_a_borrowed_entry() {
        clear_probe_source_cache();
        let dir = scratch_dir("probe-pin");
        let held_path = write_module(&dir, 0);
        let held = probe_source_cached(&held_path, u64::MAX).expect("first read");
        probe_source_cache_set_limit(1);

        for i in 1..4 {
            let _ = probe_source_cached(&write_module(&dir, i), u64::MAX);
        }

        assert!(probe_source_cache_stats().pinned_skips >= 1);
        let still_there = probe_source_cached(&held_path, u64::MAX).expect("retained");
        assert!(
            std::sync::Arc::ptr_eq(&held, &still_there),
            "a borrowed probe source must be the SAME allocation, not a silent re-read"
        );

        clear_probe_source_cache();
        probe_source_cache_set_limit(super::probe_source_cache_max());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn filtered_dict_cache_evicts_past_its_bound_and_rebuilds_identically() {
        use super::{filter_functions_from_value, FILTERED_DICT_CACHE};
        use crate::value::Value;
        use std::collections::HashMap;
        use std::sync::Arc;

        FILTERED_DICT_CACHE.with(|c| {
            c.borrow_mut().clear();
            c.borrow_mut().set_limit(2);
        });

        // Every source dict is dropped at the end of its iteration -- nothing
        // outside the cache holds it -- so the entries are unpinned and the
        // bound can make progress. Only plain data is carried out of the loop;
        // keeping the source `Arc`s would pin every entry and the assertions
        // below would then be measuring nothing.
        let expect_body = |i: usize| (format!("k{i}"), i as i64);
        for i in 0..8usize {
            let mut map = crate::value::DictMap::new();
            let (k, v) = expect_body(i);
            map.insert(k, Value::Int(v));
            let dict = Arc::new(map);
            let filtered = filter_functions_from_value(&Value::Dict(Arc::clone(&dict)));
            let Value::Dict(out) = &filtered else {
                panic!("filter must return a dict");
            };
            assert_eq!(out.len(), 1);
        }

        let stats = FILTERED_DICT_CACHE.with(|c| c.borrow().stats());
        assert!(
            FILTERED_DICT_CACHE.with(|c| c.borrow().len()) <= 2,
            "cache held {} entries at limit 2",
            FILTERED_DICT_CACHE.with(|c| c.borrow().len())
        );
        assert_eq!(stats.evictions, 6, "8 fills at limit 2 with nothing pinned must drop 6");
        assert_eq!(stats.pinned_skips, 0, "nothing was borrowed, so nothing blocked a release");

        // Rebuild after eviction: the filtered map must be identical to the
        // first build. This is also the case the raw-address key is most
        // exposed to -- the evicted allocations were freed, so a new dict may
        // land on an address a stale entry still names, and the `Arc::ptr_eq`
        // re-check in `filter_functions_from_value` is what makes that a miss
        // and a rebuild instead of a false hit.
        for i in 0..8usize {
            let mut map = crate::value::DictMap::new();
            let (k, v) = expect_body(i);
            map.insert(k.clone(), Value::Int(v));
            let dict = Arc::new(map);
            let again = filter_functions_from_value(&Value::Dict(dict));
            let Value::Dict(out) = &again else {
                panic!("filter must return a dict");
            };
            assert_eq!(out.len(), 1, "rebuilt map must have the same entries");
            assert!(
                matches!(out.get(&k), Some(Value::Int(x)) if *x == v),
                "rebuilt value for {k} must be {v}, got {:?}",
                out.get(&k)
            );
        }

        FILTERED_DICT_CACHE.with(|c| {
            c.borrow_mut().clear();
            c.borrow_mut().set_limit(super::filtered_dict_cache_max());
        });
    }

    #[test]
    fn path_key_cache_evicts_past_its_bound_and_recomputes_identically() {
        path_key_cache_set_limit(0);
        let dir = scratch_dir("path-key");
        let paths: Vec<_> = (0..8).map(|i| write_module(&dir, i)).collect();
        let expected: Vec<_> = paths.iter().map(|p| normalize_path_key(p)).collect();

        let before = path_key_cache_len();
        path_key_cache_set_limit(2);
        assert!(path_key_cache_len() <= 2, "set_limit must enforce immediately");
        assert!(
            path_key_cache_stats().evictions >= (before.saturating_sub(2)) as u64,
            "shrinking the limit must evict the excess"
        );

        for (path, want) in paths.iter().zip(expected.iter()) {
            assert_eq!(&normalize_path_key(path), want, "recomputed key must be identical");
        }
        assert_eq!(
            path_key_cache_stats().pinned_skips,
            0,
            "path keys are handed out by value and can never be pinned"
        );

        path_key_cache_set_limit(super::path_key_cache_max());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn probe_source_memo_respects_the_size_limit() {
        clear_probe_source_cache();
        let path = std::env::temp_dir().join(format!("probe-source-memo-{}", std::process::id()));
        std::fs::write(&path, "pub fn probe(): 1\n").expect("write probe source");

        assert!(probe_source_cached(&path, 1).is_none());
        let source = probe_source_cached(&path, u64::MAX).expect("larger limit reads source");
        let cached = probe_source_cached(&path, u64::MAX).expect("same limit hits memo");
        assert_eq!(source.as_str(), "pub fn probe(): 1\n");
        assert!(std::sync::Arc::ptr_eq(&source, &cached));

        std::fs::write(&path, "pub fn changed(): 2\n").expect("mutate probe source");
        super::clear_module_cache_selective();
        assert_eq!(
            probe_source_cached(&path, u64::MAX)
                .expect("edited source is visible")
                .as_str(),
            "pub fn changed(): 2\n"
        );

        std::fs::remove_file(&path).expect("delete probe source");
        super::clear_module_cache_selective();
        assert!(probe_source_cached(&path, u64::MAX).is_none());

        std::fs::write(&path, "pub fn recreated(): 3\n").expect("recreate probe source");
        super::clear_module_cache_selective();
        assert_eq!(
            probe_source_cached(&path, u64::MAX)
                .expect("recreated source is visible")
                .as_str(),
            "pub fn recreated(): 3\n"
        );

        let _ = std::fs::remove_file(path);
        clear_probe_source_cache();
    }

    #[test]
    fn module_load_reservation_commits_only_successful_loads() {
        reset_total_modules();
        {
            let _reservation = reserve_module_load(1).unwrap();
            assert_eq!(total_modules_loaded(), 1);
        }
        assert_eq!(total_modules_loaded(), 0);

        reserve_module_load(1).unwrap().commit();
        assert_eq!(total_modules_loaded(), 1);
        assert!(matches!(reserve_module_load(1), Err(2)));
        assert_eq!(total_modules_loaded(), 1);
        reset_total_modules();

        let unlimited = reserve_module_load(0).unwrap();
        assert_eq!(total_modules_loaded(), 1);
        drop(unlimited);
        assert_eq!(total_modules_loaded(), 0);
    }
}

/// Enum registered by the module that is currently executing (the importing /
/// declaring module of the running function), if that module declares `name`.
/// Used to resolve a bare enum name deterministically: the current module's own
/// enum beats the cross-module `GLOBAL_ENUMS` last-registration-wins entry.
/// See bug `seed_enum_variant_bare_name_last_registration_wins_2026_10_19`.
pub fn owner_module_enum(name: &str) -> Option<Arc<EnumDef>> {
    owner_module_def(name, |owner, name| {
        FLATTEN_OWNER_ENUMS
            .with(|t| t.borrow().get(owner).and_then(|m| m.get(name).cloned()))
            .or_else(|| {
                MODULE_ENUMS_CACHE.with(|cache| cache.borrow().get(Path::new(owner)).and_then(|m| m.get(name).cloned()))
            })
    })
}

/// Walk from the executing module (or `<entry>` at top level) through explicit
/// `use m.{Name}` bindings to the declaring module, returning its definition.
/// Bounded: facade chains resolve, cycles cannot hang.
pub(crate) fn owner_module_def<T>(name: &str, lookup: impl Fn(&str, &str) -> Option<Arc<T>>) -> Option<Arc<T>> {
    let mut owner = crate::interpreter::CURRENT_EXEC_MODULE
        .with(|cell| cell.borrow().clone())
        .unwrap_or_else(|| Arc::from("<entry>"));
    let mut name = name.to_owned();
    for _ in 0..8 {
        let hit = lookup(&owner, &name);
        if *DBG_COLLISION {
            eprintln!("[DBG WALK] name={name} owner={owner} hit={}", hit.is_some());
        }
        if hit.is_some() {
            return hit;
        }
        let explicit_or_single = crate::interpreter::owner_bindings(&owner).and_then(|bindings| {
            if let Some(explicit) = bindings.explicit(&name) {
                return Some(explicit.clone());
            }
            let layers = bindings.layer_bindings(&name);
            if layers.len() > 1 {
                return None;
            }
            bindings
                .get(&name)
                .map(std::borrow::Cow::into_owned)
                .filter(|(_, src_name)| src_name != "*")
        });
        if let Some((next_owner, next_name)) = explicit_or_single {
            if next_owner == owner && next_name == name {
                return None;
            }
            owner = next_owner;
            name = next_name;
            continue;
        }
        let mut globs = crate::interpreter::owner_glob_sources(&owner);
        if globs.is_empty() {
            if let Some(edge) = crate::interpreter::owner_bindings(&owner).and_then(|b| b.get("*").map(|e| Arc::clone(&e.0))) {
                globs.push(edge);
            }
        }
        if globs.is_empty() {
            return None;
        }
        if globs.len() == 1 {
            if globs[0] == owner {
                return None;
            }
            owner = Arc::clone(&globs[0]);
            continue;
        }
        let mut found: Option<Arc<T>> = None;
        let mut count = 0usize;
        for g in &globs {
            if let Some(def) = lookup(g, &name) {
                count += 1;
                found = Some(def);
            }
        }
        return (count == 1).then_some(found).flatten();
    }
    None
}

/// `SIMPLE_DBG_COLLISION=1` traces owner walks and scope resolution (read
/// once; these run on every construction and dispatch).
static DBG_COLLISION: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var("SIMPLE_DBG_COLLISION").is_ok());

thread_local! {
    /// Every owner (module path key or `<entry>`) that declares a class of a
    /// given bare name. A name with two or more owners is the ONLY case the
    /// scope resolver has to do more than the owner walk plus the flat table,
    /// so the common no-collision path costs one hash probe.
    static CLASS_NAME_OWNERS: RefCell<HashMap<String, Vec<Arc<str>>>> = RefCell::new(HashMap::new());
}

fn note_class_owner(name: &str, owner: &str) {
    CLASS_NAME_OWNERS.with(|t| {
        let mut t = t.borrow_mut();
        let owners = t.entry(name.to_owned()).or_default();
        if !owners.iter().any(|o| **o == *owner) {
            owners.push(Arc::from(owner));
        }
    });
}

thread_local! {
    /// Every owner that declares an enum of a given bare name. Separate from
    /// `CLASS_NAME_OWNERS`: an enum and a class sharing a name never rename
    /// one another.
    static ENUM_NAME_OWNERS: RefCell<HashMap<String, Vec<Arc<str>>>> = RefCell::new(HashMap::new());
    /// Bare `Type__m` names whose enum another module also declares (or an enum
    /// and another module's class of that name): the first owner registered
    /// them bare, so a call from a module that sees the other `Type` must
    /// resolve through its scope instead of taking the bare entry.
    /// Empty unless two modules declare an enum (or an enum and a class) of
    /// one name; while non-empty, every identifier call hashes its name
    /// against it.
    static SHARED_ENUM_STATICS: RefCell<std::collections::HashSet<String>> = RefCell::new(std::collections::HashSet::new());
}

pub(crate) fn note_shared_enum_static(bare_name: String) {
    SHARED_ENUM_STATICS.with(|names| names.borrow_mut().insert(bare_name));
}

pub(crate) fn is_shared_enum_static(name: &str) -> bool {
    SHARED_ENUM_STATICS.with(|names| {
        let names = names.borrow();
        !names.is_empty() && names.contains(name)
    })
}

/// Whether any enum static is shared (see `SHARED_ENUM_STATICS`).
pub(crate) fn shared_enum_statics_present() -> bool {
    SHARED_ENUM_STATICS.with(|names| !names.borrow().is_empty())
}

/// Record `owner` as a declarer of enum `name`.
pub(crate) fn note_enum_owner(name: &str, owner: &str) {
    ENUM_NAME_OWNERS.with(|t| {
        let mut t = t.borrow_mut();
        let owners = t.entry(name.to_owned()).or_default();
        if !owners.iter().any(|o| **o == *owner) {
            owners.push(Arc::from(owner));
        }
    });
}

/// Whether a module other than `owner` already declared an enum named `name`.
pub(crate) fn enum_name_owned_elsewhere(name: &str, owner: &str) -> bool {
    ENUM_NAME_OWNERS.with(|t| t.borrow().get(name).is_some_and(|owners| owners.iter().any(|o| **o != *owner)))
}

/// Whether any module is recorded as declaring an enum named `name`.
pub(crate) fn enum_name_declared(name: &str) -> bool {
    ENUM_NAME_OWNERS.with(|t| t.borrow().contains_key(name))
}

/// Whether `owner` is recorded as a declarer of enum `name`.
pub(crate) fn enum_declared_by(name: &str, owner: &str) -> bool {
    ENUM_NAME_OWNERS.with(|t| t.borrow().get(name).is_some_and(|owners| owners.iter().any(|o| **o == *owner)))
}

/// Prefix the statics of `owner`'s enum `name` register under (`<key>__m`):
/// the bare name for the first recorded declarer, unless another module's
/// class of that name already holds it; the owner identity otherwise. Record
/// `owner` with `note_enum_owner` first. Independent of where the enum or an
/// `impl` of it sits in its file.
pub(crate) fn enum_static_key(name: &str, owner: &str) -> String {
    let first_owner = ENUM_NAME_OWNERS.with(|t| t.borrow().get(name).and_then(|owners| owners.first().cloned()));
    if first_owner.is_some_and(|first| *first != *owner) || class_name_owned_elsewhere(name, owner) {
        crate::interpreter::flatten_owner_mangled_name(owner, name)
    } else {
        name.to_owned()
    }
}

/// Whether several modules declare an enum named `name`.
pub(crate) fn enum_name_is_shared(name: &str) -> bool {
    ENUM_NAME_OWNERS.with(|t| t.borrow().get(name).is_some_and(|owners| owners.len() > 1))
}

pub(crate) fn class_name_is_shared(name: &str) -> bool {
    CLASS_NAME_OWNERS.with(|t| t.borrow().get(name).is_some_and(|owners| owners.len() > 1))
}

/// Whether a module other than `owner` already declared a class named `name`
/// (the lazily evaluated module is then the second owner of that name).
pub(crate) fn class_name_owned_elsewhere(name: &str, owner: &str) -> bool {
    CLASS_NAME_OWNERS.with(|t| t.borrow().get(name).is_some_and(|owners| owners.iter().any(|o| **o != *owner)))
}

/// Drop every owner for which `keep` is false (mirrors a selective cache clear).
fn retain_class_owners(keep: impl Fn(&str) -> bool) {
    CLASS_NAME_OWNERS.with(|t| {
        let mut t = t.borrow_mut();
        for owners in t.values_mut() {
            owners.retain(|o| keep(o));
        }
        t.retain(|_, owners| !owners.is_empty());
    });
}

thread_local! {
    /// Flattened-lane enum table keyed by declaring module (owner path key);
    /// the flat `enums`/`GLOBAL_ENUMS` maps are last-registration-wins by bare
    /// name. See bug seed_enum_variant_bare_name_last_registration_wins_2026_10_19.
    static FLATTEN_OWNER_ENUMS: RefCell<HashMap<Arc<str>, HashMap<String, Arc<EnumDef>>>> =
        RefCell::new(HashMap::new());
}

/// Record a flattened enum under its declaring module, read from the owner
/// attribute the flattening loader puts on the enum declaration itself (so a
/// methodless enum is covered). Untagged enums (entry-declared or a
/// non-flattened run) are not recorded.
pub fn record_flattened_owner_enum(enum_def: &Arc<EnumDef>) {
    let owner = enum_def.attributes.iter().find_map(|a| {
        a.name
            .strip_prefix(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX)
            .map(|raw| Arc::<str>::from(normalize_path_key(Path::new(raw)).to_string_lossy().as_ref()))
    });
    if let Some(owner) = owner {
        FLATTEN_OWNER_ENUMS.with(|t| {
            t.borrow_mut()
                .entry(owner)
                .or_default()
                .insert(enum_def.name.clone(), Arc::clone(enum_def));
        });
    }
}

/// Class declared by the module that is currently executing, if that module
/// declares `name`. Mirrors [`owner_module_enum`]: a same-named class from
/// another co-loaded module must not hijack construction or method dispatch
/// inside the declaring module. See bug
/// `interp_class_name_collision_breaks_test_db_persistence_2026-08-10`.
pub fn owner_module_class(name: &str) -> Option<Arc<ClassDef>> {
    owner_module_def(name, |owner, name| {
        FLATTEN_OWNER_CLASSES
            .with(|t| t.borrow().get(owner).and_then(|m| m.get(name).cloned()))
            .or_else(|| {
                MODULE_CLASSES_CACHE.with(|cache| cache.borrow().get(Path::new(owner)).and_then(|m| m.get(name).cloned()))
            })
    })
}

thread_local! {
    /// Flattened-lane class table keyed by declaring module (owner path key).
    /// The flat `classes` map is last-registration-wins by bare name; this one
    /// is not. See bug interp_class_name_collision_breaks_test_db_persistence_2026-08-10.
    static FLATTEN_OWNER_CLASSES: RefCell<HashMap<Arc<str>, HashMap<String, Arc<ClassDef>>>> =
        RefCell::new(HashMap::new());
}

/// Record a flattened class under its declaring module, derived from the
/// owner attribute the flattening loader puts on the declaration itself (so
/// a methodless class is covered) or on its methods. Untagged classes
/// (entry-declared, or a non-flattened run) are not recorded here.
pub fn record_flattened_owner_class(class_def: &Arc<ClassDef>) {
    if let Some(owner) = flattened_owner_of(class_def) {
        record_owner_class(owner, class_def);
    }
}

fn record_owner_class(owner: Arc<str>, class_def: &Arc<ClassDef>) {
    bump_registry_generation();
    crate::interpreter::note_active_eval_owner(&owner);
    // A class renamed to its owner-exact symbol (same-named classes of
    // several flattened modules) is still written by its own module under the
    // source name, so the owner walk indexes it by that name and hands back
    // the renamed definition.
    let source_name = crate::interpreter::flatten_owner_source_name(&class_def.name);
    note_class_owner(source_name, &owner);
    FLATTEN_OWNER_CLASSES.with(|t| {
        t.borrow_mut()
            .entry(owner)
            .or_default()
            .insert(source_name.to_string(), Arc::clone(class_def));
    });
}

/// Owner key under which the entry/root script's own classes are recorded.
/// Matches the `FUNCTION_MODULE_OWNER` sentinel for entry-declared functions
/// and the `owner_module_def` default when no module is executing.
pub const ENTRY_OWNER: &str = "<entry>";

/// Owner the flattening loader stamped on a declaration (its own attribute,
/// or one of its methods'), if any.
fn flattened_owner_of(class_def: &ClassDef) -> Option<Arc<str>> {
    class_def
        .attributes
        .iter()
        .chain(class_def.methods.iter().flat_map(|m| m.attributes.iter()))
        .find_map(|a| {
            a.name
                .strip_prefix(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX)
                .map(|raw| Arc::<str>::from(normalize_path_key(Path::new(raw)).to_string_lossy().as_ref()))
        })
}

/// Module that declares `class_def`, for the names its field defaults use.
/// `None` for a type declared inside a block: its defaults may name locals of
/// that block. The entry's types are known by declaration, not by allocation:
/// they are registered more than once.
pub fn class_declaring_module(class_def: &ClassDef) -> Option<Arc<str>> {
    flattened_owner_of(class_def).or_else(|| {
        FLATTEN_OWNER_CLASSES.with(|t| {
            t.borrow()
                .get(ENTRY_OWNER)?
                .get(crate::interpreter::flatten_owner_source_name(&class_def.name))
                .is_some_and(|entry| entry.span == class_def.span)
                .then(|| Arc::from(ENTRY_OWNER))
        })
    })
}

/// Record a class declared by the entry/root script under [`ENTRY_OWNER`],
/// so a bare name used from the entry resolves to the entry's own definition
/// even when an imported module declares the same name. In the flattened
/// lane the root item list also carries every imported module's classes,
/// each stamped with its true owner; those are NOT the entry's and are left
/// to [`record_flattened_owner_class`].
pub fn record_entry_owner_class(class_def: &Arc<ClassDef>) {
    if flattened_owner_of(class_def).is_some() {
        return;
    }
    record_owner_class(Arc::from(ENTRY_OWNER), class_def);
}

/// Record an enum the entry/root script declares (no flattened owner
/// attribute) under [`ENTRY_OWNER`], the owner the enum census records it
/// under, so `owner_module_enum` answers it at top level. A tagged enum is
/// recorded by [`record_flattened_owner_enum`].
pub fn record_entry_owner_enum(enum_def: &Arc<EnumDef>) {
    let tagged = enum_def
        .attributes
        .iter()
        .any(|a| a.name.starts_with(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX));
    if tagged {
        return;
    }
    FLATTEN_OWNER_ENUMS.with(|t| {
        t.borrow_mut()
            .entry(Arc::from(ENTRY_OWNER))
            .or_default()
            .insert(enum_def.name.clone(), Arc::clone(enum_def));
    });
}

/// Forget the entry script's recorded classes (a new entry is about to be
/// evaluated in this process, e.g. the next spec file).
pub fn clear_entry_owner_classes() {
    bump_registry_generation();
    FLATTEN_OWNER_CLASSES.with(|t| {
        t.borrow_mut().remove(ENTRY_OWNER);
    });
    retain_class_owners(|owner| owner != ENTRY_OWNER);
    // The entry's enums too: the next entry records its own.
    retain_enum_owners(|owner| owner != ENTRY_OWNER);
}

/// Drop every enum owner for which `keep` is false, with its owner-keyed enum
/// table, then every shared static name whose type no longer has two
/// declarers (two enums, or an enum and a class). Run after
/// `retain_class_owners` with the same predicate.
fn retain_enum_owners(keep: impl Fn(&str) -> bool) {
    ENUM_NAME_OWNERS.with(|t| {
        let mut t = t.borrow_mut();
        for owners in t.values_mut() {
            owners.retain(|o| keep(o));
        }
        t.retain(|_, owners| !owners.is_empty());
    });
    FLATTEN_OWNER_ENUMS.with(|t| t.borrow_mut().retain(|owner, _| keep(owner)));
    SHARED_ENUM_STATICS.with(|names| {
        names.borrow_mut().retain(|name| {
            name.match_indices("__").any(|(at, _)| {
                let ty = &name[..at];
                enum_name_is_shared(ty) || (enum_name_declared(ty) && CLASS_NAME_OWNERS.with(|c| c.borrow().contains_key(ty)))
            })
        })
    });
}

/// After an `impl` block enriched a class definition (`Arc::make_mut` gave
/// the global table a NEW allocation), point every owner-keyed slot that
/// still holds the pre-enrichment allocation at the enriched one. Only slots
/// that are `ptr_eq` to `prior` move: a same-named class of ANOTHER module
/// keeps its own definition. (The previous code replaced every slot whose
/// bare NAME matched, which is how module A's cached `Config` became module
/// B's `Config` the moment B's `impl Config:` was evaluated.)
pub fn refresh_cached_class(prior: &Arc<ClassDef>, enriched: &Arc<ClassDef>) {
    bump_registry_generation();
    if Arc::ptr_eq(prior, enriched) {
        return;
    }
    MODULE_CLASSES_CACHE.with(|cache| {
        for module_classes in cache.borrow_mut().values_mut() {
            if let Some(slot) = module_classes.get_mut(&enriched.name) {
                if Arc::ptr_eq(slot, prior) {
                    *slot = Arc::clone(enriched);
                }
            }
        }
    });
    FLATTEN_OWNER_CLASSES.with(|t| {
        for owner_classes in t.borrow_mut().values_mut() {
            if let Some(slot) = owner_classes.get_mut(crate::interpreter::flatten_owner_source_name(&enriched.name)) {
                if Arc::ptr_eq(slot, prior) {
                    *slot = Arc::clone(enriched);
                }
            }
        }
    });
}

thread_local! {
    /// Bumped whenever an owner-keyed class registry or an import-binding
    /// table changes (module load, flattened/entry registration, impl
    /// enrichment, cache clears, `use` bindings). Every cached resolution is
    /// stamped with the generation it was computed under and ignored after a
    /// bump, so no invalidation walks the caches.
    static REGISTRY_GEN: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Bare name -> every distinct owned definition, stamped with the
    /// generation (see [`owned_class_candidates`]).
    static CANDIDATES_CACHE: RefCell<HashMap<String, (u64, Arc<[(Arc<str>, Arc<ClassDef>)]>)>> =
        RefCell::new(HashMap::new());
    /// Importer owner -> bare name -> the owner walk's answer, stamped with
    /// the generation. Keyed by `&str` at both levels, so a hit allocates
    /// nothing; only a miss stores an owned key.
    static SCOPE_CACHE: RefCell<HashMap<Arc<str>, HashMap<String, (u64, Option<Arc<ClassDef>>)>>> =
        RefCell::new(HashMap::new());
}

/// Invalidate every cached class resolution (called by the registry and
/// binding writers; cheap: one counter increment).
pub(crate) fn bump_registry_generation() {
    REGISTRY_GEN.with(|g| g.set(g.get().wrapping_add(1)));
}

fn registry_generation() -> u64 {
    REGISTRY_GEN.with(|g| g.get())
}

static ENTRY_OWNER_ARC: std::sync::LazyLock<Arc<str>> = std::sync::LazyLock::new(|| Arc::from(ENTRY_OWNER));

/// Owner key of the executing module (`<entry>` at top level); an `Arc`
/// clone, never a fresh allocation.
fn current_owner() -> Arc<str> {
    crate::interpreter::CURRENT_EXEC_MODULE
        .with(|cell| cell.borrow().clone())
        .unwrap_or_else(|| Arc::clone(&ENTRY_OWNER_ARC))
}

/// Every distinct definition of `name` in the owner-keyed registries, as
/// `(owner, def)`, sorted by owner so the answer never depends on hash
/// order. Two slots that hold the same allocation or the same owner count
/// once (identity, never a structural `ClassDef` compare). Memoised per
/// generation: a hit is one hash probe plus an `Arc` clone.
///
/// `pub(crate)` for the tier-shim exemption in
/// `interpreter_call::provable_class_rejection` (runtime-tier shim modules
/// re-declare byte-identical struct families; the exemption needs each
/// definition's owner path and a pairwise layout comparison).
pub(crate) fn owned_class_candidates(name: &str) -> Arc<[(Arc<str>, Arc<ClassDef>)]> {
    let generation = registry_generation();
    let hit = CANDIDATES_CACHE.with(|c| {
        c.borrow()
            .get(name)
            .filter(|(stamp, _)| *stamp == generation)
            .map(|(_, candidates)| Arc::clone(candidates))
    });
    if let Some(candidates) = hit {
        return candidates;
    }
    let mut out: Vec<(Arc<str>, Arc<ClassDef>)> = Vec::new();
    let mut push = |owner: Arc<str>, def: Arc<ClassDef>| {
        let dup = out.iter().any(|(o, d)| **o == *owner || Arc::ptr_eq(d, &def));
        if !dup {
            out.push((owner, def));
        }
    };
    FLATTEN_OWNER_CLASSES.with(|t| {
        for (owner, classes) in t.borrow().iter() {
            if let Some(def) = classes.get(name) {
                push(Arc::clone(owner), Arc::clone(def));
            }
        }
    });
    MODULE_CLASSES_CACHE.with(|cache| {
        for (path, classes) in cache.borrow().iter() {
            if let Some(def) = classes.get(name) {
                push(Arc::from(path.to_string_lossy().as_ref()), Arc::clone(def));
            }
        }
    });
    out.sort_by(|a, b| a.0.cmp(&b.0));
    let candidates: Arc<[(Arc<str>, Arc<ClassDef>)]> = Arc::from(out);
    CANDIDATES_CACHE.with(|c| {
        c.borrow_mut().insert(name.to_owned(), (generation, Arc::clone(&candidates)));
    });
    candidates
}

/// The owner walk ([`owner_module_class`]) for `name` as seen from `owner`,
/// memoised per (owner, name, generation). Misses are cached too: a bare
/// name no module in the chain declares costs one probe after the first
/// walk.
fn scoped_walk(owner: &Arc<str>, name: &str) -> Option<Arc<ClassDef>> {
    let generation = registry_generation();
    let cached = SCOPE_CACHE.with(|c| {
        c.borrow()
            .get(&**owner)
            .and_then(|names| names.get(name))
            .filter(|(stamp, _)| *stamp == generation)
            .map(|(_, def)| def.clone())
    });
    if let Some(answer) = cached {
        return answer;
    }
    let answer = owner_module_class(name);
    SCOPE_CACHE.with(|c| {
        c.borrow_mut()
            .entry(Arc::clone(owner))
            .or_default()
            .insert(name.to_owned(), (generation, answer.clone()));
    });
    answer
}

thread_local! {
    /// Set once a flattened unit renamed same-named classes to owner-exact
    /// symbols (`interpreter_eval::evaluate_module_items`); gates the
    /// identifier / namespace-member probes below so units without such a
    /// collision pay one `Cell` load.
    static OWNER_QUALIFIED_CLASSES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Set once ANY class got an owner-exact identity (flattened census or a
    /// lazily loaded second owner); gates the per-call owner-exact checks.
    static RENAMED_CLASSES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Whole-module imports of the flattened unit: importer owner -> local
    /// namespace name -> source owner (`__simple_flatten_module_namespace__=`).
    static FLATTEN_MODULE_NAMESPACES: RefCell<HashMap<Arc<str>, HashMap<String, Arc<str>>>> =
        RefCell::new(HashMap::new());
}

/// Arm the owner-qualified class probes.
pub(crate) fn enable_owner_qualified_classes() {
    OWNER_QUALIFIED_CLASSES.with(|flag| flag.set(true));
    note_renamed_class();
}

/// Record the unit's whole-module imports (`(importer, local, source_owner)`).
pub(crate) fn record_module_namespaces<'a>(namespaces: impl IntoIterator<Item = (&'a str, &'a str, &'a str)>) {
    FLATTEN_MODULE_NAMESPACES.with(|table| {
        let mut table = table.borrow_mut();
        for (importer, local, source) in namespaces {
            // Marker owners are already `normalize_path_key` strings (or `<entry>`).
            table.entry(Arc::<str>::from(importer)).or_default().insert(local.to_string(), Arc::<str>::from(source));
        }
    });
}

/// The module that `namespace` names in the executing module (`use m`,
/// `use m as namespace`).
pub(crate) fn module_namespace_source(namespace: &str) -> Option<Arc<str>> {
    FLATTEN_MODULE_NAMESPACES.with(|table| table.borrow().get(&current_owner())?.get(namespace).cloned())
}

/// Whether any flattened unit renamed a class for a same-name collision (the
/// identifier hooks are skipped entirely otherwise).
#[inline]
pub fn owner_qualified_classes_enabled() -> bool {
    OWNER_QUALIFIED_CLASSES.with(|flag| flag.get())
}

/// Record that a class got an owner-exact identity.
pub(crate) fn note_renamed_class() {
    RENAMED_CLASSES.with(|flag| flag.set(true));
}

/// Whether any class got an owner-exact identity in this process (monotonic:
/// lazily loaded modules outlive `clear_interpreter_state`).
#[inline]
pub(crate) fn renamed_classes_present() -> bool {
    RENAMED_CLASSES.with(|flag| flag.get())
}

/// Forget the owner-qualified class state (a fresh interpreter run).
pub(crate) fn clear_owner_qualified_classes() {
    OWNER_QUALIFIED_CLASSES.with(|flag| flag.set(false));
    FLATTEN_MODULE_NAMESPACES.with(|table| table.borrow_mut().clear());
}

fn owner_qualified_symbol(def: &ClassDef, local: &str) -> Option<String> {
    (def.name != local && def.name.starts_with(crate::interpreter::FLATTEN_OWNER_SYMBOL_PREFIX)).then(|| def.name.clone())
}

/// Owner-exact class symbol a bare (or aliased) name denotes in the executing
/// module, when that class was renamed for a same-name collision. A local
/// name such as `Legacy` in `use pb.Thing as Legacy` is otherwise bound to the
/// source module's bare `Thing` constructor, which the scope walk would then
/// re-resolve from the importer (owner decision 2026-11-27: classes are
/// identified by their owner module).
pub fn owner_qualified_class_symbol(name: &str) -> Option<String> {
    if !OWNER_QUALIFIED_CLASSES.with(|flag| flag.get()) {
        return None;
    }
    let owner = current_owner();
    scoped_walk(&owner, name).and_then(|def| owner_qualified_symbol(&def, name))
}

/// Scoped class definition for a shared class name (`class_name_is_shared(name)`),
/// resolved from the executing module (or `lexical_caller` when different).
pub(crate) fn scoped_shared_class_def(name: &str, lexical_caller: &Arc<str>) -> Option<Arc<ClassDef>> {
    let owner = current_owner();
    scoped_walk(&owner, name).or_else(|| {
        if lexical_caller != &owner {
            with_exec_owner(Some(Arc::clone(lexical_caller)), || scoped_walk(lexical_caller, name))
        } else {
            None
        }
    })
}

/// Active co-compiled owners of shared class `name` when neither the executing
/// module nor `lexical_caller` defines or imports it. Returns `Some(owners)`
/// (sorted, deduplicated, length >= 2) when the bare reference is ambiguous.
pub(crate) fn ambiguous_shared_class_owners(name: &str, lexical_caller: &Arc<str>) -> Option<Vec<String>> {
    if !class_name_is_shared(name) {
        return None;
    }
    if scoped_shared_class_def(name, lexical_caller).is_some() {
        return None;
    }
    let mut owners: Vec<String> = CLASS_NAME_OWNERS.with(|t| {
        t.borrow()
            .get(name)
            .into_iter()
            .flatten()
            .filter(|o| crate::interpreter::is_active_eval_owner(o))
            .map(|o| {
                if &**o == ENTRY_OWNER {
                    "<entry file>".to_string()
                } else {
                    o.to_string()
                }
            })
            .collect()
    });
    owners.sort();
    owners.dedup();
    (owners.len() > 1).then_some(owners)
}

/// Whether a value whose class identity is `instance` is an instance of the
/// type spelled `type_name` in the executing module (patterns, typed match
/// arms, overload scoring). An owner-exact identity (`__spl_flat_...__Thing`)
/// satisfies `Thing` -- or a local alias of it -- when that name denotes
/// exactly this class in the executing module's scope. With no scope answer a
/// SHARED name fails closed (the module imported no owner of it, so the bare
/// name cannot denote this class); a single owner resolves through the flat
/// table by its source name.
pub fn class_identity_matches(instance: &str, type_name: &str) -> bool {
    if instance == type_name {
        // A bare identity is this module's `type_name` only when the name has
        // one owner, or the scope resolves it to the bare (unrenamed) class --
        // never when the scope denotes another module's renamed class.
        if !class_name_is_shared(type_name) {
            return true;
        }
        return scoped_walk(&current_owner(), type_name).is_none_or(|def| def.name == type_name);
    }
    if !instance.starts_with(crate::interpreter::FLATTEN_OWNER_SYMBOL_PREFIX) {
        return false;
    }
    let source = crate::interpreter::flatten_owner_source_name(instance);
    match scoped_walk(&current_owner(), type_name) {
        Some(def) => def.name == instance,
        // Fail closed on a shared name the executing module never bound:
        // accepting the owner-exact instance by source name alone let a
        // module that imported no owner of the name match another module's
        // class (bug interpreter_class_identity_no_scope_fallback_fail_open_2026_11_27).
        None => !class_name_is_shared(type_name) && source == type_name,
    }
}

/// Run `f` with `owner` as the executing module (the declaring module of a
/// candidate whose parameter types are being scored).
pub(crate) fn with_exec_owner<R>(owner: Option<Arc<str>>, f: impl FnOnce() -> R) -> R {
    let Some(owner) = owner else {
        return f();
    };
    let saved = crate::interpreter::CURRENT_EXEC_MODULE.with(|c| c.replace(Some(owner)));
    let result = f();
    crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = saved);
    result
}

/// Owner-exact class symbol for `ns.Name` where `ns` is a whole-module
/// import of the executing module and `Name` a renamed class of that module.
pub fn owner_qualified_namespace_class_symbol(namespace: &str, name: &str) -> Option<String> {
    if !OWNER_QUALIFIED_CLASSES.with(|flag| flag.get()) {
        return None;
    }
    let source = module_namespace_source(namespace)?;
    let def = FLATTEN_OWNER_CLASSES.with(|t| t.borrow().get(&source).and_then(|m| m.get(name).cloned()))?;
    owner_qualified_symbol(&def, name)
}

/// Resolve `ns.Class` for a whole-module namespace dict (`use m as ns` /
/// `import m as ns`) to the class owned or re-exported by `m`, instead of
/// letting the caller's bare-name scope table select another co-loaded owner.
pub fn resolve_namespace_class(namespace: &str, module_dict: &Arc<DictMap>, member: &str) -> Option<Arc<ClassDef>> {
    if OWNER_QUALIFIED_CLASSES.with(|flag| flag.get()) {
        let caller = current_owner();
        if let Some(source) =
            FLATTEN_MODULE_NAMESPACES.with(|table| table.borrow().get(&caller)?.get(namespace).cloned())
        {
            if let Some(def) =
                FLATTEN_OWNER_CLASSES.with(|t| t.borrow().get(&source).and_then(|m| m.get(member).cloned()))
            {
                return Some(def);
            }
        }
    }
    let owner = MODULE_EXPORT_OWNERS.with(|cache| cache.borrow().get(&(Arc::as_ptr(module_dict) as usize)).cloned())?;
    with_exec_owner(Some(owner), || owner_module_class(member))
}

/// Resolve a bare class name the way the SOURCE module sees it:
///
/// 1. the executing module's own definition, or the one its `use m.{Name}`
///    / `use m.{Name as Alias}` / `use m.*` / `export use` bindings lead to
///    (the owner walk);
/// 2. otherwise, when the bare name has a single owner, the caller's flat
///    scope table, else that owner's definition;
/// 3. otherwise the unique definition across every loaded module.
///
/// Two or more DIFFERENT owned definitions with no binding in scope is an
/// error, not a last-registration-wins pick: the flat table is keyed by bare
/// name and used to hand `physics/config.spl`'s `Vec3` to code that imported
/// `math3d.Vec3` ("unknown static method one on class Vec3").
pub fn resolve_class_in_scope(
    classes: &HashMap<String, Arc<ClassDef>>,
    name: &str,
) -> Result<Option<Arc<ClassDef>>, crate::error::CompileError> {
    let owner = current_owner();
    if let Some(def) = scoped_walk(&owner, name) {
        return Ok(Some(def));
    }
    // The caller's `name` is an enum another module's class shares the name
    // with: no class is in scope, so `Name.m(..)` reaches the enum's statics.
    if enum_name_declared(name) && owner_module_enum(name).is_some() {
        return Ok(None);
    }
    if !class_name_is_shared(name) {
        // One owner at most: the flat table, else that owner's definition
        // (an import path that did not merge the class into the caller's
        // scope -- the case the old cache scan existed for).
        return Ok(classes
            .get(name)
            .cloned()
            .or_else(|| owned_class_candidates(name).first().map(|(_, d)| Arc::clone(d))));
    }
    // A runtime (block-scoped / lazily loaded) `use m.{Name}` binds the
    // constructor into the flat global surface but records no owner binding,
    // so the walk above dead-ends and this name would read as "not imported
    // by" the executing module. That constructor IS the import: resolve the
    // identity it denotes, accepting only the definition whose identity still
    // matches it -- a flat slot overtaken by a different identity keeps the
    // ambiguity error below.
    if let Some(def) = runtime_imported_class(classes, name) {
        return Ok(Some(def));
    }
    let candidates = owned_class_candidates(name);
    if *DBG_COLLISION {
        eprintln!(
            "[DBG SCOPE] name={name} owner={owner} walk=miss candidates=[{}] flat={}",
            candidates.iter().map(|(o, _)| o.to_string()).collect::<Vec<_>>().join(", "),
            classes.contains_key(name)
        );
    }
    match &*candidates {
        [] => Ok(classes.get(name).cloned()),
        [(_, def)] => Ok(Some(Arc::clone(def))),
        many => {
            let owners: Vec<&str> = many.iter().map(|(o, _)| o.as_ref()).collect();
            Err(crate::error::CompileError::semantic(format!(
                "ambiguous type `{name}`: defined in {} and none of them is imported by {owner}; \
                 import one explicitly (`use <module>.{{{name}}}`)",
                owners.join(", ")
            )))
        }
    }
}

/// The class denoted by a runtime-imported constructor bound under `name` in
/// the flat global surface. Block-scoped and lazily loaded `use` statements
/// (`load_and_merge_module`) unpack the imported constructor into
/// `MODULE_GLOBALS` and the local env without an owner binding, so a shared
/// bare name imported that way dead-ends the owner walk. `class_name` is
/// owner-exact for a renamed (second-owner) class and bare for the first
/// owner, and each import merged the matching definition into the caller's
/// flat class table -- so the flat slot the import wrote answers exactly,
/// while a slot since overtaken by a different identity is rejected.
fn runtime_imported_class(classes: &HashMap<String, Arc<ClassDef>>, name: &str) -> Option<Arc<ClassDef>> {
    let bound = crate::interpreter::MODULE_GLOBALS.with(|globals| globals.borrow().get(name).cloned())?;
    let Value::Constructor { class_name } = bound else {
        return None;
    };
    let def = classes.get(&class_name)?;
    (def.name == class_name).then(|| Arc::clone(def))
}

/// Resolve the class of a live instance. A `Value::Object` carries only its
/// bare class name, so when same-named classes are loaded the instance's own
/// field set is the tie-breaker: the definition whose declared fields are
/// exactly the instance's fields wins. A name with a single owner takes the
/// plain owner-walk-then-flat answer, and nothing matching falls back to
/// that same order, so a value with runtime-added fields keeps its previous
/// dispatch.
pub fn resolve_class_for_instance<V>(
    classes: &HashMap<String, Arc<ClassDef>>,
    name: &str,
    fields: &HashMap<String, V>,
) -> Option<Arc<ClassDef>> {
    // An instance carries its class IDENTITY. An owner-exact identity
    // (`__spl_flat_...`) names exactly one definition; a bare-named instance
    // is never an instance of a definition that has an owner-exact identity.
    if name.starts_with(crate::interpreter::FLATTEN_OWNER_SYMBOL_PREFIX) {
        return classes.get(name).cloned().or_else(|| {
            let source = crate::interpreter::flatten_owner_source_name(name);
            owned_class_candidates(source)
                .iter()
                .find(|(_, d)| d.name == name)
                .map(|(_, d)| Arc::clone(d))
        });
    }
    let owner = current_owner();
    let same_identity = |def: &Arc<ClassDef>| !def.name.starts_with(crate::interpreter::FLATTEN_OWNER_SYMBOL_PREFIX);
    let walked = scoped_walk(&owner, name).filter(same_identity);
    if !class_name_is_shared(name) {
        return walked.or_else(|| classes.get(name).cloned());
    }
    let fields_match = |def: &ClassDef| {
        def.fields.len() == fields.len() && def.fields.iter().all(|f| fields.contains_key(&f.name))
    };
    if let Some(def) = walked.as_ref().filter(|d| fields_match(d)) {
        return Some(Arc::clone(def));
    }
    let flat = classes.get(name).cloned().filter(same_identity);
    if let Some(def) = flat.as_ref().filter(|d| fields_match(d)) {
        return Some(Arc::clone(def));
    }
    let candidates = owned_class_candidates(name);
    let mut same = candidates.iter().filter(|(_, d)| same_identity(d));
    if let Some((_, def)) = same.clone().find(|(_, d)| fields_match(d)) {
        return Some(Arc::clone(def));
    }
    walked.or(flat).or_else(|| same.next().map(|(_, d)| Arc::clone(d)))
}

/// [`resolve_class_for_instance`] for a method receiver's `self` table. A
/// reference-identity `class` receiver reaches dispatch as the single-key
/// `{"self": Value::ClassInstance}` table (see the `Value::ClassInstance` arm
/// of `evaluate_method_call`); its real fields live inside the instance.
pub fn resolve_class_for_receiver(
    classes: &HashMap<String, Arc<ClassDef>>,
    name: &str,
    fields: &HashMap<String, Value>,
) -> Option<Arc<ClassDef>> {
    if fields.len() == 1 {
        if let Some(Value::ClassInstance(instance)) = fields.get("self") {
            return instance.with_fields(|inner| resolve_class_for_instance(classes, name, inner));
        }
    }
    resolve_class_for_instance(classes, name, fields)
}

/// Snapshot scope classes that a `use m.{a, b}` import must not clobber:
/// a name the incoming module defines, that is already bound in scope to a
/// DIFFERENT class (another module's), and that the braced list does not name.
/// Callers re-insert the snapshot after merging. Non-group imports keep the
/// previous last-registration behaviour.
pub fn unimported_def_collisions<T>(
    explicit: Option<&[String]>,
    incoming: &HashMap<String, Arc<T>>,
    classes: &HashMap<String, Arc<T>>,
) -> Vec<(String, Arc<T>)> {
    let Some(explicit) = explicit else { return Vec::new() };
    incoming
        .iter()
        .filter_map(|(name, def)| {
            let existing = classes.get(name)?;
            if Arc::ptr_eq(existing, def) || explicit.iter().any(|n| n == name) {
                return None;
            }
            Some((name.clone(), Arc::clone(existing)))
        })
        .collect()
}

/// Cached class table of a module, if loaded.
pub fn cached_module_classes(path: &Path) -> Option<HashMap<String, Arc<ClassDef>>> {
    let key = normalize_path_key(path);
    MODULE_CLASSES_CACHE.with(|cache| cache.borrow().get(&key).cloned())
}

#[cfg(test)]
mod class_collision_tests {
    use super::*;
    use simple_parser::ast::Node;

    fn class_def(src: &str) -> Arc<ClassDef> {
        let module = simple_parser::Parser::new(src).parse().expect("parse class fixture");
        module
            .items
            .into_iter()
            .find_map(|n| match n {
                Node::Class(c) => Some(Arc::new(c)),
                _ => None,
            })
            .expect("fixture declares a class")
    }

    #[test]
    fn braced_import_keeps_importers_same_name_class() {
        let a = class_def("class Interner:\n    n: i64\n");
        let b = class_def("class Interner:\n    label: text\n");
        let mut scope = HashMap::new();
        scope.insert("Interner".to_string(), Arc::clone(&a));
        let mut incoming = HashMap::new();
        incoming.insert("Interner".to_string(), Arc::clone(&b));

        let explicit = vec!["tag_b".to_string()];
        let preserved = unimported_def_collisions(Some(&explicit), &incoming, &scope);
        scope.extend(incoming.clone());
        scope.extend(preserved);
        assert!(Arc::ptr_eq(&scope["Interner"], &a), "unimported same-name class clobbered importer's");
    }

    #[test]
    fn explicitly_imported_same_name_class_still_wins() {
        let a = class_def("class Point:\n    x: i64\n");
        let b = class_def("class Point:\n    y: i64\n");
        let scope: HashMap<_, _> = [("Point".to_string(), Arc::clone(&a))].into_iter().collect();
        let incoming: HashMap<_, _> = [("Point".to_string(), Arc::clone(&b))].into_iter().collect();
        let explicit = vec!["Point".to_string()];
        assert!(unimported_def_collisions(Some(&explicit), &incoming, &scope).is_empty());
        // Non-braced imports keep previous behaviour.
        assert!(unimported_def_collisions(None, &incoming, &scope).is_empty());
        // Same Arc re-merged is not a collision.
        let same: HashMap<_, _> = [("Point".to_string(), Arc::clone(&a))].into_iter().collect();
        assert!(unimported_def_collisions(Some(&[]), &same, &scope).is_empty());
    }

    #[test]
    fn owner_module_class_prefers_executing_modules_class() {
        let a = class_def("class Pair:\n    l: i64\n");
        let b = class_def("class Pair:\n    r: i64\n");
        let owner = "/probe/owner_b.spl";
        cache_class(owner, &b);
        // The entry declares its own `Pair` (flat scope + `<entry>` record).
        record_entry_owner_class(&a);
        let scope: HashMap<_, _> = [("Pair".to_string(), Arc::clone(&a))].into_iter().collect();
        let got = with_exec_module(Some(owner), || resolve_class_in_scope(&scope, "Pair"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &b));
        let got = with_exec_module(None, || resolve_class_in_scope(&scope, "Pair"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &a));
        clear_entry_owner_classes();
        uncache(&[owner]);
    }

    // --- module-qualified registry (same-name type collision) ---------------
    // Bugs: engine_specs_spec_runner_interpreter_divergence_2026-09-16 (shape 3),
    // cuda_jit_hello_lane_lower_module_missing_import_2026-08-25 (symptom 2).

    /// What `cache_module_definitions` does for one class: the slot plus the
    /// owner census the resolvers consult.
    fn cache_class(owner: &str, def: &Arc<ClassDef>) {
        MODULE_CLASSES_CACHE.with(|c| {
            c.borrow_mut()
                .entry(PathBuf::from(owner))
                .or_default()
                .insert(def.name.clone(), Arc::clone(def));
        });
        note_class_owner(&def.name, owner);
        bump_registry_generation();
    }

    fn uncache(owners: &[&str]) {
        MODULE_CLASSES_CACHE.with(|c| {
            for owner in owners {
                c.borrow_mut().remove(Path::new(owner));
            }
        });
        retain_class_owners(|owner| !owners.contains(&owner));
        bump_registry_generation();
        crate::interpreter::MODULE_GLOBAL_BINDINGS_BY_OWNER.with(|c| {
            for owner in owners {
                c.borrow_mut().remove(*owner);
            }
        });
    }

    fn with_exec_module<T>(owner: Option<&str>, body: impl FnOnce() -> T) -> T {
        let saved = crate::interpreter::CURRENT_EXEC_MODULE.with(|c| c.replace(owner.map(Arc::from)));
        let out = body();
        crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = saved);
        out
    }

    #[test]
    fn refresh_cached_class_moves_only_the_prior_allocation() {
        let a = class_def("class Config:\n    backend: text\n");
        let b = class_def("class Config:\n    mode: i64\n");
        let (owner_a, owner_b) = ("/probe/refresh/geo_a.spl", "/probe/refresh/geo_b.spl");
        cache_class(owner_a, &a);
        cache_class(owner_b, &b);
        // B's `impl Config:` enriches B's allocation into a NEW one.
        let mut enriched_b = (*b).clone();
        enriched_b.methods.push(class_def("class X:\n    fn label(): 1\n").methods[0].clone());
        let enriched_b = Arc::new(enriched_b);
        refresh_cached_class(&b, &enriched_b);
        let slot = |owner: &str| {
            MODULE_CLASSES_CACHE.with(|c| c.borrow()[Path::new(owner)]["Config"].clone())
        };
        assert!(Arc::ptr_eq(&slot(owner_b), &enriched_b), "B's slot follows its enrichment");
        assert!(Arc::ptr_eq(&slot(owner_a), &a), "A's same-named slot must NOT be replaced");
        uncache(&[owner_a, owner_b]);
    }

    #[test]
    fn resolve_class_in_scope_walks_the_importing_modules_binding() {
        let a = class_def("class Vec3:\n    x: f64\n    y: f64\n    z: f64\n");
        let b = class_def("class Vec3:\n    x: f64\n    y: f64\n");
        let (geo_a, geo_b, use_a) = ("/probe/walk/geo_a.spl", "/probe/walk/geo_b.spl", "/probe/walk/use_a.spl");
        cache_class(geo_a, &a);
        cache_class(geo_b, &b);
        crate::interpreter::record_owner_binding(Arc::from(use_a), "Vec3".to_string(), (Arc::from(geo_a), "Vec3".to_string()));
        // Flat scope table holds the LAST registration (B); the importer still gets A.
        let scope: HashMap<_, _> = [("Vec3".to_string(), Arc::clone(&b))].into_iter().collect();
        let got = with_exec_module(Some(use_a), || resolve_class_in_scope(&scope, "Vec3"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &a));
        uncache(&[geo_a, geo_b, use_a]);
    }

    #[test]
    fn enum_and_class_census_are_independent() {
        note_enum_owner("CensusColor", "/census/enum.spl");
        assert!(!class_name_owned_elsewhere("CensusColor", "/census/class.spl"));
        note_class_owner("CensusShape", "/census/class.spl");
        assert!(!enum_name_owned_elsewhere("CensusShape", "/census/enum.spl"));
        assert!(enum_name_owned_elsewhere("CensusColor", "/census/class.spl"));
        clear_module_cache();
        assert!(!enum_name_owned_elsewhere("CensusColor", "/census/class.spl"));
    }

    #[test]
    fn selective_clear_drops_non_stdlib_enum_owner_state() {
        clear_module_cache();
        note_enum_owner("SelOpt", "/sel/a.spl");
        note_enum_owner("SelOpt", "/sel/b.spl");
        note_shared_enum_static("SelOpt__make".to_string());
        note_enum_owner("SelLib", "/r/src/lib/x.spl");
        note_enum_owner("SelLib", "/r/src/lib/y.spl");
        note_shared_enum_static("SelLib__make".to_string());
        clear_module_cache_selective();
        assert!(!enum_name_declared("SelOpt"));
        assert!(!is_shared_enum_static("SelOpt__make"));
        assert!(enum_name_is_shared("SelLib"));
        assert!(is_shared_enum_static("SelLib__make"));
        clear_module_cache();
    }

    #[test]
    fn entry_clear_drops_shared_statics_the_entry_made_shared() {
        clear_module_cache();
        note_enum_owner("EntOpt", "/ent/a.spl");
        note_enum_owner("EntOpt", ENTRY_OWNER);
        note_shared_enum_static("EntOpt__make".to_string());
        clear_entry_owner_classes();
        assert!(enum_declared_by("EntOpt", "/ent/a.spl"));
        assert!(!is_shared_enum_static("EntOpt__make"));
        clear_module_cache();
    }

    #[test]
    fn resolve_class_in_scope_falls_back_to_the_unique_owned_definition() {
        let only = class_def("class Only:\n    n: i64\n");
        let (geo, user) = ("/probe/unique/geo.spl", "/probe/unique/user.spl");
        cache_class(geo, &only);
        let scope: HashMap<String, Arc<ClassDef>> = HashMap::new();
        let got = with_exec_module(Some(user), || resolve_class_in_scope(&scope, "Only"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &only));
        // Nothing owns the name at all: the flat table answers, or nobody does.
        let got = with_exec_module(Some(user), || resolve_class_in_scope(&scope, "Nowhere"));
        assert!(got.unwrap().is_none());
        uncache(&[geo, user]);
    }

    #[test]
    fn resolve_class_in_scope_refuses_an_ambiguous_bare_name() {
        let a = class_def("class Vec3:\n    x: f64\n    y: f64\n    z: f64\n");
        let b = class_def("class Vec3:\n    x: f64\n    y: f64\n");
        let (geo_a, geo_b, user) = ("/probe/ambig/geo_a.spl", "/probe/ambig/geo_b.spl", "/probe/ambig/user.spl");
        cache_class(geo_a, &a);
        cache_class(geo_b, &b);
        let scope: HashMap<_, _> = [("Vec3".to_string(), Arc::clone(&b))].into_iter().collect();
        let err = with_exec_module(Some(user), || resolve_class_in_scope(&scope, "Vec3")).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("ambiguous type `Vec3`"), "got: {msg}");
        assert!(msg.contains("geo_a.spl") && msg.contains("geo_b.spl"), "names both owners: {msg}");
        uncache(&[geo_a, geo_b, user]);
    }

    #[test]
    fn the_same_allocation_under_two_owner_keys_is_not_ambiguous() {
        // Identity, not a structural compare: one `Arc<ClassDef>` reachable
        // through two owner keys is one definition.
        let a = class_def("class Vec3:\n    x: f64\n    y: f64\n    z: f64\n");
        let (x, y, user) = ("/probe/same/x.spl", "/probe/same/y.spl", "/probe/same/user.spl");
        cache_class(x, &a);
        cache_class(y, &a);
        let scope: HashMap<String, Arc<ClassDef>> = HashMap::new();
        let got = with_exec_module(Some(user), || resolve_class_in_scope(&scope, "Vec3"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &a));
        uncache(&[x, y, user]);
    }

    fn bind(importer: &str, local: &str, owner: &str, name: &str) {
        crate::interpreter::record_owner_binding(Arc::from(importer), local.to_string(), (Arc::from(owner), name.to_string()));
    }

    fn two_vec3s(geo_a: &str, geo_b: &str) -> (Arc<ClassDef>, Arc<ClassDef>) {
        let a = class_def("class Vec3:\n    x: f64\n    y: f64\n    z: f64\n");
        let b = class_def("class Vec3:\n    x: f64\n    y: f64\n");
        cache_class(geo_a, &a);
        cache_class(geo_b, &b);
        (a, b)
    }

    #[test]
    fn resolve_class_in_scope_follows_a_glob_import_edge() {
        // `use geo_a.*` records the whole-surface edge under "*".
        let (geo_a, geo_b, user) = ("/probe/glob/geo_a.spl", "/probe/glob/geo_b.spl", "/probe/glob/user.spl");
        let (a, _b) = two_vec3s(geo_a, geo_b);
        bind(user, "*", geo_a, "*");
        let scope: HashMap<String, Arc<ClassDef>> = HashMap::new();
        let got = with_exec_module(Some(user), || resolve_class_in_scope(&scope, "Vec3"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &a));
        uncache(&[geo_a, geo_b, user]);
    }

    #[test]
    fn resolve_class_in_scope_follows_an_alias_binding() {
        // `use geo_b.{Vec3 as V}`: the local name differs from the declared one.
        let (geo_a, geo_b, user) = ("/probe/alias/geo_a.spl", "/probe/alias/geo_b.spl", "/probe/alias/user.spl");
        let (_a, b) = two_vec3s(geo_a, geo_b);
        bind(user, "V", geo_b, "Vec3");
        let scope: HashMap<String, Arc<ClassDef>> = HashMap::new();
        let got = with_exec_module(Some(user), || resolve_class_in_scope(&scope, "V"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &b));
        uncache(&[geo_a, geo_b, user]);
    }

    #[test]
    fn resolve_class_in_scope_follows_a_reexport_chain() {
        // facade: `export use geo_a.{Vec3}`; user: `use facade.{Vec3}` (two hops).
        let (geo_a, geo_b, facade, user) = (
            "/probe/reexport/geo_a.spl",
            "/probe/reexport/geo_b.spl",
            "/probe/reexport/facade.spl",
            "/probe/reexport/user.spl",
        );
        let (a, _b) = two_vec3s(geo_a, geo_b);
        bind(facade, "Vec3", geo_a, "Vec3");
        bind(user, "Vec3", facade, "Vec3");
        let scope: HashMap<String, Arc<ClassDef>> = HashMap::new();
        let got = with_exec_module(Some(user), || resolve_class_in_scope(&scope, "Vec3"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &a));
        uncache(&[geo_a, geo_b, facade, user]);
    }

    #[test]
    fn resolve_class_in_scope_follows_nested_imports_mixing_name_and_glob_edges() {
        // user -> mid (per-name) -> geo_a (glob): three modules, two edge kinds.
        let (geo_a, geo_b, mid, user) =
            ("/probe/nested/geo_a.spl", "/probe/nested/geo_b.spl", "/probe/nested/mid.spl", "/probe/nested/user.spl");
        let (a, _b) = two_vec3s(geo_a, geo_b);
        bind(user, "Vec3", mid, "Vec3");
        bind(mid, "*", geo_a, "*");
        let scope: HashMap<String, Arc<ClassDef>> = HashMap::new();
        let got = with_exec_module(Some(user), || resolve_class_in_scope(&scope, "Vec3"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &a));
        uncache(&[geo_a, geo_b, mid, user]);
    }

    #[test]
    fn generic_classes_with_a_colliding_name_resolve_per_owner() {
        let a = class_def("class Pair<T>:\n    first: T\n    second: T\n");
        let b = class_def("class Pair<T>:\n    only: T\n");
        let (geo_a, geo_b, user_a, user_b) =
            ("/probe/generic/geo_a.spl", "/probe/generic/geo_b.spl", "/probe/generic/user_a.spl", "/probe/generic/user_b.spl");
        cache_class(geo_a, &a);
        cache_class(geo_b, &b);
        bind(user_a, "Pair", geo_a, "Pair");
        bind(user_b, "Pair", geo_b, "Pair");
        let scope: HashMap<_, _> = [("Pair".to_string(), Arc::clone(&b))].into_iter().collect();
        let got = with_exec_module(Some(user_a), || resolve_class_in_scope(&scope, "Pair"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &a));
        let got = with_exec_module(Some(user_b), || resolve_class_in_scope(&scope, "Pair"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &b));
        // An instance built from A's generic def dispatches to A even from a
        // module that imports neither.
        let two: HashMap<String, ()> = [("first".to_string(), ()), ("second".to_string(), ())].into_iter().collect();
        let got = with_exec_module(Some("/probe/generic/elsewhere.spl"), || resolve_class_for_instance(&scope, "Pair", &two));
        assert!(Arc::ptr_eq(&got.unwrap(), &a));
        uncache(&[geo_a, geo_b, user_a, user_b]);
    }

    #[test]
    fn cached_resolution_is_invalidated_when_bindings_or_registries_change() {
        let (geo_a, geo_b, user) = ("/probe/gen/geo_a.spl", "/probe/gen/geo_b.spl", "/probe/gen/user.spl");
        let a = class_def("class Vec3:\n    x: f64\n    y: f64\n    z: f64\n");
        cache_class(geo_a, &a);
        bind(user, "Vec3", geo_a, "Vec3");
        let scope: HashMap<String, Arc<ClassDef>> = HashMap::new();
        let got = with_exec_module(Some(user), || resolve_class_in_scope(&scope, "Vec3"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &a), "first answer is cached");
        // A later module load plus a rebinding must not be answered from the cache.
        let b = class_def("class Vec3:\n    x: f64\n    y: f64\n");
        cache_class(geo_b, &b);
        bind(user, "Vec3", geo_b, "Vec3");
        let got = with_exec_module(Some(user), || resolve_class_in_scope(&scope, "Vec3"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &b), "rebinding is visible");
        uncache(&[geo_a, geo_b, user]);
    }

    #[test]
    fn entry_declared_class_beats_an_imported_same_name_from_the_entry() {
        let entry = class_def("class Config:\n    backend: text\n");
        let imported = class_def("class Config:\n    mode: i64\n");
        let geo = "/probe/entry/geo.spl";
        cache_class(geo, &imported);
        record_entry_owner_class(&entry);
        let scope: HashMap<_, _> = [("Config".to_string(), Arc::clone(&imported))].into_iter().collect();
        let got = with_exec_module(None, || resolve_class_in_scope(&scope, "Config"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &entry));
        clear_entry_owner_classes();
        let got = with_exec_module(None, || resolve_class_in_scope(&scope, "Config"));
        assert!(Arc::ptr_eq(&got.unwrap().unwrap(), &imported), "after clear only the module owns it");
        uncache(&[geo]);
    }

    #[test]
    fn resolve_class_for_instance_prefers_the_definition_matching_its_fields() {
        let a = class_def("class Pair:\n    l: i64\n");
        let b = class_def("class Pair:\n    r: i64\n");
        let (geo_a, geo_b) = ("/probe/inst/geo_a.spl", "/probe/inst/geo_b.spl");
        cache_class(geo_a, &a);
        cache_class(geo_b, &b);
        let scope: HashMap<_, _> = [("Pair".to_string(), Arc::clone(&a))].into_iter().collect();
        let r_fields: HashMap<String, ()> = [("r".to_string(), ())].into_iter().collect();
        let l_fields: HashMap<String, ()> = [("l".to_string(), ())].into_iter().collect();
        let other: HashMap<String, ()> = [("q".to_string(), ())].into_iter().collect();
        with_exec_module(None, || {
            assert!(Arc::ptr_eq(&resolve_class_for_instance(&scope, "Pair", &r_fields).unwrap(), &b));
            assert!(Arc::ptr_eq(&resolve_class_for_instance(&scope, "Pair", &l_fields).unwrap(), &a));
            // No field match: previous flat-table answer is kept.
            assert!(Arc::ptr_eq(&resolve_class_for_instance(&scope, "Pair", &other).unwrap(), &a));
        });
        uncache(&[geo_a, geo_b]);
    }

    #[test]
    fn resolve_namespace_class_selects_module_dict_owner_over_later_same_name() {
        let compiler_cr = class_def("class CheckResult:\n    file_results: [i64]\n");
        let lean_cr = class_def("class CheckResult:\n    errors: [text]\n    warnings: [text]\n");
        let (checker_owner, lean_owner) = ("/probe/ns/checker.spl", "/probe/ns/lean.spl");
        cache_class(checker_owner, &compiler_cr);
        cache_class(lean_owner, &lean_cr);
        let mut raw_exports = DictMap::new();
        raw_exports.insert(
            "CheckResult".to_string(),
            Value::Constructor {
                class_name: "CheckResult".to_string(),
            },
        );
        let table = Arc::new(ModuleTable::leaf(Arc::new(raw_exports)));
        let dict = Arc::clone(table.own());
        cache_module_export_table(Path::new(checker_owner), table);

        let resolved = resolve_namespace_class("checker", &dict, "CheckResult");
        assert!(resolved.is_some());
        assert!(Arc::ptr_eq(&resolved.unwrap(), &compiler_cr));
        uncache(&[checker_owner, lean_owner]);
    }
}

/// Cached enum table of a module, if loaded.
pub fn cached_module_enums(path: &Path) -> Option<HashMap<String, Arc<EnumDef>>> {
    let key = normalize_path_key(path);
    MODULE_ENUMS_CACHE.with(|cache| cache.borrow().get(&key).cloned())
}

#[cfg(test)]
mod enum_owner_collision_tests {
    //! seed_enum_variant_bare_name_last_registration_wins_2026_10_19: same-named
    //! enums from two co-loaded (flattened) modules must resolve per owner.
    use super::*;
    use simple_parser::ast::{Attribute, Node};

    fn enum_def(src: &str, owner: Option<&str>) -> Arc<EnumDef> {
        let module = simple_parser::Parser::new(src).parse().expect("parse enum fixture");
        let mut e = module
            .items
            .into_iter()
            .find_map(|n| match n {
                Node::Enum(e) => Some(e),
                _ => None,
            })
            .expect("fixture declares an enum");
        if let Some(owner) = owner {
            e.attributes.push(Attribute {
                span: e.span,
                name: format!("{}{owner}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX),
                value: None,
                args: None,
                named_args: None,
            });
        }
        Arc::new(e)
    }

    fn variants(e: &EnumDef) -> Vec<&str> {
        e.variants.iter().map(|v| v.name.as_str()).collect()
    }

    fn with_exec_module<R>(owner: Option<&str>, f: impl FnOnce() -> R) -> R {
        let saved = crate::interpreter::CURRENT_EXEC_MODULE.with(|c| c.replace(owner.map(Arc::from)));
        let r = f();
        crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = saved);
        r
    }

    fn owner_key(raw: &str) -> String {
        normalize_path_key(Path::new(raw)).to_string_lossy().into_owned()
    }

    #[test]
    fn each_declaring_module_resolves_its_own_same_name_enum() {
        let (a_path, b_path) = ("/probe/enum_own_a.spl", "/probe/enum_own_b.spl");
        let a = enum_def("enum Mode:\n    Fast\n    Slow\n", Some(a_path));
        let b = enum_def("enum Mode:\n    Red\n    Blue(i64)\n", Some(b_path));
        record_flattened_owner_enum(&a);
        record_flattened_owner_enum(&b); // last registration: would win by bare name
        let in_a = with_exec_module(Some(&owner_key(a_path)), || owner_module_enum("Mode")).unwrap();
        let in_b = with_exec_module(Some(&owner_key(b_path)), || owner_module_enum("Mode")).unwrap();
        assert_eq!(variants(&in_a), ["Fast", "Slow"]);
        assert_eq!(variants(&in_b), ["Red", "Blue"]);
        // Payload variant keeps its fields through the owner table.
        assert!(in_b.variants[1].fields.as_ref().is_some_and(|f| f.len() == 1));
    }

    #[test]
    fn module_without_own_or_bound_enum_falls_back_to_flat_table() {
        let a = enum_def("enum Lone:\n    One\n", Some("/probe/enum_lone.spl"));
        record_flattened_owner_enum(&a);
        // Another module neither declares nor binds `Lone`: no owner answer,
        // callers fall back to the flat `enums` / GLOBAL_ENUMS tables.
        assert!(with_exec_module(Some(&owner_key("/probe/enum_other.spl")), || owner_module_enum("Lone")).is_none());
        assert!(with_exec_module(None, || owner_module_enum("Lone")).is_none());
    }

    #[test]
    fn untagged_enum_is_not_recorded_under_any_owner() {
        let e = enum_def("enum Untagged:\n    X\n", None);
        record_flattened_owner_enum(&e);
        let found = FLATTEN_OWNER_ENUMS.with(|t| t.borrow().values().any(|m| m.contains_key("Untagged")));
        assert!(!found);
    }

    #[test]
    fn braced_import_keeps_importers_same_name_enum() {
        let a = enum_def("enum Mode:\n    Fast\n    Slow\n", None);
        let b = enum_def("enum Mode:\n    Red\n", None);
        let mut scope: HashMap<_, _> = [("Mode".to_string(), Arc::clone(&a))].into_iter().collect();
        let incoming: HashMap<_, _> = [("Mode".to_string(), Arc::clone(&b))].into_iter().collect();
        let explicit = vec!["mode_b_name".to_string()];
        let preserved = unimported_def_collisions(Some(&explicit), &incoming, &scope);
        scope.extend(incoming.clone());
        scope.extend(preserved);
        assert!(Arc::ptr_eq(&scope["Mode"], &a));
        // Explicitly importing the same name lets it win.
        let named = vec!["Mode".to_string()];
        assert!(unimported_def_collisions(Some(&named), &incoming, &scope).is_empty());
    }
}
