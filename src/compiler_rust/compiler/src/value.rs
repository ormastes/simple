//! Value types for the interpreter.
//!
//! This module contains the runtime value representation and
//! pointer wrapper types for manual memory management.

use std::collections::{HashMap, HashSet};

/// Per-frame maps of `CowEnv`. These are probed several times per variable
/// read/write in the tree-walking interpreter (overlay, tombstones, block
/// locals, dirty set); SipHash over the name dominated those probes in the
/// sampled profile. `ahash` keeps the same randomized-per-process iteration
/// order contract as `std::collections::HashMap`'s `RandomState`, so nothing
/// observable changes. Private fields only -- every public signature that
/// hands a map out still builds a std `HashMap`.
pub(crate) type FrameMap<K, V> = HashMap<K, V, ahash::RandomState>;
pub(crate) type FrameSet<K> = HashSet<K, ahash::RandomState>;
use std::fmt;
use std::sync::{Arc, Mutex, OnceLock, RwLock};

use simple_common::actor::ActorHandle;
use simple_common::manual_mem::{
    Handle as ManualHandle, HandlePool as ManualHandlePool, ManualGc, Shared as ManualShared, Unique as ManualUnique,
    WeakPtr as ManualWeak,
};
use simple_parser::ast::{EnumDef, Expr, FunctionDef, Node};

use crate::error::{codes, CompileError, ErrorContext};

pub type SharedText = Arc<String>;

/// Backing map of `Value::Dict` / `Value::FrozenDict`. Insertion-ordered:
/// `Dict` iterates in insertion order on every engine
/// (`doc/07_guide/language/dict_iteration_order.md`). Remove with
/// `shift_remove` -- `swap_remove` (and the deprecated `remove`) reorder.
pub type DictMap = indexmap::IndexMap<String, Value>;

/// Frequently-used enum type and variant names as constants.
/// Eliminates repeated string allocation at hot paths and establishes
/// a single source of truth for these names.
pub mod enum_names {
    pub const OPTION: &str = "Option";
    pub const SOME: &str = "Some";
    pub const NONE: &str = "None";
    pub const RESULT: &str = "Result";
    pub const OK: &str = "Ok";
    pub const ERR: &str = "Err";
}

// Async value types (Future, Generator, Channel, ThreadPool)
// These are split into a separate file for maintainability
include!("value_async.rs");

// Mock and Spy types for testing
include!("value_mock.rs");

//==============================================================================
// Magic Names (for formal verification)
//==============================================================================
// These constants define the special names used by the interpreter.
// Making them constants ensures consistency and enables Lean verification.
//
// Lean equivalent:
//   def BUILTIN_RANGE : String := "__range__"
//   def BUILTIN_ARRAY : String := "__array__"
//   def METHOD_NEW : String := "new"
//   def METHOD_SELF : String := "self"
//   def METHOD_MISSING : String := "method_missing"
//   def FUNC_MAIN : String := "main"
//   def ATTR_STRONG : String := "strong"

/// Magic class name for range objects created by range() or `..` syntax
pub const BUILTIN_RANGE: &str = "__range__";

/// Magic class name for array-like objects
pub const BUILTIN_ARRAY: &str = "__array__";

//==============================================================================
// Special Method Names (for formal verification)
//==============================================================================

/// Constructor method name
pub const METHOD_NEW: &str = "new";

/// Self parameter name
pub const METHOD_SELF: &str = "self";

/// Method missing hook name (Ruby-style metaprogramming)
pub const METHOD_MISSING: &str = "method_missing";

/// Entry point function name
pub const FUNC_MAIN: &str = "main";

//==============================================================================
// Special Attribute Names (for formal verification)
//==============================================================================

/// Strong enum attribute (enforces exhaustive matching)
pub const ATTR_STRONG: &str = "strong";

//==============================================================================
// Built-in Type/Function Names (for formal verification)
//==============================================================================

/// Channel constructor name
pub const BUILTIN_CHANNEL: &str = "Channel";

/// Spawn function name for actor creation
pub const BUILTIN_SPAWN: &str = "spawn";

/// Send function name for sending an actor message
pub const BUILTIN_SEND: &str = "send";

/// Recv function name for receiving an actor message
pub const BUILTIN_RECV: &str = "recv";

/// Join function name for actor synchronization
pub const BUILTIN_JOIN: &str = "join";

/// Reply function name for actor message response
pub const BUILTIN_REPLY: &str = "reply";

/// User-facing Range class name (alias for BUILTIN_RANGE)
pub const CLASS_RANGE: &str = "Range";

/// User-facing Array class name (alias for BUILTIN_ARRAY)
pub const CLASS_ARRAY: &str = "Array";

//==============================================================================
// Builtin Operation Categories (for formal verification)
//==============================================================================
// These arrays define categories of builtin operations for effect analysis.
// Making them constants enables Lean verification of effect properties.

/// Blocking operations - cannot be used in async contexts
pub const BLOCKING_BUILTINS: &[&str] = &[
    "await",
    "join",
    "recv",
    "sleep",
    "input",
    "read_file",
    "write_file",
    // Native filesystem operations
    "native_fs_read",
    "native_fs_write",
    "native_fs_append",
    "native_fs_create_dir",
    "native_fs_remove_file",
    "native_fs_remove_dir",
    "native_fs_rename",
    "native_fs_copy",
    "native_fs_metadata",
    "native_fs_read_dir",
    "native_fs_open",
    "native_file_read",
    "native_file_write",
    "native_file_flush",
    "native_file_seek",
    "native_file_sync",
    "native_file_close",
    // Native terminal operations
    "native_term_read",
    "native_term_write",
    "native_term_read_timeout",
    "native_term_flush",
    "native_term_poll",
];

/// Actor operations - require actor runtime
pub const ACTOR_BUILTINS: &[&str] = &["spawn", "send", "recv", "reply", "join"];

/// Generator operations - require generator runtime
pub const GENERATOR_BUILTINS: &[&str] = &["generator", "next", "collect"];

/// Built-in class types with special handling.
///
/// Lean equivalent:
/// ```lean
/// inductive BuiltinClass
///   | range   -- Range objects (start..end)
///   | array   -- Array-like objects
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuiltinClass {
    /// Range type: represents a range of values
    Range,
    /// Array type: built-in array wrapper
    Array,
}

impl BuiltinClass {
    /// Try to parse a class name as a built-in class.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "__range__" | "Range" => Some(BuiltinClass::Range),
            "__array__" | "Array" => Some(BuiltinClass::Array),
            _ => None,
        }
    }

    /// Get the internal string name of this built-in class.
    pub fn as_str(&self) -> &'static str {
        match self {
            BuiltinClass::Range => BUILTIN_RANGE,
            BuiltinClass::Array => BUILTIN_ARRAY,
        }
    }

    /// Check if the given class name matches this built-in class.
    pub fn matches(&self, name: &str) -> bool {
        match self {
            BuiltinClass::Range => name == BUILTIN_RANGE || name == CLASS_RANGE,
            BuiltinClass::Array => name == BUILTIN_ARRAY || name == CLASS_ARRAY,
        }
    }
}

/// Classification of a class type - either builtin or user-defined.
///
/// Lean equivalent:
/// ```lean
/// inductive ClassType
///   | builtin (b : BuiltinClass)
///   | user (name : String)
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClassType {
    /// A built-in class with special handling
    Builtin(BuiltinClass),
    /// A user-defined class
    User(String),
}

impl ClassType {
    /// Classify a class name as either builtin or user-defined.
    pub fn from_name(name: &str) -> Self {
        match BuiltinClass::from_name(name) {
            Some(builtin) => ClassType::Builtin(builtin),
            None => ClassType::User(name.to_string()),
        }
    }

    /// Check if this is a built-in class.
    pub fn is_builtin(&self) -> bool {
        matches!(self, ClassType::Builtin(_))
    }

    /// Check if this is the range type.
    pub fn is_range(&self) -> bool {
        matches!(self, ClassType::Builtin(BuiltinClass::Range))
    }
}

//==============================================================================
// Method Lookup (for formal verification)
//==============================================================================
// These types replace magic string "method_missing" with explicit enum variants.
// This makes method dispatch logic verifiable.
// Note: METHOD_MISSING constant is defined above with other special names.

/// Result of looking up a method on a type.
///
/// Lean equivalent:
/// ```lean
/// inductive MethodLookupResult
///   | found           -- Regular method found
///   | notFound        -- Method not found, no fallback
///   | missingHook     -- method_missing fallback available
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MethodLookupResult {
    /// Regular method was found
    Found,
    /// Method not found and no method_missing hook
    NotFound,
    /// Method not found but method_missing hook is available
    MissingHook,
}

impl MethodLookupResult {
    /// Check if a method was found (either direct or via method_missing).
    pub fn is_callable(&self) -> bool {
        matches!(self, MethodLookupResult::Found | MethodLookupResult::MissingHook)
    }

    /// Check if this is the method_missing fallback.
    pub fn is_missing_hook(&self) -> bool {
        matches!(self, MethodLookupResult::MissingHook)
    }
}

// ---------------------------------------------------------------------------
// Strict interpreter mode (plan M5, "Miri-lite"): SIMPLE_STRICT_MEM=1.
// Gated: OFF by default, off-path is a single cached-bool relaxed load — no
// per-check env read, no lock. Mirrors `heap.rs` `ATTR_ENABLED`/
// `mem_attr_enabled()` and `nodes.spl` `ast_gen_check_enabled`.
// ---------------------------------------------------------------------------

static STRICT_MEM_ENABLED: OnceLock<bool> = OnceLock::new();
static STRICT_MEM_FORCED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

#[inline]
pub fn strict_mem_enabled() -> bool {
    STRICT_MEM_FORCED.load(std::sync::atomic::Ordering::Relaxed)
        || *STRICT_MEM_ENABLED.get_or_init(|| std::env::var("SIMPLE_STRICT_MEM").map(|v| v == "1").unwrap_or(false))
}

/// Programmatic enable (CLI `--mem-infra=strict` path, and tests). Effective
/// even after the env-derived `OnceLock` has been primed false — a plain
/// `OnceLock::set` here would silently lose to any earlier check (the exact
/// ordering trap the strict-mode integration test hit).
pub fn strict_mem_enable() {
    STRICT_MEM_FORCED.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Live per-owner module-global stores: owner -> (name -> value). The outer
/// and inner maps are both `Arc`-shared so a call frame can SNAPSHOT the whole
/// store in O(1) (`GlobalScope`), while a write copies only the map it
/// touches (`Arc::make_mut`) — never the thousands of bindings a module env
/// used to materialize per call.
/// doc/08_tracking/bug/seed_interpreter_env_rebuild_per_call_o_globals_2026-08-21.md
pub type OwnedGlobals = Arc<HashMap<Arc<str>, Arc<HashMap<String, Value>>>>;

thread_local! {
    /// Shared empty store for released scopes (`CowEnv::release_scope`).
    static EMPTY_GLOBALS: OwnedGlobals = Arc::new(HashMap::new());
}

/// Memo of a shared name table, on the per-lookup path of every module-global
/// read. Owned by the thread that built the table and touched ONLY from that
/// thread, so a hit costs one `ahash` probe and no atomic operation (a lock
/// here measured ~4% on a lookup-heavy loop). Other threads skip the memo and
/// resolve directly, which answers the same value.
struct NameMemo<V> {
    owner: u64,
    map: std::cell::UnsafeCell<FrameMap<String, V>>,
}

// SAFETY: `map` is only dereferenced by `with`, which first checks that the
// calling thread is `owner`; `get_mut` requires `&mut self`. No two threads
// can therefore reach the map concurrently.
unsafe impl<V: Send> Sync for NameMemo<V> {}
unsafe impl<V: Send> Send for NameMemo<V> {}

fn current_thread_tag() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    thread_local! {
        static TAG: u64 = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
    TAG.with(|tag| *tag)
}

impl<V> Default for NameMemo<V> {
    fn default() -> Self {
        NameMemo {
            owner: current_thread_tag(),
            map: std::cell::UnsafeCell::new(FrameMap::default()),
        }
    }
}

impl<V> fmt::Debug for NameMemo<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("NameMemo")
    }
}

impl<V> NameMemo<V> {
    /// Run `f` on the map when called from the owning thread; `None` from any
    /// other thread. `f` must not re-enter this memo.
    fn with<R>(&self, f: impl FnOnce(&mut FrameMap<String, V>) -> R) -> Option<R> {
        if current_thread_tag() != self.owner {
            return None;
        }
        // SAFETY: owner-thread only (see the `Sync` impl), and `f` does not
        // re-enter, so this is the only live reference to the map.
        Some(f(unsafe { &mut *self.map.get() }))
    }

    fn get_mut(&mut self) -> &mut FrameMap<String, V> {
        self.map.get_mut()
    }
}

/// A module's export surface: the entries the module itself put in its
/// export table (`own`, which IS the module's `Value::Dict`) plus the
/// surfaces it imported whole (`use X.*`, `use X.{..}`, `export use X.*`),
/// shared by `Arc` instead of copied in.
///
/// A lookup is `own`, then the layers latest-first, recursively -- the
/// last-insert-wins result of copying every imported entry in import order,
/// because a layer evicts the own entries it rebinds when it is pushed
/// (`ExportTable::push_layer`). Copying made every export table as wide as
/// the module's transitive import closure: 2.4M entries over 1000 modules.
/// doc/08_tracking/bug/interpreter_use_unpack_reexports_transitive_closure_2026-10-20.md
///
/// Lookups never walk the layer DAG blindly: [`OWN_NAME_INDEX`] maps a name
/// to the tables whose `own` defines it (total size = the sum of own sizes),
/// and `reach` is the set of tables reachable from this one, so "which layer
/// answers `name`" is a few bit tests per level, and a miss costs one index
/// probe. Nothing per (table, name) is memoized, so no state grows with the
/// closure. Immutable once built.
pub fn fn_name_bloom_bit(name: &str) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in name.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    (1u64 << (h & 63)) | (1u64 << ((h >> 6) & 63))
}

pub struct ModuleTable {
    id: u32,
    own: Arc<DictMap>,
    layers: Vec<Arc<ModuleTable>>,
    /// Ids of every table reachable through `layers`, plus `id` itself.
    reach: SparseIdSet,
    /// Two-bit Bloom summary of `own` function names (excluding `main`).
    own_fn_bloom: u64,
    /// Union of `own_fn_bloom` across `self` and all `layers`.
    fn_bloom: u64,
    /// `own` with `filter_functions_from_value` applied per entry, built on
    /// first use (the captured-env-stripped view a module env holds).
    filtered_own: OnceLock<Arc<DictMap>>,
    /// Non-`main` `Value::Function` entries in `own`, extracted lazily once.
    own_functions: OnceLock<Vec<(String, Arc<FunctionDef>)>>,
}

impl fmt::Debug for ModuleTable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ModuleTable")
            .field("id", &self.id)
            .field("own", &self.own.len())
            .field("layers", &self.layers.len())
            .finish()
    }
}

/// name -> ids of the live tables whose `own` map defines it.
static OWN_NAME_INDEX: OnceLock<parking_lot::RwLock<FrameMap<String, Vec<u32>>>> = OnceLock::new();
static NEXT_TABLE_ID: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(1);

fn own_name_index() -> &'static parking_lot::RwLock<FrameMap<String, Vec<u32>>> {
    OWN_NAME_INDEX.get_or_init(|| parking_lot::RwLock::new(FrameMap::default()))
}

/// Sorted (word index, 64-bit word) pairs: a bitset that stays small when ids
/// are clustered, as they are (a process loads modules in bursts).
#[derive(Debug, Clone, Default)]
struct SparseIdSet {
    words: Vec<(u32, u64)>,
}

impl SparseIdSet {
    fn single(id: u32) -> Self {
        SparseIdSet {
            words: vec![(id / 64, 1u64 << (id % 64))],
        }
    }

    fn union_with(&mut self, other: &SparseIdSet) {
        let mut merged = Vec::with_capacity(self.words.len().max(other.words.len()));
        let (mut i, mut j) = (0, 0);
        while i < self.words.len() && j < other.words.len() {
            let (a, b) = (self.words[i], other.words[j]);
            if a.0 == b.0 {
                merged.push((a.0, a.1 | b.1));
                i += 1;
                j += 1;
            } else if a.0 < b.0 {
                merged.push(a);
                i += 1;
            } else {
                merged.push(b);
                j += 1;
            }
        }
        merged.extend_from_slice(&self.words[i..]);
        merged.extend_from_slice(&other.words[j..]);
        self.words = merged;
    }

    fn contains(&self, id: u32) -> bool {
        match self.words.binary_search_by_key(&(id / 64), |w| w.0) {
            Ok(index) => self.words[index].1 & (1u64 << (id % 64)) != 0,
            Err(_) => false,
        }
    }
}

impl ModuleTable {
    pub fn new(own: Arc<DictMap>, layers: Vec<Arc<ModuleTable>>) -> Self {
        let id = NEXT_TABLE_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut reach = SparseIdSet::single(id);
        let mut fn_bloom: u64 = 0;
        for layer in &layers {
            reach.union_with(&layer.reach);
            fn_bloom |= layer.fn_bloom;
        }
        let mut own_fn_bloom: u64 = 0;
        if !own.is_empty() {
            let mut index = own_name_index().write();
            for (name, val) in own.iter() {
                index.entry(name.clone()).or_default().push(id);
                if name != "main" && matches!(val, Value::Function { .. }) {
                    own_fn_bloom |= fn_name_bloom_bit(name);
                }
            }
        }
        fn_bloom |= own_fn_bloom;
        ModuleTable {
            id,
            own,
            layers,
            reach,
            own_fn_bloom,
            fn_bloom,
            filtered_own: OnceLock::new(),
            own_functions: OnceLock::new(),
        }
    }

    /// A table with no layers: exactly the given dict.
    pub fn leaf(own: Arc<DictMap>) -> Self {
        Self::new(own, Vec::new())
    }

    pub fn id(&self) -> u32 {
        self.id
    }

    pub fn own_fn_bloom(&self) -> u64 {
        self.own_fn_bloom
    }

    pub fn fn_bloom(&self) -> u64 {
        self.fn_bloom
    }

    pub fn own_functions(&self) -> &[(String, Arc<FunctionDef>)] {
        self.own_functions.get_or_init(|| {
            if self.own_fn_bloom == 0 {
                return Vec::new();
            }
            self.own
                .iter()
                .filter_map(|(name, value)| {
                    if name != "main" {
                        if let Value::Function { def, .. } = value {
                            return Some((name.clone(), Arc::clone(def)));
                        }
                    }
                    None
                })
                .collect()
        })
    }

    pub fn own(&self) -> &Arc<DictMap> {
        &self.own
    }

    pub fn layers(&self) -> &[Arc<ModuleTable>] {
        &self.layers
    }

    /// `own` with every entry passed through `filter`, built once.
    pub fn filtered_own(&self, filter: impl Fn(&Value) -> Value) -> &Arc<DictMap> {
        self.filtered_own.get_or_init(|| {
            Arc::new(
                self.own
                    .iter()
                    .map(|(name, value)| (name.clone(), filter(value)))
                    .collect(),
            )
        })
    }

    /// The table whose `own` map holds the visible entry for `key`.
    pub fn locate(&self, key: &str) -> Option<&ModuleTable> {
        if self.own.contains_key(key) {
            return Some(self);
        }
        if self.layers.is_empty() {
            return None;
        }
        let candidates: smallvec::SmallVec<[u32; 8]> = {
            let index = own_name_index().read();
            match index.get(key) {
                Some(ids) => ids.iter().copied().filter(|id| self.reach.contains(*id)).collect(),
                None => return None,
            }
        };
        if candidates.is_empty() {
            return None;
        }
        self.locate_among(key, &candidates)
    }

    fn locate_among(&self, key: &str, candidates: &[u32]) -> Option<&ModuleTable> {
        if self.own.contains_key(key) {
            return Some(self);
        }
        // Precedence is latest layer first; the first layer that can reach a
        // defining table is the one whose visible map answers `key`.
        for layer in self.layers.iter().rev() {
            if candidates.iter().any(|id| layer.reach.contains(*id)) {
                return layer.locate_among(key, candidates);
            }
        }
        None
    }

    pub fn get(&self, key: &str) -> Option<&Value> {
        self.locate(key).and_then(|table| table.own.get(key))
    }

    pub fn contains_key(&self, key: &str) -> bool {
        if self.own.contains_key(key) {
            return true;
        }
        if self.layers.is_empty() {
            return false;
        }
        let index = own_name_index().read();
        index
            .get(key)
            .is_some_and(|ids| ids.iter().any(|id| self.reach.contains(*id)))
    }

    /// Every visible entry exactly once, in lookup precedence (so the first
    /// occurrence of a name is its visible value).
    pub fn for_each_visible<'a>(&'a self, mut f: impl FnMut(&'a ModuleTable, &'a String, &'a Value)) {
        let mut seen: HashSet<&'a str> = HashSet::new();
        let mut visited: HashSet<u32> = HashSet::new();
        self.visit_visible(&mut seen, &mut visited, &mut f);
    }

    fn visit_visible<'a>(
        &'a self,
        seen: &mut HashSet<&'a str>,
        visited: &mut HashSet<u32>,
        f: &mut dyn FnMut(&'a ModuleTable, &'a String, &'a Value),
    ) {
        // A table met again later in precedence order can only offer names
        // its first visit already emitted or found shadowed.
        if !visited.insert(self.id) {
            return;
        }
        for (name, value) in self.own.iter() {
            if seen.insert(name.as_str()) {
                f(self, name, value);
            }
        }
        for layer in self.layers.iter().rev() {
            layer.visit_visible(seen, visited, f);
        }
    }
}

impl Drop for ModuleTable {
    fn drop(&mut self) {
        if self.own.is_empty() {
            return;
        }
        let Some(index) = OWN_NAME_INDEX.get() else {
            return;
        };
        let mut index = index.write();
        for name in self.own.keys() {
            if let Some(ids) = index.get_mut(name.as_str()) {
                ids.retain(|id| *id != self.id);
                if ids.is_empty() {
                    index.remove(name.as_str());
                }
            }
        }
    }
}

/// The view of a [`ModuleTable`] a consumer reads: its raw export entries, or
/// the `filter_functions_from_value` view a module env holds.
#[derive(Debug, Clone)]
pub struct TableView {
    pub table: Arc<ModuleTable>,
    pub filtered: bool,
}

impl TableView {
    pub fn raw(table: Arc<ModuleTable>) -> Self {
        TableView { table, filtered: false }
    }

    pub fn get(&self, key: &str) -> Option<&Value> {
        let located = self.table.locate(key)?;
        if self.filtered {
            located
                .filtered_own(crate::interpreter::filter_functions_from_value)
                .get(key)
        } else {
            located.own.get(key)
        }
    }

    pub fn contains_key(&self, key: &str) -> bool {
        self.table.contains_key(key)
    }

    pub fn for_each_visible<'a>(&'a self, mut f: impl FnMut(&'a String, &'a Value)) {
        let filtered = self.filtered;
        self.table.for_each_visible(|table, name, value| {
            if filtered {
                let view = table.filtered_own(crate::interpreter::filter_functions_from_value);
                if let Some(value) = view.get(name.as_str()) {
                    f(name, value);
                }
            } else {
                f(name, value);
            }
        });
    }

    fn same(&self, other: &TableView) -> bool {
        self.filtered == other.filtered && Arc::ptr_eq(&self.table, &other.table)
    }
}

/// A module export table under construction (see [`ModuleTable`]).
#[derive(Debug, Default, Clone)]
pub struct ExportTable {
    own: DictMap,
    layers: Vec<Arc<ModuleTable>>,
}

impl ExportTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, name: String, value: Value) -> Option<Value> {
        self.own.insert(name, value)
    }

    pub fn get(&self, name: &str) -> Option<&Value> {
        if let Some(value) = self.own.get(name) {
            return Some(value);
        }
        self.layers.iter().rev().find_map(|layer| layer.get(name))
    }

    pub fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    /// Re-export `layer`'s whole surface: what inserting each of its visible
    /// entries used to do. Own entries it rebinds are evicted; an identical
    /// earlier layer is moved rather than stacked.
    pub fn push_layer(&mut self, layer: Arc<ModuleTable>) {
        if !self.own.is_empty() {
            self.own.retain(|name, _| !layer.contains_key(name));
        }
        self.layers.retain(|existing| !Arc::ptr_eq(existing, &layer));
        self.layers.push(layer);
    }

    /// Own entries only (the partial-export snapshot taken before imports).
    pub fn own_snapshot(&self) -> DictMap {
        self.own.clone()
    }

    /// Entries this table RETAINS (own plus one per layer).
    pub fn retained_len(&self) -> usize {
        self.own.len() + self.layers.len()
    }

    /// Every visible entry exactly once, in lookup precedence.
    pub fn for_each_visible<'a>(&'a self, mut f: impl FnMut(&'a String, &'a Value)) {
        let mut seen: HashSet<&'a str> = HashSet::new();
        let mut visited: HashSet<u32> = HashSet::new();
        for (name, value) in self.own.iter() {
            seen.insert(name.as_str());
            f(name, value);
        }
        let mut emit = |_: &'a ModuleTable, name: &'a String, value: &'a Value| f(name, value);
        for layer in self.layers.iter().rev() {
            layer.visit_visible(&mut seen, &mut visited, &mut emit);
        }
    }

    pub fn into_table(self) -> ModuleTable {
        ModuleTable::new(Arc::new(self.own), self.layers)
    }
}

/// One imported module's surface, bound BY REFERENCE: every visible name of
/// `names` is bound in the importer exactly as `source` (the imported
/// module's own binding table, snapshotted at import time) binds it, or to
/// (`owner`, name) when `source` does not bind it.
///
/// This is what `use X.*` / `use X.{..}` used to copy name by name into the
/// importer's table (`record_import_binding` once per export).
#[derive(Debug, Clone)]
struct BindingLayer {
    owner: Arc<str>,
    names: Arc<ModuleTable>,
    source: Option<Arc<ModuleBindings>>,
}

impl BindingLayer {
    fn same(&self, other: &BindingLayer) -> bool {
        self.owner == other.owner
            && Arc::ptr_eq(&self.names, &other.names)
            && match (&self.source, &other.source) {
                (None, None) => true,
                (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                _ => false,
            }
    }

    /// The binding the eager copy would have recorded for `name`:
    /// `imported_binding(owner, name)` evaluated against the snapshot.
    fn resolve(&self, name: &str) -> Option<(Arc<str>, String)> {
        if !self.names.contains_key(name) {
            return None;
        }
        Some(
            self.source
                .as_ref()
                .and_then(|source| source.get(name).map(std::borrow::Cow::into_owned))
                .unwrap_or_else(|| (Arc::clone(&self.owner), name.to_owned())),
        )
    }
}

type BindingMemo = NameMemo<Option<Box<(Arc<str>, String)>>>;

/// Per-module import table: local alias -> (defining owner, defining name),
/// plus the reverse index (owner -> name -> aliases) so every alias of a
/// written global is found in O(1) instead of scanning the whole table.
///
/// `forward`/`reverse` hold the module's per-name bindings: explicit ones
/// (selective imports, aliases, selective re-exports) and the few a glob
/// marker expands name by name (`from_glob`). Whole-surface imports are
/// `layers`, resolved lazily: a lookup is `forward`, then the layers
/// latest-first. An EXPLICIT binding always beats a glob, in either `use`
/// order, as on the HIR lane (`flatten_owned_callable` rule 2 before rule
/// 3): pushing a layer evicts only the `from_glob` entries it rebinds, and a
/// glob-expanded insert never replaces an explicit entry. Bug:
/// seed_interp_glob_evicts_selective_import_and_option_arg_unchecked_2026-12-08.
#[derive(Debug, Default)]
pub struct ModuleBindings {
    forward: HashMap<String, (Arc<str>, String)>,
    reverse: HashMap<Arc<str>, HashMap<String, Vec<String>>>,
    /// Pre-collapse `(source_owner, source_name)` for explicit imports
    /// (`use m.{x}`), preserved so facade ambiguity checks see multi-owner
    /// re-export facades (`export use left.*; export use right.*`) even when
    /// `forward` has collapsed through `ModuleBindings::get`.
    explicit_sources: HashMap<String, (Arc<str>, String)>,
    /// `forward` names recorded by a glob expansion, not an explicit import.
    from_glob: HashSet<String>,
    layers: Vec<BindingLayer>,
    /// Modules selectively imported by this owner (`use m.{...}`), used to
    /// reject reads and writes of unlisted module variables of those modules.
    selective_sources: Vec<Arc<str>>,
    /// Lookups already answered once the table has layers (`None` = unbound).
    /// Each answer is boxed, so its address survives map growth. INSERT-ONLY
    /// while `&self` is borrowed; cleared only through `&mut self` (`insert`,
    /// `push_layer`) or by `Clone` starting empty. That invariant is what
    /// makes the `&` returned by `get` sound.
    memo: BindingMemo,
}

/// The import edges an owner explicitly publishes with `export use`.
#[derive(Clone, Debug, Default)]
pub(crate) struct ExternReexports(HashMap<String, Vec<ExternReexport>>);

#[derive(Clone, Debug)]
pub(crate) struct ExternReexport {
    pub(crate) local: String,
    pub(crate) owner: String,
    pub(crate) source: String,
}

impl ExternReexports {
    pub(crate) fn record(&mut self, importer: &str, local: &str, owner: &str, source: &str) {
        let edges = self.0.entry(importer.to_string()).or_default();
        if edges
            .iter()
            .any(|e| e.local == local && e.owner == owner && e.source == source)
        {
            return;
        }
        edges.push(ExternReexport {
            local: local.to_string(),
            owner: owner.to_string(),
            source: source.to_string(),
        });
    }

    pub(crate) fn forwards<'a>(&'a self, owner: &str, source: &'a str) -> impl Iterator<Item = &'a ExternReexport> {
        let edges = self.0.get(owner).map(Vec::as_slice).unwrap_or_default();
        let selective = edges.iter().rev().find(|binding| binding.local == source);
        edges
            .iter()
            .filter(move |binding| selective.is_none() && binding.local == "*")
            .chain(selective)
    }
}

impl Clone for ModuleBindings {
    fn clone(&self) -> Self {
        ModuleBindings {
            forward: self.forward.clone(),
            reverse: self.reverse.clone(),
            explicit_sources: self.explicit_sources.clone(),
            from_glob: self.from_glob.clone(),
            layers: self.layers.clone(),
            selective_sources: self.selective_sources.clone(),
            memo: NameMemo::default(),
        }
    }
}

impl ModuleBindings {
    fn remove_forward(&mut self, local_name: &str) {
        self.from_glob.remove(local_name);
        if let Some(old) = self.forward.remove(local_name) {
            if let Some(aliases) = self.reverse.get_mut(&old.0).and_then(|by_name| by_name.get_mut(&old.1)) {
                aliases.retain(|alias| alias != local_name);
            }
        }
    }

    /// Record an EXPLICIT binding (selective import, alias, re-export).
    pub fn insert(&mut self, local_name: String, binding: (Arc<str>, String)) {
        if let Some(old) = self.forward.get(&local_name) {
            if *old == binding {
                if !self.from_glob.is_empty() {
                    self.from_glob.remove(&local_name);
                }
                return;
            }
        }
        if !self.from_glob.is_empty() {
            self.from_glob.remove(&local_name);
        }
        self.insert_entry(local_name, binding);
    }

    /// Record a module that this owner imported selectively (`use m.{...}`).
    pub fn record_selective_source(&mut self, source: Arc<str>) {
        if !self.selective_sources.iter().any(|existing| existing == &source) {
            self.selective_sources.push(source);
        }
    }

    /// Modules selectively imported by this owner.
    pub fn selective_sources(&self) -> &[Arc<str>] {
        &self.selective_sources
    }

    /// Record one name of a glob import expanded name by name (a flattened
    /// `use m.*` marker). It never replaces an explicit binding.
    pub fn insert_from_glob(&mut self, local_name: String, binding: (Arc<str>, String)) {
        if let Some(old) = self.forward.get(&local_name) {
            if *old == binding || !self.from_glob.contains(&local_name) {
                return;
            }
        }
        self.from_glob.insert(local_name.clone());
        self.insert_entry(local_name, binding);
    }

    fn insert_entry(&mut self, local_name: String, binding: (Arc<str>, String)) {
        if !self.layers.is_empty() {
            self.memo.get_mut().clear();
        }
        if let Some(old) = self.forward.get(&local_name) {
            if let Some(aliases) = self.reverse.get_mut(&old.0).and_then(|by_name| by_name.get_mut(&old.1)) {
                aliases.retain(|alias| alias != &local_name);
            }
        }
        self.reverse
            .entry(Arc::clone(&binding.0))
            .or_default()
            .entry(binding.1.clone())
            .or_default()
            .push(local_name.clone());
        self.forward.insert(local_name, binding);
    }

    /// Bind every visible name of `names` the way `source` binds it (see
    /// [`BindingLayer`]). Equivalent to `insert_from_glob` of each name in
    /// turn: the glob-expanded entries a name rebinds are evicted so the
    /// layer answers them, EXPLICIT entries are kept (they outrank any glob,
    /// whichever `use` comes first), and re-pushing an identical layer moves
    /// it to the front of the precedence order instead of stacking a
    /// duplicate.
    pub fn push_layer(&mut self, owner: Arc<str>, names: Arc<ModuleTable>, source: Option<Arc<ModuleBindings>>) {
        let layer = BindingLayer { owner, names, source };
        let evicted: Vec<String> = self
            .from_glob
            .iter()
            .filter(|name| layer.names.contains_key(name.as_str()))
            .cloned()
            .collect();
        for name in evicted {
            self.remove_forward(&name);
        }
        self.layers.retain(|existing| !existing.same(&layer));
        self.layers.push(layer);
        self.memo.get_mut().clear();
    }

    /// The binding for `local_name`. Borrowed from the table on the owning
    /// thread; owned when another thread reads a layered table (it may not
    /// touch the memo that anchors borrowed answers).
    pub fn get(&self, local_name: &str) -> Option<std::borrow::Cow<'_, (Arc<str>, String)>> {
        use std::borrow::Cow;
        if self.layers.is_empty() {
            return self.forward.get(local_name).map(Cow::Borrowed);
        }
        // Explicit bindings always win over layers, so they need no memo.
        if let Some(binding) = self.forward.get(local_name) {
            return Some(Cow::Borrowed(binding));
        }
        let addr = |entry: &Option<Box<(Arc<str>, String)>>| entry.as_deref().map(|b| b as *const (Arc<str>, String));
        // Outer `Some`: answered before (inner `None` = memoized "unbound").
        let cached = self.memo.with(|memo| memo.get(local_name).map(addr)).flatten();
        let ptr = match cached {
            Some(ptr) => ptr,
            None => {
                // Resolve outside the memo: a layer's source is a different
                // (earlier-finished) module's table with its own memo.
                // Resolved exactly ONCE. A non-owner thread used to resolve a
                // second time after the memo refused it; every layer's source
                // is itself a layered table, so that doubled the walk at each
                // import level (2^depth) and a worker thread spent seconds per
                // global lookup or overflowed its stack.
                // doc/08_tracking/bug/seed_thread_shared_class_object_crash_2026-11-23.md
                let mut resolved = Some(self.layers.iter().rev().find_map(|layer| layer.resolve(local_name)));
                match self.memo.with(|memo| {
                    addr(
                        memo.entry(local_name.to_owned())
                            .or_insert(resolved.take().flatten().map(Box::new)),
                    )
                }) {
                    Some(ptr) => ptr,
                    // Not the owning thread: hand the answer out by value.
                    None => return resolved.flatten().map(Cow::Owned),
                }
            }
        };
        // SAFETY: the pointee is boxed inside a memo entry, and memo entries
        // are never replaced or removed while `&self` is borrowed (see the
        // field's invariant), so it outlives the returned borrow.
        ptr.map(|ptr| Cow::Borrowed(unsafe { &*ptr }))
    }

    /// Selective binding to a named source, independent of glob layers.
    pub(crate) fn explicit(&self, name: &str) -> Option<&(Arc<str>, String)> {
        self.forward.get(name).filter(|_| !self.from_glob.contains(name))
    }

    /// Record the pre-collapse source `(module, name)` of an explicit import.
    pub fn record_explicit_source(&mut self, local_name: String, source: (Arc<str>, String)) {
        self.explicit_sources.insert(local_name, source);
    }

    /// Pre-collapse source of an explicit import (falls back to `explicit`).
    pub(crate) fn explicit_source(&self, name: &str) -> Option<&(Arc<str>, String)> {
        self.explicit_sources.get(name).or_else(|| self.explicit(name))
    }

    /// Owners of the whole-surface (glob) import layers, latest first.
    pub fn layer_owners(&self) -> impl Iterator<Item = &Arc<str>> {
        self.layers.iter().rev().map(|layer| &layer.owner)
    }

    /// Every DISTINCT binding the glob layers offer for `local_name`,
    /// latest layer first; empty when an explicit or glob-expanded `forward`
    /// entry answers the name. More than one answer means two glob imports
    /// both provide the name: the caller decides whether they reach
    /// different declarations (an ambiguity, as on the HIR lane).
    pub fn layer_bindings(&self, local_name: &str) -> Vec<(Arc<str>, String)> {
        let mut out: Vec<(Arc<str>, String)> = Vec::new();
        if self.layers.len() < 2 || self.forward.contains_key(local_name) {
            return out;
        }
        for layer in self.layers.iter().rev() {
            if let Some(binding) = layer.resolve(local_name) {
                if !out.contains(&binding) {
                    out.push(binding);
                }
            }
        }
        out
    }

    /// Local aliases bound to (`owner`, `name`), appended to `out`.
    pub fn aliases_of(&self, owner: &str, name: &str, out: &mut Vec<String>) {
        let start = out.len();
        if let Some(aliases) = self.reverse.get(owner).and_then(|by_name| by_name.get(name)) {
            out.extend(aliases.iter().cloned());
        }
        if self.layers.is_empty() {
            return;
        }
        // Superset of the layered names that can resolve to (owner, name),
        // then filtered through the real lookup so shadowing is exact.
        let mut candidates: Vec<String> = Vec::new();
        let mut visited: HashSet<usize> = HashSet::new();
        self.layer_alias_candidates(owner, name, &mut candidates, &mut visited);
        candidates.sort();
        candidates.dedup();
        for candidate in candidates {
            if self.forward.contains_key(&candidate) || out[start..].contains(&candidate) {
                continue;
            }
            if self
                .get(&candidate)
                .is_some_and(|binding| &*binding.0 == owner && binding.1 == name)
            {
                out.push(candidate);
            }
        }
    }

    fn layer_alias_candidates(&self, owner: &str, name: &str, out: &mut Vec<String>, visited: &mut HashSet<usize>) {
        for layer in &self.layers {
            if &*layer.owner == owner && layer.names.contains_key(name) {
                out.push(name.to_owned());
            }
            if let Some(source) = &layer.source {
                if !visited.insert(Arc::as_ptr(source) as usize) {
                    continue;
                }
                if let Some(aliases) = source.reverse.get(owner).and_then(|by_name| by_name.get(name)) {
                    out.extend(aliases.iter().cloned());
                }
                source.layer_alias_candidates(owner, name, out, visited);
            }
        }
    }

    /// Every binding in precedence order, each local name once.
    pub fn for_each_resolved<'a>(&'a self, mut f: impl FnMut(&'a String, (Arc<str>, String))) {
        for (local_name, binding) in &self.forward {
            f(local_name, binding.clone());
        }
        if self.layers.is_empty() {
            return;
        }
        let mut seen: HashSet<&'a str> = self.forward.keys().map(String::as_str).collect();
        for layer in self.layers.iter().rev() {
            layer.names.for_each_visible(|_, local_name, _| {
                if seen.insert(local_name.as_str()) {
                    if let Some(binding) = layer.resolve(local_name) {
                        f(local_name, binding);
                    }
                }
            });
        }
    }

    /// Entries this table RETAINS (explicit bindings plus one per layer), not
    /// the number of names it resolves.
    pub fn len(&self) -> usize {
        self.forward.len() + self.layers.len()
    }

    pub fn is_empty(&self) -> bool {
        self.forward.is_empty() && self.layers.is_empty()
    }
}

/// Module-scope name table: the module's OWN entries plus the export tables
/// it imported, shared by `Arc` instead of copied in. A lookup is `own`, then
/// the layers latest-first -- the last-insert-wins result of copying each
/// layer in import order, because `push_layer` evicts the own entries a layer
/// rebinds. Replaces the flat `Arc<HashMap>` a module env used to freeze into
/// (as wide as the transitive import closure).
/// doc/08_tracking/bug/interpreter_use_unpack_reexports_transitive_closure_2026-10-20.md
#[derive(Debug, Default)]
pub struct LayeredEnv {
    own: HashMap<String, Value>,
    layers: Vec<TableView>,
    /// name -> address of the visible `Value` (0: unbound), once the table
    /// has layers. Bounded by the names code in this module actually looks
    /// up. The values live in `own` or in immutable tables `layers` holds by
    /// `Arc`, so an address stays valid while `self` does; entries are
    /// insert-only under `&self` and cleared only by `push_layer` (`&mut`).
    memo: NameMemo<usize>,
}

impl Clone for LayeredEnv {
    fn clone(&self) -> Self {
        LayeredEnv {
            own: self.own.clone(),
            layers: self.layers.clone(),
            memo: NameMemo::default(),
        }
    }
}

impl LayeredEnv {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn from_map(own: HashMap<String, Value>) -> Self {
        Self::from_parts(own, Vec::new())
    }

    pub fn from_parts(own: HashMap<String, Value>, layers: Vec<TableView>) -> Self {
        LayeredEnv {
            own,
            layers,
            memo: NameMemo::default(),
        }
    }

    pub fn own(&self) -> &HashMap<String, Value> {
        &self.own
    }

    pub fn layers(&self) -> &[TableView] {
        &self.layers
    }

    /// Append an imported table (see the type docs). Own entries it rebinds
    /// are evicted; an identical earlier layer is moved, not duplicated --
    /// both leave the same visible map as re-copying it.
    pub fn push_layer(&mut self, layer: TableView) {
        if !self.own.is_empty() {
            self.own.retain(|name, _| !layer.contains_key(name));
        }
        self.layers.retain(|existing| !existing.same(&layer));
        self.layers.push(layer);
        self.memo.get_mut().clear();
    }

    pub fn get(&self, key: &str) -> Option<&Value> {
        if self.layers.is_empty() {
            return self.own.get(key);
        }
        let cached = self.memo.with(|memo| memo.get(key).copied()).flatten();
        let addr = match cached {
            Some(addr) => addr,
            None => {
                let found = self
                    .own
                    .get(key)
                    .or_else(|| self.layers.iter().rev().find_map(|layer| layer.get(key)));
                let addr = found.map_or(0, |value| value as *const Value as usize);
                if self.memo.with(|memo| memo.insert(key.to_owned(), addr)).is_none() {
                    // Not the owning thread: answer without memoizing.
                    return found;
                }
                addr
            }
        };
        if addr == 0 {
            None
        } else {
            // SAFETY: see the `memo` field: the value sits in `own` or in an
            // immutable table owned (through `Arc`) by `self.layers`.
            Some(unsafe { &*(addr as *const Value) })
        }
    }

    pub fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    /// Every entry in lookup precedence (own, then each layer's visible
    /// entries latest-first). A name may be offered more than once; the FIRST
    /// offer is the visible one, so callers dedupe first-wins.
    pub fn for_each_precedence<'a>(&'a self, mut f: impl FnMut(&'a String, &'a Value)) {
        for (name, value) in self.own.iter() {
            f(name, value);
        }
        // One seen/visited set across all layers: a table shared by several
        // layers is walked once, not once per layer.
        let mut seen: HashSet<&'a str> = self.own.keys().map(String::as_str).collect();
        let mut visited: HashSet<u32> = HashSet::new();
        for layer in self.layers.iter().rev() {
            let filtered = layer.filtered;
            let mut emit = |table: &'a ModuleTable, name: &'a String, value: &'a Value| {
                if filtered {
                    let view = table.filtered_own(crate::interpreter::filter_functions_from_value);
                    if let Some(value) = view.get(name.as_str()) {
                        f(name, value);
                    }
                } else {
                    f(name, value);
                }
            };
            layer.table.visit_visible(&mut seen, &mut visited, &mut emit);
        }
    }

    /// Entries this table RETAINS (own entries plus one per layer), not the
    /// number of names it resolves.
    pub fn retained_len(&self) -> usize {
        self.own.len() + self.layers.len()
    }
}

/// The module-level scope a call frame resolves globals through, by parent
/// pointer rather than by copy. Lookup order for a name not in the frame's
/// overlay: the owner's live globals, then its imports (resolved through the
/// defining owner's live globals), then the static module env (functions,
/// classes, constants). All four handles are `Arc`s: attaching a scope to a
/// frame is four refcount increments, independent of how many globals exist.
#[derive(Debug, Clone)]
pub struct GlobalScope {
    owner: Arc<str>,
    module_env: Option<Arc<LayeredEnv>>,
    bindings: Option<Arc<ModuleBindings>>,
    globals: OwnedGlobals,
}

impl GlobalScope {
    pub fn new(
        owner: Arc<str>,
        module_env: Option<Arc<LayeredEnv>>,
        bindings: Option<Arc<ModuleBindings>>,
        globals: OwnedGlobals,
    ) -> Self {
        GlobalScope {
            owner,
            module_env,
            bindings,
            globals,
        }
    }

    pub fn owner(&self) -> &Arc<str> {
        &self.owner
    }

    fn owner_globals(&self) -> Option<&Arc<HashMap<String, Value>>> {
        self.globals.get(&self.owner)
    }

    /// True while `release_scope` has pointed this scope at the shared empty
    /// store (the frame is not executing, or is about to write the store).
    fn is_released(&self) -> bool {
        EMPTY_GLOBALS.with(|empty| Arc::ptr_eq(&self.globals, empty))
    }

    /// Is `name` one of the owner's own module globals? Answered from the
    /// snapshot while one is held; from the live store while released. The
    /// released case is what `publish_and_repoint` and the callee-side sync
    /// run in, and answering "no" there silently dropped every publish of a
    /// frame's writes to its own module globals (stage-1 then read a
    /// one-append-stale arena: `index is 742 but length is 742`).
    fn owner_has(&self, name: &str) -> bool {
        if self.is_released() {
            return crate::interpreter::owned_global_present(&self.owner, name);
        }
        self.owner_globals().is_some_and(|globals| globals.contains_key(name))
    }

    /// Live value: owner globals first, then imported globals.
    fn get_live(&self, name: &str) -> Option<&Value> {
        if let Some(value) = self.owner_globals().and_then(|globals| globals.get(name)) {
            return Some(value);
        }
        let binding = self.bindings.as_ref()?.get(name)?;
        let (owner, source) = &*binding;
        self.globals.get(owner)?.get(source.as_str())
    }

    fn get_static(&self, name: &str) -> Option<&Value> {
        self.module_env.as_ref()?.get(name)
    }

    fn contains_live(&self, name: &str) -> bool {
        self.get_live(name).is_some()
    }

    fn contains_static(&self, name: &str) -> bool {
        self.module_env.as_ref().is_some_and(|env| env.contains_key(name))
    }

    /// (defining owner, defining name) of a global visible as `name`.
    fn binding(&self, name: &str) -> Option<(Arc<str>, String)> {
        if self.owner_has(name) {
            return Some((Arc::clone(&self.owner), name.to_owned()));
        }
        self.bindings.as_ref()?.get(name).map(std::borrow::Cow::into_owned)
    }

    /// Live value of `name` read from the store of the module that defines
    /// it. Outer `None`: `name` has no owner provenance in this scope.
    fn live_owned(&self, name: &str) -> Option<Option<Value>> {
        if self.owner_has(name) {
            return Some(crate::interpreter::owned_global(&self.owner, name));
        }
        let binding = self.bindings.as_ref()?.get(name)?;
        let (owner, source) = &*binding;
        Some(crate::interpreter::owned_global(owner, source))
    }

    /// Every local name through which (`owner`, `source`) is visible.
    fn aliases_of(&self, owner: &Arc<str>, source: &str, out: &mut Vec<String>) {
        if *owner == self.owner && self.owner_has(source) {
            out.push(source.to_owned());
        }
        if let Some(bindings) = &self.bindings {
            bindings.aliases_of(owner, source, out);
        }
    }

    fn for_each_binding<'a>(&'a self, mut f: impl FnMut(&'a String, (Arc<str>, String))) {
        if let Some(globals) = self.owner_globals() {
            for name in globals.keys() {
                f(name, (Arc::clone(&self.owner), name.clone()));
            }
        }
        if let Some(bindings) = &self.bindings {
            bindings.for_each_resolved(f);
        }
    }

    /// Live-layer entries in precedence order (owner globals, then imports).
    fn for_each_live<'a>(&'a self, mut f: impl FnMut(&'a String, &'a Value)) {
        if let Some(globals) = self.owner_globals() {
            for (name, value) in globals.iter() {
                f(name, value);
            }
        }
        if let Some(bindings) = &self.bindings {
            let globals = &self.globals;
            bindings.for_each_resolved(|local_name, (owner, source)| {
                if let Some(value) = globals.get(&owner).and_then(|globals| globals.get(source.as_str())) {
                    f(local_name, value);
                }
            });
        }
    }
}

/// Shallow loop and method scopes usually have one or two active declarations.
/// Keep those entries inline, including the old mark of a shadowed name.
#[derive(Clone, Debug, Default)]
enum BlockLocalBindings {
    #[default]
    Empty,
    One(String, u32),
    Two([(String, u32); 2]),
    Many(FrameMap<String, smallvec::SmallVec<[u32; 2]>>),
}

impl BlockLocalBindings {
    fn contains(&self, name: &str) -> bool {
        match self {
            Self::Empty => false,
            Self::One(key, _) => key == name,
            Self::Two([outer, inner]) => inner.0 == name || outer.0 == name,
            Self::Many(names) => !names.is_empty() && names.contains_key(name),
        }
    }

    fn mark(&self, name: &str) -> Option<&u32> {
        match self {
            Self::One(key, mark) if key == name => Some(mark),
            Self::Two([outer, inner]) => {
                if inner.0 == name { Some(&inner.1) } else { (outer.0 == name).then_some(&outer.1) }
            }
            Self::Many(names) => names.get(name)?.last(),
            _ => None,
        }
    }

    fn mark_mut(&mut self, name: &str) -> Option<&mut u32> {
        match self {
            Self::One(key, mark) if key == name => Some(mark),
            Self::Two([outer, inner]) => {
                if inner.0 == name { Some(&mut inner.1) } else { (outer.0 == name).then_some(&mut outer.1) }
            }
            Self::Many(names) => names.get_mut(name)?.last_mut(),
            _ => None,
        }
    }

    fn enter(&mut self, name: String) {
        let clear = u32::from(UNMARKED);
        if matches!(self, Self::Empty) {
            *self = Self::One(name, clear);
            return;
        }
        if matches!(self, Self::One(..)) {
            let Self::One(key, mark) = std::mem::take(self) else {
                unreachable!()
            };
            *self = Self::Two([(key, mark), (name, clear)]);
            return;
        }
        if matches!(self, Self::Two(_)) {
            let Self::Two(entries) = std::mem::take(self) else { unreachable!() };
            let mut names = FrameMap::default();
            for (key, mark) in entries {
                names.entry(key).or_insert_with(smallvec::SmallVec::new).push(mark);
            }
            *self = Self::Many(names);
        }
        if let Self::Many(names) = self {
            names.entry(name).or_default().push(clear);
        }
    }

    /// Return whether the outermost scope for this name has ended.
    fn exit(&mut self, name: &str) -> Option<bool> {
        match self {
            Self::One(key, _) if key == name => {
                *self = Self::Empty;
                Some(true)
            }
            Self::Two([outer, inner]) if inner.0 == name || outer.0 == name => {
                let Self::Two([outer, inner]) = std::mem::take(self) else { unreachable!() };
                let (key, mark) = if inner.0 == name { outer } else { inner };
                let finished = key != name;
                *self = Self::One(key, mark);
                Some(finished)
            }
            Self::Many(names) => {
                let stack = names.get_mut(name)?;
                stack.pop();
                let finished = stack.is_empty();
                if finished {
                    names.remove(name);
                }
                Some(finished)
            }
            _ => None,
        }
    }
}

/// Copy-on-write environment: reads check the frame's overlay first, then the
/// module scope (live globals by parent pointer), then the immutable base.
/// Clone is O(overlay_size): base and scope are `Arc`s.
///
/// This replaces the old `type Env = HashMap<String, Value>` with a struct
/// that avoids deep-cloning the entire captured environment on every
/// function/lambda call.
#[derive(Debug)]
pub struct CowEnv {
    /// Shared immutable base environment (cheap to clone via Arc)
    base: Option<Arc<LayeredEnv>>,
    /// Module scope resolved by parent pointer: never copied into the frame.
    scope: Option<GlobalScope>,
    /// Local modifications/additions (typically small — function args, locals)
    overlay: FrameMap<String, Value>,
    /// Keys removed from base/scope (tombstones)
    tombstones: FrameSet<String>,
    /// Frame declarations. The byte records numeric provenance in the existing
    /// name slot, avoiding another owned key for ordinary integer locals.
    local_bindings: FrameMap<String, u32>,
    // Indexes above the byte marks name statically known object classes.
    binding_classes: Option<Arc<Vec<Arc<simple_parser::ast::ClassDef>>>>,
    pub(crate) track_array_provenance: bool,
    /// SUPERSET of `{ k in overlay : !is_local(k) }` — the only overlay keys a
    /// call-entry global publish can ever act on.
    ///
    /// `publish_live_bound_globals` runs on EVERY call out of a frame and used
    /// to walk the whole overlay, paying two string hashes per entry in
    /// `is_local` to discard almost all of them: measured at 23 entries
    /// scanned per call for a caller with 20 locals versus 3 for the same
    /// call in a narrow caller, with **1** entry surviving the filter and
    /// **0** published across a 2,000,000-call run. That O(caller width) scan
    /// is the mechanism behind the per-call cost growing with the caller
    /// frame's width (PERF-7's +650 ns per 20 caller locals).
    ///
    /// Deliberately a SUPERSET, not an exact set: `entry()` hands out a raw
    /// `Entry` that may or may not insert, and a stale extra name costs only
    /// one failed `overlay.get`, whereas a MISSING name would silently drop a
    /// global write. Every consumer re-checks membership in `overlay`,
    /// `is_local` and `is_refreshed_global`, so over-approximation is
    /// unobservable.
    ///
    /// The call-path consumers (`publish_live_bound_globals`,
    /// `drop_published_globals`, `mark_published_globals_refreshed` and the
    /// sync/refresh walks) no longer iterate this set: they walk
    /// `publish_candidate_entries` (dirty ∪ refreshed), which is provably the
    /// same set after their filters but stays O(names written or synced)
    /// instead of O(module globals) for a module-level caller frame. The
    /// superset is retained for the `SIMPLE_ENV_AUDIT=1` gate and the
    /// exact-set unit tests in `value_tests_nonlocal_overlay.rs`.
    nonlocal_overlay: Option<FrameSet<String>>,
    /// One provenance byte per shadowed declaration. The common shallow
    /// scopes fit inline; popping restores the enclosing static type.
    block_local_bindings: BlockLocalBindings,
    /// Owner-global values copied from a callee for reads, not caller writes.
    refreshed_globals: FrameSet<String>,
    /// Owner-qualified updates crossing frames from another module.
    forwarded_globals: FrameMap<(Arc<str>, String), Value>,
    /// Explicit local-name -> defining module/name bindings (selective lambda
    /// capture, tests). The module scope answers the same question lazily for
    /// every other name, so this stays small.
    global_bindings: Arc<HashMap<String, (Arc<str>, String)>>,
    /// Names written through this frame since the last `clear_dirty()`.
    /// Distinguishes actual frame writes from values merely present in a
    /// cloned environment, so block/closure write-back can be dirty-only.
    dirty_names: FrameSet<String>,
    /// Strict-mode only (plan M5 §2): names bound by an initializer-less
    /// `let` that have not yet received a first assignment. Stays an
    /// unallocated empty `HashSet` when `SIMPLE_STRICT_MEM` is unset — no
    /// off-path cost beyond the field itself.
    uninit_names: FrameSet<String>,
    /// Field names this frame pre-bound as locals on entry to a method body
    /// (see `exec_method_body`). They look like ordinary locals to
    /// `contains_key`, which is exactly what made the implicit-self field
    /// assignment guard dead for plain `fn` methods. Cleared by `mark_local`
    /// / `enter_block_local` so a genuine user declaration that shadows a
    /// field name is not misreported.
    field_prebinds: FrameSet<String>,
    /// Declared sub-i64 SIGNED width (8/16/32) of frame-local integer
    /// bindings: `val y: i32`, `val w = x as i32`, `fn f(x: i32)`.
    ///
    /// `Value::Int` carries no width (unlike `Value::UInt { width }`), and a
    /// width-carrying signed variant would have to be honoured at every one of
    /// the ~4,300 `Value::Int` match sites while `src/lib` alone declares
    /// ~16,700 `i8/i16/i32` bindings — so the width is kept BESIDE the value,
    /// the way the pure-Simple resolver keys `impl Trait for i32` on the
    /// receiver's static `Int(bits, signed)` type
    /// (`35.semantics/resolve_strategies.spl`), not on a runtime tag.
    /// Consulted only by the trait-impl fallback of method dispatch for an
    /// identifier receiver; arithmetic, equality and printing never read it.
    /// Boxed and `None` until the first narrow-int OR `T?` / `Option<T>`
    /// binding in the frame (an inline ahash `FrameMap` is 64 bytes, measured
    /// +1.5 MB max RSS across the retained captured envs of a stdlib-loading
    /// run), so a frame with neither pays one pointer; a frame that declares
    /// one pays that one `Box` (~130 bytes, also cloned into a closure env
    /// captured from such a frame) plus one owned key per name it marks. A
    /// cleared entry stays as an [`UNMARKED`] slot, so re-binding a name (a
    /// loop body's `val x: i64?` every iteration) allocates nothing (todo
    /// 896). i64 is never recorded. A `T?` /
    /// `Option<T>` binding records [`DECLARED_OPTIONAL`] here instead of a
    /// width, and an `f32` binding records [`DECLARED_F32`].
    ///
    /// INVARIANT: an entry belongs to exactly one binding of the name. Every
    /// binder that introduces the name — `mark_local` (frame locals, function
    /// and lambda params) and `enter_block_local` (block `val`s, `for` vars,
    /// `if val`/`while val`, match arms; a destructuring `val (a, b)` /
    /// `val [a, b]` Let via `record_let_declared_width`) — clears it, and `exit_block_local`
    /// restores the width the enclosing scope had, so a block-scoped
    /// `val q: i32` never leaks onto the outer `q` and a `for y in ...` never
    /// inherits the outer `y: i32`. Narrow Lets and params record AFTER that
    /// clear.
    /// Bug: doc/08_tracking/bug/primitive_receiver_trait_impl_dispatch_2026-08-07.md
    declared_int_widths: Option<Box<DeclaredWidths>>,
    /// Declared AST slot types (`Type`) for bindings annotated with a narrow-integer
    /// payload (`i8`/`i16`/`i32`/`u8`/`u16`/`u32`, or `T?`/`[T]`/`fn -> T` over
    /// one). Lazily allocated only when a frame introduces such a binding, with the
    /// same shadow/unshadow discipline as [`declared_int_widths`].
    declared_slot_types: Option<Box<DeclaredSlotTypes>>,
    /// Set only on the captured env of a lambda / block closure written in a
    /// test file (`closure_created_in_test`); read when the closure body runs
    /// so the private-fn call rule treats the test, not the invoking frame,
    /// as the caller. Bug: test_private_access_closure_attribution_2026-11-14.
    closure_in_test: bool,
    /// Module that wrote the closure (`private_call_caller()` at capture);
    /// installed as the caller while its body runs, so the call rule judges
    /// the writer, not whoever invokes it. `None` = unstamped (strict).
    /// Bug: private_call_gate_skips_import_bound_and_entry_calls_2026-11-14.
    closure_caller: Option<Arc<str>>,
    /// Lexical block-local enum definitions visible in this frame (`EnumDef`
    /// per block-local enum name), carried beside `BLOCK_ENUMS` so variant
    /// construction resolves lexically without touching frame `len()`.
    block_enum_defs: Option<Arc<HashMap<String, Arc<EnumDef>>>>,
    /// Function-body local `use` imports (explicit bindings and wildcard
    /// sources), scoped to this frame and dropped cleanly on exit.
    local_use_imports: Option<Box<LocalUseImports>>,
    /// Active block's temporal-dead-zone / late-init cell for block-local enums
    /// (`None` when the frame has no block-local enum declarations).
    block_enum_cell: Option<Arc<RwLock<BlockEnumCell>>>,
}

/// Per-block lexical enum state shared with nested `fn` / lambda closures
/// declared inside the block: tracks which block-local enums have not yet
/// reached their declaration statement (`declared \ ready`) and holds the
/// definitions + static groups of those that have.
#[derive(Debug, Default)]
pub struct BlockEnumCell {
    pub declared: FrameSet<String>,
    pub ready: HashMap<String, (Arc<EnumDef>, Arc<DictMap>, Option<Arc<DictMap>>, Option<Arc<HashMap<String, Arc<EnumDef>>>>)>,
    pub parent: Option<Arc<RwLock<BlockEnumCell>>>,
}

/// Entry of [`CowEnv::declared_int_widths`] marking a binding declared
/// `T?` / `Option<T>` rather than a narrow int (never a real width: those are
/// 8/16/32). It shares the table so it gets the same one-entry-per-binding
/// clear/shadow/restore discipline; [`CowEnv::declared_int_width`] hides it.
pub const DECLARED_OPTIONAL: u8 = 0;

/// Entry of [`CowEnv::declared_int_widths`] marking a binding declared `f32`,
/// so reassigning an untyped float expression (`x = x + 0.05`) narrows back to
/// `Value::Float32` like the native store. Hidden by [`CowEnv::declared_int_width`].
pub const DECLARED_F32: u8 = 33;

/// Entry of [`DeclaredWidths::entries`] for a name that currently has no
/// declared mark. Clearing keeps the slot (and its interned key) instead of
/// removing it, so the next binding of the name refreshes it in place.
const UNMARKED: u8 = u8::MAX;

/// Payload of [`CowEnv::declared_int_widths`]: the live `name -> width`
/// marks plus the LIFO of per-block markers (`name`, width the enclosing
/// scope had) pushed by `shadow_declared_int_width` on block entry and popped
/// by the matching `unshadow_declared_int_width` on block exit.
#[derive(Clone, Debug, Default)]
pub struct DeclaredWidths {
    marks: DeclaredMarks,
    shadows: Vec<(Box<str>, Option<u8>)>,
}

/// Up to this many marks a frame scans an inline vector; past it the marks
/// move to a hash map so a frame with hundreds of typed names keeps O(1)
/// lookups.
const SMALL_MARKS_MAX: usize = 16;

/// A frame's marks. Keys are owned by the frame (no process- or thread-wide
/// interning, so nothing outlives the frame). An entry is never removed, only
/// set [`UNMARKED`], so the next binding of the same name refreshes it in
/// place without allocating. A NEW name past [`SMALL_MARKS_MAX`] entries
/// switches the frame to the map (never evicting a dead slot's key), so the
/// scan never exceeds [`SMALL_MARKS_MAX`] entries and every distinct name
/// costs one key per frame.
#[derive(Clone, Debug)]
enum DeclaredMarks {
    Small(smallvec::SmallVec<[(Box<str>, u8); 4]>),
    Large(FrameMap<Box<str>, u8>),
}

impl Default for DeclaredMarks {
    fn default() -> Self {
        DeclaredMarks::Small(smallvec::SmallVec::new())
    }
}

impl DeclaredWidths {
    fn slot(&mut self, name: &str) -> Option<&mut u8> {
        match &mut self.marks {
            DeclaredMarks::Small(entries) => entries.iter_mut().find(|(n, _)| &**n == name).map(|(_, w)| w),
            DeclaredMarks::Large(map) => map.get_mut(name),
        }
    }

    /// The live mark of `name` (`None` when absent or [`UNMARKED`]).
    fn live(&self, name: &str) -> Option<u8> {
        let w = match &self.marks {
            DeclaredMarks::Small(entries) => entries.iter().find(|(n, _)| &**n == name).map(|(_, w)| *w),
            DeclaredMarks::Large(map) => map.get(name).copied(),
        };
        w.filter(|w| *w != UNMARKED)
    }

    fn set_live(&mut self, name: &str, w: u8) {
        if let Some(slot) = self.slot(name) {
            *slot = w;
            return;
        }
        crate::perf_counters::bump(&crate::perf_counters::DECLARED_WIDTH_KEY_INSERTS, 1);
        match &mut self.marks {
            DeclaredMarks::Small(entries) => {
                // Grow, then move to the hash form. A dead slot is NOT
                // handed to the new name: its key would be evicted, and a
                // loop whose sibling blocks bind more than SMALL_MARKS_MAX
                // distinct names would re-allocate the evicted keys every
                // iteration (todo 926).
                if entries.len() < SMALL_MARKS_MAX {
                    entries.push((name.into(), w));
                } else {
                    let mut map: FrameMap<Box<str>, u8> = entries.drain(..).collect();
                    map.insert(name.into(), w);
                    self.marks = DeclaredMarks::Large(map);
                }
            }
            DeclaredMarks::Large(map) => {
                map.insert(name.into(), w);
            }
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct DeclaredSlotTypes {
    marks: FrameMap<Box<str>, Option<simple_parser::ast::Type>>,
    shadows: Vec<(Box<str>, Option<simple_parser::ast::Type>)>,
}

impl DeclaredSlotTypes {
    fn live(&self, name: &str) -> Option<&simple_parser::ast::Type> {
        self.marks.get(name).and_then(Option::as_ref)
    }

    fn set_live(&mut self, name: &str, ty: Option<simple_parser::ast::Type>) {
        if let Some(slot) = self.marks.get_mut(name) {
            *slot = ty;
        } else if ty.is_some() {
            self.marks.insert(name.into(), ty);
        }
    }
}

impl CowEnv {
    /// The process-wide (per thread) EMPTY captured environment.
    ///
    /// Every module env entry that names an imported function, and every
    /// exported method, carries a `captured_env` that is deliberately empty
    /// (`filter_functions_from_value`, `export_functions`). Allocating a fresh
    /// `Arc<CowEnv>` for each of them costs ~9 heap-allocated maps' worth of
    /// headers plus a second `Arc<HashMap>` for `global_bindings` -- ~600 B --
    /// per binding, per importing module. A native-build shard holds ~950k
    /// such entries (`[mem] env_entries`), so the copies alone were ~0.5 GB of
    /// retained memory that encoded no information. Nothing ever mutates an
    /// empty captured env in place (`Arc::make_mut` on a shared Arc clones
    /// first), so sharing one is semantics-preserving.
    pub fn shared_empty() -> Arc<CowEnv> {
        thread_local! {
            static EMPTY: Arc<CowEnv> = Arc::new(CowEnv::new());
        }
        EMPTY.with(Arc::clone)
    }

    /// The process-wide (per thread) EMPTY `global_bindings` map.
    ///
    /// Sibling of `shared_empty()` for the map INSIDE a `CowEnv`. Every
    /// `CowEnv::new()` / `from_map()` / `with_base()` -- i.e. every function
    /// call frame -- used to `Arc::new(HashMap::new())` here, a fresh heap
    /// allocation (Arc control block + `HashMap` header) for a map that is
    /// empty in the overwhelming majority of frames: `global_bindings` is
    /// populated only by selective lambda capture and tests, and the module
    /// scope answers the same question lazily for every other name. Every
    /// mutation already goes through `Arc::make_mut`, which clones a shared
    /// Arc before writing, so sharing one empty map is semantics-preserving:
    /// an empty map has no observable identity.
    pub fn shared_empty_global_bindings() -> Arc<HashMap<String, (Arc<str>, String)>> {
        thread_local! {
            static EMPTY_GB: Arc<HashMap<String, (Arc<str>, String)>> = Arc::new(HashMap::new());
        }
        EMPTY_GB.with(Arc::clone)
    }

    /// Create an empty environment.
    pub fn new() -> Self {
        CowEnv {
            base: None,
            scope: None,
            overlay: FrameMap::default(),
            tombstones: FrameSet::default(),
            local_bindings: FrameMap::default(),
            binding_classes: None,
            track_array_provenance: true,
            nonlocal_overlay: None,
            block_local_bindings: BlockLocalBindings::default(),
            refreshed_globals: FrameSet::default(),
            forwarded_globals: FrameMap::default(),
            global_bindings: CowEnv::shared_empty_global_bindings(),
            dirty_names: FrameSet::default(),
            uninit_names: FrameSet::default(),
            field_prebinds: FrameSet::default(),
            declared_int_widths: None,
            declared_slot_types: None,
            closure_in_test: false,
            closure_caller: None,
            block_enum_defs: None,
            local_use_imports: None,
            block_enum_cell: None,
        }
    }

    pub fn record_local_use_explicit(&mut self, local_name: String, source: (Arc<str>, String)) {
        let imports = self.local_use_imports.get_or_insert_with(Default::default);
        imports.explicit.insert(local_name, source);
    }

    pub fn local_use_explicit(&self, local_name: &str) -> Option<&(Arc<str>, String)> {
        self.local_use_imports.as_ref()?.explicit.get(local_name)
    }

    pub fn record_local_use_glob(&mut self, owner: Arc<str>) {
        let imports = self.local_use_imports.get_or_insert_with(Default::default);
        if !imports.globs.contains(&owner) {
            imports.globs.push(owner);
        }
    }

    pub fn local_use_globs(&self) -> &[Arc<str>] {
        self.local_use_imports
            .as_ref()
            .map(|i| i.globs.as_slice())
            .unwrap_or(&[])
    }

    pub fn local_use_imports_is_none(&self) -> bool {
        self.local_use_imports.is_none()
    }

    pub(crate) fn local_use_imports_snapshot(&self) -> Option<Box<LocalUseImports>> {
        self.local_use_imports.clone()
    }

    pub(crate) fn set_local_use_imports(&mut self, imports: Option<Box<LocalUseImports>>) {
        self.local_use_imports = imports;
    }

    pub fn bind_local_use_value(&mut self, name: String, value: Value) {
        let prev_overlay = self.overlay.get(&name).cloned();
        let was_tombstoned = self.tombstones.contains(&name);
        let was_refreshed = self.refreshed_globals.contains(&name);
        let was_dirty = self.dirty_names.contains(&name);
        let prev_was_local_use_value = self.is_local_use_value(&name);
        let imports = self.local_use_imports.get_or_insert_with(Default::default);
        imports.bound_values.push(LocalUseValueShadow {
            name: name.clone(),
            prev_overlay,
            was_tombstoned,
            was_refreshed,
            was_dirty,
            prev_was_local_use_value,
        });
        imports.value_names.insert(name.clone());
        self.enter_block_local(name.clone());
        self.insert(name, value);
    }

    pub fn is_local_use_value(&self, name: &str) -> bool {
        self.local_use_imports
            .as_ref()
            .is_some_and(|i| i.value_names.contains(name))
    }

    /// True when `local_name` may resolve or sync as a global binding: either
    /// it is not a local binding, or it carries an explicit local-`use` global
    /// alias (for example during the pre-`let` window before a hoisted
    /// block-local `val`/`var` executes).
    pub fn allows_global_binding(&self, local_name: &str) -> bool {
        !self.is_local(local_name) || self.global_bindings.contains_key(local_name)
    }

    /// True when `name` is an initialized user-declared local binding
    /// (parameter, executed `val`/`var`, or pattern binding) rather than a
    /// hoisted-but-unexecuted declaration, a refreshed global, a local-`use`
    /// global alias, or a local-`use` callable/type binding.
    pub fn is_active_user_local(&self, name: &str) -> bool {
        self.is_local(name)
            && self.has_overlay_entry(name)
            && !self.is_refreshed_global(name)
            && !self.global_bindings.contains_key(name)
            && !self.is_local_use_value(name)
    }

    /// Transition `name` from any local-`use` binding (global alias or
    /// imported callable/type) to a real user local declaration. Publishes and
    /// forwards any unpublished write made through the explicit global alias
    /// before dropping `global_bindings`.
    pub fn clear_local_use_override(&mut self, name: &str) {
        if let Some((owner, source_name)) = self.global_bindings.get(name).cloned() {
            if self.has_overlay_entry(name) && !self.is_refreshed_global(name) {
                if let Some(val) = self.overlay.get(name).cloned() {
                    crate::interpreter::set_owned_global(&owner, &source_name, val.clone(), false);
                    self.forward_globals(Arc::clone(&owner), [(source_name, val)]);
                }
            }
            Arc::make_mut(&mut self.global_bindings).remove(name);
        }
        if let Some(imports) = self.local_use_imports.as_mut() {
            imports.value_names.remove(name);
        }
    }

    /// Drop any local-`use` binding metadata for `name` on a cloned child env
    /// (e.g. match guard/arm clone or comprehension env) without publishing
    /// overlay entries back to the outer module store.
    pub(crate) fn discard_local_use_override(&mut self, name: &str) {
        if self.global_bindings.contains_key(name) {
            Arc::make_mut(&mut self.global_bindings).remove(name);
        }
        if let Some(imports) = self.local_use_imports.as_mut() {
            imports.value_names.remove(name);
        }
    }

    /// Snapshot and clear any outer local-`use` binding for `name` when a
    /// scoped user binding (`if val`, `for`, `match`, `while val`, `with`,
    /// dict `for_each`) temporarily shadows it.
    pub(crate) fn save_and_clear_local_use_override(&mut self, name: &str) -> SavedLocalUseShadow {
        let saved = SavedLocalUseShadow {
            prev_explicit_global: self.global_bindings.get(name).cloned(),
            prev_was_local_use_value: self.is_local_use_value(name),
        };
        self.clear_local_use_override(name);
        saved
    }

    /// Restore an outer local-`use` binding saved by
    /// `save_and_clear_local_use_override`.
    pub(crate) fn restore_local_use_override(&mut self, name: &str, saved: SavedLocalUseShadow) {
        if let Some((owner, source_name)) = saved.prev_explicit_global {
            Arc::make_mut(&mut self.global_bindings).insert(name.to_owned(), (owner, source_name));
        }
        if saved.prev_was_local_use_value {
            let imports = self.local_use_imports.get_or_insert_with(Default::default);
            imports.value_names.insert(name.to_owned());
        }
    }

    pub fn bind_global_for_local_use(&mut self, local_name: String, owner: Arc<str>, source_name: String) {
        if !self.is_active_user_local(&local_name) {
            Arc::make_mut(&mut self.global_bindings).insert(local_name, (owner, source_name));
        }
    }

    pub(crate) fn local_use_bound_values_len(&self) -> usize {
        self.local_use_imports
            .as_ref()
            .map(|i| i.bound_values.len())
            .unwrap_or(0)
    }

    pub(crate) fn take_local_use_bound_values_since(&mut self, len: usize) -> Vec<LocalUseValueShadow> {
        let Some(imports) = self.local_use_imports.as_mut() else {
            return Vec::new();
        };
        if imports.bound_values.len() <= len {
            return Vec::new();
        }
        imports.bound_values.split_off(len)
    }

    pub(crate) fn is_local_use_bound_value_since(&self, name: &str, start_len: usize) -> bool {
        self.local_use_imports.as_ref().is_some_and(|i| {
            i.bound_values
                .get(start_len..)
                .is_some_and(|slice| slice.iter().any(|s| s.name == name))
        })
    }

    pub(crate) fn restore_local_use_value(&mut self, shadow: LocalUseValueShadow) {
        match shadow.prev_overlay {
            Some(v) => {
                self.overlay.insert(shadow.name.clone(), v);
            }
            None => {
                self.overlay.remove(&shadow.name);
                self.unnote_overlay_key(&shadow.name);
            }
        }
        if shadow.was_tombstoned {
            self.tombstones.insert(shadow.name.clone());
        } else if !self.tombstones.is_empty() {
            self.tombstones.remove(&shadow.name);
        }
        if shadow.was_refreshed {
            self.refreshed_globals.insert(shadow.name.clone());
        } else if !self.refreshed_globals.is_empty() {
            self.refreshed_globals.remove(&shadow.name);
        }
        if shadow.was_dirty {
            self.dirty_names.insert(shadow.name.clone());
        } else {
            self.dirty_names.remove(&shadow.name);
        }
        if shadow.prev_was_local_use_value {
            let imports = self.local_use_imports.get_or_insert_with(Default::default);
            imports.value_names.insert(shadow.name.clone());
        } else if let Some(imports) = self.local_use_imports.as_mut() {
            imports.value_names.remove(&shadow.name);
        }
        self.exit_block_local(&shadow.name);
    }

    pub fn block_enum_def(&self, name: &str) -> Option<Arc<EnumDef>> {
        self.block_enum_defs.as_ref()?.get(name).cloned()
    }

    pub fn insert_block_enum_def(&mut self, name: String, def: Arc<EnumDef>) {
        let map = self.block_enum_defs.get_or_insert_with(|| Arc::new(HashMap::new()));
        Arc::make_mut(map).insert(name, def);
    }

    pub fn block_enum_defs_snapshot(&self) -> Option<Arc<HashMap<String, Arc<EnumDef>>>> {
        self.block_enum_defs.clone()
    }

    pub fn set_block_enum_defs(&mut self, defs: Option<Arc<HashMap<String, Arc<EnumDef>>>>) {
        self.block_enum_defs = defs;
    }

    pub fn block_enum_cell(&self) -> Option<&Arc<RwLock<BlockEnumCell>>> {
        self.block_enum_cell.as_ref()
    }

    pub fn set_block_enum_cell(&mut self, cell: Option<Arc<RwLock<BlockEnumCell>>>) {
        self.block_enum_cell = cell;
    }

    /// Look up a key: overlay, then (skipping tombstones) the live module
    /// scope, the base, and finally the static module env.
    pub fn get(&self, key: &str) -> Option<&Value> {
        if let Some(v) = self.overlay.get(key) {
            return Some(v);
        }
        if self.tombstones.contains(key) {
            return None;
        }
        if let Some(scope) = &self.scope {
            if let Some(v) = scope.get_live(key) {
                return Some(v);
            }
        }
        if let Some(ref base) = self.base {
            if let Some(v) = base.get(key) {
                return Some(v);
            }
        }
        self.scope.as_ref().and_then(|scope| scope.get_static(key))
    }

    /// Insert a key-value pair. Returns the previous value if any.
    pub fn insert(&mut self, key: String, value: Value) -> Option<Value> {
        // Both sets are empty in the common frame; a `remove` on an empty
        // set still hashes the key (SipHash over the name) for nothing.
        if !self.tombstones.is_empty() {
            self.tombstones.remove(&key);
        }
        if !self.refreshed_globals.is_empty() {
            self.refreshed_globals.remove(&key);
        }
        self.dirty_names.insert(key.clone());
        // First assignment to a strict-mode uninit name clears its trap
        // (same removal point `tombstones` uses above).
        if !self.uninit_names.is_empty() {
            self.uninit_names.remove(&key);
        }
        self.note_overlay_key(&key);
        self.overlay.insert(key, value)
    }

    /// `insert(key.to_string(), value)` for a borrowed name, without the two
    /// `String` allocations `insert` costs when `key` is ALREADY in the
    /// overlay (a re-assignment of a frame variable: every `x = x + 1` of a
    /// loop). `insert` takes an owned key, the caller clones one per call, and
    /// `insert` clones it again for `dirty_names`; for a present key the first
    /// is dropped by the map and the second by the set, so both were pure
    /// allocator traffic. Same side effects, same returned old value; an absent
    /// key takes the unchanged `insert` path. The side effects read no overlay
    /// state, so running them after the value swap is unobservable.
    pub fn insert_str(&mut self, key: &str, value: Value) -> Option<Value> {
        let Some(slot) = self.overlay.get_mut(key) else {
            return self.insert(key.to_string(), value);
        };
        let old = std::mem::replace(slot, value);
        if !self.tombstones.is_empty() {
            self.tombstones.remove(key);
        }
        if !self.refreshed_globals.is_empty() {
            self.refreshed_globals.remove(key);
        }
        if !self.dirty_names.contains(key) {
            self.dirty_names.insert(key.to_string());
        }
        if !self.uninit_names.is_empty() {
            self.uninit_names.remove(key);
        }
        self.note_overlay_key(key);
        Some(old)
    }

    /// Record `key` as a publishable overlay name unless this frame already
    /// declares it local. The ONE place the `nonlocal_overlay` superset grows;
    /// every overlay key insertion must pass through here or through a
    /// constructor that seeds the set (see the field's doc comment).
    #[inline]
    fn note_overlay_key(&mut self, key: &str) {
        if self.is_local(key) {
            return;
        }
        // Lazily allocated: an ordinary frame declares every name it binds, so
        // the set is never created and the field costs 0 to construct, clone
        // and drop. Constructing one `ahash::RandomState` per frame for a set
        // that stays empty was measurable at ~2,000,000 calls/run.
        match &mut self.nonlocal_overlay {
            Some(set) => {
                if !set.contains(key) {
                    set.insert(key.to_string());
                }
            }
            None => {
                let mut set = FrameSet::default();
                set.insert(key.to_string());
                self.nonlocal_overlay = Some(set);
            }
        }
    }

    #[inline]
    fn unnote_overlay_key(&mut self, key: &str) {
        if let Some(set) = &mut self.nonlocal_overlay {
            set.remove(key);
        }
    }

    /// Strict mode only (plan M5 §2): mark `name` as bound-but-uninitialized
    /// by an initializer-less `let`. No overlay entry is created, so a plain
    /// read still falls through today's lookup cascade unless this state is
    /// checked first (see `is_uninit`).
    pub fn mark_uninit(&mut self, name: impl Into<String>) {
        self.uninit_names.insert(name.into());
    }

    /// Strict mode only: true if `name` was `mark_uninit`-ed and has not yet
    /// received a first assignment via `insert`.
    pub fn is_uninit(&self, name: &str) -> bool {
        self.uninit_names.contains(name)
    }

    /// Sub-i64 signed width (8/16/32) of a declared integer type name, else
    /// `None`. i64 is deliberately `None`: it is the untagged default and must
    /// keep the existing `["i64", "i32", "int"]` dispatch order.
    pub fn narrow_signed_width_of(ty: Option<&simple_parser::ast::Type>) -> Option<u8> {
        match ty {
            Some(simple_parser::ast::Type::Simple(name)) => match name.as_str() {
                "i8" => Some(8),
                "i16" => Some(16),
                "i32" => Some(32),
                _ => None,
            },
            _ => None,
        }
    }

    /// True for a declared `T?` / `Option<T>` type.
    pub fn is_optional_type(ty: Option<&simple_parser::ast::Type>) -> bool {
        match ty {
            Some(simple_parser::ast::Type::Optional(_)) => true,
            Some(simple_parser::ast::Type::Generic { name, .. }) => name == "Option",
            Some(simple_parser::ast::Type::Capability { inner, .. }) => Self::is_optional_type(Some(inner)),
            _ => false,
        }
    }

    /// The `declared_int_widths` entry a binding declared with `ty` records:
    /// its narrow signed width, [`DECLARED_OPTIONAL`] for `T?` / `Option<T>`,
    /// [`DECLARED_F32`] for `f32`, else `None`.
    pub fn declared_binding_mark_of(ty: Option<&simple_parser::ast::Type>) -> Option<u8> {
        Self::declared_scalar_mark_of(ty).or_else(|| {
            crate::interpreter::numeric_array::NumericKind::from_type(ty?).map(|kind| kind.mark())
        })
    }

    pub(crate) fn declared_scalar_mark_of(ty: Option<&simple_parser::ast::Type>) -> Option<u8> {
        if Self::is_optional_type(ty) {
            return Some(DECLARED_OPTIONAL);
        }
        if matches!(ty, Some(simple_parser::ast::Type::Simple(name)) if name == "f32") {
            return Some(DECLARED_F32);
        }
        Self::narrow_signed_width_of(ty)
    }

    /// True when the frame-local `name` was declared `T?` / `Option<T>`
    /// (`val q: C? = ..`, `fn f(p: C?)`, `fn g<T>(x: T?)`): `q.is_some()` /
    /// `q.is_none()` then test presence and never dispatch to a user method
    /// of that name. Fable decision 2026-12-05 Q1.
    pub fn is_declared_optional(&self, name: &str) -> bool {
        self.declared_int_widths
            .as_ref()
            .is_some_and(|dw| dw.live(name) == Some(DECLARED_OPTIONAL))
    }

    /// Record (or, with `None`, forget) the declared narrow signed width of
    /// a frame-local binding. A re-declaration without a narrow type clears
    /// the entry so `val y: i32 = 1; val y = 2; y.m()` resolves as i64 again.
    /// Allocates the table only on the first narrow binding of the frame.
    pub fn set_declared_int_width(&mut self, name: &str, width: Option<u8>) {
        if !self.track_array_provenance {
            self.set_indirect_binding_mark(name, width);
            return;
        }
        if let Some(slot) = self.binding_slot_mut(name) {
            let direct = width.filter(|w| (63..u8::MAX).contains(w));
            *slot = u32::from(direct.unwrap_or(UNMARKED));
            self.set_indirect_binding_mark(name, width.filter(|_| direct.is_none()));
        } else {
            self.set_indirect_binding_mark(name, width);
        }
    }

    fn set_indirect_binding_mark(&mut self, name: &str, width: Option<u8>) {
        match width {
            Some(w) => {
                let dw = self.declared_int_widths.get_or_insert_with(|| {
                    crate::perf_counters::bump(&crate::perf_counters::DECLARED_WIDTH_TABLE_ALLOCS, 1);
                    Default::default()
                });
                // A loop body re-executes its `val y: i32 = ...` every
                // iteration: the cleared slot is refreshed in place.
                dw.set_live(name, w);
            }
            None => self.clear_declared_int_width(name),
        }
    }

    /// Forget `name`'s declared width: every binder that introduces `name`
    /// calls this (see the field's INVARIANT) before a narrow Let/param may
    /// record a new one. The slot stays, [`UNMARKED`].
    fn clear_declared_int_width(&mut self, name: &str) {
        if let Some(slot) = self.declared_int_widths.as_mut().and_then(|dw| dw.slot(name)) {
            *slot = UNMARKED;
        }
    }

    /// The declared narrow signed width of `name` in this frame, if any.
    pub fn declared_int_width(&self, name: &str) -> Option<u8> {
        self.declared_int_widths
            .as_ref()?
            .live(name)
            .filter(|w| matches!(w, 8 | 16 | 32))
    }

    /// True when the frame-local `name` was declared `f32`.
    pub fn is_declared_f32(&self, name: &str) -> bool {
        self.declared_int_widths
            .as_ref()
            .is_some_and(|dw| dw.live(name) == Some(DECLARED_F32))

    }

    fn binding_slot_mut(&mut self, name: &str) -> Option<&mut u32> {
        self.block_local_bindings.mark_mut(name)
            .or_else(|| self.local_bindings.get_mut(name))
    }

    fn binding_mark(&self, name: &str) -> Option<u32> {
        if let Some(mark) = self.block_local_bindings.mark(name) {
            return Some(*mark);
        }
        self.local_bindings.get(name).copied()
    }

    pub(crate) fn numeric_kind(&self, name: &str) -> Option<crate::interpreter::numeric_array::NumericKind> {
        use crate::interpreter::numeric_array::NumericKind;
        if let Some(mark) = self.binding_mark(name) {
            if mark < u32::from(UNMARKED) {
                return NumericKind::from_mark(mark as u8);
            }
        }
        NumericKind::from_mark(self.declared_int_widths.as_ref()?.live(name)?)
    }

    pub(crate) fn declared_binding_class(&self, name: &str) -> Option<&Arc<simple_parser::ast::ClassDef>> {
        let index = self.binding_mark(name)?.checked_sub(256)? as usize;
        self.binding_classes.as_ref()?.get(index)
    }

    pub(crate) fn record_binding_class(&mut self, name: &str, class: &Arc<simple_parser::ast::ClassDef>) {
        if !self.is_local(name) { return; }
        let classes = self.binding_classes.get_or_insert_with(Default::default);
        let index = match classes.iter().position(|known| Arc::ptr_eq(known, class)) {
            Some(index) => index,
            None => {
                Arc::make_mut(classes).push(Arc::clone(class));
                classes.len() - 1
            }
        };
        if let Some(slot) = self.binding_slot_mut(name) {
            *slot = 256 + index as u32;
        }
    }

    pub(crate) fn set_declared_slot_type(&mut self, name: &str, ty: Option<simple_parser::ast::Type>) {
        match ty {
            Some(t) => {
                let dst = self.declared_slot_types.get_or_insert_with(Default::default);
                dst.set_live(name, Some(t));
            }
            None => {
                if let Some(dst) = self.declared_slot_types.as_mut() {
                    dst.set_live(name, None);
                }
            }
        }
    }

    pub(crate) fn declared_slot_type(&self, name: &str) -> Option<&simple_parser::ast::Type> {
        self.declared_slot_types.as_ref()?.live(name)
    }

    fn shadow_declared_slot_type(&mut self, name: &str) {
        let Some(dst) = self.declared_slot_types.as_mut() else {
            return;
        };
        let prior = dst.marks.get_mut(name).and_then(Option::take);
        if prior.is_some() || !dst.shadows.is_empty() {
            dst.shadows.push((name.into(), prior));
        }
    }

    fn unshadow_declared_slot_type(&mut self, name: &str) {
        let Some(dst) = self.declared_slot_types.as_mut() else {
            return;
        };
        if let Some(slot) = dst.marks.get_mut(name) {
            *slot = None;
        }
        if let Some(pos) = dst.shadows.iter().rposition(|(n, _)| &**n == name) {
            let (n, prior) = dst.shadows.remove(pos);
            if let Some(ty) = prior {
                dst.set_live(&n, Some(ty));
            }
        }
    }

    /// Block entry for `name`: stash the enclosing scope's width (if any) so
    /// `exit_block_local` can put it back, and clear the live entry.
    pub(crate) fn shadow_declared_int_width(&mut self, name: &str) {
        let Some(dw) = self.declared_int_widths.as_mut() else {
            return;
        };
        let prior = dw.slot(name).map(|slot| std::mem::replace(slot, UNMARKED)).filter(|w| *w != UNMARKED);
        // One marker per enter, popped by the matching exit, so a nested
        // block never pops an OUTER block's stash (block depth for a name is
        // a single counter: the function body is depth 1, an `if` inside it
        // depth 2, and the inner exit must restore the depth-1 state, not
        // wait for depth 0). A marker is needed only while there is
        // something to protect: a live width, or any stash at all (a `None`
        // marker then keeps a deeper exit from popping a shallower entry).
        // With nothing stashed and no width, exit's unconditional clear is
        // already the right restore, so the common narrow-free block pays no
        // allocation.
        if prior.is_some() || !dw.shadows.is_empty() {
            dw.shadows.push((name.into(), prior));
        }
    }

    /// Block exit for `name`: drop the block's own entry and restore what the
    /// matching `shadow_declared_int_width` stashed (if anything).
    pub(crate) fn unshadow_declared_int_width(&mut self, name: &str) {
        let Some(dw) = self.declared_int_widths.as_mut() else {
            return;
        };
        if let Some(slot) = dw.slot(name) {
            *slot = UNMARKED;
        }
        if let Some(pos) = dw.shadows.iter().rposition(|(n, _)| &**n == name) {
            let (n, prior) = dw.shadows.remove(pos);
            if let Some(w) = prior {
                dw.set_live(&n, w);
            }
        }
    }

    /// Record `name` as a method-entry field pre-bind. Call AFTER
    /// `mark_local`/`insert`, which clear the flag.
    pub fn mark_field_prebind(&mut self, name: impl Into<String>) {
        self.field_prebinds.insert(name.into());
    }

    /// True if `name` is currently only a method-entry field pre-bind, i.e.
    /// a bare `name = ...` here would write a doomed local instead of the
    /// receiver's field.
    pub fn is_field_prebind(&self, name: &str) -> bool {
        self.field_prebinds.contains(name) && self.block_local_bindings.mark(name).is_none()
    }

    pub fn mark_local(&mut self, name: impl Into<String>) {
        let name: String = name.into();
        self.set_declared_slot_type(&name, None);
        self.mark_local_with_width(name, None);
    }

    /// Install the binding and its static mark in one operation. Most names
    /// in a loop already have a frame slot, so a borrowed key needs no clone.
    pub(crate) fn mark_local_with_width<'a>(
        &mut self,
        name: impl Into<std::borrow::Cow<'a, str>>,
        width: Option<u8>,
    ) {
        let name = name.into();
        let key = name.as_ref();
        if !self.field_prebinds.is_empty() {
            self.field_prebinds.remove(key);
        }
        self.clear_local_use_override(key);
        self.unnote_overlay_key(key);
        let direct = width.filter(|w| (63..u8::MAX).contains(w));
        self.set_indirect_binding_mark(key, width.filter(|_| direct.is_none()));
        let mark = u32::from(direct.unwrap_or(UNMARKED));
        if let Some(active) = self.block_local_bindings.mark_mut(key) {
            *active = mark;
            if !self.local_bindings.contains_key(key) {
                self.local_bindings.insert(name.into_owned(), u32::from(UNMARKED));
            }
        } else if let Some(slot) = self.local_bindings.get_mut(key) {
            *slot = mark;
        } else {
            self.local_bindings.insert(name.into_owned(), mark);
        }
    }

    pub fn enter_block_local(&mut self, name: impl Into<String>) {
        let name = name.into();
        if !self.field_prebinds.is_empty() {
            self.field_prebinds.remove(&name);
        }
        self.unnote_overlay_key(&name);
        // Block binder (`val` in a block, `for` var, `if val`, match arm):
        // stash the enclosing width and start this binding without one.
        self.shadow_declared_int_width(&name);
        self.shadow_declared_slot_type(&name);
        self.block_local_bindings.enter(name);
    }

    pub fn exit_block_local(&mut self, name: &str) {
        let Some(finished) = self.block_local_bindings.exit(name) else { return };
        // Every exit pairs with one enter: the block's own width goes with
        // it and the enclosing scope's width returns, at ANY depth.
        self.unshadow_declared_int_width(name);
        self.unshadow_declared_slot_type(name);
        if finished {
            // The name is publishable again unless the frame declares it.
            if self.overlay.contains_key(name) && !self.local_bindings.contains_key(name) {
                self.note_overlay_key(name);
            }
        }
    }

    pub fn is_local(&self, name: &str) -> bool {
        // Hashing the name twice against two empty tables is pure loss, and
        // this runs on every overlay insertion and every publish candidate.
        (!self.local_bindings.is_empty() && self.local_bindings.contains_key(name))
            || self.block_local_bindings.contains(name)
    }

    /// Attach (or replace) the module scope this frame resolves globals through.
    pub fn set_scope(&mut self, scope: GlobalScope) {
        self.scope = Some(scope);
    }

    pub fn scope(&self) -> Option<&GlobalScope> {
        self.scope.as_ref()
    }

    /// See [`CowEnv::closure_in_test`] (the field).
    pub fn closure_in_test(&self) -> bool {
        self.closure_in_test
    }

    pub fn set_closure_in_test(&mut self, in_test: bool) {
        self.closure_in_test = in_test;
    }

    /// See [`CowEnv::closure_caller`] (the field).
    pub fn closure_caller(&self) -> Option<&Arc<str>> {
        self.closure_caller.as_ref()
    }

    pub fn set_closure_caller(&mut self, caller: Option<Arc<str>>) {
        self.closure_caller = caller;
    }

    /// Re-point the scope at the current live stores. O(1): the frame keeps
    /// no copy of any global, so "refreshing" is swapping one `Arc`.
    /// After the overlay has been published to the store, drop the overlay's
    /// copies of globals the scope can resolve. Reads resume through the
    /// refreshed scope snapshot (the published value), so nothing observable
    /// changes -- but the frame no longer pins those collections while a callee
    /// runs, which is what let `steal_owned_global` hand the callee unique
    /// ownership. Locals, tombstoned names and names the scope cannot resolve
    /// are left alone.
    pub fn drop_published_globals(&mut self) {
        let Some(scope) = self.scope.as_ref() else {
            return;
        };
        // Candidate-driven (see CowEnv::publish_candidate_entries): same set
        // the superset walk produced after these filters, without scanning
        // frame-local writes or module-wide overlays.
        if self.publish_candidate_len() != 0 {
            let names: Vec<String> = self
                .publish_candidate_names()
                .filter(|name| self.overlay.contains_key(name.as_str()))
                .filter(|name| !self.is_local(name) && !self.tombstones.contains(name.as_str()))
                .filter(|name| scope.binding(name).is_some())
                .cloned()
                .collect();
            for name in names {
                self.overlay.remove(&name);
                if let Some(set) = &mut self.nonlocal_overlay {
                    set.remove(&name);
                }
                self.dirty_names.remove(&name);
                self.refreshed_globals.remove(&name);
            }
        }
        // Values a callee forwarded for OTHER owners are a fallback for sync's
        // `owned_global(..).unwrap_or(fallback)`; once the store holds the
        // global they are redundant and only pin the collection.
        if !self.forwarded_globals.is_empty() {
            self.forwarded_globals
                .retain(|(owner, name), _| !crate::interpreter::owned_global_present(owner, name));
        }
    }

    /// After a publish, a bound global still in the overlay (no scope binding to
    /// read it through, so `drop_published_globals` kept it) equals the store but
    /// is no longer this frame's own write. Mark it refreshed: reads go to the
    /// store and no later publish can replay it over a newer value.
    pub fn mark_published_globals_refreshed(&mut self) {
        if !self.has_bound_publish_candidates() {
            return;
        }
        let names: Vec<String> = self
            .bound_publish_candidate_entries()
            .filter(|(name, _)| self.global_binding(name).is_some())
            .map(|(name, _)| name.clone())
            .collect();
        self.refreshed_globals.extend(names);
    }

    pub fn refresh_scope(&mut self, globals: OwnedGlobals) {
        if let Some(scope) = &mut self.scope {
            scope.globals = globals;
        }
    }

    /// Drop this frame's store snapshot while it is not executing (its callee
    /// is). A held snapshot pins the store version at frame entry, and every
    /// pinned version forces the next COW mutation of a global container to
    /// deep-copy — O(recursion depth x container) memory under the parser.
    /// The frame re-acquires a snapshot through `refresh_scope` at sync.
    /// True while `release_scope` has dropped this frame's store snapshot.
    pub fn scope_released(&self) -> bool {
        self.scope.as_ref().is_some_and(|scope| scope.is_released())
    }

    pub fn release_scope(&mut self) {
        if let Some(scope) = &mut self.scope {
            scope.globals = EMPTY_GLOBALS.with(Arc::clone);
        }
    }

    /// Get a mutable reference to a value, promoting it from the shared
    /// base/scope into the local overlay on first mutable access (so the
    /// shared layers stay immutable). Enables in-place mutation of
    /// arrays/dicts held in a local or `self`, avoiding an O(n) copy-on-write
    /// clone per element write. Copy-on-write semantics are preserved: the
    /// promoted value Arc-clones the container handle, so a genuinely aliased
    /// container still deep-copies on the first `Arc::make_mut` and only then
    /// mutates in place.
    /// Promotion-time unique ownership for a global collection (see
    /// `interpreter_state::steal_owned_global`): drop this frame's scope
    /// snapshot so the store is uniquely owned, take the value out of the
    /// store, then re-pin a fresh snapshot. Everything is O(1); nothing is
    /// cloned. Scalars are left alone -- copying them is already O(1).
    fn steal_for_mutation(&mut self, key: &str, promoted: &Value) {
        let shared = match promoted {
            Value::Array(a) => Arc::strong_count(a) > 1,
            Value::Dict(d) => Arc::strong_count(d) > 1,
            Value::Object { fields, .. } => Arc::strong_count(fields) > 1,
            _ => false,
        };
        if !shared || self.local_bindings.contains_key(key) {
            return;
        }
        let Some((owner, source)) = self.scope.as_ref().and_then(|scope| scope.binding(key)) else {
            crate::perf_counters::bump(&crate::perf_counters::STEAL_NO_BINDING, 1);
            return;
        };
        self.release_scope();
        let _ = crate::interpreter::steal_owned_global(&owner, &source, promoted);
        self.refresh_scope(crate::interpreter::owned_globals_snapshot());
    }

    pub fn get_mut(&mut self, key: &str) -> Option<&mut Value> {
        if self.overlay.contains_key(key) {
            self.refreshed_globals.remove(key);
            self.dirty_names.insert(key.to_string());
            return self.overlay.get_mut(key);
        }
        if self.tombstones.contains(key) {
            return None;
        }
        let promoted = self.get(key).cloned();
        if let Some(v) = promoted {
            self.steal_for_mutation(key, &v);
            self.note_overlay_key(key);
            self.overlay.insert(key.to_string(), v);
            self.refreshed_globals.remove(key);
            self.dirty_names.insert(key.to_string());
            return self.overlay.get_mut(key);
        }
        None
    }

    fn shared_contains(&self, key: &str) -> bool {
        self.scope
            .as_ref()
            .is_some_and(|scope| scope.contains_live(key) || scope.contains_static(key))
            || self.base.as_ref().is_some_and(|base| base.contains_key(key))
    }

    /// Remove a key. Returns the removed value if any.
    pub fn remove(&mut self, key: &str) -> Option<Value> {
        self.refreshed_globals.remove(key);
        // A removed name has no overlay entry, so it must not stay dirty
        // (strict-mem `check_dirty_names_invariant`).
        self.dirty_names.remove(key);
        self.unnote_overlay_key(key);
        if let Some(v) = self.overlay.remove(key) {
            // If the key also exists in a shared layer, add a tombstone so we don't see it
            if self.shared_contains(key) {
                self.tombstones.insert(key.to_string());
            }
            return Some(v);
        }
        if self.tombstones.contains(key) {
            return None;
        }
        let shared = self.get(key).cloned();
        if shared.is_some() {
            self.tombstones.insert(key.to_string());
        }
        shared
    }

    /// Take `key` out of THIS frame's own overlay, but only when the frame is
    /// its sole home -- no shared base/scope layer binds it and no tombstone is
    /// pending. Returns `None`, leaving the env byte-identical, whenever the
    /// removal would be observable (`remove` would have to plant a tombstone,
    /// or would clone out of a shared layer for nothing).
    ///
    /// Purpose: a caller that is about to overwrite `key` anyway must not hold
    /// a second handle to the value while it mutates it, or `Arc::make_mut`
    /// deep-copies against an alias that is already dead. Pair with
    /// `restore_frame_owned` on the paths that decide not to write.
    pub fn take_frame_owned(&mut self, key: &str) -> Option<Value> {
        if self.tombstones.contains(key) || self.shared_contains(key) {
            return None;
        }
        self.unnote_overlay_key(key);
        self.overlay.remove(key)
    }

    /// Put back a value obtained from `take_frame_owned` without recording a
    /// frame write: the exact state that existed before the take.
    pub fn restore_frame_owned(&mut self, key: String, value: Value) {
        self.note_overlay_key(&key);
        self.overlay.insert(key, value);
    }

    /// Check if a key exists in the environment.
    pub fn contains_key(&self, key: &str) -> bool {
        if self.overlay.contains_key(key) {
            return true;
        }
        if self.tombstones.contains(key) {
            return false;
        }
        self.shared_contains(key)
    }

    /// All visible (key, value) pairs, first-wins in lookup precedence:
    /// overlay, live scope, base, static module env; tombstones hide the
    /// shared layers.
    fn visible_entries<'a>(&'a self) -> Vec<(&'a String, &'a Value)> {
        let mut out: Vec<(&'a String, &'a Value)> = Vec::with_capacity(self.overlay.len());
        let mut seen: HashSet<&'a str> = HashSet::with_capacity(self.overlay.len());
        for (k, v) in &self.overlay {
            seen.insert(k.as_str());
            out.push((k, v));
        }
        let tombstones = &self.tombstones;
        let mut push_shared = |k: &'a String, v: &'a Value| {
            if !tombstones.contains(k.as_str()) && seen.insert(k.as_str()) {
                out.push((k, v));
            }
        };
        if let Some(scope) = &self.scope {
            scope.for_each_live(&mut push_shared);
        }
        if let Some(base) = &self.base {
            base.for_each_precedence(&mut push_shared);
        }
        if let Some(env) = self.scope.as_ref().and_then(|scope| scope.module_env.as_ref()) {
            env.for_each_precedence(&mut push_shared);
        }
        out
    }

    /// Number of visible entries.
    pub fn len(&self) -> usize {
        self.visible_entries().len()
    }

    /// The `Arc` whose address `template_key` reports, when this env has one.
    /// The template cache holds a `Weak` clone of it and verifies identity on
    /// every hit: `template_key` is a raw ADDRESS, and an address is reusable
    /// once the allocation dies, so a key alone admits an ABA hit on a
    /// different env that happens to land at the same address. A `Weak` keeps
    /// the allocation (not its contents) alive, so the address cannot be
    /// recycled while the entry exists, and a dead base fails `upgrade()`.
    /// Returns `None` for both "no base" and "not a template-able env" --
    /// callers pair it with `template_key`, which distinguishes the two.
    pub fn template_base(&self) -> Option<Arc<LayeredEnv>> {
        if !self.overlay.is_empty() || !self.tombstones.is_empty() {
            return None;
        }
        self.base.clone()
    }

    /// Check if the environment is empty.
    pub fn is_empty(&self) -> bool {
        self.visible_entries().is_empty()
    }

    /// Iterate over all keys (merged, deduplicated).
    pub fn keys(&self) -> impl Iterator<Item = &String> {
        self.iter().map(|(k, _)| k)
    }

    /// Iterate over all values (merged).
    pub fn values(&self) -> impl Iterator<Item = &Value> {
        self.iter().map(|(_, v)| v)
    }

    /// Iterate over all (key, value) pairs (merged).
    pub fn iter(&self) -> std::vec::IntoIter<(&String, &Value)> {
        self.visible_entries().into_iter()
    }

    /// True when this frame holds its own copy of `name` (written, bound, or
    /// refreshed here), as opposed to reading it through a shared layer.
    pub fn has_overlay_entry(&self, name: &str) -> bool {
        self.overlay.contains_key(name)
    }

    /// Iterate over values written in this environment frame.
    pub fn overlay_entries(&self) -> impl Iterator<Item = (&String, &Value)> {
        self.overlay.iter()
    }

    /// The overlay entries a call-entry global publish or refresh can act on:
    /// the `nonlocal_overlay` superset filtered back through `overlay` and
    /// `is_local`. Callers that also exclude refreshed globals apply
    /// `is_refreshed_global` themselves, exactly as the overlay walk did.
    ///
    /// Same set as walking the whole overlay with those three predicates —
    /// that is what the superset invariant buys — but O(superset), which is
    /// empty for an ordinary frame, instead of O(caller frame width). Only
    /// the ITERATION ORDER differs, and both are `ahash` HashMap orders
    /// already, so nothing observable depended on it.
    pub fn nonlocal_overlay_entries(&self) -> impl Iterator<Item = (&String, &Value)> + '_ {
        self.nonlocal_overlay
            .iter()
            .flatten()
            .filter(move |name| !self.is_local(name))
            .filter_map(move |name| self.overlay.get_key_value(name.as_str()))
    }

    /// True when [`CowEnv::bound_publish_candidate_entries`] can yield any
    /// entry. O(1) with zero hash probes.
    #[inline]
    pub fn has_bound_publish_candidates(&self) -> bool {
        self.bound_publish_candidate_len() != 0
    }

    /// Upper bound (and exact iteration width of the driver set) for
    /// [`CowEnv::bound_publish_candidate_entries`], used by
    /// `PUBLISH_GLOBALS_SCANNED`.
    ///
    /// When `self.scope` is `None` (module top-level frames, ownerless frames,
    /// spec `it` bodies), [`CowEnv::global_binding`] can only match keys in
    /// `self.global_bindings`. Initialized top-level `var`/`val` declarations
    /// already sync into `MODULE_GLOBALS` / `MODULE_GLOBALS_BY_OWNER` directly
    /// and carry no `global_bindings` entry, so they contribute 0 candidates
    /// here instead of being rescanned O(module globals) on every call.
    ///
    /// When `self.scope` is `Some` (function frames), intersecting with
    /// `nonlocal_overlay` ensures local writes in `dirty_names` contribute 0
    /// candidates when no non-local global is in the overlay.
    #[inline]
    pub fn bound_publish_candidate_len(&self) -> usize {
        let nonlocal_len = self.nonlocal_overlay_len();
        if nonlocal_len == 0 {
            return 0;
        }
        let dr_len = self.dirty_names.len() + self.refreshed_globals.len();
        if dr_len == 0 {
            return 0;
        }
        if self.scope.is_none() {
            let gb_len = self.global_bindings.len();
            if gb_len == 0 {
                return 0;
            }
            gb_len.min(nonlocal_len).min(dr_len)
        } else {
            nonlocal_len.min(dr_len)
        }
    }

    /// Overlay entries a call-entry publish/refresh/sync that requires
    /// [`CowEnv::global_binding`] can act on: the intersection of
    /// `nonlocal_overlay`, (`dirty_names` ∪ `refreshed_globals`), and (when
    /// `self.scope` is `None`) `global_bindings`, driven from the smallest set
    /// and filtered through `is_local` and `overlay`.
    ///
    /// Provably identical to walking `dirty_names ∪ refreshed_globals` and
    /// filtering by `global_binding(name).is_some()`:
    /// - every overlay entry with `!is_local(name)` is covered by
    ///   `nonlocal_overlay` (enforced by `SIMPLE_ENV_AUDIT=1`);
    /// - when `self.scope` is `None`, `global_binding(name)` only consults
    ///   `self.global_bindings`.
    pub fn bound_publish_candidate_entries(&self) -> impl Iterator<Item = (&String, &Value)> + '_ {
        self.candidate_name_iter(true)
            .filter(move |name| !self.is_local(name))
            .filter_map(move |name| self.overlay.get_key_value(name.as_str()))
    }

    /// Overlay entries a frame publish/drop/sync can act on: the intersection
    /// of `nonlocal_overlay` and (`dirty_names` ∪ `refreshed_globals`),
    /// driven from the smaller set and filtered through `is_local` and
    /// `overlay`.
    ///
    /// Used by `drop_published_globals` (which already requires
    /// `self.scope.is_some()`) and `sync_globals_of_module` (which falls back
    /// to `(owner, local_name)` for callee frames without explicit bindings).
    pub fn publish_candidate_entries(&self) -> impl Iterator<Item = (&String, &Value)> + '_ {
        self.candidate_name_iter(false)
            .filter(move |name| !self.is_local(name))
            .filter_map(move |name| self.overlay.get_key_value(name.as_str()))
    }

    /// Entry count of [`CowEnv::publish_candidate_entries`].
    #[inline]
    pub fn publish_candidate_len(&self) -> usize {
        let nonlocal_len = self.nonlocal_overlay_len();
        if nonlocal_len == 0 {
            return 0;
        }
        let dr_len = self.dirty_names.len() + self.refreshed_globals.len();
        nonlocal_len.min(dr_len)
    }

    /// Name-level source of [`CowEnv::publish_candidate_entries`] — see there.
    fn publish_candidate_names(&self) -> PublishCandidateIter<'_> {
        self.candidate_name_iter(false)
    }

    fn candidate_name_iter(&self, require_global_binding: bool) -> PublishCandidateIter<'_> {
        let Some(nonlocal) = self.nonlocal_overlay.as_ref().filter(|s| !s.is_empty()) else {
            return PublishCandidateIter::Empty;
        };
        let dr_len = self.dirty_names.len() + self.refreshed_globals.len();
        if dr_len == 0 {
            return PublishCandidateIter::Empty;
        }
        let nonlocal_len = nonlocal.len();
        if require_global_binding && self.scope.is_none() {
            let gb_len = self.global_bindings.len();
            if gb_len == 0 {
                return PublishCandidateIter::Empty;
            }
            if gb_len <= nonlocal_len && gb_len <= dr_len {
                return PublishCandidateIter::GlobalBindings {
                    iter: self.global_bindings.keys(),
                    nonlocal,
                    dirty: &self.dirty_names,
                    refreshed: &self.refreshed_globals,
                };
            }
            let gb = Some(self.global_bindings.as_ref());
            if nonlocal_len <= dr_len {
                return PublishCandidateIter::Nonlocal {
                    iter: nonlocal.iter(),
                    dirty: &self.dirty_names,
                    refreshed: &self.refreshed_globals,
                    global_bindings: gb,
                };
            }
            return PublishCandidateIter::DirtyAndRefreshed {
                iter: self.dirty_names.iter().chain(self.refreshed_globals.iter()),
                nonlocal,
                global_bindings: gb,
            };
        }
        if nonlocal_len <= dr_len {
            PublishCandidateIter::Nonlocal {
                iter: nonlocal.iter(),
                dirty: &self.dirty_names,
                refreshed: &self.refreshed_globals,
                global_bindings: None,
            }
        } else {
            PublishCandidateIter::DirtyAndRefreshed {
                iter: self.dirty_names.iter().chain(self.refreshed_globals.iter()),
                nonlocal,
                global_bindings: None,
            }
        }
    }

    /// Entries in the superset, for counters. Not the publishable count.
    pub fn nonlocal_overlay_len(&self) -> usize {
        self.nonlocal_overlay.as_ref().map_or(0, |set| set.len())
    }

    /// Overlay keys the superset FAILS to cover. Always empty by construction;
    /// a non-empty result means a global write would be silently dropped by
    /// `publishable_overlay_entries`. Used by the `SIMPLE_ENV_AUDIT=1` gate in
    /// `publish_live_bound_globals` and by this module's own unit tests, so the
    /// invariant is checked against real workloads rather than argued.
    pub fn nonlocal_overlay_audit_misses(&self) -> Vec<String> {
        self.overlay
            .keys()
            .filter(|k| {
                !self.is_local(k)
                    && !self
                        .nonlocal_overlay
                        .as_ref()
                        .is_some_and(|set| set.contains(k.as_str()))
            })
            .cloned()
            .collect()
    }

    /// Extend the overlay with entries from an iterator.
    pub fn extend<I: IntoIterator<Item = (String, Value)>>(&mut self, iter: I) {
        for (k, v) in iter {
            self.insert(k, v);
        }
    }

    /// Refresh globals after a callee without marking them as caller writes.
    pub fn refresh_globals<I: IntoIterator<Item = (String, Value)>>(&mut self, iter: I) {
        for (key, value) in iter {
            self.tombstones.remove(&key);
            self.note_overlay_key(&key);
            self.overlay.insert(key.clone(), value);
            self.refreshed_globals.insert(key);
        }
    }

    pub fn is_refreshed_global(&self, name: &str) -> bool {
        self.refreshed_globals.contains(name)
    }

    /// Overlay entries that were refreshed from the global store (callee
    /// sync), as opposed to written by this frame.
    pub fn refreshed_global_entries(&self) -> impl Iterator<Item = (&String, &Value)> {
        self.refreshed_globals
            .iter()
            .filter_map(move |name| self.overlay.get_key_value(name.as_str()))
    }

    pub fn forward_globals<I: IntoIterator<Item = (String, Value)>>(&mut self, owner: Arc<str>, iter: I) {
        for (name, value) in iter {
            self.forwarded_globals.insert((Arc::clone(&owner), name), value);
        }
    }

    pub fn forwarded_globals(&self) -> impl Iterator<Item = (&(Arc<str>, String), &Value)> {
        self.forwarded_globals.iter()
    }

    pub fn bind_global(&mut self, local_name: String, owner: Arc<str>, source_name: String) {
        if !self.is_local(&local_name) {
            Arc::make_mut(&mut self.global_bindings).insert(local_name, (owner, source_name));
        }
    }

    pub fn explicit_global_binding(&self, local_name: &str) -> Option<(Arc<str>, String)> {
        self.global_bindings.get(local_name).cloned()
    }

    pub fn global_bindings_arc(&self) -> Arc<HashMap<String, (Arc<str>, String)>> {
        Arc::clone(&self.global_bindings)
    }

    pub fn set_global_bindings_arc(&mut self, bindings: Arc<HashMap<String, (Arc<str>, String)>>) {
        self.global_bindings = bindings;
    }

    /// (defining owner, defining name) behind `local_name`: an explicit
    /// binding first, otherwise the module scope — unless the name is a local
    /// of this frame, which shadows any global.
    pub fn global_binding(&self, local_name: &str) -> Option<(Arc<str>, String)> {
        if let Some(binding) = self.global_bindings.get(local_name) {
            return Some(binding.clone());
        }
        if self.is_local(local_name) {
            return None;
        }
        self.scope.as_ref()?.binding(local_name)
    }

    /// (defining owner, defining name) behind `local_name` when it is imported
    /// from a module OTHER than this frame's own. Such a name must resolve
    /// through that owner's store: the flat `MODULE_GLOBALS` map is keyed by
    /// bare name, so a same-named global of any other loaded module shadows it
    /// there (PR #1905: x86_32 `g_vmm` read in place of `memory.vmm.g_vmm`).
    pub fn foreign_global_binding(&self, local_name: &str) -> Option<(Arc<str>, String)> {
        let (owner, source) = self.global_binding(local_name)?;
        if self.scope.as_ref().is_some_and(|scope| *scope.owner() == owner) {
            return None;
        }
        Some((owner, source))
    }

    /// Live value of a non-local global that has owner provenance (defined by
    /// this module or imported), read from its defining owner's store rather
    /// than the bare-name flat map. Outer `None`: no provenance.
    pub fn live_owned_global(&self, local_name: &str) -> Option<Option<Value>> {
        if let Some((owner, source)) = self.global_bindings.get(local_name) {
            return Some(crate::interpreter::owned_global(owner, source));
        }
        if self.is_local(local_name) {
            return None;
        }
        self.scope.as_ref()?.live_owned(local_name)
    }

    /// True when this frame wrote the global `local_name` and has not published
    /// the value yet: a plain `name = value` reaches the owner's store only when
    /// the frame calls out or returns, so until then the frame's copy is the
    /// newest one and must not be replaced from the store. Same rule as the
    /// identifier read (interpreter/expr/literals.rs).
    pub fn holds_unpublished_global(&self, local_name: &str) -> bool {
        self.has_overlay_entry(local_name)
            && self.allows_global_binding(local_name)
            && !self.is_refreshed_global(local_name)
            && self.global_binding(local_name).is_some()
    }

    /// Every (local name, (owner, source)) pair this frame treats as a global
    /// alias. Materialized — O(globals) — so only for diagnostics.
    pub fn global_bindings(&self) -> Vec<(String, (Arc<str>, String))> {
        let mut out: Vec<(String, (Arc<str>, String))> = self
            .global_bindings
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        if let Some(scope) = &self.scope {
            scope.for_each_binding(|name, binding| {
                if !self.is_local(name) && !self.global_bindings.contains_key(name) {
                    out.push((name.clone(), binding));
                }
            });
        }
        out
    }

    /// Names written through this frame since the last `clear_dirty()`.
    pub fn dirty_names(&self) -> impl Iterator<Item = &String> {
        self.dirty_names.iter()
    }

    /// Reset dirty tracking; call right after cloning an env into a frame so
    /// only writes made by that frame count as dirty.
    pub fn clear_dirty(&mut self) {
        self.dirty_names.clear();
    }

    /// Remove a single name from dirty tracking without altering its overlay entry.
    pub fn clear_dirty_name(&mut self, name: &str) {
        self.dirty_names.remove(name);
    }

    /// Strict-mode only (plan M5 §3.2, "poison-on-free"/stale-state class):
    /// regression lock on the `copy_back_block_writes` invariant that broke
    /// once already (`block_exec.rs`, historical bug: copying every shared
    /// key instead of only `dirty_names` replayed a cloned block env's stale
    /// snapshot over values a deeper call had since written). The invariant
    /// is: every name recorded dirty must still be present in THIS env's own
    /// overlay (i.e. actually written by this frame, not merely inherited
    /// from a clone). Returns the first offending name, or `None` when the
    /// invariant holds. Callers gate the call itself on `strict_mem_enabled()`
    /// so the off-path never iterates `dirty_names`.
    pub fn check_dirty_names_invariant(&self) -> Option<&str> {
        for name in &self.dirty_names {
            if !self.overlay.contains_key(name) {
                return Some(name.as_str());
            }
        }
        None
    }

    /// Test-only escape hatch (see `value_tests_strict_mem.rs`) to construct
    /// exactly the violation shape `check_dirty_names_invariant` guards
    /// against, without needing to actually reintroduce the historical
    /// `copy_back_block_writes` bug in production code: mark a name dirty
    /// with no corresponding overlay entry.
    #[cfg(test)]
    pub(crate) fn test_mark_dirty_without_overlay(&mut self, name: &str) {
        self.dirty_names.insert(name.to_string());
    }

    /// Project a subset of names into a fresh env, preserving global-binding,
    /// local-binding and refreshed-global metadata, and the module scope.
    /// Selective lambda capture MUST use this instead of a plain name->value
    /// map: `from_map` demotes an imported global alias to a local-looking
    /// value, losing its defining owner — the exact metadata-loss path behind
    /// the stage-4 stale-arena reads.
    pub fn project_preserving_bindings(&self, names: &HashSet<String>) -> CowEnv {
        let mut env = CowEnv::new();
        env.scope = self.scope.clone();
        env.binding_classes = self.binding_classes.clone();
        env.track_array_provenance = self.track_array_provenance;
        env.release_scope();
        for (k, v) in self.iter() {
            if names.contains(k.as_str()) {
                env.overlay.insert(k.clone(), v.clone());
            }
        }
        for (local_name, (owner, source_name)) in self.global_bindings.iter() {
            if names.contains(local_name.as_str()) {
                Arc::make_mut(&mut env.global_bindings)
                    .insert(local_name.clone(), (Arc::clone(owner), source_name.clone()));
            }
        }
        for name in names {
            if self.is_local(name) {
                // Capturing an array across a closure boundary also captures
                // its visible binding type, including a block shadow.
                let mark = self.binding_mark(name).filter(|mark| *mark != u32::from(UNMARKED))
                    .unwrap_or_else(|| u32::from(self.numeric_kind(name).map_or(UNMARKED, |kind| kind.mark())));
                env.local_bindings.insert(name.clone(), mark);
            }
            if let Some(w) = self.declared_int_widths.as_ref().and_then(|dw| dw.live(name)) {
                env.set_indirect_binding_mark(name, Some(w));
            }
            if let Some(ty) = self.declared_slot_type(name) {
                env.set_declared_slot_type(name, Some(ty.clone()));
            }
        }
        // Built field-by-field above, so seed the superset from the finished
        // overlay/local sets rather than from any single insertion point.
        let projected: FrameSet<String> = env
            .overlay
            .keys()
            .filter(|k| !env.local_bindings.contains_key(k.as_str()))
            .cloned()
            .collect();
        for name in &projected {
            if self.refreshed_globals.contains(name.as_str()) || self.global_binding(name).is_some() {
                env.refreshed_globals.insert(name.clone());
            }
        }
        env.nonlocal_overlay = if projected.is_empty() { None } else { Some(projected) };
        if names.contains("\u{1}block_enums") {
            env.block_enum_defs = self.block_enum_defs.clone();
        }
        env.local_use_imports = self.local_use_imports.clone();
        env.block_enum_cell = self.block_enum_cell.clone();
        env
    }

    /// Make the live value of (`owner`, `source_name`) visible through every
    /// local alias of it. A stale copy sitting in this frame's overlay is
    /// overwritten (marked refreshed, not dirty); an alias not in the overlay
    /// already reads the value through the scope and needs nothing. Returns
    /// true when the global is visible in this frame at all.
    pub fn refresh_bound_global(&mut self, owner: &Arc<str>, source_name: &str, value: Value) -> bool {
        let mut local_names = self
            .global_bindings
            .iter()
            .filter(|(_, (bound_owner, bound_name))| bound_owner == owner && bound_name == source_name)
            .map(|(local_name, _)| local_name.clone())
            .collect::<Vec<_>>();
        if let Some(scope) = &self.scope {
            scope.aliases_of(owner, source_name, &mut local_names);
        }
        local_names.retain(|local_name| self.allows_global_binding(local_name));
        let refreshed = !local_names.is_empty();
        if self.scope.is_some() {
            local_names.retain(|local_name| self.overlay.contains_key(local_name.as_str()));
        }
        self.refresh_globals(local_names.into_iter().map(|local_name| (local_name, value.clone())));
        refreshed
    }

    /// Create a CowEnv from an existing HashMap (map becomes the overlay).
    pub fn from_map(map: HashMap<String, Value>) -> Self {
        // Nothing here is marked local, so every key is publishable and the
        // superset must name all of them (see `nonlocal_overlay`).
        let nonlocal_overlay: Option<FrameSet<String>> = if map.is_empty() {
            None
        } else {
            Some(map.keys().cloned().collect())
        };
        CowEnv {
            base: None,
            scope: None,
            overlay: map.into_iter().collect(),
            tombstones: FrameSet::default(),
            local_bindings: FrameMap::default(),
            binding_classes: None,
            track_array_provenance: true,
            nonlocal_overlay,
            block_local_bindings: BlockLocalBindings::default(),
            refreshed_globals: FrameSet::default(),
            forwarded_globals: FrameMap::default(),
            global_bindings: CowEnv::shared_empty_global_bindings(),
            dirty_names: FrameSet::default(),
            uninit_names: FrameSet::default(),
            field_prebinds: FrameSet::default(),
            declared_int_widths: None,
            declared_slot_types: None,
            closure_in_test: false,
            closure_caller: None,
            block_enum_defs: None,
            local_use_imports: None,
            block_enum_cell: None,
        }
    }

    /// Create a CowEnv with a shared base (for function calls).
    pub fn with_base(base: Arc<LayeredEnv>) -> Self {
        CowEnv {
            base: Some(base),
            scope: None,
            overlay: FrameMap::default(),
            tombstones: FrameSet::default(),
            local_bindings: FrameMap::default(),
            binding_classes: None,
            track_array_provenance: true,
            nonlocal_overlay: None,
            block_local_bindings: BlockLocalBindings::default(),
            refreshed_globals: FrameSet::default(),
            forwarded_globals: FrameMap::default(),
            global_bindings: CowEnv::shared_empty_global_bindings(),
            dirty_names: FrameSet::default(),
            uninit_names: FrameSet::default(),
            field_prebinds: FrameSet::default(),
            declared_int_widths: None,
            declared_slot_types: None,
            closure_in_test: false,
            closure_caller: None,
            block_enum_defs: None,
            local_use_imports: None,
            block_enum_cell: None,
        }
    }

    /// Materialize into a flat HashMap (for cases that need it).
    pub fn to_map(&self) -> HashMap<String, Value> {
        self.visible_entries()
            .into_iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect()
    }

    /// Bind an imported module's whole export table into this env BY
    /// REFERENCE: what `insert`ing every entry of `layer` used to do, without
    /// copying it. Overlay entries the layer rebinds are evicted directly
    /// (never through `remove`, whose tombstone would hide the layer), so
    /// "later wins" holds in both directions: an overlay write after the
    /// layer shadows it, one before is replaced by it.
    pub fn push_import_layer(&mut self, layer: TableView) {
        let evicted: Vec<String> = self
            .overlay
            .keys()
            .filter(|name| layer.contains_key(name.as_str()))
            .cloned()
            .collect();
        for name in &evicted {
            self.unnote_overlay_key(name);
            self.overlay.remove(name);
            // No longer a frame write: the layer now answers the name.
            self.dirty_names.remove(name.as_str());
        }
        // `insert` also clears these per key; they are empty in a module
        // evaluation env, so only pay for the scan when they are not.
        if !self.tombstones.is_empty() {
            self.tombstones.retain(|name| !layer.contains_key(name.as_str()));
        }
        if !self.refreshed_globals.is_empty() {
            self.refreshed_globals.retain(|name| !layer.contains_key(name.as_str()));
        }
        if !self.uninit_names.is_empty() {
            self.uninit_names.retain(|name| !layer.contains_key(name.as_str()));
        }
        let base = self.base.get_or_insert_with(|| Arc::new(LayeredEnv::new()));
        Arc::make_mut(base).push_layer(layer);
    }

    /// The module-evaluation shape of this env -- overlay over an optional
    /// layered base, no live scope, no tombstones -- or `None` for any other
    /// shape (callers then materialize with `iter`).
    pub fn module_parts(&self) -> Option<(impl Iterator<Item = (&String, &Value)>, Option<&Arc<LayeredEnv>>)> {
        if self.scope.is_some() || !self.tombstones.is_empty() {
            return None;
        }
        Some((self.overlay.iter(), self.base.as_ref()))
    }

    /// Clear all entries.
    pub fn clear(&mut self) {
        self.overlay.clear();
        self.nonlocal_overlay = None;
        self.tombstones.clear();
        self.base = None;
        self.scope = None;
        self.refreshed_globals.clear();
        self.forwarded_globals.clear();
        self.local_bindings.clear();
        self.binding_classes = None;
        self.block_local_bindings = BlockLocalBindings::default();
        self.global_bindings = CowEnv::shared_empty_global_bindings();
        self.dirty_names.clear();
        self.uninit_names.clear();
        self.declared_slot_types = None;
    }

    /// Provide entry-like API by delegating to the overlay.
    /// If the key exists in a shared layer but not overlay, copy it to overlay first.
    pub fn entry(&mut self, key: String) -> std::collections::hash_map::Entry<'_, String, Value> {
        self.refreshed_globals.remove(&key);
        self.dirty_names.insert(key.clone());
        // If key is in a shared layer but not in overlay, promote it
        if !self.overlay.contains_key(&key) && !self.tombstones.contains(&key) {
            if let Some(v) = self.get(&key).cloned() {
                self.overlay.insert(key.clone(), v);
            }
        }
        self.tombstones.remove(&key);
        // The raw `Entry` may insert without coming back through `insert`, so
        // record the key unconditionally — over-approximating is safe.
        self.note_overlay_key(&key);
        self.overlay.entry(key)
    }
}

/// Zero-allocation iterator over the smallest candidate set for
/// `publish_candidate_entries` / `bound_publish_candidate_entries`.
enum PublishCandidateIter<'a> {
    Empty,
    Nonlocal {
        iter: std::collections::hash_set::Iter<'a, String>,
        dirty: &'a FrameSet<String>,
        refreshed: &'a FrameSet<String>,
        global_bindings: Option<&'a HashMap<String, (Arc<str>, String)>>,
    },
    DirtyAndRefreshed {
        iter: std::iter::Chain<
            std::collections::hash_set::Iter<'a, String>,
            std::collections::hash_set::Iter<'a, String>,
        >,
        nonlocal: &'a FrameSet<String>,
        global_bindings: Option<&'a HashMap<String, (Arc<str>, String)>>,
    },
    GlobalBindings {
        iter: std::collections::hash_map::Keys<'a, String, (Arc<str>, String)>,
        nonlocal: &'a FrameSet<String>,
        dirty: &'a FrameSet<String>,
        refreshed: &'a FrameSet<String>,
    },
}

impl<'a> Iterator for PublishCandidateIter<'a> {
    type Item = &'a String;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            PublishCandidateIter::Empty => None,
            PublishCandidateIter::Nonlocal {
                iter,
                dirty,
                refreshed,
                global_bindings,
            } => {
                for name in iter.by_ref() {
                    if (dirty.contains(name) || refreshed.contains(name))
                        && global_bindings.map_or(true, |gb| gb.contains_key(name))
                    {
                        return Some(name);
                    }
                }
                None
            }
            PublishCandidateIter::DirtyAndRefreshed {
                iter,
                nonlocal,
                global_bindings,
            } => {
                for name in iter.by_ref() {
                    if nonlocal.contains(name) && global_bindings.map_or(true, |gb| gb.contains_key(name)) {
                        return Some(name);
                    }
                }
                None
            }
            PublishCandidateIter::GlobalBindings {
                iter,
                nonlocal,
                dirty,
                refreshed,
            } => {
                for name in iter.by_ref() {
                    if nonlocal.contains(name) && (dirty.contains(name) || refreshed.contains(name)) {
                        return Some(name);
                    }
                }
                None
            }
        }
    }
}

impl Default for CowEnv {
    fn default() -> Self {
        Self::new()
    }
}

impl Clone for CowEnv {
    fn clone(&self) -> Self {
        CowEnv {
            base: self.base.clone(),             // Arc::clone — O(1)
            scope: self.scope.clone(),           // four Arc::clones — O(1)
            overlay: self.overlay.clone(),       // small
            tombstones: self.tombstones.clone(), // small
            local_bindings: self.local_bindings.clone(),
            binding_classes: self.binding_classes.clone(),
            track_array_provenance: self.track_array_provenance,
            nonlocal_overlay: self.nonlocal_overlay.clone(),
            block_local_bindings: self.block_local_bindings.clone(),
            refreshed_globals: self.refreshed_globals.clone(),
            forwarded_globals: self.forwarded_globals.clone(),
            global_bindings: self.global_bindings.clone(),
            dirty_names: self.dirty_names.clone(),
            uninit_names: self.uninit_names.clone(),
            field_prebinds: self.field_prebinds.clone(),
            declared_int_widths: self.declared_int_widths.clone(),
            declared_slot_types: self.declared_slot_types.clone(),
            closure_in_test: self.closure_in_test,
            closure_caller: self.closure_caller.clone(),
            block_enum_defs: self.block_enum_defs.clone(),
            local_use_imports: self.local_use_imports.clone(),
            block_enum_cell: self.block_enum_cell.clone(),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct SavedLocalUseShadow {
    pub(crate) prev_explicit_global: Option<(Arc<str>, String)>,
    pub(crate) prev_was_local_use_value: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct LocalUseValueShadow {
    pub(crate) name: String,
    pub(crate) prev_overlay: Option<Value>,
    pub(crate) was_tombstoned: bool,
    pub(crate) was_refreshed: bool,
    pub(crate) was_dirty: bool,
    pub(crate) prev_was_local_use_value: bool,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct LocalUseImports {
    explicit: HashMap<String, (Arc<str>, String)>,
    globs: Vec<Arc<str>>,
    pub(crate) bound_values: Vec<LocalUseValueShadow>,
    pub(crate) value_names: std::collections::HashSet<String>,
}

impl PartialEq for CowEnv {
    fn eq(&self, other: &Self) -> bool {
        // Materialize and compare — used rarely (e.g., in Value::PartialEq)
        self.to_map() == other.to_map()
    }
}

impl IntoIterator for CowEnv {
    type Item = (String, Value);
    type IntoIter = std::collections::hash_map::IntoIter<String, Value>;

    fn into_iter(self) -> Self::IntoIter {
        self.to_map().into_iter()
    }
}

impl<'a> IntoIterator for &'a CowEnv {
    type Item = (&'a String, &'a Value);
    type IntoIter = std::vec::IntoIter<(&'a String, &'a Value)>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl From<HashMap<String, Value>> for CowEnv {
    fn from(map: HashMap<String, Value>) -> Self {
        CowEnv::from_map(map)
    }
}

impl std::iter::FromIterator<(String, Value)> for CowEnv {
    fn from_iter<T: IntoIterator<Item = (String, Value)>>(iter: T) -> Self {
        CowEnv::from_map(iter.into_iter().collect())
    }
}

impl std::ops::Index<&str> for CowEnv {
    type Output = Value;
    fn index(&self, key: &str) -> &Value {
        self.get(key).expect("key not found in CowEnv")
    }
}

/// Variable environment for compile-time evaluation.
/// Now backed by CowEnv for O(1) clone at function call sites.
pub type Env = CowEnv;

thread_local! {
    pub(crate) static MANUAL_GC: ManualGc = ManualGc::new();
}

/// NewType for class/struct names - improves type safety for formal verification.
/// In Lean 4, this becomes: `structure ClassName where name : String`
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ClassName(pub String);

impl ClassName {
    pub fn new(name: impl Into<String>) -> Self {
        Self(name.into())
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl From<&str> for ClassName {
    fn from(s: &str) -> Self {
        Self(s.to_string())
    }
}

impl From<String> for ClassName {
    fn from(s: String) -> Self {
        Self(s)
    }
}

/// NewType for enum type names - improves type safety for formal verification.
/// In Lean 4, this becomes: `structure EnumTypeName where name : String`
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct EnumTypeName(pub String);

impl EnumTypeName {
    pub fn new(name: impl Into<String>) -> Self {
        Self(name.into())
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl From<&str> for EnumTypeName {
    fn from(s: &str) -> Self {
        Self(s.to_string())
    }
}

impl From<String> for EnumTypeName {
    fn from(s: String) -> Self {
        Self(s)
    }
}

/// NewType for enum variant names - improves type safety for formal verification.
/// In Lean 4, this becomes: `structure VariantName where name : String`
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VariantName(pub String);

impl VariantName {
    pub fn new(name: impl Into<String>) -> Self {
        Self(name.into())
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl From<&str> for VariantName {
    fn from(s: &str) -> Self {
        Self(s.to_string())
    }
}

impl From<String> for VariantName {
    fn from(s: String) -> Self {
        Self(s)
    }
}

//==============================================================================
// Special Enum Types (for formal verification)
//==============================================================================
// These enums replace magic string comparisons for built-in enum types.
// This enables more precise verification and eliminates string-based dispatch.

/// Built-in enum types with special handling.
///
/// Lean equivalent:
/// ```lean
/// inductive SpecialEnumType
///   | option  -- Option<T> (Some/None)
///   | result  -- Result<T, E> (Ok/Err)
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpecialEnumType {
    /// Option type: Some(T) | None
    Option,
    /// Result type: Ok(T) | Err(E)
    Result,
}

impl SpecialEnumType {
    /// Try to parse an enum name as a special enum type.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            enum_names::OPTION => Some(SpecialEnumType::Option),
            enum_names::RESULT => Some(SpecialEnumType::Result),
            _ => None,
        }
    }

    /// Get the string name of this special enum type.
    pub fn as_str(&self) -> &'static str {
        match self {
            SpecialEnumType::Option => enum_names::OPTION,
            SpecialEnumType::Result => enum_names::RESULT,
        }
    }
}

/// Option enum variants.
///
/// Lean equivalent:
/// ```lean
/// inductive OptionVariant
///   | some
///   | none
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptionVariant {
    Some,
    None,
}

impl OptionVariant {
    /// Try to parse a variant name as an Option variant.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            enum_names::SOME => Some(OptionVariant::Some),
            enum_names::NONE => Some(OptionVariant::None),
            _ => None,
        }
    }

    /// Get the string name of this variant.
    pub fn as_str(&self) -> &'static str {
        match self {
            OptionVariant::Some => enum_names::SOME,
            OptionVariant::None => enum_names::NONE,
        }
    }
}

/// Result enum variants.
///
/// Lean equivalent:
/// ```lean
/// inductive ResultVariant
///   | ok
///   | err
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResultVariant {
    Ok,
    Err,
}

impl ResultVariant {
    /// Try to parse a variant name as a Result variant.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            enum_names::OK => Some(ResultVariant::Ok),
            enum_names::ERR => Some(ResultVariant::Err),
            _ => None,
        }
    }

    /// Get the string name of this variant.
    pub fn as_str(&self) -> &'static str {
        match self {
            ResultVariant::Ok => enum_names::OK,
            ResultVariant::Err => enum_names::ERR,
        }
    }
}

/// Represents the kind of special enum value, combining type and variant.
///
/// Lean equivalent:
/// ```lean
/// inductive SpecialEnumValue
///   | optionSome (payload : Value)
///   | optionNone
///   | resultOk (payload : Value)
///   | resultErr (payload : Value)
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpecialEnumKind {
    /// Option::Some
    OptionSome,
    /// Option::None
    OptionNone,
    /// Result::Ok
    ResultOk,
    /// Result::Err
    ResultErr,
}

impl SpecialEnumKind {
    /// Try to parse enum_name and variant as a special enum kind.
    pub fn from_names(enum_name: &str, variant: &str) -> Option<Self> {
        match (enum_name, variant) {
            ("Option", "Some") => Some(SpecialEnumKind::OptionSome),
            ("Option", "None") => Some(SpecialEnumKind::OptionNone),
            ("Result", "Ok") => Some(SpecialEnumKind::ResultOk),
            ("Result", "Err") => Some(SpecialEnumKind::ResultErr),
            _ => None,
        }
    }

    /// Check if this is an Option variant.
    pub fn is_option(&self) -> bool {
        matches!(self, SpecialEnumKind::OptionSome | SpecialEnumKind::OptionNone)
    }

    /// Check if this is a Result variant.
    pub fn is_result(&self) -> bool {
        matches!(self, SpecialEnumKind::ResultOk | SpecialEnumKind::ResultErr)
    }
}

/// Shared-identity class instance storage (source `class` values).
#[derive(Debug)]
pub struct ClassInstance {
    class: String,
    fields: RwLock<HashMap<String, Value>>,
}

impl ClassInstance {
    pub fn new(class: String, fields: HashMap<String, Value>) -> Self {
        Self {
            class,
            fields: RwLock::new(fields),
        }
    }

    pub fn class(&self) -> &str {
        &self.class
    }

    pub fn field(&self, name: &str) -> Option<Value> {
        self.fields.read().unwrap().get(name).cloned()
    }

    pub fn set_field(&self, name: String, value: Value) {
        self.fields.write().unwrap().insert(name, value);
    }

    /// Mutate a field's value in place under the write lock. Returns None
    /// when the field does not exist. Used by indexed field assignment
    /// (`obj.field[i] = v`) so hot raster loops avoid cloning the container
    /// on every write.
    pub fn field_mut<R>(&self, name: &str, f: impl FnOnce(&mut Value) -> R) -> Option<R> {
        self.fields.write().unwrap().get_mut(name).map(f)
    }

    pub fn fields_snapshot(&self) -> HashMap<String, Value> {
        self.fields.read().unwrap().clone()
    }

    /// Read the field table under the read lock without cloning it.
    pub fn with_fields<R>(&self, f: impl FnOnce(&HashMap<String, Value>) -> R) -> R {
        f(&self.fields.read().unwrap())
    }

    /// Swap a field's value, returning the old one; `None` (nothing swapped)
    /// when the field does not exist. Lets a nested place write move the
    /// field out, mutate it with NO lock held, and put it back
    /// (`interpreter/place.rs::write_through`).
    pub fn replace_field(&self, name: &str, value: Value) -> Option<Value> {
        self.fields
            .write()
            .unwrap()
            .get_mut(name)
            .map(|slot| std::mem::replace(slot, value))
    }
}

/// Element storage of a mutable `Value::Array`.
///
/// Two representations, chosen so that every observable behaviour is that of
/// the boxed `Vec<Value>` (doc/05_design/compiler/interpreter/packed_word_array_storage_2026-10-05.md):
///
/// * `Boxed` -- one `Value` per element (64 bytes each).
/// * `Packed` -- exact compact storage for arrays whose every element is
///   `Value::Int(v)` with `0 <= v <= u32::MAX` or `Value::UInt { width: 32 }`:
///   a `u32` word plus one kind bit per element, about 4 bytes per element.
///   Reading an element rebuilds exactly the `Value` that was stored.
///
/// Invariants that make the packed form unobservable:
/// * `Deref` (`&Vec<Value>`) on a packed array materializes a boxed VIEW once
///   (`OnceLock`) and returns it. The view is derived from the words; nothing
///   can write through `&Vec<Value>`, so the view stays equal to the words.
/// * `DerefMut` (`&mut Vec<Value>`) permanently converts a packed array to
///   boxed first (reusing the view when one exists). Every mutation the
///   interpreter has not been taught about therefore runs on a boxed array --
///   correct by construction, at the old memory cost.
/// * Packed-aware mutators (`assign_index`, `write_span_from`) take `&mut
///   self`, write the words, and drop any materialized view, so the view can
///   never go stale.
/// Runtime element guard carried by a declared `[f32]` / `[f64]` array in the
/// interpreter so an unannotated parameter (`fn put(f, v): f[0] = v`) rejects
/// non-float stores identically to the JIT's packed `[f64]` runtime check
/// (bug seed_any_int_index_store_into_f64_list_converts_2026-12-25).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatArrayKind {
    F32,
    F64,
}

impl FloatArrayKind {
    /// Validate a runtime value stored into a floating array without static
    /// integer-widening permission. Only runtime floats are accepted.
    pub fn check_runtime_float_value(self, value: Value) -> Result<Value, crate::error::CompileError> {
        use crate::error::{codes, CompileError, ErrorContext};
        match (self, value) {
            (Self::F64, Value::Float(f)) => Ok(Value::Float(f)),
            (Self::F64, Value::Float32(f)) => Ok(Value::Float(f.into())),
            (Self::F32, Value::Float32(f)) => Ok(Value::Float32(f)),
            (Self::F32, Value::Float(f)) => Ok(Value::Float32(f as f32)),
            (_, other) => {
                let ty = if self == Self::F32 { "f32" } else { "f64" };
                Err(CompileError::semantic_with_context(
                    format!(
                        "f64 array store: only a float can be stored into a [{ty}] array (an integer is not converted), got {}",
                        other.type_name()
                    ),
                    ErrorContext::new().with_code(codes::TYPE_MISMATCH),
                ))
            }
        }
    }
}

/// Bitmask constants for `ArrayData::clean_mask`: each bit records that every
/// element currently stored in the array is known to need no declared-type
/// coercion for that element type (`!value_needs_declared_coercion` and, for
/// `[T?]`, bare/`Nil` normalized). Cleared on arbitrary `&mut Vec<Value>`
/// access (`DerefMut`) and updated in O(1) by mask-preserving mutation methods.
pub(crate) const ARRAY_CLEAN_BOOL: u32 = 1 << 0;
pub(crate) const ARRAY_CLEAN_I8: u32 = 1 << 1;
pub(crate) const ARRAY_CLEAN_I16: u32 = 1 << 2;
pub(crate) const ARRAY_CLEAN_I32: u32 = 1 << 3;
pub(crate) const ARRAY_CLEAN_I64: u32 = 1 << 4;
pub(crate) const ARRAY_CLEAN_U8: u32 = 1 << 5;
pub(crate) const ARRAY_CLEAN_U16: u32 = 1 << 6;
pub(crate) const ARRAY_CLEAN_U32: u32 = 1 << 7;
pub(crate) const ARRAY_CLEAN_U64: u32 = 1 << 8;
pub(crate) const ARRAY_CLEAN_F32: u32 = 1 << 9;
pub(crate) const ARRAY_CLEAN_F64: u32 = 1 << 10;
pub(crate) const ARRAY_CLEAN_TEXT: u32 = 1 << 11;
pub(crate) const ARRAY_CLEAN_OPT_NO_ENUM: u32 = 1 << 12;
pub(crate) const ARRAY_CLEAN_OPT_SHIFT: u32 = 13;
pub(crate) const ARRAY_CLEAN_SCALAR_ALL: u32 = (1 << 12) - 1;
pub(crate) const ARRAY_CLEAN_ALL: u32 = (1 << 25) - 1;

pub struct ArrayData {
    store: ArrayStore,
    float_kind: Option<FloatArrayKind>,
    clean_mask: std::sync::atomic::AtomicU32,
}

enum ArrayStore {
    Boxed(Vec<Value>),
    Packed(Box<PackedWords>),
}

/// Kind of one packed element.
#[derive(Clone, Copy, PartialEq, Eq)]
enum WordKind {
    Int,
    U32,
}

struct PackedWords {
    words: Vec<u32>,
    /// One bit per element: set = `Value::Int`, clear = `Value::UInt { width: 32 }`.
    int_bits: Vec<u64>,
    /// Boxed view, built on first `Deref`.
    view: std::sync::OnceLock<Vec<Value>>,
}

/// Process-wide count of packed arrays materialized to a boxed view or
/// converted to boxed storage (element counts). `SIMPLE_MEM_TRACE` reports
/// it; a framebuffer-sized entry means a hot path is not packed-aware.
pub static ARRAY_MATERIALIZE_ELEMS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub static ARRAY_MATERIALIZE_COUNT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Smallest array the repeat literal stores packed. Below it the boxed form is
/// cheap and the packed bookkeeping is not worth having.
pub const PACKED_WORDS_MIN_LEN: usize = 1024;

fn packed_word_of(value: &Value) -> Option<(u32, WordKind)> {
    match value {
        Value::Int(v) if (0..=i64::from(u32::MAX)).contains(v) => Some((*v as u32, WordKind::Int)),
        Value::UInt { value, width: 32 } if *value <= u64::from(u32::MAX) => Some((*value as u32, WordKind::U32)),
        _ => None,
    }
}

impl PackedWords {
    fn len(&self) -> usize {
        self.words.len()
    }

    fn kind(&self, i: usize) -> WordKind {
        if self.int_bits[i / 64] & (1u64 << (i % 64)) != 0 {
            WordKind::Int
        } else {
            WordKind::U32
        }
    }

    fn value(&self, i: usize) -> Value {
        let w = self.words[i];
        match self.kind(i) {
            WordKind::Int => Value::Int(i64::from(w)),
            WordKind::U32 => Value::UInt {
                value: u64::from(w),
                width: 32,
            },
        }
    }

    fn set(&mut self, i: usize, word: u32, kind: WordKind) {
        self.words[i] = word;
        let bit = 1u64 << (i % 64);
        match kind {
            WordKind::Int => self.int_bits[i / 64] |= bit,
            WordKind::U32 => self.int_bits[i / 64] &= !bit,
        }
        // Any materialized view is now stale; drop it (we hold `&mut`).
        self.view = std::sync::OnceLock::new();
    }

    fn to_values(&self) -> Vec<Value> {
        ARRAY_MATERIALIZE_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        ARRAY_MATERIALIZE_ELEMS.fetch_add(self.len() as u64, std::sync::atomic::Ordering::Relaxed);
        if crate::mem_trace::enabled() && self.len() >= 1 << 16 {
            eprintln!(
                "[mem][array-materialize] packed array of {} elements boxed; interp stack: {}\n{}",
                self.len(),
                crate::mem_trace::interp_stack_tail(8),
                std::backtrace::Backtrace::force_capture()
                    .to_string()
                    .lines()
                    .filter(|l| l.contains("simple_compiler::") && !l.contains("value::ArrayData") && !l.contains("PackedWords") && !l.contains("mem_trace"))
                    .take(10)
                    .collect::<Vec<_>>()
                    .join("\n")
            );
        }
        (0..self.len()).map(|i| self.value(i)).collect()
    }

    fn repeat(word: u32, kind: WordKind, n: usize) -> Self {
        let fill = if kind == WordKind::Int { u64::MAX } else { 0 };
        PackedWords {
            words: vec![word; n],
            int_bits: vec![fill; n.div_ceil(64)],
            view: std::sync::OnceLock::new(),
        }
    }
}

impl Clone for PackedWords {
    fn clone(&self) -> Self {
        // The view is a cache; a clone rebuilds it only if it is needed.
        PackedWords {
            words: self.words.clone(),
            int_bits: self.int_bits.clone(),
            view: std::sync::OnceLock::new(),
        }
    }
}

impl Clone for ArrayData {
    fn clone(&self) -> Self {
        ArrayData {
            store: match &self.store {
                ArrayStore::Boxed(values) => ArrayStore::Boxed(values.clone()),
                ArrayStore::Packed(p) => ArrayStore::Packed(p.clone()),
            },
            float_kind: self.float_kind,
            clean_mask: std::sync::atomic::AtomicU32::new(
                self.clean_mask.load(std::sync::atomic::Ordering::Relaxed),
            ),
        }
    }
}

impl Default for ArrayData {
    fn default() -> Self {
        ArrayData {
            store: ArrayStore::Boxed(Vec::new()),
            float_kind: None,
            clean_mask: std::sync::atomic::AtomicU32::new(ARRAY_CLEAN_ALL),
        }
    }
}

impl ArrayData {
    /// Compute the exact set of `ARRAY_CLEAN_*` bits satisfied by a single
    /// element `value`, matching `value_needs_declared_coercion` and
    /// `flat_optional_inner` in `interpreter::node_exec`.
    #[inline]
    pub(crate) fn elem_clean_mask(value: &Value) -> u32 {
        let scalar = match value {
            Value::Int(i) => {
                let mut m = ARRAY_CLEAN_BOOL | ARRAY_CLEAN_I64 | ARRAY_CLEAN_TEXT;
                if (*i as i8 as i64) == *i {
                    m |= ARRAY_CLEAN_I8;
                }
                if (*i as i16 as i64) == *i {
                    m |= ARRAY_CLEAN_I16;
                }
                if (*i as i32 as i64) == *i {
                    m |= ARRAY_CLEAN_I32;
                }
                m
            }
            Value::UInt { width, .. } => {
                let mut m = ARRAY_CLEAN_BOOL | ARRAY_CLEAN_TEXT;
                match width {
                    8 => m |= ARRAY_CLEAN_U8,
                    16 => m |= ARRAY_CLEAN_U16,
                    32 => m |= ARRAY_CLEAN_U32,
                    64 => m |= ARRAY_CLEAN_U64,
                    _ => {}
                }
                m
            }
            Value::Float(_) => ARRAY_CLEAN_BOOL | ARRAY_CLEAN_F64 | ARRAY_CLEAN_TEXT,
            Value::Float32(_) => ARRAY_CLEAN_BOOL | ARRAY_CLEAN_F32 | ARRAY_CLEAN_TEXT,
            Value::Nil => return ARRAY_CLEAN_ALL & !ARRAY_CLEAN_BOOL,
            Value::Symbol(_) => ARRAY_CLEAN_SCALAR_ALL & !ARRAY_CLEAN_TEXT,
            Value::Enum {
                enum_name,
                variant,
                payload,
            } if enum_name == "Option" => {
                if variant == "Some" && payload.is_some() {
                    return 0;
                }
                return ARRAY_CLEAN_SCALAR_ALL & !ARRAY_CLEAN_BOOL;
            }
            _ => return ARRAY_CLEAN_ALL,
        };
        scalar | ARRAY_CLEAN_OPT_NO_ENUM | (scalar << ARRAY_CLEAN_OPT_SHIFT)
    }

    #[inline]
    pub(crate) fn is_coercion_clean(&self, bit: u32) -> bool {
        bit != 0 && (self.clean_mask.load(std::sync::atomic::Ordering::Relaxed) & bit) == bit
    }

    #[inline]
    pub(crate) fn mark_coercion_clean(&self, bit: u32) {
        if bit != 0 {
            self.clean_mask.fetch_or(bit, std::sync::atomic::Ordering::Relaxed);
        }
    }

    #[inline]
    pub(crate) fn clean_mask_bits(&self) -> u32 {
        self.clean_mask.load(std::sync::atomic::Ordering::Relaxed)
    }

    #[inline]
    pub(crate) fn with_clean_mask(mut self, mask: u32) -> Self {
        *self.clean_mask.get_mut() = mask;
        self
    }

    /// Ensure boxed storage without clearing `clean_mask` (caller updates it).
    #[inline]
    fn boxed_mut_raw(&mut self) -> &mut Vec<Value> {
        if let ArrayStore::Packed(p) = &mut self.store {
            let values = p.view.take().unwrap_or_else(|| p.to_values());
            self.store = ArrayStore::Boxed(values);
        }
        match &mut self.store {
            ArrayStore::Boxed(values) => values,
            ArrayStore::Packed(_) => unreachable!("converted to boxed above"),
        }
    }

    /// Push `value` while incrementally preserving `clean_mask` in O(1).
    pub(crate) fn push_value(&mut self, value: Value) {
        let mask = *self.clean_mask.get_mut() & Self::elem_clean_mask(&value);
        self.boxed_mut_raw().push(value);
        *self.clean_mask.get_mut() = mask;
    }

    /// Pop the last element without invalidating `clean_mask`.
    pub(crate) fn pop_value(&mut self) -> Option<Value> {
        let popped = self.boxed_mut_raw().pop();
        if self.len() == 0 {
            *self.clean_mask.get_mut() = ARRAY_CLEAN_ALL;
        }
        popped
    }

    /// Overwrite an in-bounds element while incrementally preserving `clean_mask`.
    pub(crate) fn set_value(&mut self, idx: usize, value: Value) {
        let mask = *self.clean_mask.get_mut() & Self::elem_clean_mask(&value);
        self.boxed_mut_raw()[idx] = value;
        *self.clean_mask.get_mut() = mask;
    }

    /// Insert `value` at `idx` while incrementally preserving `clean_mask`.
    pub(crate) fn insert_value(&mut self, idx: usize, value: Value) {
        let mask = *self.clean_mask.get_mut() & Self::elem_clean_mask(&value);
        self.boxed_mut_raw().insert(idx, value);
        *self.clean_mask.get_mut() = mask;
    }

    /// Remove the element at `idx` without invalidating `clean_mask`.
    pub(crate) fn remove_value(&mut self, idx: usize) -> Value {
        let removed = self.boxed_mut_raw().remove(idx);
        if self.len() == 0 {
            *self.clean_mask.get_mut() = ARRAY_CLEAN_ALL;
        }
        removed
    }

    /// Clear all elements and reset `clean_mask` to `ARRAY_CLEAN_ALL`.
    pub(crate) fn clear_values(&mut self) {
        self.boxed_mut_raw().clear();
        *self.clean_mask.get_mut() = ARRAY_CLEAN_ALL;
    }

    /// Extend from another `ArrayData`, intersecting both `clean_mask` values.
    pub(crate) fn extend_from_array_data(&mut self, other: &ArrayData) {
        let mask = *self.clean_mask.get_mut() & other.clean_mask_bits();
        self.boxed_mut_raw().extend(other.iter().cloned());
        *self.clean_mask.get_mut() = mask;
    }

    /// Extend from an iterator of values while folding `clean_mask` per element.
    pub(crate) fn extend_from_values(&mut self, values: impl IntoIterator<Item = Value>) {
        let mut mask = *self.clean_mask.get_mut();
        let vec = self.boxed_mut_raw();
        for value in values {
            mask &= Self::elem_clean_mask(&value);
            vec.push(value);
        }
        *self.clean_mask.get_mut() = mask;
    }

    /// `[value; n]`: packed when `value` is in the packed domain and the
    /// array is large, boxed otherwise. Element-for-element equal either way.
    pub fn repeat(value: Value, n: usize) -> Self {
        let mask = if n == 0 {
            ARRAY_CLEAN_ALL
        } else {
            Self::elem_clean_mask(&value)
        };
        if n >= PACKED_WORDS_MIN_LEN {
            if let Some((word, kind)) = packed_word_of(&value) {
                return ArrayData {
                    store: ArrayStore::Packed(Box::new(PackedWords::repeat(word, kind, n))),
                    float_kind: None,
                    clean_mask: std::sync::atomic::AtomicU32::new(mask),
                };
            }
        }
        ArrayData::from(vec![value; n]).with_clean_mask(mask)
    }

    pub fn with_float_kind(mut self, kind: Option<FloatArrayKind>) -> Self {
        self.float_kind = kind;
        self
    }

    pub fn float_kind(&self) -> Option<FloatArrayKind> {
        self.float_kind
    }

    pub fn check_float_element(&self, value: Value) -> Result<Value, crate::error::CompileError> {
        match self.float_kind {
            Some(kind) => kind.check_runtime_float_value(value),
            None => Ok(value),
        }
    }

    pub fn checked_assign_index(&mut self, idx: usize, value: Value) -> Result<(), crate::error::CompileError> {
        let value = self.check_float_element(value)?;
        self.assign_index(idx, value);
        Ok(())
    }

    /// The boxed elements, by value.
    pub fn into_vec(self) -> Vec<Value> {
        match self.store {
            ArrayStore::Boxed(values) => values,
            ArrayStore::Packed(mut p) => p.view.take().unwrap_or_else(|| p.to_values()),
        }
    }

    /// Whether the elements are currently stored packed (tests, tracing).
    pub fn is_packed(&self) -> bool {
        matches!(self.store, ArrayStore::Packed(_))
    }

    /// True when stored packed with every element already matching `elem_name`
    /// (`"u32"` or `"i64"`) without materializing the boxed view.
    pub(crate) fn is_packed_all(&self, elem_name: &str) -> bool {
        let ArrayStore::Packed(p) = &self.store else {
            return false;
        };
        let len = p.words.len();
        match elem_name {
            "u32" => p.int_bits.iter().all(|w| *w == 0),
            "i64" => {
                if len == 0 {
                    return true;
                }
                let full_words = len / 64;
                let rem = len % 64;
                if !p.int_bits[..full_words].iter().all(|w| *w == u64::MAX) {
                    return false;
                }
                if rem == 0 {
                    true
                } else {
                    let mask = (1u64 << rem) - 1;
                    p.int_bits[full_words] & mask == mask
                }
            }
            _ => false,
        }
    }

    /// Element count, without materializing a packed array.
    pub fn len(&self) -> usize {
        match &self.store {
            ArrayStore::Boxed(values) => values.len(),
            ArrayStore::Packed(p) => p.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Element `i` by value, without materializing a packed array.
    pub fn get_value(&self, i: usize) -> Option<Value> {
        match &self.store {
            ArrayStore::Boxed(values) => values.get(i).cloned(),
            ArrayStore::Packed(p) => (i < p.len()).then(|| p.value(i)),
        }
    }

    /// A boxed copy of the elements. Shadows `<[Value]>::to_vec` so a packed
    /// array is copied once, without also building (and keeping) its view.
    pub fn to_vec(&self) -> Vec<Value> {
        match &self.store {
            ArrayStore::Boxed(values) => values.clone(),
            ArrayStore::Packed(p) => match p.view.get() {
                Some(view) => view.clone(),
                None => (0..p.len()).map(|i| p.value(i)).collect(),
            },
        }
    }

    /// Iterate the elements by value, without materializing a packed array.
    pub fn values_iter(&self) -> impl Iterator<Item = Value> + '_ {
        (0..self.len()).map(move |i| self.get_value(i).expect("index below len"))
    }

    /// `arr[idx] = value`, with exactly the boxed semantics the interpreter's
    /// index-assignment paths implement: overwrite when `idx < len`, otherwise
    /// pad with `nil` up to `idx` and append. A packed array stays packed when
    /// the store is an in-range overwrite with an in-domain value; any other
    /// store converts it to boxed first.
    pub fn assign_index(&mut self, idx: usize, value: Value) {
        let mut val_mask = Self::elem_clean_mask(&value);
        if idx > self.len() {
            val_mask &= Self::elem_clean_mask(&Value::Nil);
        }
        let new_mask = *self.clean_mask.get_mut() & val_mask;
        if let ArrayStore::Packed(p) = &mut self.store {
            if idx < p.len() {
                if let Some((word, kind)) = packed_word_of(&value) {
                    p.set(idx, word, kind);
                    *self.clean_mask.get_mut() = new_mask;
                    return;
                }
            }
        }
        let arr = self.boxed_mut_raw();
        if idx < arr.len() {
            arr[idx] = value;
        } else {
            while arr.len() < idx {
                arr.push(Value::Nil);
            }
            arr.push(value);
        }
        *self.clean_mask.get_mut() = new_mask;
    }

    /// `dst[dst_off..dst_off+n] = src[src_off..src_off+n]` for a range the
    /// caller has already validated, where `src` is a snapshot taken before
    /// this call (memmove semantics). Stays packed when every copied element
    /// is in the packed domain.
    pub fn write_span_from(&mut self, src: &ArrayData, dst_off: usize, src_off: usize, n: usize) {
        let new_mask = *self.clean_mask.get_mut() & src.clean_mask_bits();
        if let (ArrayStore::Packed(dst), ArrayStore::Packed(s)) = (&mut self.store, &src.store) {
            dst.words[dst_off..dst_off + n].copy_from_slice(&s.words[src_off..src_off + n]);
            for i in 0..n {
                let kind = s.kind(src_off + i);
                let bit = 1u64 << ((dst_off + i) % 64);
                match kind {
                    WordKind::Int => dst.int_bits[(dst_off + i) / 64] |= bit,
                    WordKind::U32 => dst.int_bits[(dst_off + i) / 64] &= !bit,
                }
            }
            dst.view = std::sync::OnceLock::new();
            *self.clean_mask.get_mut() = new_mask;
            return;
        }
        if let ArrayStore::Packed(dst) = &mut self.store {
            let words: Option<Vec<(u32, WordKind)>> =
                (src_off..src_off + n).map(|i| src.get_value(i).and_then(|v| packed_word_of(&v))).collect();
            if let Some(words) = words {
                for (k, (word, kind)) in words.into_iter().enumerate() {
                    dst.set(dst_off + k, word, kind);
                }
                *self.clean_mask.get_mut() = new_mask;
                return;
            }
        }
        let dst = self.boxed_mut_raw();
        for k in 0..n {
            dst[dst_off + k] = src.get_value(src_off + k).expect("validated span");
        }
        *self.clean_mask.get_mut() = new_mask;
    }
}

impl std::ops::Deref for ArrayData {
    type Target = Vec<Value>;
    fn deref(&self) -> &Vec<Value> {
        match &self.store {
            ArrayStore::Boxed(values) => values,
            ArrayStore::Packed(p) => p.view.get_or_init(|| p.to_values()),
        }
    }
}

impl std::ops::DerefMut for ArrayData {
    fn deref_mut(&mut self) -> &mut Vec<Value> {
        // Any arbitrary mutable Vec borrow can insert values of any type, so
        // invalidate the cached coercion-clean bitmask conservatively.
        *self.clean_mask.get_mut() = 0;
        self.boxed_mut_raw()
    }
}

impl From<Vec<Value>> for ArrayData {
    fn from(values: Vec<Value>) -> Self {
        let mask = if values.is_empty() { ARRAY_CLEAN_ALL } else { 0 };
        ArrayData {
            store: ArrayStore::Boxed(values),
            float_kind: None,
            clean_mask: std::sync::atomic::AtomicU32::new(mask),
        }
    }
}

impl FromIterator<Value> for ArrayData {
    fn from_iter<I: IntoIterator<Item = Value>>(iter: I) -> Self {
        ArrayData::from(iter.into_iter().collect::<Vec<Value>>())
    }
}

/// Debug renders exactly as the `Vec<Value>` it replaced, so every
/// `{:?}`-based diagnostic and probe is byte-identical.
impl std::fmt::Debug for ArrayData {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.store {
            ArrayStore::Boxed(values) => std::fmt::Debug::fmt(values, f),
            ArrayStore::Packed(_) => f.debug_list().entries(self.values_iter()).finish(),
        }
    }
}

/// Element-wise `Value` equality: the same answer the boxed `Vec<Value>`
/// comparison gave, for any mix of representations.
impl PartialEq for ArrayData {
    fn eq(&self, other: &Self) -> bool {
        match (&self.store, &other.store) {
            (ArrayStore::Boxed(a), ArrayStore::Boxed(b)) => a == b,
            _ => self.len() == other.len() && self.values_iter().zip(other.values_iter()).all(|(a, b)| a == b),
        }
    }
}

impl<'a> IntoIterator for &'a ArrayData {
    type Item = &'a Value;
    type IntoIter = std::slice::Iter<'a, Value>;
    fn into_iter(self) -> Self::IntoIter {
        let values: &'a Vec<Value> = self;
        values.iter()
    }
}

/// Parameter names of a lambda value, the default of each parameter a call
/// may leave out, and the declared return type (`fn(...) -> RetType:`), if any.
/// Derefs to the names.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct LambdaParams {
    names: Vec<String>,
    /// Empty when no parameter has a default.
    defaults: Vec<Option<Expr>>,
    /// Declared return type (`fn(...) -> RetType: ...`), when present.
    return_type: Option<simple_parser::ast::Type>,
}

impl LambdaParams {
    pub fn new(names: Vec<String>, defaults: Vec<Option<Expr>>) -> Self {
        Self {
            names,
            defaults,
            return_type: None,
        }
    }

    pub fn with_return_type(
        names: Vec<String>,
        defaults: Vec<Option<Expr>>,
        return_type: Option<simple_parser::ast::Type>,
    ) -> Self {
        Self {
            names,
            defaults,
            return_type,
        }
    }

    pub fn default_of(&self, index: usize) -> Option<&Expr> {
        self.defaults.get(index).and_then(Option::as_ref)
    }

    pub fn return_type(&self) -> Option<&simple_parser::ast::Type> {
        self.return_type.as_ref()
    }
}

impl From<Vec<String>> for LambdaParams {
    fn from(names: Vec<String>) -> Self {
        Self::new(names, Vec::new())
    }
}

impl std::ops::Deref for LambdaParams {
    type Target = Vec<String>;
    fn deref(&self) -> &Vec<String> {
        &self.names
    }
}

/// Runtime value representation.
#[derive(Debug)]
pub enum Value {
    Int(i64),
    /// Unsigned integer with explicit bit width (8/16/32/64).
    /// Carries width so arithmetic ops can apply modulo-2^width wrap.
    /// `value` stores the unsigned value zero-extended into u64.
    UInt {
        value: u64,
        width: u8, // 8, 16, 32, or 64
    },
    Float(f64),
    /// Single-precision float (`f32`).
    ///
    /// Carries native `f32` storage so arithmetic preserves IEEE 754 single-precision
    /// rounding. Without this variant, values typed `f32` were silently promoted to
    /// `f64`, producing wrong results like `0.1f32 + 0.2f32 - 0.3f32 == 5.55e-17`
    /// (the f64 error) instead of the correct `0.0f32`.
    ///
    /// Mirrors the W5-I `Value::UInt { value, width }` width-tag pattern — but uses a
    /// dedicated variant rather than a width tag because storing an `f32` value in an
    /// `f64` slot would introduce double rounding at literal parse time.
    Float32(f32),
    Bool(bool),
    Str(SharedText),
    /// Text carrying raw bytes that are not valid UTF-8 on their own.
    /// Produced ONLY by byte-indexed text slicing that splits a multi-byte
    /// codepoint (s[i:i+1] walks). The compiled lane's text is raw bytes, so
    /// a mid-codepoint fragment must survive reassembly: concatenation and
    /// join re-validate and collapse back to `Str` the moment the joined
    /// bytes form valid UTF-8. Substituting U+FFFD at slice time instead
    /// (the previous behavior) shredded every fragment-reassembly parser —
    /// see doc/09_report/seed_redeploy_readiness_2026-07-30.md (the NO-GO
    /// blocker). Display/keying boundaries may render it lossily; equality
    /// and length are byte-wise.
    StrBytes(Arc<Vec<u8>>),
    Symbol(String),
    /// Mutable array (default for array literals)
    /// Wrapped in Arc for O(1) clone (COW via Arc::make_mut for mutations).
    /// `ArrayData` derefs to `Vec<Value>`; it is the storage seam for packed
    /// word arrays (doc/05_design/compiler/interpreter/packed_word_array_storage_2026-10-05.md).
    Array(Arc<ArrayData>),
    /// Packed mutable `[u8]` storage. Mutations use `Arc::make_mut` COW.
    ByteArray(Arc<Vec<u8>>),
    /// Immutable frozen array (created via freeze(), copy-on-freeze semantics)
    FrozenArray(Arc<ArrayData>),
    /// Packed immutable `[u8]` storage.
    FrozenByteArray(Arc<Vec<u8>>),
    /// Fixed-size array with runtime size checking ([T; N] syntax)
    /// Rejects size-changing operations (push, pop, insert, remove, clear)
    FixedSizeArray {
        size: usize,
        data: Vec<Value>,
    },
    Tuple(Vec<Value>),
    /// Tuple with field labels preserved for runtime field access and display.
    ///
    /// Storage remains positional; labels are metadata paired with values.
    LabeledTuple {
        labels: Vec<String>,
        values: Vec<Value>,
    },
    /// Mutable dict (default for dict literals). Insertion-ordered.
    Dict(Arc<DictMap>),
    /// Immutable frozen dict (created via freeze(), copy-on-freeze semantics)
    FrozenDict(Arc<DictMap>),
    Lambda {
        params: Arc<LambdaParams>,
        body: Box<Expr>,
        env: Arc<Env>,
    },
    /// A block closure - used for BDD DSL colon-blocks like `describe "name": body`
    /// Contains a list of statements to execute when called
    BlockClosure {
        nodes: Vec<Node>,
        env: Arc<Env>,
    },
    /// A function reference - used for decorators and first-class functions
    /// Includes captured environment for closure semantics
    Function {
        name: String,
        def: Arc<FunctionDef>,
        captured_env: Arc<Env>,
    },
    Object {
        class: String,
        fields: Arc<HashMap<String, Value>>,
    },
    /// A source `class` value. Clones share this identity cell, unlike the
    /// copy-on-write `Object` carrier used by source `struct` values.
    ClassInstance(Arc<ClassInstance>),
    Enum {
        enum_name: String,
        variant: String,
        payload: Option<Box<Value>>,
    },
    /// Union type value - wraps a value with its type index
    /// Represents values of union types like `str | i64`
    Union {
        /// Index of the actual type in the union's variant list
        type_index: usize,
        /// The actual value
        inner: Box<Value>,
    },
    /// Constructor reference - a class that can be used to create instances
    /// Used for constructor polymorphism: Constructor[T] type
    Constructor {
        class_name: String,
    },
    /// Enum type reference - allows EnumName.VariantName syntax
    /// Used for enum variant construction: Color.Red, Option.Some(x)
    EnumType {
        enum_name: String,
    },
    /// Trait type reference - represents a trait definition
    /// Used for trait exports and "impl Trait for Type" syntax
    TraitType {
        trait_name: String,
    },
    /// Enum variant constructor - callable to create enum with payload
    /// Used for variants with data: Option.Some(x), Result.Ok(value)
    EnumVariantConstructor {
        enum_name: String,
        variant_name: String,
    },
    /// Dynamic trait object - wraps a value with its trait for dynamic dispatch
    /// Enables polymorphism via trait implementations (dyn Trait syntax)
    TraitObject {
        trait_name: String,
        inner: Box<Value>,
    },
    /// Unit value - wraps a numeric value with its unit suffix
    /// Enables type-safe unit arithmetic and conversion methods
    Unit {
        value: Box<Value>,
        suffix: String,
        family: Option<String>, // Name of unit family for conversions
    },
    Actor(ActorHandle),
    Future(FutureValue),
    Generator(GeneratorValue),
    Channel(ChannelValue),
    ThreadPool(ThreadPoolValue),
    Unique(ManualUniqueValue),
    Shared(ManualSharedValue),
    Weak(ManualWeakValue),
    Handle(ManualHandleValue),
    Borrow(BorrowValue),
    BorrowMut(BorrowMutValue),
    /// Mock object for testing - stores method configurations and call records
    Mock(MockValue),
    /// Argument matcher for mock verification
    Matcher(MatcherValue),
    /// Native callable for interpreter intrinsics (internal use only).
    NativeFunction(NativeFunction),
    /// Custom block value - result of evaluating m{}, sh{}, sql{}, re{}, etc.
    /// Stores the block kind and payload for block-specific processing.
    Block {
        kind: String,               // Block kind: "m", "sh", "sql", "re", "md", "html", "graph", "img"
        payload: String,            // Raw payload content
        result: Option<Box<Value>>, // Parsed/evaluated result (lazily computed)
    },
    Nil,
}

/// Boxed native function callable from the interpreter.
pub type NativeFnArc = Arc<dyn Fn(&[Value]) -> Result<Value, CompileError> + Send + Sync>;

pub struct NativeFunction {
    pub name: String,
    pub func: NativeFnArc,
}

impl fmt::Debug for NativeFunction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "NativeFunction({})", self.name)
    }
}

impl Clone for NativeFunction {
    fn clone(&self) -> Self {
        Self {
            name: self.name.clone(),
            func: Arc::clone(&self.func),
        }
    }
}

impl Value {
    /// Construct an aggregate (`struct` or `class`) instance value.
    ///
    /// Both value types (`struct`) and reference types (`class`) currently build
    /// `Value::Object`. `981c88435e0` routed `is_value_type == false` to
    /// `Value::ClassInstance`, but neither primary resolution path has a
    /// `ClassInstance` arm — field access (`interpreter/expr/calls.rs`) and method
    /// dispatch (`interpreter_method/mod.rs`) both only match `Value::Object` —
    /// so every interpreted `class` field read and method call failed with
    /// "not found on type `object`".
    ///
    /// TODO(class-instance): re-land reference-class identity via
    /// `Value::ClassInstance` only together with `ClassInstance` arms in BOTH
    /// primary resolution paths plus an audit of the remaining `Value::Object`
    /// pattern matches in the interpreter. See
    /// `doc/08_tracking/bug/method_field_not_found_on_object_2026-08-18.md`.
    pub fn aggregate(class: String, fields: HashMap<String, Value>, is_value_type: bool) -> Self {
        if !is_value_type && class_instance_storage_enabled() {
            return Value::ClassInstance(Arc::new(ClassInstance::new(class, fields)));
        }
        Value::Object {
            class,
            fields: Arc::new(fields),
        }
    }

    pub fn aggregate_class(&self) -> Option<&str> {
        match self {
            Value::Object { class, .. } => Some(class),
            Value::ClassInstance(instance) => Some(instance.class()),
            _ => None,
        }
    }

    pub fn aggregate_field(&self, name: &str) -> Option<Value> {
        match self {
            Value::Object { fields, .. } => fields.get(name).cloned(),
            Value::ClassInstance(instance) => instance.field(name),
            _ => None,
        }
    }

    pub fn text(value: impl Into<String>) -> Self {
        Value::Str(Arc::new(value.into()))
    }

    pub fn shared_text(value: SharedText) -> Self {
        Value::Str(value)
    }

    pub fn text_owned(value: String) -> Self {
        Value::text(value)
    }

    pub fn as_text_str(&self) -> Option<&str> {
        match self {
            Value::Str(value) => Some(value.as_str()),
            Value::Symbol(value) => Some(value.as_str()),
            _ => None,
        }
    }

    pub fn into_text_string(self) -> Option<String> {
        match self {
            Value::Str(value) => Some(Arc::try_unwrap(value).unwrap_or_else(|value| value.as_ref().clone())),
            Value::Symbol(value) => Some(value),
            _ => None,
        }
    }

    /// Create a new mutable array value (default for array literals)
    pub fn array(vec: impl Into<ArrayData>) -> Self {
        Value::Array(Arc::new(vec.into()))
    }

    pub fn byte_array(vec: Vec<u8>) -> Self {
        Value::ByteArray(Arc::new(vec))
    }

    /// Create a new frozen (immutable) array value
    pub fn frozen_array(vec: impl Into<ArrayData>) -> Self {
        Value::FrozenArray(Arc::new(vec.into()))
    }

    pub fn frozen_byte_array(vec: Vec<u8>) -> Self {
        Value::FrozenByteArray(Arc::new(vec))
    }

    /// Borrow packed byte storage without confusing it with raw text bytes.
    pub fn byte_array_view(&self) -> Option<&[u8]> {
        match self {
            Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Some(bytes.as_slice()),
            _ => None,
        }
    }

    /// Widen packed bytes to ordinary interpreter values at a generic-array boundary.
    pub fn byte_array_values(bytes: &[u8]) -> Vec<Value> {
        bytes
            .iter()
            .map(|byte| Value::UInt {
                value: u64::from(*byte),
                width: 8,
            })
            .collect()
    }

    /// Extract `[u8]` semantics from packed or legacy boxed array storage.
    pub fn try_array_bytes(&self) -> Option<Vec<u8>> {
        if let Some(bytes) = self.byte_array_view() {
            return Some(bytes.to_vec());
        }
        let values = match self {
            Value::Array(values) | Value::FrozenArray(values) => values.as_slice(),
            Value::FixedSizeArray { data, .. } => data.as_slice(),
            _ => return None,
        };
        values
            .iter()
            .map(|value| match value {
                Value::UInt { value, .. } => u8::try_from(*value).ok(),
                Value::Int(value) => u8::try_from(*value).ok(),
                _ => None,
            })
            .collect()
    }

    /// Create a new mutable dict value (default for dict literals)
    pub fn dict<M: IntoIterator<Item = (String, Value)>>(map: M) -> Self {
        Value::Dict(Arc::new(map.into_iter().collect()))
    }

    /// Create a new frozen (immutable) dict value
    pub fn frozen_dict<M: IntoIterator<Item = (String, Value)>>(map: M) -> Self {
        Value::FrozenDict(Arc::new(map.into_iter().collect()))
    }

    /// True if this value is "nil-like": either the bare `nil` literal
    /// (`Value::Nil`) or an `Option::None` enum.
    ///
    /// These two share semantics ("absence of a value") but have distinct
    /// runtime representations: a `nil` literal evaluates to `Value::Nil`,
    /// while a function declared to return `T?` that does `return nil` yields
    /// `Option::None` (a `Value::Enum`). Equality (`==` / `!=`) against the
    /// `nil` literal must treat both as equal, so callers like
    /// `if opt != nil:` work regardless of which representation `opt` holds.
    /// `Result::Err`/`Result::Ok` and `Option::Some(_)` are NOT nil-like.
    pub fn is_nil_like(&self) -> bool {
        match self {
            Value::Nil => true,
            Value::Enum { enum_name, variant, .. } => enum_name == enum_names::OPTION && variant == enum_names::NONE,
            _ => false,
        }
    }

    /// Unwrap a single-payload `Option::Some(x)` down to `x`; any other value is
    /// returned unchanged.
    ///
    /// A nullable `T?` has two runtime representations, exactly like the
    /// nil/`Option::None` split documented on [`Value::is_nil_like`]: a literal
    /// `7` assigned to a `T?` stays a bare `Value::Int`, while a function
    /// declared `-> i64?` that returns `7` yields `Option::Some(7)`
    /// (a `Value::Enum`). Equality must bridge those, or `opt == 7` is
    /// unconditionally false for the function-returned form.
    pub fn unwrap_option_payload(&self) -> &Value {
        match self {
            Value::Enum {
                enum_name,
                variant,
                payload: Some(inner),
            } if enum_name == enum_names::OPTION && variant == enum_names::SOME => inner.as_ref(),
            _ => self,
        }
    }

    /// Owned form of [`Value::unwrap_option_payload`]: peel a single-payload
    /// `Option::Some(x)` down to `x`, returning any other value unchanged.
    ///
    /// Field WRITES need it where field reads already see through the
    /// wrapper: `var s = table.get(id)` on a `-> T?` method holds
    /// `Option::Some(obj)`, and `s.name = ...` used to be rejected as
    /// "cannot assign field on non-object value" while `s.name` read fine.
    pub fn into_option_payload(self) -> Value {
        match self {
            Value::Enum {
                enum_name,
                variant,
                payload: Some(inner),
            } if enum_name == enum_names::OPTION && variant == enum_names::SOME => *inner,
            other => other,
        }
    }

    /// Equality with nullable (`T?`) semantics — the single source of truth for
    /// `==`/`!=` on values that may be Option-wrapped.
    ///
    /// Bridges BOTH representation splits a nullable can present:
    /// - `nil` literal vs `Option::None` (see [`Value::is_nil_like`])
    /// - a bare payload vs `Option::Some(payload)`
    ///
    /// Without the second bridge every `expect(f()).to_equal(v)` on a function
    /// returning `T?` compares `Option::Some(v)` against `v` and reports a
    /// FALSE FAILURE, while `to_not_equal(v)` reports a FALSE PASS.
    ///
    /// Numeric scalars compare with the same `u64` word and mixed int/float
    /// promotion rules as `BinOp::Eq` (`interpreter/expr/ops.rs`).
    pub fn nullable_eq(&self, other: &Value) -> bool {
        if self.is_nil_like() || other.is_nil_like() {
            return self.is_nil_like() && other.is_nil_like();
        }
        let l = self.unwrap_option_payload();
        let r = other.unwrap_option_payload();
        if let Some(eq) = crate::interpreter::numeric_float_equality(l, r) {
            return eq;
        }
        l == r
    }

    /// Create a new fixed-size array with runtime size checking
    /// Returns error if data length doesn't match expected size
    pub fn fixed_size_array(size: usize, data: Vec<Value>) -> Result<Self, String> {
        if data.len() != size {
            return Err(format!(
                "Fixed-size array size mismatch: expected {}, got {}",
                size,
                data.len()
            ));
        }
        Ok(Value::FixedSizeArray { size, data })
    }
}

// Value implementation methods
include!("value_impl.rs");

// Pointer wrappers (Manual memory management, Borrow types)
include!("value_pointers.rs");

// Include tests from separate file
include!("value_tests.rs");

/// Reference-semantics `class` storage switch
/// (doc/05_design/compiler/interpreter/class_instance_reference_storage_2026-11-03.md).
/// ON by default since 2026-11-04: `Value::aggregate` yields
/// `Value::ClassInstance` for `class` aggregates, so a class held in a field,
/// an array element, or a local alias shares identity with its origin.
/// `SIMPLE_INTERP_CLASS_REF=0` restores the legacy value-copy `Value::Object`
/// storage (opt-out kept for bisection only).
pub fn class_instance_storage_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("SIMPLE_INTERP_CLASS_REF").map(|v| v != "0").unwrap_or(true))
}
