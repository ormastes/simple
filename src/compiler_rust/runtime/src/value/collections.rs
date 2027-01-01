//! Collection types: Array, Tuple, String and their SFFI functions.
//! Dict SFFI functions are in the dict module.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering as AtomicOrdering};
use std::sync::{Arc, Mutex, OnceLock};

use super::byte_kernels::{
    avx2_byte_find, avx2_byte_rfind, avx512_byte_find, avx512_byte_rfind, byte_split_ranges_for_tier, neon_byte_find,
    neon_byte_rfind, scalar_byte_find, scalar_byte_rfind, scalar_byte_split_ranges,
};
use super::core::RuntimeValue;
use super::dict::RuntimeDict;
use super::heap::{
    gc_flags, get_typed_ptr, get_typed_ptr_mut, get_typed_ptr_mut_packed, get_typed_ptr_packed, note_aux_alloc, note_aux_free, register_heap_ptr, unregister_heap_ptr,
    unregister_heap_ptr_checked, HeapHeader, HeapObjectType,
};
use super::objects::{
    rt_closure_func_ptr, rt_float_release_fresh, rt_float_unscoped_token, rt_option_map, ClosureCallFacts, rt_option_none, rt_option_some, RuntimeClosure, RuntimeEnum, RuntimeObject,
};
use super::primitive_sort;
use simple_simd::{clear_host_cpu_config_cache, detect_profile, host_cpu_config, SimdTier};
use simple_simd::HostCpuConfigError;

thread_local! {
    static TRANSIENT_HEAP_SCOPE: RefCell<Option<TransientHeapScope>> = const { RefCell::new(None) };
    /// Open promotion share window (see `rt_transient_heap_promote_share_begin`).
    /// Kept outside `TRANSIENT_HEAP_SCOPE` so a heap free can erase from it
    /// without re-borrowing the scope.
    static TRANSIENT_PROMOTE_SHARE: RefCell<Option<TransientPromoteShare>> = const { RefCell::new(None) };
    /// Build session heap (BSM T1): one live session per thread, twin of the
    /// C runtime's `rt_core_session_heap_*` state (runtime_native.c).
    static SESSION_HEAP: RefCell<Option<SessionHeap>> = const { RefCell::new(None) };
    /// Nodes the last `rt_transient_heap_adopt` visited (I2 pruning evidence).
    static SESSION_ADOPT_VISITS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Output buffer for `rt_interp_cstr`'s NUL-terminated copy of a runtime
    /// string. Reused per thread so the C-ABI return stays borrowed (no leak
    /// per call); the pointer is invalidated by the next `rt_interp_cstr`
    /// call on the same thread, which every current consumer already honors
    /// by reading the pointer immediately.
    static INTERP_CSTR_BUFFER: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    /// Number of active transient scopes/sessions owned by the current thread (0..=2).
    static LOCAL_OPEN_OWNERS: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
    /// Same-thread deferred untracks queued when `TRANSIENT_HEAP_SCOPE` was borrowed.
    static HAS_PENDING_SCOPE_UNTRACK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static PENDING_SCOPE_UNTRACK: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
    /// Same-thread deferred untracks queued when `SESSION_HEAP` was borrowed.
    static HAS_PENDING_SESSION_UNTRACK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static PENDING_SESSION_UNTRACK: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
}

struct ForeignUntrackInbox {
    has_pending: AtomicBool,
    addrs: Mutex<Vec<usize>>,
}

impl ForeignUntrackInbox {
    fn new() -> Self {
        Self {
            has_pending: AtomicBool::new(false),
            addrs: Mutex::new(Vec::new()),
        }
    }

    fn push(&self, addr: usize) {
        if let Ok(mut guard) = self.addrs.lock() {
            guard.push(addr);
            self.has_pending.store(true, AtomicOrdering::Release);
        }
    }

    fn drain(&self) -> Vec<usize> {
        if !self.has_pending.load(AtomicOrdering::Acquire) {
            return Vec::new();
        }
        let Ok(mut guard) = self.addrs.lock() else {
            return Vec::new();
        };
        self.has_pending.store(false, AtomicOrdering::Release);
        std::mem::take(&mut *guard)
    }
}

struct InboxRegistration {
    tag: usize,
}

impl Drop for InboxRegistration {
    fn drop(&mut self) {
        unregister_foreign_untrack_inbox(self.tag);
    }
}

static ACTIVE_SCOPE_OR_SESSION_COUNT: AtomicUsize = AtomicUsize::new(0);
static ACTIVE_UNTRACK_INBOXES: OnceLock<Mutex<Vec<(std::thread::ThreadId, usize, Arc<ForeignUntrackInbox>)>>> =
    OnceLock::new();
static NEXT_INBOX_TAG: AtomicUsize = AtomicUsize::new(1);

fn active_untrack_inboxes() -> &'static Mutex<Vec<(std::thread::ThreadId, usize, Arc<ForeignUntrackInbox>)>> {
    ACTIVE_UNTRACK_INBOXES.get_or_init(|| Mutex::new(Vec::new()))
}

fn register_foreign_untrack_inbox(inbox: &Arc<ForeignUntrackInbox>) -> InboxRegistration {
    let tag = NEXT_INBOX_TAG.fetch_add(1, AtomicOrdering::Relaxed);
    let tid = std::thread::current().id();
    if let Ok(mut guard) = active_untrack_inboxes().lock() {
        guard.push((tid, tag, Arc::clone(inbox)));
    }
    ACTIVE_SCOPE_OR_SESSION_COUNT.fetch_add(1, AtomicOrdering::Release);
    let _ = LOCAL_OPEN_OWNERS.try_with(|c| c.set(c.get().saturating_add(1)));
    InboxRegistration { tag }
}

fn unregister_foreign_untrack_inbox(tag: usize) {
    ACTIVE_SCOPE_OR_SESSION_COUNT.fetch_sub(1, AtomicOrdering::AcqRel);
    let _ = LOCAL_OPEN_OWNERS.try_with(|c| c.set(c.get().saturating_sub(1)));
    if let Ok(mut guard) = active_untrack_inboxes().lock() {
        if let Some(pos) = guard.iter().position(|(_, t, _)| *t == tag) {
            guard.swap_remove(pos);
        }
    }
}

fn enqueue_foreign_untrack(addr: usize) {
    let tid = std::thread::current().id();
    let Ok(guard) = active_untrack_inboxes().lock() else {
        return;
    };
    for (owner_tid, _, inbox) in guard.iter() {
        if *owner_tid != tid {
            inbox.push(addr);
        }
    }
}

static SESSION_HEAP_NEXT_ID: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(1);
static TRANSIENT_HEAP_NEXT_ID: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(1);

/// Objects owned by a build session (doc/05_design/compiler/memory/
/// build_session_memory_model_v1.md §2-§4). Rust objects carry no scope tag,
/// so ownership is membership: `owned` holds header addresses for O(1) checks.
/// It is the only record, and a freed object leaves it at once. A second
/// ordered list of the same objects used to sit beside it (8 bytes per
/// adoption, never removed by a free). At the end of parse on a full-CLI
/// frontend worker it held 11.0 M entries, 84 MiB resident; about 10.2 M of
/// them duplicated live objects the set already recorded, about 0.8 M were
/// stale entries for freed objects.
struct SessionHeap {
    id: u32,
    alloc_depth: i32,
    owned: super::heap::HeapPtrSet<usize>,
    inbox: Arc<ForeignUntrackInbox>,
    inbox_reg: Option<InboxRegistration>,
}

impl SessionHeap {
    fn drain_pending(&mut self) {
        if HAS_PENDING_SESSION_UNTRACK
            .try_with(|f| f.replace(false))
            .unwrap_or(false)
        {
            if let Ok(pending) = PENDING_SESSION_UNTRACK.try_with(|q| std::mem::take(&mut *q.borrow_mut())) {
                for addr in pending {
                    self.owned.remove(&addr);
                }
            }
        }
        for addr in self.inbox.drain() {
            self.owned.remove(&addr);
        }
    }

    fn adopt(&mut self, value: RuntimeValue) {
        self.drain_pending();
        if value.is_heap() {
            set_scope_owned(value, true);
            self.owned.insert(value.as_heap_ptr() as usize);
        }
    }

    /// Drop every session-owned object whose exact value bits are in
    /// `reachable` (it became an rc root's graph).
    fn release_reachable(&mut self, reachable: &super::heap::HeapPtrSet<u64>) {
        for bits in reachable.iter() {
            let value = RuntimeValue(*bits);
            if value.is_heap() && self.owned.remove(&(value.as_heap_ptr() as usize)) {
                set_scope_owned(value, false);
            }
        }
    }

    /// Ends the session's ownership record and returns what it still owned.
    /// A heap address has one RuntimeValue representation, so the values
    /// are rebuilt from the addresses. They are returned in ascending address
    /// order, so session-end frees do not depend on the set's iteration order
    /// (ahash keys are random per process). `free_transient_objects` then
    /// groups them by registry shard, a fixed function of the address, so the
    /// whole free order is a function of the set of addresses alone. It is
    /// also faster than hash order: ending a session of 1 M live arrays took
    /// ~375 ms in hash order and ~138 ms sorted. Sorting 1 M shuffled
    /// addresses alone takes 11-17 ms (median ~14 ms, 9 reps, 2026-12-09)
    /// (tests/session_heap_end_sweep_timing.rs, `session_end_sweep_timing`).
    fn take_owned_objects(&mut self) -> Vec<RuntimeValue> {
        let mut addrs: Vec<usize> = std::mem::take(&mut self.owned).into_iter().collect();
        addrs.sort_unstable();
        addrs
            .into_iter()
            .map(|addr| RuntimeValue(addr as u64 | super::tags::TAG_HEAP))
            .collect()
    }
}

/// Nodes visited by this thread's last `rt_transient_heap_adopt`.
pub fn session_adopt_visits_debug() -> u64 {
    SESSION_ADOPT_VISITS.with(|visits| visits.get())
}

/// True when the session (if any) owns header address `ptr`.
pub fn session_heap_owns(value: RuntimeValue) -> bool {
    value.is_heap()
        && SESSION_HEAP.with(|slot| {
            let mut slot = slot.borrow_mut();
            let Some(session) = slot.as_mut() else {
                return false;
            };
            session.drain_pending();
            session.owned.contains(&(value.as_heap_ptr() as usize))
        })
}

struct TransientHeapScope {
    id: u32,
    paused: bool,
    objects: Vec<RuntimeValue>,
    /// Lazily built header-address -> `objects` position index, so promotion
    /// answers ownership and removal in O(reachable) instead of rescanning
    /// every object the scope ever tracked. Tracking only appends while the
    /// scope is running and promotion only runs while it is paused, so the
    /// index is synced (extended over `objects[indexed..]`) at promote time.
    /// Profiled 2026-10-24 (Windows stage2 parse of the parser closure): the
    /// two full rescans were ~50% of parse-phase samples.
    by_ptr: std::collections::HashMap<usize, usize, std::hash::BuildHasherDefault<ahash::AHasher>>,
    indexed: usize,
    /// Two tracked objects share a header address. Ownership remains indexed;
    /// removal defers duplicate compaction using the exact-bit promoted set.
    index_ambiguous: bool,
    /// Exact value bits promoted while the index is ambiguous. Compaction of
    /// `objects` is deferred to ONE filter at scope end instead of a
    /// per-promote `retain` (O(objects) per call -> O(N^2) for N promotes;
    /// doc/05_design/compiler/memory/build_session_memory_model_v1.md §6, BSM P0).
    promoted: super::heap::HeapPtrSet<u64>,
    inbox: Arc<ForeignUntrackInbox>,
    inbox_reg: Option<InboxRegistration>,
}

/// The object is live: its owner sets the bit when it takes the object and
/// clears it when it lets go of an object that stays alive.
fn set_scope_owned(value: RuntimeValue, owned: bool) {
    let hdr = value.as_heap_ptr();
    unsafe {
        if owned {
            header_flag_set(hdr, super::heap::HEAP_FLAG_SCOPE_OWNED);
        } else {
            header_flag_clear(hdr, super::heap::HEAP_FLAG_SCOPE_OWNED);
        }
    }
}

/// Another thread may own heap objects, or a pin alone keeps one alive.
fn heap_owned_elsewhere_possible() -> bool {
    ACTIVE_SCOPE_OR_SESSION_COUNT.load(AtomicOrdering::Acquire) > LOCAL_OPEN_OWNERS.with(|c| c.get() as usize)
        || super::objects::heap_orphans_live()
}

/// `value`, a registered heap object that this thread's scope does not own, is
/// freed at the end of a scope or session of another thread: a promote or an
/// adopt here cannot keep it. A string shared with a cache is never freed.
fn heap_owned_elsewhere(value: RuntimeValue) -> bool {
    let hdr = value.as_heap_ptr();
    let has = |flag| unsafe { header_flag_is_set(hdr, flag) };
    has(super::heap::HEAP_FLAG_SCOPE_OWNED)
        && !(value.heap_type() == Some(HeapObjectType::String) && has(RT_STRING_FLAG_SHARED))
        && !session_heap_owns(value)
}

impl TransientHeapScope {
    fn drain_pending(&mut self) {
        if HAS_PENDING_SCOPE_UNTRACK
            .try_with(|f| f.replace(false))
            .unwrap_or(false)
        {
            if let Ok(pending) = PENDING_SCOPE_UNTRACK.try_with(|q| std::mem::take(&mut *q.borrow_mut())) {
                for addr in pending {
                    transient_untrack_in_scope(self, RuntimeValue(addr as u64 | super::tags::TAG_HEAP));
                }
            }
        }
        for addr in self.inbox.drain() {
            transient_untrack_in_scope(self, RuntimeValue(addr as u64 | super::tags::TAG_HEAP));
        }
    }

    fn sync_index_up_to(&mut self, limit: usize) {
        let target = limit.min(self.objects.len());
        while self.indexed < target {
            let object = self.objects[self.indexed];
            if object.is_heap() {
                let ptr = object.as_heap_ptr() as usize;
                if self.by_ptr.insert(ptr, self.indexed).is_some() {
                    self.index_ambiguous = true;
                }
            }
            self.indexed += 1;
        }
    }

    fn sync_index(&mut self) {
        let len = self.objects.len();
        self.sync_index_up_to(len);
    }

    fn owns_heap_ptr(&mut self, root_ptr: *mut super::heap::HeapHeader) -> bool {
        self.drain_pending();
        self.sync_index();
        // A heap address has one canonical RuntimeValue representation (the
        // address plus TAG_HEAP). Duplicate tracking therefore does not make
        // ownership ambiguous: every entry for this address has the same
        // promoted status. Keep the index even when removal must defer duplicate
        // compaction. Scanning `objects` here makes adopt quadratic in the graph.
        let Some(&position) = self.by_ptr.get(&(root_ptr as usize)) else {
            return false;
        };
        let object = self.objects[position];
        object.is_heap() && object.as_heap_ptr() == root_ptr && !self.promoted.contains(&object.0)
    }

    /// Drop every tracked object whose exact value bits are in `reachable`.
    /// With `released`, also report each object that left the scope (BSM:
    /// it moves to the live session instead of becoming permanent, so it keeps
    /// its owned mark).
    fn release_reachable(
        &mut self,
        reachable: &super::heap::HeapPtrSet<u64>,
        mut released: Option<&mut Vec<RuntimeValue>>,
    ) {
        self.drain_pending();
        self.sync_index();
        if self.index_ambiguous {
            // Deferred: rt_transient_array_scope_end filters once.
            // Only tracked addresses are recorded, so the set stays bounded
            // by `objects` however much persistent graph a promote walks.
            for bits in reachable.iter().copied() {
                let value = RuntimeValue(bits);
                if value.is_heap()
                    && self.by_ptr.contains_key(&(value.as_heap_ptr() as usize))
                    && self.promoted.insert(bits)
                {
                    match released.as_deref_mut() {
                        Some(out) => out.push(value),
                        None => set_scope_owned(value, false),
                    }
                }
            }
            return;
        }
        for bits in reachable.iter() {
            let value = RuntimeValue(*bits);
            if !value.is_heap() {
                continue;
            }
            let ptr = value.as_heap_ptr() as usize;
            if let Some(&position) = self.by_ptr.get(&ptr) {
                if self.objects[position].0 == *bits {
                    // Tombstone: NIL is not heap, so scope end skips it and
                    // the free order of the survivors is unchanged.
                    self.objects[position] = RuntimeValue::NIL;
                    self.by_ptr.remove(&ptr);
                    match released.as_deref_mut() {
                        Some(out) => out.push(value),
                        None => set_scope_owned(value, false),
                    }
                }
            }
        }
    }
}

/// Nodes whose promotion fully committed earlier in the open share window:
/// heap objects by header address, raw blocks by canonical pointer.
#[derive(Default)]
struct TransientPromoteShare {
    heap: super::heap::HeapPtrSet<usize>,
    raw: super::heap::HeapPtrSet<usize>,
}

/// Erase a freed heap object from the open share window so a recycled address
/// is never mistaken for a committed node. Called by `unregister_heap_ptr`.
pub(crate) fn transient_promote_share_forget(addr: usize) {
    // A runtime-owned TLS destructor can free a string after this optional
    // per-thread cache has been destroyed. The cache is already gone then;
    // registry removal, accounting and the real deallocation still proceed.
    let _ = TRANSIENT_PROMOTE_SHARE.try_with(|slot| {
        if let Ok(mut slot) = slot.try_borrow_mut() {
            if let Some(share) = slot.as_mut() {
                share.heap.remove(&addr);
            }
        }
    });
}

/// How far back `transient_untrack_freed` scans before using the index. A
/// block-local array is freed a few allocations after it was tracked.
const TRANSIENT_UNTRACK_WINDOW: usize = 64;

/// Erase a heap object that is being freed from this thread's open transient
/// scope and session. Without this the stale entry survives the free; if the
/// allocator then hands the same address to an object the scope/session does
/// NOT own (allocated while paused, or adopted elsewhere), scope/session end
/// would free that live object, because it frees by registry membership of
/// the address
/// (doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md, Option A
/// risk table). Entries are tombstoned to NIL, as promotion does.
///
/// Called from the single-object registry erase (`unregister_heap_ptr*`), so
/// every free path is covered, not only `rt_array_free`. Bug:
/// native_build_hir_sigsegv_under_20g_cgroup_cuda_port_closure_2026-11-22
/// (an object freed mid-scope; its address went to the paused-born
/// `join_point_attr_dirty_fn_names` header, which scope end then freed).
#[inline]
pub(crate) fn transient_untrack_freed_addr(addr: usize) {
    super::objects::heap_pin_unorphan(addr);
    transient_untrack_freed(RuntimeValue(addr as u64 | super::tags::TAG_HEAP));
}

/// Hand the orphans among a joined worker's `inputs` to this thread's scope or
/// session (or, without one, to the process), when its `result` may refer to
/// them: the joiner reads it after their pins are gone. The result is never
/// walked, because other threads may still be writing to it. A leaf refers to
/// nothing but itself; any other heap object may refer to every input.
pub(crate) fn adopt_joined_orphans(result: RuntimeValue, inputs: &[RuntimeValue]) {
    let leaf = match super::heap::registered_heap_type(result) {
        // Not a heap object, or a raw i64 result that only looks like one.
        None => return,
        Some(kind) => matches!(
            kind,
            HeapObjectType::String | HeapObjectType::Float | HeapObjectType::UInt | HeapObjectType::Int
        ),
    };
    for input in inputs.iter().filter(|input| !leaf || input.0 == result.0) {
        if super::objects::heap_pin_unorphan(input.as_heap_ptr() as usize) {
            set_scope_owned(*input, false);
            track_transient_heap(*input);
        }
    }
}

/// Hot free path: one thread-local access per slot, inlined; the scope work
/// runs out of line only when this thread has an open scope. Cross-thread frees
/// and frees while a slot is borrowed are queued into the owner's inbox or
/// same-thread pending list and drained before reuse/promotion/scope-end.
#[inline]
fn transient_untrack_freed(value: RuntimeValue) {
    let addr = value.as_heap_ptr() as usize;
    let _ = SESSION_HEAP.try_with(|slot| match slot.try_borrow_mut() {
        Ok(mut slot) => {
            if let Some(session) = slot.as_mut() {
                // `owned` is the membership truth; `rt_session_heap_end`
                // frees only entries still in it.
                session.owned.remove(&addr);
            }
        }
        Err(_) => {
            let _ = PENDING_SESSION_UNTRACK.try_with(|q| {
                if let Ok(mut q) = q.try_borrow_mut() {
                    q.push(addr);
                    let _ = HAS_PENDING_SESSION_UNTRACK.try_with(|f| f.set(true));
                }
            });
        }
    });
    let _ = TRANSIENT_HEAP_SCOPE.try_with(|slot| match slot.try_borrow_mut() {
        Ok(mut slot) => {
            if let Some(scope) = slot.as_mut() {
                transient_untrack_in_scope(scope, value);
            }
        }
        Err(_) => {
            let _ = PENDING_SCOPE_UNTRACK.try_with(|q| {
                if let Ok(mut q) = q.try_borrow_mut() {
                    q.push(addr);
                    let _ = HAS_PENDING_SCOPE_UNTRACK.try_with(|f| f.set(true));
                }
            });
        }
    });
    let global = ACTIVE_SCOPE_OR_SESSION_COUNT.load(AtomicOrdering::Acquire);
    let local = LOCAL_OPEN_OWNERS.try_with(|c| c.get() as usize).unwrap_or(0);
    if global > local {
        enqueue_foreign_untrack(addr);
    }
}

#[inline(never)]
fn transient_untrack_in_scope(scope: &mut TransientHeapScope, value: RuntimeValue) {
    let addr = value.as_heap_ptr() as usize;
    let len = scope.objects.len();
    let window_start = len.saturating_sub(TRANSIENT_UNTRACK_WINDOW);
    let same = |object: &RuntimeValue| object.is_heap() && object.as_heap_ptr() as usize == addr;
    for pos in (window_start..len).rev() {
        if same(&scope.objects[pos]) {
            scope.objects[pos] = RuntimeValue::NIL;
        }
    }
    // Reclaim trailing NIL tombstones in the unindexed tail so short-lived
    // temporary allocations do not force monotonic Vec growth or index churn.
    while scope.objects.len() > scope.indexed && scope.objects.last() == Some(&RuntimeValue::NIL) {
        scope.objects.pop();
    }
    // Every entry for this address must go, not just the newest: an
    // older duplicate left behind would be freed at scope end once
    // `promoted` no longer filters it. Only entries below `window_start`
    // remain unchecked, so cap index sync at `older_end` instead of indexing
    // the live unindexed tail.
    let older_end = window_start.min(scope.objects.len());
    if older_end > 0 {
        scope.sync_index_up_to(older_end);
        if scope.index_ambiguous {
            for object in scope.objects[..older_end].iter_mut() {
                if same(object) {
                    *object = RuntimeValue::NIL;
                }
            }
            scope.by_ptr.remove(&addr);
        } else if let Some(pos) = scope.by_ptr.remove(&addr) {
            if pos < scope.objects.len() && same(&scope.objects[pos]) {
                scope.objects[pos] = RuntimeValue::NIL;
            }
        }
    } else if !scope.by_ptr.is_empty() {
        scope.by_ptr.remove(&addr);
    }
    if !scope.promoted.is_empty() {
        scope.promoted.remove(&value.0);
    }
}

/// True when the calling thread holds a transient heap scope that is paused,
/// the only state in which `rt_transient_heap_promote` may succeed.
pub fn transient_heap_scope_paused() -> bool {
    TRANSIENT_HEAP_SCOPE.with(|slot| slot.borrow().as_ref().is_some_and(|scope| scope.paused))
}

/// A transient heap scope or a session heap exists on this thread, so a fresh
/// heap object may be owned by it (`track_transient_heap`).
pub(crate) fn transient_or_session_heap_live() -> bool {
    TRANSIENT_HEAP_SCOPE.with(|slot| slot.borrow().is_some()) || SESSION_HEAP.with(|slot| slot.borrow().is_some())
}

fn allocation_uses_session_v1(alloc_depth: i32, module_running: bool) -> bool {
    alloc_depth > 0 || !module_running
}

pub(crate) fn track_transient_heap(value: RuntimeValue) -> RuntimeValue {
    // The unit tuple is immortal: no scope or session may own (and free) it.
    if is_canonical_unit_tuple(value) {
        return value;
    }
    // Both owners below grow under a `RefCell` borrow; the sandbox heap guard
    // must not leave from inside that growth (it would stay borrowed).
    let _hold = crate::sandbox_exit::hold_raise_if_armed();
    // A live session owns what a paused/absent module scope would have left
    // permanent, and everything inside rt_session_alloc_begin/end (I3).
    let to_session = SESSION_HEAP.with(|slot| {
        let mut slot = slot.borrow_mut();
        let Some(session) = slot.as_mut() else {
            return false;
        };
        let module_running =
            TRANSIENT_HEAP_SCOPE.with(|scope| scope.borrow().as_ref().is_some_and(|scope| !scope.paused));
        if allocation_uses_session_v1(session.alloc_depth, module_running) {
            session.adopt(value);
            return true;
        }
        false
    });
    if to_session {
        return value;
    }
    TRANSIENT_HEAP_SCOPE.with(|slot| {
        if let Some(scope) = slot.borrow_mut().as_mut() {
            if !scope.paused {
                scope.drain_pending();
                set_scope_owned(value, true);
                scope.objects.push(value);
            }
        }
    });
    value
}

// ============================================================================
// Helper macros to reduce SFFI boilerplate
// ============================================================================

/// Get typed pointer from heap object with validation, returning early if invalid
macro_rules! as_typed_ptr {
    ($val:expr, $expected:expr, $ty:ty, $ret:expr) => {{
        match get_typed_ptr::<$ty>($val, $expected) {
            Some(ptr) => ptr,
            None => return $ret,
        }
    }};
    (mut $val:expr, $expected:expr, $ty:ty, $ret:expr) => {{
        match get_typed_ptr_mut::<$ty>($val, $expected) {
            Some(ptr) => ptr,
            None => return $ret,
        }
    }};
}

/// Same as `as_typed_ptr!` but leaves an in-place packed array packed
/// (`gc_flags::LAZY_WORDS`). Only for functions that branch on
/// `is_byte_packed()` / `is_u64_packed()` themselves.
macro_rules! as_typed_ptr_packed {
    ($val:expr, $expected:expr, $ty:ty, $ret:expr) => {{
        match get_typed_ptr_packed::<$ty>($val, $expected) {
            Some(ptr) => ptr,
            None => return $ret,
        }
    }};
    (mut $val:expr, $expected:expr, $ty:ty, $ret:expr) => {{
        match get_typed_ptr_mut_packed::<$ty>($val, $expected) {
            Some(ptr) => ptr,
            None => return $ret,
        }
    }};
}

// ============================================================================
// Lazy word packing for `[i64]` arrays
// ============================================================================

/// True when `slot` is a tagged integer or a heap-boxed wide integer.
#[inline]
fn slot_is_int_like(slot: RuntimeValue) -> bool {
    slot.is_int() || slot.as_heap_i64().is_some() || slot.as_heap_u64().is_some()
}

/// Decode one slot of a tagged array to its i64 word.
#[inline]
fn slot_word(slot: RuntimeValue) -> i64 {
    if slot.is_int() {
        return slot.as_int();
    }
    if let Some(wide) = slot.as_heap_i64() {
        return wide;
    }
    if let Some(wide) = slot.as_heap_u64() {
        return wide as i64;
    }
    slot.to_raw() as i64
}

/// Set once any user-visible concurrency starts (thread / actor / async / parallel
/// launch). In-place pack and unpack change an array's representation, which is
/// only safe while no other thread can touch the array: the runtime keeps no
/// ownership or reference-count information to tell a private array from a
/// shared one. So packing happens only before user threads exist, and the first
/// spawn unpacks every packed array; afterwards the lane degrades to the plain
/// tagged store (one heap box per wide store) and no array changes layout.
static USER_THREADS_STARTED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Call from every entry point that starts user-visible concurrency, BEFORE the
/// new thread can run.
pub fn note_user_threads_started() {
    // Unit tests run in parallel inside one process, and several of them start
    // executors/actors/pools. Only threads that opted in (the serialised `[i64]`
    // lane tests) may flip or sweep the process-global switch.
    #[cfg(test)]
    if !HONOR_SPAWN_NOTE.with(|honor| honor.get()) {
        return;
    }
    if !USER_THREADS_STARTED.swap(true, std::sync::atomic::Ordering::SeqCst) {
        for addr in super::heap::live_lazy_word_arrays() {
            unsafe { unpack_lazy_words(addr as *mut RuntimeArray) };
        }
    }
}

/// Entry for the C thread/pool runtime (weak reference there): it starts pthreads
/// that run Simple code, so it must reach the same switch as the Rust spawn
/// entry points. Not an `rt_*` symbol on purpose (no second implementation lane).
#[no_mangle]
pub extern "C" fn simple_note_user_threads_started() {
    note_user_threads_started();
}

#[used]
static KEEP_SIMPLE_NOTE_USER_THREADS_STARTED: extern "C" fn() = simple_note_user_threads_started;

#[cfg(test)]
thread_local! {
    static HONOR_SPAWN_NOTE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Let the calling test thread's spawn notifications reach the global switch.
#[cfg(test)]
pub(crate) fn honor_spawn_note_for_test() {
    HONOR_SPAWN_NOTE.with(|honor| honor.set(true));
}

#[cfg(test)]
pub(crate) fn reset_user_threads_started_for_test() {
    USER_THREADS_STARTED.store(false, std::sync::atomic::Ordering::SeqCst);
}

/// Pack a tagged array of integers in place: every slot becomes its raw i64
/// word, `U64_PACKED | LAZY_WORDS` is set, and the data buffer (8 bytes per
/// slot either way) is reused. Returns false, leaving the array untouched,
/// when the array cannot be packed (byte-packed, already packed, or holding a
/// non-integer slot).
///
/// # Safety
/// `arr` must point to a live `RuntimeArray`.
unsafe fn pack_tagged_words_in_place(arr: *mut RuntimeArray) -> bool {
    if (*arr).is_byte_packed()
        || (*arr).is_u64_packed()
        || (*arr).header.gc_flags & gc_flags::NO_REPACK != 0
        || USER_THREADS_STARTED.load(std::sync::atomic::Ordering::SeqCst)
        // The C thread/pool runtime cannot reach the thread-start switch on
        // Windows (`SPL_NOTE_USER_THREADS` is a no-op there), so packing there
        // could race a CreateThread worker: never pack.
        || cfg!(windows)
    {
        return false;
    }
    let len = (*arr).len as usize;
    if len > 0 {
        if (*arr).data.is_null() {
            return false;
        }
        for i in 0..len {
            if !slot_is_int_like(*(*arr).data.add(i)) {
                return false;
            }
        }
        for i in 0..len {
            let word = slot_word(*(*arr).data.add(i));
            *((*arr).data as *mut i64).add(i) = word;
        }
    }
    (*arr).header.gc_flags |= gc_flags::U64_PACKED | gc_flags::LAZY_WORDS;
    true
}

/// Undo `pack_tagged_words_in_place`: rebuild the tagged slots (wide words are
/// heap-boxed again) and clear the flags. No-op for any other array.
///
/// # Safety
/// `arr` must point to a live `RuntimeArray`.
#[inline(always)]
pub(crate) unsafe fn unpack_lazy_words(arr: *mut RuntimeArray) {
    if (*arr).header.gc_flags & gc_flags::LAZY_WORDS != 0 {
        unpack_lazy_words_slow(arr);
    }
}

/// Out of line: every push checks the flag, few arrays carry it.
#[cold]
#[inline(never)]
unsafe fn unpack_lazy_words_slow(arr: *mut RuntimeArray) {
    let len = (*arr).len as usize;
    for i in 0..len {
        let word = *((*arr).data as *const i64).add(i);
        // not scope-tracked: the array outlives whichever scope is open here
        *(*arr).data.add(i) = RuntimeValue::from_int_unscoped(word);
    }
    (*arr).header.gc_flags &= !(gc_flags::U64_PACKED | gc_flags::LAZY_WORDS);
    (*arr).header.gc_flags |= gc_flags::NO_REPACK;
}

/// A generic (type-erased) writer is about to store `value` into `arr`. A
/// word-lane array only holds integer words, so a nil/float/text/object value
/// first returns the array to the tagged layout (and bars repacking).
///
/// # Safety
/// `arr` must point to a live `RuntimeArray`.
#[inline]
unsafe fn unpack_for_foreign_value(arr: *mut RuntimeArray, value: RuntimeValue) {
    if (*arr).header.gc_flags & gc_flags::LAZY_WORDS != 0 && !slot_is_int_like(value) {
        unpack_lazy_words(arr);
    }
}

/// The word a u64-packed array stores for `value`: integers (inline or
/// heap-boxed wide) decode to their word; anything else keeps `as_int`.
#[inline]
unsafe fn packed_store_word(arr: *mut RuntimeArray, value: RuntimeValue) -> u64 {
    if (*arr).is_f64_packed() {
        return f64_store_bits(value);
    }
    int_store_word(value) as u64
}

/// The word an integer-packed array stores for `value`; a byte array keeps its
/// low byte. A non-integer (nil, float, text, bool, object, ...) is a runtime
/// type error with the same message and exit status (70) as `extend`.
#[inline]
fn int_store_word(value: RuntimeValue) -> i64 {
    if value.is_int() {
        return value.as_int();
    }
    if let Some(wide) = value.as_heap_i64() {
        return wide;
    }
    if let Some(wide) = value.as_heap_u64() {
        return wide as i64;
    }
    int_list_extend_trap()
}

/// The double a generic (type-erased) store may put into a packed `[f64]`
/// array: `Some` for a float (heap-boxed or legacy inline), `None` for
/// anything else, an integer included (no implicit int -> f64).
#[inline]
pub(crate) fn f64_store_value(value: RuntimeValue) -> Option<f64> {
    value.is_float().then(|| value.as_float())
}

/// Raw bits a generic store writes into a packed `[f64]` array; a non-float
/// value is a runtime type error and nothing is written.
#[inline]
fn f64_store_bits(value: RuntimeValue) -> u64 {
    match f64_store_value(value) {
        Some(d) => d.to_bits(),
        None => typed_f64_store_type_trap(),
    }
}

/// Normalize a Python-style index (handles negative indices)
#[inline]
fn normalize_index(index: i64, len: i64) -> i64 {
    if index < 0 {
        len + index
    } else {
        index
    }
}

/// Number of times [`fnv1a_hash`] actually walked bytes. Test-only instrumentation
/// used to pin the lazy-hash mechanism (see `lazy_string_hash_tests`).
#[cfg(test)]
pub(crate) static FNV1A_HASH_CALLS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// FNV-1a hash for strings (64-bit)
/// This is a simple, fast hash suitable for hash tables.
#[inline]
fn fnv1a_hash(bytes: &[u8]) -> u64 {
    const FNV_OFFSET: u64 = 0xcbf29ce484222325;
    const FNV_PRIME: u64 = 0x100000001b3;

    #[cfg(test)]
    FNV1A_HASH_CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);

    let mut hash = FNV_OFFSET;
    for &byte in bytes {
        hash ^= byte as u64;
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    hash
}

/// Sentinel stored in [`RuntimeString::hash`] meaning "not computed yet".
///
/// String construction (literal, `rt_string_new`, concat, file read) does NOT
/// hash its bytes: hashing was pure overhead on every construction while the
/// field has exactly ONE reader, `rt_value_hash` in `value/sffi/equality.rs`,
/// which is only reached when a string is used as a dict/set key. Concatenation
/// in particular was alloc + copy + rehash-the-whole-result, making
/// `s = s + x` in a loop quadratic in HASHING as well as in copying.
///
/// `0` is used as the sentinel because it is also the hash of the empty string
/// under this scheme (an empty string has nothing to walk), so the empty case
/// needs no special handling. A non-empty string whose real FNV-1a value is `0`
/// (probability 2^-64) is simply re-hashed on each lookup — slower, never wrong.
pub(crate) const STRING_HASH_UNCOMPUTED: u64 = 0;

/// Read the cached hash of a runtime string, computing and memoising it on the
/// first call. This is the only place that turns string bytes into a hash for
/// key lookups.
///
/// # Safety
/// `ptr` must point to a live, fully initialised [`RuntimeString`].
pub(crate) unsafe fn runtime_string_hash(ptr: *mut RuntimeString) -> u64 {
    let cached = (*ptr).hash;
    if cached != STRING_HASH_UNCOMPUTED {
        return cached;
    }
    let len = (*ptr).len;
    if len == 0 {
        return STRING_HASH_UNCOMPUTED;
    }
    let data = (ptr as *const u8).add(std::mem::size_of::<RuntimeString>());
    let hash = fnv1a_hash(std::slice::from_raw_parts(data, len as usize));
    (*ptr).hash = hash;
    hash
}

// ============================================================================
// Hybrid dispatch providers for hot primitive/byte kernels
// ============================================================================

type ArraySortKernel = fn(&mut [RuntimeValue]);
type ByteFindKernel = fn(&[u8], &[u8], usize) -> Option<usize>;
type ByteRfindKernel = fn(&[u8], &[u8]) -> Option<usize>;
type ByteSplitKernel = fn(&str, &str) -> Vec<(usize, usize)>;

#[derive(Clone, Copy)]
struct CollectionProviders {
    array_sort: ArraySortKernel,
    byte_find: ByteFindKernel,
    byte_rfind: ByteRfindKernel,
    byte_split: ByteSplitKernel,
    simd_tier: SimdTier,
}

#[derive(Clone, Copy)]
struct CollectionProviderCache {
    host_simd_tier: Option<SimdTier>,
    providers: Option<CollectionProviders>,
    provider_simd_tier: Option<SimdTier>,
    resolutions: usize,
        // Cached SIMPLE_SIMD_TIER override for the current tier epoch: loaded
    // once from the environment per epoch (see read_simd_tier_override_env)
    // so the hot text-search path never re-scans the environment. Reset with
    // the rest of the epoch by clear_collection_provider_cache().
    override_loaded: bool,
    override_tier: Option<SimdTier>,
}

fn collection_provider_cache() -> &'static Mutex<CollectionProviderCache> {
    static CACHE: OnceLock<Mutex<CollectionProviderCache>> = OnceLock::new();
    CACHE.get_or_init(|| {
        Mutex::new(CollectionProviderCache {
            host_simd_tier: None,
            override_loaded: false,
            override_tier: None,
            providers: None,
            provider_simd_tier: None,
            resolutions: 0,
        })
    })
}

fn providers_for_tier(tier: SimdTier) -> CollectionProviders {
    match tier {
        SimdTier::X86_64Sse2 => CollectionProviders {
            array_sort: scalar_array_sort,
            byte_find: scalar_byte_find,
            byte_rfind: scalar_byte_rfind,
            byte_split: scalar_byte_split_ranges,
            simd_tier: SimdTier::X86_64Sse2,
        },
        SimdTier::X86_64Avx2 => CollectionProviders {
            array_sort: scalar_array_sort,
            byte_find: avx2_byte_find,
            byte_rfind: avx2_byte_rfind,
            byte_split: avx2_byte_split_ranges,
            simd_tier: SimdTier::X86_64Avx2,
        },
        // Default core contains AVX2/scalar only; host AVX512 capability is unchanged.
        SimdTier::X86_64Avx512 => providers_for_tier(super::byte_kernels::default_runtime_simd_tier(tier)),
        SimdTier::Aarch64Neon | SimdTier::Aarch64Sve | SimdTier::Aarch64Sve2 => CollectionProviders {
            array_sort: scalar_array_sort,
            byte_find: neon_byte_find,
            byte_rfind: neon_byte_rfind,
            byte_split: neon_byte_split_ranges,
            simd_tier: SimdTier::Aarch64Neon,
        },
        tier => CollectionProviders {
            array_sort: scalar_array_sort,
            byte_find: scalar_byte_find,
            byte_rfind: scalar_byte_rfind,
            byte_split: scalar_byte_split_ranges,
            simd_tier: tier,
        },
    }
}

// Raw env read for the SIMPLE_SIMD_TIER launch-time knob. Callers must cache
// the result -- a std::env::var per call is an O(environ) __findenv_locked
// scan, and this knob feeds EVERY text search (byte_find/byte_split back
// Simple's index_of/str_split/contains). Measured on the stage2-compiler-tests
// row as 338/409 sample frames inside __findenv_locked over the phase's
// 165-entry env, crawling the HIR shard worker to ~1 s of work per 10 min wall
// while the parent sat in rt_process_wait (v15 test_runner hang, v16
// compiler_cli_build hang, 2026-10-18). The value is cached per provider-cache
// epoch by collection_providers() and re-read on clear_collection_provider_cache
// (the existing tier-epoch reset the tests already use).
fn read_simd_tier_override_env() -> Option<SimdTier> {
    std::env::var("SIMPLE_SIMD_TIER").ok()?.parse().ok()
}

fn resolve_host_simd_tier() -> (SimdTier, bool) {
    host_cpu_config()
        .map(|config| (config.enabled.simd_tier, true))
        .unwrap_or_else(|error| {
            let cacheable = !matches!(error, HostCpuConfigError::Unstable(_));
            (detect_profile().best_available_implementation(), cacheable)
        })
}

fn collection_providers() -> CollectionProviders {
    let mut cache = collection_provider_cache()
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());

    if !cache.override_loaded {
        cache.override_loaded = true;
        cache.override_tier = read_simd_tier_override_env();
    }
    let override_tier = cache.override_tier;

    let (simd_tier, cacheable) = if let Some(override_tier) = override_tier {
        (override_tier, true)
    } else if let Some(host_simd_tier) = cache.host_simd_tier {
        (host_simd_tier, true)
    } else {
        let (host_simd_tier, cacheable) = resolve_host_simd_tier();
        if cacheable {
            cache.host_simd_tier = Some(host_simd_tier);
        }
        (host_simd_tier, cacheable)
    };

    if cacheable && cache.provider_simd_tier == Some(simd_tier) {
        if let Some(providers) = cache.providers {
            return providers;
        }
    }

    let providers = providers_for_tier(simd_tier);
    cache.resolutions += 1;
    if cacheable {
        cache.provider_simd_tier = Some(simd_tier);
        cache.providers = Some(providers);
    }
    providers
}

pub(crate) fn active_collection_simd_tier() -> SimdTier {
    collection_providers().simd_tier
}

pub(crate) fn clear_collection_provider_cache() {
    let mut cache = collection_provider_cache()
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    cache.host_simd_tier = None;
    cache.override_loaded = false;
    cache.override_tier = None;
    cache.providers = None;
    cache.provider_simd_tier = None;
    cache.resolutions = 0;
    clear_host_cpu_config_cache();
}

#[cfg(test)]
pub(crate) fn collection_provider_resolution_count_for_tests() -> usize {
    collection_provider_cache()
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .resolutions
}

/// Rust-lane twin of the C runtime's `rt_sorted_value_cmp` static comparator
/// (`src/runtime/runtime_native.c`): identical precedence — unsigned-boxed
/// values compare as u64 (including against tagged ints, with a negative int
/// always losing to any unsigned box), tagged ints precede floats, and every
/// other mixed-type pair compares Equal. Two TEXT values compare
/// byte-lexicographically over their UTF-8 bytes (= codepoint order), the
/// interpreter's `(Value::Str(a), Value::Str(b)) => a.cmp(b)` arm in
/// `interpreter_method/collections.rs`; before this arm every text pair
/// compared Equal, so `sort`/`sorted` on `[text]` were silent no-ops under
/// the JIT. Used by `scalar_array_sort` below, exactly as the C static helper
/// is used by `rt_array_sort`/`rt_array_sorted`.
#[inline]
fn rt_sorted_value_cmp(a: &RuntimeValue, b: &RuntimeValue) -> Ordering {
    if let (Some(left), Some(right)) = (sorted_text_bytes(*a), sorted_text_bytes(*b)) {
        return left.cmp(right);
    }
    match (a.as_heap_u64(), b.as_heap_u64()) {
        (Some(left), Some(right)) => return left.cmp(&right),
        (Some(_), None) if b.is_int() && b.as_int() < 0 => return Ordering::Greater,
        (Some(left), None) if b.is_int() => return left.cmp(&(b.as_int() as u64)),
        (None, Some(_)) if a.is_int() && a.as_int() < 0 => return Ordering::Less,
        (None, Some(right)) if a.is_int() => return (a.as_int() as u64).cmp(&right),
        _ => {}
    }
    match (a.is_int(), b.is_int(), a.is_float(), b.is_float()) {
        (true, true, _, _) => a.as_int().cmp(&b.as_int()),
        (_, _, true, true) => a.as_float().partial_cmp(&b.as_float()).unwrap_or(Ordering::Equal),
        (true, false, _, true) => Ordering::Less,
        (false, true, true, _) => Ordering::Greater,
        _ => Ordering::Equal,
    }
}

/// The UTF-8 bytes of a text value, or `None` for any other value.
fn sorted_text_bytes<'a>(value: RuntimeValue) -> Option<&'a [u8]> {
    let len = rt_string_len(value);
    if len < 0 {
        return None;
    }
    let data = rt_string_data(value);
    if len == 0 || data.is_null() {
        return Some(&[]);
    }
    Some(unsafe { std::slice::from_raw_parts(data, len as usize) })
}

fn scalar_array_sort(values: &mut [RuntimeValue]) {
    if sorted_value_order_is_total(values) {
        values.sort_by(rt_sorted_value_cmp);
    } else {
        stable_merge_sort(values, rt_sorted_value_cmp);
    }
}

/// True when `rt_sorted_value_cmp` is a total order on `values`: all text,
/// all integers, or all floats with no NaN. Then `sort_by` (faster, and as
/// stable as the merge) cannot panic.
fn sorted_value_order_is_total(values: &[RuntimeValue]) -> bool {
    let kind = |value: &RuntimeValue| {
        if value.is_int() || value.as_heap_u64().is_some() {
            Some(0)
        } else if value.is_float() {
            (!value.as_float().is_nan()).then_some(1)
        } else if sorted_text_bytes(*value).is_some() {
            Some(2)
        } else {
            None
        }
    };
    let Some(first) = values.first().map(kind) else {
        return true;
    };
    first.is_some() && values.iter().all(|value| kind(value) == first)
}

/// Stable bottom-up merge sort, the twin of the C runtime's `rt_array_sorted`
/// merge (`src/runtime/runtime_native.c`). `rt_sorted_value_cmp` is not a
/// total order (NaN and values of different kinds compare equal), on purpose
/// for C parity; `slice::sort_by` panics on such an order, and that panic at
/// an `extern "C"` edge aborts the process. A merge only ever asks "is the
/// right element smaller", so any comparator gives some permutation.
fn stable_merge_sort<T: Copy>(values: &mut [T], mut cmp: impl FnMut(&T, &T) -> Ordering) {
    let n = values.len();
    if n < 2 {
        return;
    }
    let mut scratch = values.to_vec();
    let mut width = 1;
    // `in_values`: the current run layout lives in `values`, else in `scratch`.
    let mut in_values = true;
    while width < n {
        let (src, dst): (&[T], &mut [T]) = if in_values {
            (&*values, &mut scratch[..])
        } else {
            (&scratch[..], &mut *values)
        };
        let mut left = 0;
        while left < n {
            let middle = (left + width).min(n);
            let right = (middle + width).min(n);
            let (mut i, mut j, mut out) = (left, middle, left);
            while i < middle && j < right {
                if cmp(&src[i], &src[j]) != Ordering::Greater {
                    dst[out] = src[i];
                    i += 1;
                } else {
                    dst[out] = src[j];
                    j += 1;
                }
                out += 1;
            }
            dst[out..out + (middle - i)].copy_from_slice(&src[i..middle]);
            out += middle - i;
            dst[out..out + (right - j)].copy_from_slice(&src[j..right]);
            left = right;
        }
        in_values = !in_values;
        width *= 2;
    }
    if !in_values {
        values.copy_from_slice(&scratch);
    }
}

/// Sort for a thread running sandboxed code (`sandbox_exit::thread_armed`): the
/// same order, with a deadline poll every `POLL_INTERVAL` comparisons. `cmp`
/// must be a total order on `values` (`slice::sort_by` panics otherwise).
fn sandbox_polled_sort<T>(values: &mut [T], mut cmp: impl FnMut(&T, &T) -> Ordering) {
    let mut poller = crate::sandbox_exit::Poller::new();
    values.sort_by(|a, b| {
        poller.tick();
        cmp(a, b)
    });
}

/// Rust-lane twin of the C runtime's `rt_sorted_byte_cmp` static comparator
/// (`src/runtime/runtime_native.c`): plain ascending `u8` order. Used by
/// `rt_array_sort`'s byte-packed branch below, matching C's `qsort` over the
/// same buffer.
#[inline]
fn rt_sorted_byte_cmp(a: &u8, b: &u8) -> Ordering {
    a.cmp(b)
}

/// Rust-lane twin of the C runtime's `rt_sorted_u64_cmp` static comparator
/// (`src/runtime/runtime_native.c`): plain ascending `u64` order. Used by
/// `rt_array_sort`'s u64-packed branch below, matching C's `qsort` over the
/// same buffer.
#[inline]
fn rt_sorted_u64_cmp(a: &u64, b: &u64) -> Ordering {
    a.cmp(b)
}

fn avx2_byte_split_ranges(haystack: &str, delimiter: &str) -> Vec<(usize, usize)> {
    byte_split_ranges_for_tier(SimdTier::X86_64Avx2, haystack, delimiter)
}

fn avx512_byte_split_ranges(haystack: &str, delimiter: &str) -> Vec<(usize, usize)> {
    byte_split_ranges_for_tier(SimdTier::X86_64Avx512, haystack, delimiter)
}

fn neon_byte_split_ranges(haystack: &str, delimiter: &str) -> Vec<(usize, usize)> {
    byte_split_ranges_for_tier(SimdTier::Aarch64Neon, haystack, delimiter)
}

// ============================================================================
// Heap-allocated collection structures
// ============================================================================

/// Sentinel stored in [`RuntimeString::cp_len`] meaning "not computed yet".
pub(crate) const STRING_CP_LEN_UNCOMPUTED: i64 = -1;

/// A heap-allocated string
#[repr(C)]
pub struct RuntimeString {
    pub header: HeapHeader,
    /// Length in bytes
    pub len: u64,
    /// Cached hash value
    pub hash: u64,
    /// Cached Unicode scalar (code point) count, or `STRING_CP_LEN_UNCOMPUTED` (`-1`).
    /// Computed lazily on first `rt_string_char_count` / `rt_len` / `rt_slice`
    /// so repeated `.len()` calls on non-ASCII text stay O(1).
    pub cp_len: std::sync::atomic::AtomicI64,
    // Followed by UTF-8 bytes (flexible array member)
}

impl RuntimeString {
    /// Get the string data as a byte slice
    ///
    /// # Safety
    /// The caller must ensure the RuntimeString was properly allocated
    /// with the correct length.
    pub unsafe fn as_bytes(&self) -> &[u8] {
        let data_ptr = (self as *const Self).add(1) as *const u8;
        std::slice::from_raw_parts(data_ptr, self.len as usize)
    }

    /// Get the string data as a str.
    ///
    /// Runtime text can be byte-sliced (`"h\u{e9}llo".slice(2, 3)`), so the
    /// buffer is validated: invalid UTF-8 yields its longest valid prefix
    /// instead of an unchecked `&str` (undefined behaviour) or a panic.
    ///
    /// # Safety
    /// The caller must ensure the RuntimeString was properly allocated.
    pub unsafe fn as_str(&self) -> &str {
        utf8_valid_prefix(self.as_bytes())
    }
}

/// Longest valid UTF-8 prefix of `bytes` (all of it when it is valid text).
/// Never panics and never builds a `&str` over invalid bytes.
pub(crate) fn utf8_valid_prefix(bytes: &[u8]) -> &str {
    match std::str::from_utf8(bytes) {
        Ok(s) => s,
        Err(e) => match std::str::from_utf8(&bytes[..e.valid_up_to()]) {
            Ok(s) => s,
            Err(_) => "",
        },
    }
}

/// Allocate a RuntimeString with given length (no data copied).
/// Always `Some`: a failed allocation stops the process.
/// # Safety
/// The caller must initialize the string data and hash.
pub(crate) unsafe fn alloc_runtime_string(len: u64) -> Option<*mut RuntimeString> {
    let layout = crate::sandbox_exit::checked_layout(std::mem::size_of::<RuntimeString>().checked_add(len as usize), 8);
    let size = layout.size();
    let ptr = crate::oom::alloc("text", layout) as *mut RuntimeString;
    (*ptr).header = HeapHeader::new(HeapObjectType::String, size as u32);
    (*ptr).len = len;
    std::ptr::addr_of_mut!((*ptr).cp_len).write(std::sync::atomic::AtomicI64::new(STRING_CP_LEN_UNCOMPUTED));
    Some(ptr)
}

/// Marks a heap string owned by a process-wide cache (`SHORT_STRING_CACHE` or
/// `STRING_LITERAL_INTERN`). Those objects are handed out repeatedly to
/// unrelated callers, so freeing one corrupts every other holder;
/// `rt_string_free` refuses them.
///
/// Parity note: this is the Rust twin of `RT_CORE_STRING_FLAG_SHARED` in
/// src/runtime/runtime_native.c, and like it the bit lives in the existing
/// `reserved` padding field (`HeapHeader::reserved`), so no layout changes.
pub(crate) const RT_STRING_FLAG_SHARED: u16 = 1;

/// Set once a string has been proven to contain no byte >= 0x80. Positive-only:
/// set means proven ASCII, unset means unknown (never "proven non-ASCII"), so a
/// stale-miss can only cost a rescan. Sound because Simple strings are immutable.
pub(crate) const RT_STRING_FLAG_ASCII: u16 = 1 << 1;

/// Set `RT_STRING_FLAG_SHARED` on a cache-owned string. No-op for NIL (an
/// allocation failure) or a non-heap value.
fn mark_string_shared(value: RuntimeValue) {
    if !value.is_heap() {
        return;
    }
    let ptr = value.as_heap_ptr();
    if ptr.is_null() {
        return;
    }
    unsafe {
        (*ptr).reserved |= RT_STRING_FLAG_SHARED;
    }
}

static SHORT_STRING_CACHE: OnceLock<[RuntimeValue; 257]> = OnceLock::new();

fn rt_string_new_uncached_untracked(bytes: *const u8, len: u64) -> RuntimeValue {
    unsafe {
        let Some(ptr) = alloc_runtime_string(len) else {
            return RuntimeValue::NIL;
        };

        if len > 0 {
            let data_ptr = ptr.add(1) as *mut u8;
            std::ptr::copy_nonoverlapping(bytes, data_ptr, len as usize);
        }
        // Hash lazily: see STRING_HASH_UNCOMPUTED.
        (*ptr).hash = STRING_HASH_UNCOMPUTED;

        RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader)
    }
}

fn rt_string_new_uncached(bytes: *const u8, len: u64) -> RuntimeValue {
    track_transient_heap(rt_string_new_uncached_untracked(bytes, len))
}

fn short_string_cache() -> &'static [RuntimeValue; 257] {
    SHORT_STRING_CACHE.get_or_init(|| {
        std::array::from_fn(|index| {
            let value = if index == 0 {
                rt_string_new_uncached_untracked(std::ptr::null(), 0)
            } else {
                let byte = [(index - 1) as u8];
                rt_string_new_uncached_untracked(byte.as_ptr(), 1)
            };
            // Process-wide, handed to every len<=1 caller: never freeable.
            mark_string_shared(value);
            value
        })
    })
}

pub(crate) fn reregister_short_string_cache() {
    if let Some(cache) = SHORT_STRING_CACHE.get() {
        for value in cache {
            register_heap_ptr(value.as_heap_ptr());
        }
    }
}

/// A heap-allocated array.
///
/// The element storage lives in a SEPARATE heap allocation referenced by
/// `data`. This matters for `rt_array_push_grow`: when the backing buffer
/// needs to grow, only the element buffer is reallocated (and may move),
/// while the `RuntimeArray` header stays at a stable address. Caller-side
/// SSA values that hold the array pointer therefore remain valid across
/// growths. See the 2026-04-13 codegen bug fix in native_mcp_servers.md:
/// previously the data was laid out inline after the header and `realloc`
/// could move the whole allocation, leaving every caller holding a dangling
/// pointer — that silently corrupted every growable array in native builds.
#[repr(C)]
pub struct RuntimeArray {
    pub header: HeapHeader,
    /// Number of elements
    pub len: u64,
    /// Capacity (allocated slots in `data`)
    pub capacity: u64,
    /// Pointer to the element buffer (separate allocation).
    pub data: *mut RuntimeValue,
}

impl RuntimeArray {
    #[inline]
    pub fn is_byte_packed(&self) -> bool {
        self.header.gc_flags & gc_flags::BYTE_PACKED != 0
    }

    #[inline]
    pub fn is_u64_packed(&self) -> bool {
        self.header.gc_flags & gc_flags::U64_PACKED != 0
    }

    /// True when `data` holds raw doubles (see `gc_flags::F64_PACKED`); such an
    /// array also reports `is_u64_packed()`.
    #[inline]
    pub fn is_f64_packed(&self) -> bool {
        self.header.gc_flags & gc_flags::F64_PACKED != 0
    }

    /// Word-packed integers: `is_u64_packed()` minus the packed `[f64]` lane.
    #[inline]
    pub fn is_int_word_packed(&self) -> bool {
        self.header.gc_flags & (gc_flags::U64_PACKED | gc_flags::F64_PACKED) == gc_flags::U64_PACKED
    }

    /// Raw double `i` of a packed `[f64]` array (caller guarantees the flag
    /// and `i < len`).
    ///
    /// # Safety
    /// The caller must ensure the RuntimeArray was properly allocated.
    #[inline]
    pub unsafe fn f64_at(&self, i: usize) -> f64 {
        *(self.data as *const f64).add(i)
    }

    /// The raw doubles of a packed `[f64]` array, for allocation-free scans;
    /// None for any other array.
    ///
    /// # Safety
    /// The caller must ensure the RuntimeArray was properly allocated.
    unsafe fn packed_f64s(&self) -> Option<&[f64]> {
        if !self.is_f64_packed() {
            return None;
        }
        let len = self.len as usize;
        Some(if self.data.is_null() || len == 0 { &[][..] } else { std::slice::from_raw_parts(self.data as *const f64, len) })
    }

    /// The elements as tagged values: borrowed for a tagged array, freshly
    /// boxed floats for a packed `[f64]` one, so one scan serves both and
    /// gives the boxed array's answer. Not for BYTES / integer-word arrays.
    ///
    /// # Safety
    /// The caller must ensure the RuntimeArray was properly allocated.
    pub unsafe fn tagged_view(&self) -> std::borrow::Cow<'_, [RuntimeValue]> {
        if self.is_f64_packed() {
            std::borrow::Cow::Owned(self.elements().collect())
        } else {
            std::borrow::Cow::Borrowed(self.as_slice())
        }
    }

    /// True for a tagged array that a typed signed-word store packed in place
    /// (see `gc_flags::LAZY_WORDS`).
    #[inline]
    pub fn is_lazy_words(&self) -> bool {
        self.header.gc_flags & gc_flags::LAZY_WORDS != 0
    }

    /// Get the elements as a slice
    ///
    /// # Safety
    /// The caller must ensure the RuntimeArray was properly allocated.
    pub unsafe fn as_slice(&self) -> &[RuntimeValue] {
        if self.data.is_null() {
            return &[];
        }
        std::slice::from_raw_parts(self.data, self.len as usize)
    }

    /// Convert a raw word from a word-packed array into a tagged RuntimeValue.
    /// A `LAZY_WORDS` array came from `[i64]` (signed words); every other
    /// integer word-packed array is `[u64]` (unsigned words, so `>= 2^60`
    /// stays a lossless `HeapUInt` instead of wrapping negative).
    #[inline]
    fn word_to_value(&self, word: u64) -> RuntimeValue {
        if self.is_lazy_words() {
            RuntimeValue::from_int(word as i64)
        } else {
            encode_unpacked_u64_slot(word as i64)
        }
    }

    /// Element `i` (caller guarantees `i < len`) as a tagged RuntimeValue,
    /// exactly as `rt_array_get` hands it out. A BYTES (`[u8]`) or U64_PACKED
    /// (`[u64]`) array holds RAW 1-/8-byte elements, which `as_slice()` would
    /// read as 8-byte tagged slots (past a byte buffer); they are read at
    /// their own width (byte-order independent) and tagged with `from_int`
    /// (or `from_u64` for unsigned words >= 2^60).
    ///
    /// # Safety
    /// The caller must ensure the RuntimeArray was properly allocated and
    /// `i < len`.
    #[inline]
    pub unsafe fn element_at(&self, i: usize) -> RuntimeValue {
        if self.is_byte_packed() {
            return RuntimeValue::from_int(*(self.data as *const u8).add(i) as i64);
        }
        if self.is_f64_packed() {
            return RuntimeValue::from_float(self.f64_at(i));
        }
        if self.is_u64_packed() {
            return self.word_to_value(*(self.data as *const u64).add(i));
        }
        *self.data.add(i)
    }

    /// Lazy per-index iterator over `element_at`: nothing is materialised, and
    /// an early `return`/`break` stops reading.
    ///
    /// # Safety
    /// The caller must ensure the RuntimeArray was properly allocated and
    /// stays alive and unmodified while iterating.
    pub unsafe fn elements(&self) -> ArrayElements<'_> {
        let len = if self.data.is_null() { 0 } else { self.len as usize };
        ArrayElements { array: self, front: 0, back: len }
    }

    /// The raw elements of a packed array, widened to u64, for allocation-free
    /// scans; None for a generic (tagged-slot) array.
    ///
    /// # Safety
    /// The caller must ensure the RuntimeArray was properly allocated.
    unsafe fn packed_words(&self) -> Option<PackedWords<'_>> {
        let len = self.len as usize;
        if self.is_byte_packed() {
            let bytes = if self.data.is_null() || len == 0 { &[][..] } else { std::slice::from_raw_parts(self.data as *const u8, len) };
            return Some(PackedWords::Bytes(bytes));
        }
        if self.is_int_word_packed() {
            let words = if self.data.is_null() || len == 0 { &[][..] } else { std::slice::from_raw_parts(self.data as *const u64, len) };
            return Some(PackedWords::Words(words));
        }
        // A packed `[f64]` array is not an integer scan: callers go on to
        // `tagged_view()`.
        None
    }

    /// Get the elements as a mutable slice
    ///
    /// # Safety
    /// The caller must ensure the RuntimeArray was properly allocated.
    pub unsafe fn as_mut_slice(&mut self) -> &mut [RuntimeValue] {
        if self.data.is_null() {
            return &mut [];
        }
        std::slice::from_raw_parts_mut(self.data, self.len as usize)
    }

    /// Pointer to the element buffer (returns null if not allocated).
    #[inline]
    pub fn data_ptr(&self) -> *mut RuntimeValue {
        self.data
    }
}

/// Widen a Simple `[u32]`/`[i64]` word array into little-endian bytes, four per
/// element.
///
/// The counterpart of `byte_array_bytes` for payloads that are words rather
/// than bytes. `byte_array_bytes` masks every element with `0xff`, so a caller
/// holding `u32` data has to explode each word into four array stores on the
/// Simple side before it can hand the payload over; this reads the words
/// directly. A byte-packed array is rejected (`None`) rather than reinterpreted
/// -- its elements are bytes, and silently regrouping them four at a time would
/// be a different payload, not a widening.
///
/// Signed elements are taken as their two's-complement `u32`; anything outside
/// `-2^31 ..= u32::MAX` is rejected rather than truncated.
pub(crate) fn word_array_le_bytes(value: RuntimeValue) -> Option<Vec<u8>> {
    let array = get_typed_ptr::<RuntimeArray>(value, HeapObjectType::Array)?;
    let array = unsafe { &*array };
    if array.len > array.capacity || array.data.is_null() || array.is_byte_packed() {
        return None;
    }
    let len = usize::try_from(array.len).ok()?;
    let mut bytes = Vec::with_capacity(len * 4);
    for element in unsafe { array.as_slice() } {
        if !element.is_int() {
            return None;
        }
        let raw = element.as_int();
        let widened = if raw < 0 {
            if raw < i64::from(i32::MIN) {
                return None;
            }
            (raw as i32) as u32
        } else {
            u32::try_from(raw).ok()?
        };
        bytes.extend_from_slice(&widened.to_le_bytes());
    }
    Some(bytes)
}

/// Validate a `RuntimeValue` as a live registered `RuntimeArray` (either
/// `TAG_HEAP`-tagged or an untagged native C-owned `SplArray*` pointer when
/// the C runtime's external heap checker is installed), leaving packed layouts
/// unpacked.
#[inline]
fn registered_array_ptr_packed(value: RuntimeValue) -> Option<*const RuntimeArray> {
    if let Some(ptr) = get_typed_ptr_packed::<RuntimeArray>(value, HeapObjectType::Array) {
        return Some(ptr);
    }
    let raw = value.to_raw();
    if raw != 0 && raw & super::tags::TAG_MASK == 0 {
        let tagged = RuntimeValue::from_raw(raw | super::tags::TAG_HEAP);
        return get_typed_ptr_packed::<RuntimeArray>(tagged, HeapObjectType::Array);
    }
    None
}

/// Copy bytes from either native representation of Simple `[u8]`.
///
/// Handles Rust-owned arrays (byte-packed, u64-packed, boxed) directly and
/// falls back to the C owner's bytes-basis / validated-copy accessors in a
/// mixed link when no external heap checker is installed.
pub(crate) fn byte_array_bytes(value: RuntimeValue) -> Option<Vec<u8>> {
    if let Some(array) = registered_array_ptr_packed(value) {
        let array = unsafe { &*array };
        if array.len > array.capacity {
            return None;
        }
        let len = usize::try_from(array.len).ok()?;
        if len == 0 {
            return Some(Vec::new());
        }
        if array.data.is_null() {
            return None;
        }
        if array.is_byte_packed() {
            return Some(unsafe { std::slice::from_raw_parts(array.data.cast::<u8>(), len) }.to_vec());
        }
        if array.is_f64_packed() {
            return None;
        }
        if array.is_u64_packed() {
            let words = unsafe { std::slice::from_raw_parts(array.data.cast::<u64>(), len) };
            return Some(words.iter().map(|&word| (word & 0xff) as u8).collect());
        }
        return unsafe { array.as_slice() }
            .iter()
            .map(|value| value.is_int().then(|| (value.as_int() & 0xff) as u8))
            .collect();
    }
    let raw = value.to_raw() as i64;
    if let Ok(len) = usize::try_from(rt_array_bytes_basis_len(raw)) {
        if len == 0 {
            return Some(Vec::new());
        }
        let bytes = rt_array_bytes_basis_ptr(raw) as *const u8;
        if bytes.is_null() {
            return None;
        }
        return Some(unsafe { std::slice::from_raw_parts(bytes, len) }.to_vec());
    }
    if let Ok(len) = usize::try_from(rt_array_bytes_validate(raw)) {
        if len == 0 {
            return Some(Vec::new());
        }
        let mut out = vec![0u8; len];
        let copied = unsafe { rt_array_bytes_copy_checked(raw, out.as_mut_ptr(), len as i64) };
        return (copied == len as i64).then_some(out);
    }
    None
}

/// Raw bytes of a `[u8]` that is stored in the PACKED representation, or
/// `None` for any other array (boxed-element arrays, non-arrays, corrupt
/// headers).
///
/// Unlike `byte_array_bytes` this never touches the boxed-element path, so it
/// cannot mask an out-of-range element into a byte: a packed array's elements
/// are `u8` by construction. That makes it usable as a fast path by callers
/// whose contract REJECTS out-of-range elements (`rt_bytes_to_text`) — for a
/// packed array the rejection can never fire, so skipping the per-element
/// check is behaviour-preserving rather than a relaxation.
pub(crate) fn packed_byte_array_bytes(value: RuntimeValue) -> Option<Vec<u8>> {
    let array = get_typed_ptr::<RuntimeArray>(value, HeapObjectType::Array)?;
    let array = unsafe { &*array };
    if array.len > array.capacity || array.data.is_null() || !array.is_byte_packed() {
        return None;
    }
    let len = usize::try_from(array.len).ok()?;
    Some(unsafe { std::slice::from_raw_parts(array.data.cast::<u8>(), len) }.to_vec())
}

/// See `RuntimeArray::elements`.
pub struct ArrayElements<'a> {
    array: &'a RuntimeArray,
    front: usize,
    back: usize,
}

impl Iterator for ArrayElements<'_> {
    type Item = RuntimeValue;
    #[inline]
    fn next(&mut self) -> Option<RuntimeValue> {
        if self.front >= self.back {
            return None;
        }
        let value = unsafe { self.array.element_at(self.front) };
        self.front += 1;
        Some(value)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.back - self.front;
        (n, Some(n))
    }
}

impl DoubleEndedIterator for ArrayElements<'_> {
    #[inline]
    fn next_back(&mut self) -> Option<RuntimeValue> {
        if self.front >= self.back {
            return None;
        }
        self.back -= 1;
        Some(unsafe { self.array.element_at(self.back) })
    }
}

impl ExactSizeIterator for ArrayElements<'_> {}

/// Raw elements of a packed array (see `RuntimeArray::packed_words`).
enum PackedWords<'a> {
    Bytes(&'a [u8]),
    Words(&'a [u64]),
}

impl PackedWords<'_> {
    /// First (or, with `rev`, last) position of the raw element `want`.
    fn position(&self, want: u64, rev: bool) -> Option<usize> {
        match (self, rev) {
            (PackedWords::Bytes(b), false) => b.iter().position(|&x| x as u64 == want),
            (PackedWords::Bytes(b), true) => b.iter().rposition(|&x| x as u64 == want),
            (PackedWords::Words(w), false) => w.iter().position(|&x| x == want),
            (PackedWords::Words(w), true) => w.iter().rposition(|&x| x == want),
        }
    }
    fn count(&self, want: u64) -> usize {
        match self {
            PackedWords::Bytes(b) => b.iter().filter(|&&x| x as u64 == want).count(),
            PackedWords::Words(w) => w.iter().filter(|&&x| x == want).count(),
        }
    }
    /// Wrapping i64 total of the elements.
    fn sum(&self) -> i64 {
        match self {
            PackedWords::Bytes(b) => b.iter().fold(0i64, |acc, &x| acc.wrapping_add(x as i64)),
            PackedWords::Words(w) => w.iter().fold(0i64, |acc, &x| acc.wrapping_add(x as i64)),
        }
    }
    fn all_nonzero(&self) -> bool {
        match self {
            PackedWords::Bytes(b) => b.iter().all(|&x| x != 0),
            PackedWords::Words(w) => w.iter().all(|&x| x != 0),
        }
    }
    fn any_nonzero(&self) -> bool {
        match self {
            PackedWords::Bytes(b) => b.iter().any(|&x| x != 0),
            PackedWords::Words(w) => w.iter().any(|&x| x != 0),
        }
    }
    /// The raw element a needle names, decoded once: a packed word is handed
    /// out as `from_int(word as i64)`, so an inline int, a wide `HeapInt` or a
    /// `HeapUInt` all name the word with the same bits (twin of the C
    /// `rt_array_index_of` packed arm). None: the needle cannot be an element.
    fn needle(&self, value: RuntimeValue) -> Option<u64> {
        let bits = if let Some(u) = value.as_heap_u64() {
            u
        } else if value.is_int() {
            value.as_int() as u64
        } else if let Some(i) = value.as_heap_i64() {
            i as u64
        } else {
            return None;
        };
        match self {
            PackedWords::Bytes(_) if bits > 0xFF => None,
            _ => Some(bits),
        }
    }
}

/// Bytes of a `[u8]` under the exact contract of `0..=255` integer elements
/// (`None` = rejected), read through ONE validated borrow instead of a
/// registry-checked call per byte.
///
/// The outer `None` means "not registered with Rust / external heap checker"
/// so the caller asks the C owner via `rt_array_bytes_basis_*` /
/// `rt_array_bytes_validate` in a mixed link. Packed byte arrays are `u8` by
/// construction; u64-packed integer arrays read raw `u64` words directly
/// (never decoding raw words as tagged ints); f64-packed arrays are rejected;
/// boxed-element arrays check `is_int()` and `0..=255`.
pub(crate) fn checked_byte_array_bytes(value: RuntimeValue) -> Option<Option<Vec<u8>>> {
    let array = registered_array_ptr_packed(value)?;
    let array = unsafe { &*array };
    if array.len > array.capacity {
        return Some(None);
    }
    let Ok(len) = usize::try_from(array.len) else {
        return Some(None);
    };
    if len == 0 {
        return Some(Some(Vec::new()));
    }
    if array.data.is_null() {
        return Some(None);
    }
    if array.is_byte_packed() {
        return Some(Some(
            unsafe { std::slice::from_raw_parts(array.data.cast::<u8>(), len) }.to_vec(),
        ));
    }
    if array.is_f64_packed() {
        return Some(None);
    }
    if array.is_u64_packed() {
        let words = unsafe { std::slice::from_raw_parts(array.data.cast::<u64>(), len) };
        let mut out = Vec::with_capacity(len);
        for &word in words {
            if word > 255 {
                return Some(None);
            }
            out.push(word as u8);
        }
        return Some(Some(out));
    }
    let mut out = Vec::with_capacity(len);
    for value in unsafe { array.as_slice() } {
        if !value.is_int() {
            return Some(None);
        }
        let byte = value.as_int();
        if !(0..=255).contains(&byte) {
            return Some(None);
        }
        out.push(byte as u8);
    }
    Some(Some(out))
}

/// Bytes of a `[u8]`, or `None` when `data` is not an array of byte values.
///
/// In a mixed link the C runtime owns the arrays: when `checked_byte_array_bytes`
/// does not recognize `data` (no external heap checker), the owner is asked
/// through `rt_array_bytes_basis_len`/`_ptr` (packed byte span) and then
/// `rt_array_bytes_validate`/`rt_array_bytes_copy_checked` (boxed byte arrays;
/// C refuses u64-packed/f64-packed/non-arrays with `-22`). We never fall back
/// to decoding `rt_array_get` as a tagged int, because C's `rt_array_get`
/// returns raw words for both byte-packed and u64-packed arrays.
pub(crate) fn runtime_byte_array_to_vec(data: RuntimeValue) -> Option<Vec<u8>> {
    if let Some(decided) = checked_byte_array_bytes(data) {
        return decided;
    }
    let raw = data.to_raw() as i64;
    // -1 means "not byte-packed": a boxed or word-packed array, or no array.
    if let Ok(len) = usize::try_from(rt_array_bytes_basis_len(raw)) {
        if len == 0 {
            return Some(Vec::new());
        }
        let bytes = rt_array_bytes_basis_ptr(raw) as *const u8;
        if bytes.is_null() {
            return None;
        }
        return Some(unsafe { std::slice::from_raw_parts(bytes, len) }.to_vec());
    }
    if let Ok(len) = usize::try_from(rt_array_bytes_validate(raw)) {
        if len == 0 {
            return Some(Vec::new());
        }
        let mut out = vec![0u8; len];
        let copied = unsafe { rt_array_bytes_copy_checked(raw, out.as_mut_ptr(), len as i64) };
        return (copied == len as i64).then_some(out);
    }
    // Nil reads as an empty array; any other value must be an owned byte array.
    if data.to_raw() & !7 == 0 {
        return Some(Vec::new());
    }
    None
}

/// Whether the runtime that owns the arrays knows `data` as one. The length
/// alone does not tell: C's `rt_array_len` answers 0 for a value that is none.
pub(crate) fn is_owned_array(data: RuntimeValue) -> bool {
    get_typed_ptr_packed::<RuntimeArray>(data, HeapObjectType::Array).is_some()
        || rt_array_len(data) > 0
        || rt_array_bytes_basis_len(data.to_raw() as i64) >= 0
        || rt_array_data_ptr(data) != 0
}

/// Write bytes into either native representation of Simple `[u8]`.
pub(crate) fn byte_array_write(value: RuntimeValue, bytes: &[u8]) -> bool {
    let Some(array) = get_typed_ptr_mut::<RuntimeArray>(value, HeapObjectType::Array) else {
        return false;
    };
    let array = unsafe { &mut *array };
    if array.len > array.capacity || array.data.is_null() || bytes.len() > array.len as usize || array.is_f64_packed() {
        return false;
    }
    if array.is_byte_packed() {
        unsafe { std::slice::from_raw_parts_mut(array.data.cast::<u8>(), bytes.len()) }.copy_from_slice(bytes);
    } else {
        for (slot, byte) in unsafe { array.as_mut_slice() }.iter_mut().zip(bytes) {
            *slot = RuntimeValue::from_int(*byte as i64);
        }
    }
    true
}

/// Validate either runtime representation of `[u8]` and return its length.
/// This is the Rust-owned provider used by the C owned-process adapter when
/// runtime_native.c is deliberately absent from the Rust seed composition.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_bytes_validate(raw: i64) -> i64 {
    let value = RuntimeValue(raw as u64);
    let Some(array) = get_typed_ptr_packed::<RuntimeArray>(value, HeapObjectType::Array) else {
        return -22;
    };
    let array = unsafe { &*array };
    if array.len > array.capacity
        || array.len > i64::MAX as u64
        || array.is_u64_packed()
        || (array.len > 0 && array.data.is_null())
    {
        return -22;
    }
    if !array.is_byte_packed() {
        for item in unsafe { array.as_slice() } {
            if !item.is_int() {
                return -22;
            }
            let byte = item.as_int();
            if !(0..=255).contains(&byte) {
                return -22;
            }
        }
    }
    array.len as i64
}

/// Copy a validated `[u8]` into caller-owned storage without truncation.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_array_bytes_copy_checked(raw: i64, out: *mut u8, capacity: i64) -> i64 {
    let length = rt_array_bytes_validate(raw);
    if length < 0 || capacity < length || (length > 0 && out.is_null()) {
        return -22;
    }
    let value = RuntimeValue(raw as u64);
    let array = &*get_typed_ptr::<RuntimeArray>(value, HeapObjectType::Array).expect("validated array");
    if array.is_byte_packed() {
        std::ptr::copy_nonoverlapping(array.data.cast::<u8>(), out, length as usize);
    } else {
        for (index, item) in array.as_slice().iter().enumerate() {
            *out.add(index) = item.as_int() as u8;
        }
    }
    length
}

/// Bytes-basis length (Rust twin of runtime_native.c): the logical byte count
/// of a byte-packed `[u8]`, or -1 when the backing is not a contiguous byte span.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_bytes_basis_len(raw: i64) -> i64 {
    let Some(array) = get_typed_ptr::<RuntimeArray>(RuntimeValue(raw as u64), HeapObjectType::Array) else {
        return -1;
    };
    let array = unsafe { &*array };
    if !array.is_byte_packed() || array.len > i64::MAX as u64 {
        return -1;
    }
    array.len as i64
}

/// Bytes-basis address (Rust twin of runtime_native.c): the data pointer of a
/// byte-packed `[u8]`, or 0 for non-packed or unallocated storage.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_bytes_basis_ptr(raw: i64) -> i64 {
    let Some(array) = get_typed_ptr::<RuntimeArray>(RuntimeValue(raw as u64), HeapObjectType::Array) else {
        return 0;
    };
    let array = unsafe { &*array };
    if !array.is_byte_packed() || array.data.is_null() {
        return 0;
    }
    array.data as i64
}

/// Layout used for the element storage of a `RuntimeArray` with the given
/// capacity. Capacity 0 is treated as 1 to satisfy the allocator's min-size
/// requirement.
fn array_data_layout(capacity: u64) -> std::alloc::Layout {
    let cap = capacity.max(1) as usize;
    // A guest-chosen capacity: an overflowing size is a memory trap in the
    // sandbox, never a wrapped (short) buffer.
    crate::sandbox_exit::checked_layout(
        cap.checked_mul(std::mem::size_of::<RuntimeValue>()),
        std::mem::align_of::<RuntimeValue>(),
    )
}

/// Byte-packed element buffers are 8-aligned by contract: the hoisted-loop
/// `[u8]` read tags bit 0 of the data pointer with the slot layout (see
/// `rt_typed_bytes_u8_data_at`), so bit 0 of a real data pointer must be 0.
/// Every alloc/realloc/dealloc of a packed buffer goes through this layout.
const BYTE_ARRAY_DATA_ALIGN: usize = 8;

fn byte_array_data_layout(capacity: u64) -> std::alloc::Layout {
    let cap = capacity.max(1) as usize;
    crate::sandbox_exit::checked_layout(Some(cap), BYTE_ARRAY_DATA_ALIGN)
}

/// Aux-byte accounting for an array element-buffer replacement (grow path).
/// `old_data` is the PRE-swap buffer pointer: null means no old buffer bytes
/// were ever accounted, so only the new size is added. Relaxed atomics only.
#[inline]
fn note_array_data_swap(old_data: *mut RuntimeValue, old_bytes: usize, new_bytes: usize) {
    if !old_data.is_null() {
        note_aux_free(HeapObjectType::Array as u8, old_bytes as u64);
    }
    note_aux_alloc(HeapObjectType::Array as u8, new_bytes as u64);
}

/// A heap-allocated tuple (fixed-size array)
#[repr(C)]
pub struct RuntimeTuple {
    pub header: HeapHeader,
    /// Number of elements
    pub len: u64,
    // Followed by RuntimeValue elements
}

impl RuntimeTuple {
    /// Get the elements as a slice
    ///
    /// # Safety
    /// The caller must ensure the RuntimeTuple was properly allocated.
    pub unsafe fn as_slice(&self) -> &[RuntimeValue] {
        let data_ptr = (self as *const Self).add(1) as *const RuntimeValue;
        std::slice::from_raw_parts(data_ptr, self.len as usize)
    }
}

// RuntimeDict is in dict.rs module

// ============================================================================
// Array SFFI functions
// ============================================================================

/// Allocate a new array with the given capacity.
/// Minimum capacity is 4 to allow a few pushes before the first grow.
/// The element buffer is allocated separately from the header, so later
/// growths do not move the header — callers' pointers stay valid.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_new(capacity: u64) -> RuntimeValue {
    let capacity = capacity.max(4);
    let header_size = std::mem::size_of::<RuntimeArray>();
    let header_layout = std::alloc::Layout::from_size_align(header_size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc_zeroed("array", header_layout) as *mut RuntimeArray;

        let data_layout = array_data_layout(capacity);
        let data = crate::oom::alloc_zeroed("array", data_layout) as *mut RuntimeValue;
        note_aux_alloc(HeapObjectType::Array as u8, data_layout.size() as u64);

        (*ptr).header = HeapHeader::new(HeapObjectType::Array, header_size as u32);
        (*ptr).len = 0;
        (*ptr).capacity = capacity;
        (*ptr).data = data;

        track_transient_heap(RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader))
    }
}

/// Allocate an array with uninitialized element capacity and length 0.
///
/// This matches `Vec::with_capacity`/`malloc` benchmark semantics: callers must
/// write elements before publishing length or reading slots.
pub(crate) fn rt_array_new_uninit(capacity: u64) -> RuntimeValue {
    let capacity = capacity.max(4);
    let header_size = std::mem::size_of::<RuntimeArray>();
    let header_layout = std::alloc::Layout::from_size_align(header_size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc("array", header_layout) as *mut RuntimeArray;

        let data_layout = array_data_layout(capacity);
        let data = crate::oom::alloc("array", data_layout) as *mut RuntimeValue;
        note_aux_alloc(HeapObjectType::Array as u8, data_layout.size() as u64);

        (*ptr).header = HeapHeader::new(HeapObjectType::Array, header_size as u32);
        (*ptr).len = 0;
        (*ptr).capacity = capacity;
        (*ptr).data = data;

        track_transient_heap(RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader))
    }
}

/// Packed-word array that inherits the signed-word semantics of `lazy_src`
/// (`gc_flags::LAZY_WORDS`), so a copy/slice/concat of a packed `[i64]` is
/// still ordered as signed by the generic consumers.
///
/// `src_flags` are the source array's `gc_flags`: the result also inherits
/// `F64_PACKED`, so a copy of a packed `[f64]` holds doubles under the f64
/// flag, never under the plain word flag.
fn array_new_uninit_u64_like(capacity: u64, src_flags: u8) -> RuntimeValue {
    let array = rt_array_new_uninit_u64(capacity);
    let inherit = src_flags & (gc_flags::LAZY_WORDS | gc_flags::F64_PACKED);
    if inherit != 0 && !array.is_nil() {
        if let Some(ptr) = get_typed_ptr_mut_packed::<RuntimeArray>(array, HeapObjectType::Array) {
            unsafe { (*ptr).header.gc_flags |= inherit };
        }
    }
    array
}

fn rt_array_new_uninit_u64(capacity: u64) -> RuntimeValue {
    let array = rt_array_new_uninit(capacity);
    if array.is_nil() {
        return array;
    }
    let ptr = as_typed_ptr!(mut array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        (*ptr).header.gc_flags |= gc_flags::U64_PACKED;
    }
    array
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_byte_array_new(capacity: u64) -> RuntimeValue {
    let capacity = capacity.max(4);
    let header_size = std::mem::size_of::<RuntimeArray>();
    let header_layout = std::alloc::Layout::from_size_align(header_size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc_zeroed("array", header_layout) as *mut RuntimeArray;

        let data_layout = byte_array_data_layout(capacity);
        let data = crate::oom::alloc_zeroed("array", data_layout) as *mut RuntimeValue;
        debug_assert_eq!(data as usize % BYTE_ARRAY_DATA_ALIGN, 0, "packed byte data must be 8-aligned");
        note_aux_alloc(HeapObjectType::Array as u8, data_layout.size() as u64);

        (*ptr).header = HeapHeader::new(HeapObjectType::Array, header_size as u32);
        (*ptr).header.gc_flags |= gc_flags::BYTE_PACKED;
        (*ptr).len = 0;
        (*ptr).capacity = capacity;
        (*ptr).data = data;

        track_transient_heap(RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader))
    }
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_byte_array_new_len(len: u64) -> RuntimeValue {
    let array = rt_byte_array_new(len);
    if array.is_nil() {
        return array;
    }
    let ptr = as_typed_ptr!(mut array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        (*ptr).len = len;
    }
    array
}

/// Allocate a fresh byte-packed `[u8]` array initialized from `bytes`.
pub(crate) fn array_new_from_packed_bytes(bytes: &[u8]) -> RuntimeValue {
    let array = rt_byte_array_new_len(bytes.len() as u64);
    if array.is_nil() || bytes.is_empty() {
        return array;
    }
    if let Some(ptr) = get_typed_ptr_mut_packed::<RuntimeArray>(array, HeapObjectType::Array) {
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), (*ptr).data as *mut u8, bytes.len());
        }
    }
    array
}

/// Allocate a fresh word-packed (`[u64]` / `[i64]` / `[f64]`) array initialized
/// from raw 64-bit `words` and inherited `LAZY_WORDS`/`F64_PACKED` flags.
pub(crate) fn array_new_from_packed_u64(words: &[u64], flags: u8) -> RuntimeValue {
    let array = array_new_uninit_u64_like(words.len() as u64, flags);
    if array.is_nil() {
        return array;
    }
    if let Some(ptr) = get_typed_ptr_mut_packed::<RuntimeArray>(array, HeapObjectType::Array) {
        unsafe {
            if !words.is_empty() {
                std::ptr::copy_nonoverlapping(words.as_ptr(), (*ptr).data as *mut u64, words.len());
            }
            (*ptr).len = words.len() as u64;
        }
    }
    array
}

/// Construct a packed `[u8]` array directly from an even-length ASCII hex string.
/// Used by MIR lowering for large constant byte-array literals (e.g. SPIR-V blobs)
/// so Cranelift compiles 2 instructions instead of tens of thousands of per-byte pushes.
#[no_mangle]
pub extern "C" fn rt_byte_array_from_hex(hex: RuntimeValue) -> RuntimeValue {
    let str_ptr = as_typed_ptr!(hex, HeapObjectType::String, RuntimeString, RuntimeValue::NIL);
    let src = unsafe {
        let len = (*str_ptr).len as usize;
        let data = (str_ptr as *const u8).add(std::mem::size_of::<RuntimeString>());
        std::slice::from_raw_parts(data, len)
    };
    let byte_len = src.len() / 2;
    let array = rt_byte_array_new_len(byte_len as u64);
    if array.is_nil() || byte_len == 0 {
        return array;
    }
    let arr_ptr = as_typed_ptr!(mut array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    #[inline(always)]
    fn hex_nibble(b: u8) -> u8 {
        match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => 0,
        }
    }
    unsafe {
        let dst = (*arr_ptr).data as *mut u8;
        for i in 0..byte_len {
            *dst.add(i) = (hex_nibble(src[i * 2]) << 4) | hex_nibble(src[i * 2 + 1]);
        }
    }
    array
}

/// Construct a boxed `[i64]`/`[u8]` RuntimeArray whose elements are `RuntimeValue::from_int(b)`
/// decoded from an even-length ASCII hex string. Mirrors `MirInst::ArrayLit` of boxed 0..=255
/// integer literals without emitting 2*N MIR instructions into a single Cranelift basic block.
#[no_mangle]
pub extern "C" fn rt_array_from_hex_bytes(hex: RuntimeValue) -> RuntimeValue {
    let str_ptr = as_typed_ptr!(hex, HeapObjectType::String, RuntimeString, RuntimeValue::NIL);
    let src = unsafe {
        let len = (*str_ptr).len as usize;
        let data = (str_ptr as *const u8).add(std::mem::size_of::<RuntimeString>());
        std::slice::from_raw_parts(data, len)
    };
    let byte_len = src.len() / 2;
    let array = rt_array_new(byte_len as u64);
    if array.is_nil() || byte_len == 0 {
        return array;
    }
    let arr_ptr = as_typed_ptr!(mut array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    #[inline(always)]
    fn hex_nibble(b: u8) -> u8 {
        match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => 0,
        }
    }
    unsafe {
        let dst = (*arr_ptr).data;
        for i in 0..byte_len {
            let b = (hex_nibble(src[i * 2]) << 4) | hex_nibble(src[i * 2 + 1]);
            *dst.add(i) = RuntimeValue::from_int(b as i64);
        }
        (*arr_ptr).len = byte_len as u64;
    }
    array
}

/// Second lane (rt-dual-implementation ratchet) of the C `rt_core_zero_array_alloc`
/// static helper in `src/runtime/runtime_native.c`: allocate a typed Simple
/// array and fill every slot with numeric zero (float zero when `floating`,
/// int zero otherwise), mirroring the tagged-slot array ABI the C lane fills.
fn rt_core_zero_array_alloc(len: i64, floating: bool) -> RuntimeValue {
    let capacity = if len < 0 { 0 } else { len as u64 };
    let array = rt_array_new(capacity);
    if array.is_nil() {
        return array;
    }
    for _ in 0..capacity {
        let zero = if floating {
            RuntimeValue::from_float(0.0)
        } else {
            RuntimeValue::from_int(0)
        };
        if !rt_array_push(array, zero) {
            return RuntimeValue::NIL;
        }
    }
    array
}

/// Second lane of the C `rt_f64_array_alloc` in `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_f64_array_alloc(len: i64) -> RuntimeValue {
    rt_core_zero_array_alloc(len, true)
}

/// Second lane of the C `rt_f32_array_alloc` in `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_f32_array_alloc(len: i64) -> RuntimeValue {
    rt_core_zero_array_alloc(len, true)
}

/// Second lane of the C `rt_i64_array_alloc` in `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_i64_array_alloc(len: i64) -> RuntimeValue {
    rt_core_zero_array_alloc(len, false)
}

/// Get the length of an array
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_len(array: RuntimeValue) -> i64 {
    if array.to_raw() & !7 == 0 {
        return 0;
    }
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, -1);
    unsafe { (*arr).len as i64 }
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_len_safe(array: RuntimeValue) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe { (*arr).len as i64 }
}

/// Second lane of the hosted C `rt_arm_array_len_u32` (runtime_native.c): the
/// arm64 freestanding byte helper `os/kernel/loader/byte_utils.spl` selects under
/// `@cfg(arm64)`, which a hosted aarch64 CLI also compiles. Length clamped to
/// u32, invalid array answers 0; i64 return per codegen's RuntimeFuncSpec.
#[no_mangle]
pub extern "C" fn rt_arm_array_len_u32(array: RuntimeValue) -> i64 {
    let len = rt_array_len(array);
    if len < 0 {
        0
    } else {
        (len as u32) as i64
    }
}

/// Second lane of the hosted C `rt_arm_array_get_byte_u32`: unsigned index,
/// out-of-bounds or non-byte element answers 0, never faults.
#[no_mangle]
pub extern "C" fn rt_arm_array_get_byte_u32(array: RuntimeValue, index: i64) -> i64 {
    if index < 0 || index >= rt_array_len(array) {
        return 0;
    }
    let value = rt_array_get(array, index);
    if !value.is_int() {
        return 0;
    }
    let byte = value.as_int();
    if !(0..=255).contains(&byte) {
        return 0;
    }
    byte
}

/// Get an element from an array
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_get(array: RuntimeValue, index: i64) -> RuntimeValue {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            return RuntimeValue::NIL;
        }
        if (*arr).is_byte_packed() {
            return RuntimeValue::from_int(*((*arr).data as *const u8).add(idx as usize) as i64);
        }
        if (*arr).is_f64_packed() {
            return RuntimeValue::from_float((*arr).f64_at(idx as usize));
        }
        if (*arr).is_u64_packed() {
            return (*arr).word_to_value(*((*arr).data as *const u64).add(idx as usize));
        }
        (*arr).as_slice()[idx as usize]
    }
}

#[no_mangle]
pub extern "C" fn rt_array_get_i64_raw(array: RuntimeValue, index: i64) -> i64 {
    rt_array_get(array, index).to_raw() as i64
}

/// Get a text element from a word-backed array.
#[no_mangle]
pub extern "C" fn rt_array_get_text(array: RuntimeValue, index: i64) -> RuntimeValue {
    rt_array_get(array, index)
}

/// Array `at`: bounds-checked element access with an optional (`T?`) result.
///
/// This is deliberately NOT `rt_array_get`: that one *normalizes* the index
/// (Python-style negatives), so `at(-1)` would silently wrap to the last
/// element instead of reporting absence. Bounds here are checked SIGNED and
/// unnormalized, matching the tree-walking interpreter's array `at` arm added
/// in f18c5963132 (`interpreter_method/collections.rs`), which is the reference
/// semantics: present iff `0 <= index < len`.
///
/// ENCODING -- the part that is easy to get wrong, and the reason this returns
/// a BOXED `Option` (`rt_option_some`/`rt_option_none`) rather than the "raw
/// migration form" (bare payload for present, `NIL` for absent).
///
/// The raw form cannot express this operation safely. `stmt_lowering.rs`
/// discriminates the two forms at runtime with `rt_enum_id(subj) >= 0`, and
/// deliberately passes a raw payload through UNTOUCHED -- so a raw payload must
/// be an untagged `i64`. But the nil sentinel IS the untagged word 3
/// (`SPECIAL_NIL` | `TAG_SPECIAL`), so a raw optional holding the value 3 would
/// be indistinguishable from absence BY CONSTRUCTION. `xs.at(3)` on
/// `[0, 1, 2, 3, 4]` is exactly that case.
///
/// The boxed form has no such collision: `Some(3)` is a heap `Option` object
/// whose payload is the tag-boxed `3 << 3` = 24, and absence is a distinct
/// `Option::None` object. The boxed path also gets the correct post-processing
/// for free -- `rt_enum_payload` followed by the tag-aware `UnboxInt`.
///
/// This does require `case nil:` to recognise a boxed `Option::None`; that is
/// what the `Pattern::Literal(Expr::Nil)` -> `rt_is_none` lowering in
/// `stmt_lowering.rs` provides. `case None:` already used `rt_is_none`.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_at(array: RuntimeValue, index: i64) -> RuntimeValue {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, rt_option_none());
    unsafe {
        let len = (*arr).len as i64;
        if index < 0 || index >= len {
            return rt_option_none();
        }
        let elem = if (*arr).is_byte_packed() {
            RuntimeValue::from_int(*((*arr).data as *const u8).add(index as usize) as i64)
        } else if (*arr).is_f64_packed() {
            RuntimeValue::from_float((*arr).f64_at(index as usize))
        } else if (*arr).is_u64_packed() {
            (*arr).word_to_value(*((*arr).data as *const u64).add(index as usize))
        } else {
            (*arr).as_slice()[index as usize]
        };
        rt_option_some(elem)
    }
}

/// Receiver-dispatching `at`.
///
/// The compiled lanes used to map the method name `at` straight to
/// `rt_string_char_at` by name, with no receiver-type test, so `arr.at(i)` took
/// the *text* path and silently produced `nil` for EVERY index -- in-range hits
/// included, with no error and no crash. See
/// doc/08_tracking/bug/array_at_returns_nil_for_every_index_2026-08-01.md.
///
/// The test is done here, at runtime, rather than at the five codegen sites
/// because those sites dispatch purely on the method name and do not all have a
/// reliable static receiver type available.
///
/// Text behaviour is intentionally left exactly as it was: `text.at(i)` still
/// yields a raw single-character string (or `nil`), NOT an `Option`. Only the
/// array receiver -- which previously had no implementation at all on these
/// lanes -- gains the `Option` result.
#[no_mangle]
pub extern "C" fn rt_at(receiver: RuntimeValue, index: i64) -> RuntimeValue {
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        return rt_array_at(receiver, index);
    }
    rt_string_char_at(receiver, index)
}

/// Set an element in an array
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_set(array: RuntimeValue, index: i64, value: RuntimeValue) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        unpack_for_foreign_value(arr, value);
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            return false;
        }
        if (*arr).is_byte_packed() {
            *((*arr).data as *mut u8).add(idx as usize) = int_store_word(value) as u8;
            return true;
        }
        if (*arr).is_u64_packed() {
            *((*arr).data as *mut u64).add(idx as usize) = packed_store_word(arr, value);
            return true;
        }
        (*arr).as_mut_slice()[idx as usize] = value;
        true
    }
}

/// Set a text element in a word-backed array.
#[no_mangle]
pub extern "C" fn rt_array_set_text(array: RuntimeValue, index: i64, value: RuntimeValue) -> bool {
    rt_array_set(array, index, value)
}

/// Read a single byte from a `[u8]`-style runtime array.
#[no_mangle]
pub extern "C" fn rt_bytes_u8_at(array: RuntimeValue, index: i64) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe {
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            return 0;
        }
        if (*arr).is_byte_packed() {
            return *((*arr).data as *const u8).add(idx as usize) as i64;
        }
        if (*arr).is_u64_packed() {
            return (*((*arr).data as *const u64).add(idx as usize) & 0xFF) as i64;
        }
        slot_word((*arr).as_slice()[idx as usize]) & 0xFF
    }
}

/// Decision 36 checked `[u8]` element read: `-len..-1` counts from the end,
/// while `index < -len`, `index >= len`, empty arrays, or invalid handles trap
/// via `report_index_oob` with the original un-normalized index.
#[no_mangle]
pub extern "C" fn rt_array_u8_index_checked(array: RuntimeValue, index: i64) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, {
        report_index_oob(index, 0)
    });
    unsafe {
        let len = (*arr).len as i64;
        if len <= 0 || (*arr).data.is_null() {
            report_index_oob(index, len);
        }
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            report_index_oob(index, len);
        }
        if (*arr).is_byte_packed() {
            return *((*arr).data as *const u8).add(idx as usize) as i64;
        }
        if (*arr).is_u64_packed() {
            return (*((*arr).data as *const u64).add(idx as usize) & 0xFF) as i64;
        }
        let value = (*arr).as_slice()[idx as usize];
        if let Some(u) = value.as_heap_u64() {
            return (u & 0xFF) as i64;
        }
        if let Some(i) = value.as_heap_i64() {
            return i & 0xFF;
        }
        if value.is_int() {
            return value.as_int() & 0xFF;
        }
        (value.to_raw() as i64) & 0xFF
    }
}

/// Read a u32 element from a `[u32]`-style runtime array without generic index dispatch.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_typed_words_u32_at(array: RuntimeValue, index: i64) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe {
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            return 0;
        }
        // A byte-packed `[u8]` reached through an untyped caller holds bytes,
        // not word slots (seed_jit_u8_array_into_i64_array_param_reads_zero).
        if (*arr).is_byte_packed() {
            return *((*arr).data as *const u8).add(idx as usize) as i64;
        }
        if (*arr).is_u64_packed() {
            return (*((*arr).data as *const u64).add(idx as usize) & 0xFFFF_FFFF) as i64;
        }
        let raw = (*arr).as_slice()[idx as usize];
        if let Some(value) = raw.as_heap_u64() {
            return (value & 0xFFFF_FFFF) as i64;
        }
        if let Some(value) = raw.as_heap_i64() {
            return value & 0xFFFF_FFFF;
        }
        if raw.is_int() {
            return raw.as_int() & 0xFFFF_FFFF;
        }
        (raw.to_raw() as i64) & 0xFFFF_FFFF
    }
}

/// Read a u32 element when the caller has already proved `0 <= index < len`.
#[no_mangle]
pub extern "C" fn rt_typed_words_u32_unchecked(array: RuntimeValue, index: i64) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe {
        if (*arr).is_byte_packed() {
            return *((*arr).data as *const u8).add(index as usize) as i64;
        }
        if (*arr).is_u64_packed() {
            return (*((*arr).data as *const u64).add(index as usize) & 0xFFFF_FFFF) as i64;
        }
        slot_word((*arr).as_slice()[index as usize]) & 0xFFFF_FFFF
    }
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_data_ptr(array: RuntimeValue) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe { (*arr).data as i64 }
}

#[no_mangle]
pub extern "C" fn rt_array_data_ptr_text(array: RuntimeValue) -> i64 {
    rt_array_data_ptr(array)
}

/// Return the stable array header pointer for proven native fast paths.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_header_ptr(array: RuntimeValue) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);
    arr as i64
}

/// Set array length through a caller-proven stable header pointer.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_set_len_known(header_ptr: i64, len: i64) -> bool {
    if header_ptr == 0 || len < 0 {
        return false;
    }
    unsafe {
        let arr = header_ptr as *mut RuntimeArray;
        if len as u64 > (*arr).capacity {
            return false;
        }
        (*arr).len = len as u64;
        true
    }
}

#[no_mangle]
pub extern "C" fn rt_array_set_len_known_text(header_ptr: i64, len: i64) -> bool {
    rt_array_set_len_known(header_ptr, len)
}

/// Twin of `rt_array_is_byte_packed` in `src/runtime/runtime_native.c`:
/// 1 when the array stores packed bytes, else 0 (also for non-arrays).
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_is_byte_packed(array: RuntimeValue) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe { (*arr).is_byte_packed() as i64 }
}

/// `data_ptr` bit 0 is the layout tag set by the hoisted-loop preheader:
/// set = slot layout (8-byte tagged elements), clear = byte-packed.
#[no_mangle]
pub extern "C" fn rt_typed_bytes_u8_data_at(data_ptr: i64, index: i64) -> i64 {
    let base = data_ptr & !1;
    if data_ptr & 1 != 0 {
        let raw = unsafe { *((base as *const RuntimeValue).add(index as usize)) };
        return slot_word(raw) & 0xFF;
    }
    unsafe { *((base as *const u8).add(index as usize)) as i64 }
}

#[no_mangle]
pub extern "C" fn rt_typed_words_u32_data_at(data_ptr: i64, index: i64) -> i64 {
    // Bit 0 set: the hoisted loop pointer of a byte-packed `[u8]` (MIR
    // lowering tags it; seed_jit_u8_array_into_i64_array_param_reads_zero).
    if data_ptr & 1 != 0 {
        return unsafe { *(((data_ptr & !1) as *const u8).add(index as usize)) as i64 };
    }
    unsafe {
        let raw = *((data_ptr as *const RuntimeValue).add(index as usize));
        slot_word(raw) & 0xFFFF_FFFF
    }
}

/// Decode an unpacked `[u64]` RuntimeValue slot without losing bits 60..63 on boxed wide integers.
#[inline]
fn decode_typed_u64_slot(raw: RuntimeValue) -> i64 {
    if let Some(value) = raw.as_heap_u64() {
        return value as i64;
    }
    if let Some(value) = raw.as_heap_i64() {
        return value;
    }
    if raw.is_int() {
        return raw.as_int();
    }
    raw.to_raw() as i64
}

/// Encode a `u64` word for an unpacked `[u64]` RuntimeValue slot, preserving bits 60..63 via `HeapUInt`.
#[inline]
fn encode_unpacked_u64_slot(value: i64) -> RuntimeValue {
    let raw = value as u64;
    if raw <= (i64::MAX as u64 >> 3) {
        RuntimeValue::from_int(value)
    } else {
        RuntimeValue::from_u64(raw)
    }
}

/// Read a u64 element from a `[u64]`-style runtime array without generic index dispatch.
#[no_mangle]
pub extern "C" fn rt_typed_words_u64_at(array: RuntimeValue, index: i64) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe {
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            return 0;
        }
        // A byte-packed `[u8]` reached through an untyped caller holds bytes,
        // not word slots (seed_jit_u8_array_into_i64_array_param_reads_zero).
        if (*arr).is_byte_packed() {
            return *((*arr).data as *const u8).add(idx as usize) as i64;
        }
        if (*arr).is_u64_packed() {
            return *((*arr).data as *const u64).add(idx as usize) as i64;
        }
        let raw = (*arr).as_slice()[idx as usize];
        decode_typed_u64_slot(raw)
    }
}

/// Read a u64 element when the caller has already proved `0 <= index < len`.
#[no_mangle]
pub extern "C" fn rt_typed_words_u64_unchecked(array: RuntimeValue, index: i64) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe {
        if (*arr).is_byte_packed() {
            return *((*arr).data as *const u8).add(index as usize) as i64;
        }
        if (*arr).is_u64_packed() {
            return *((*arr).data as *const u64).add(index as usize) as i64;
        }
        let raw = (*arr).as_slice()[index as usize];
        decode_typed_u64_slot(raw)
    }
}

#[no_mangle]
pub extern "C" fn rt_typed_words_u64_data_at(data_ptr: i64, index: i64) -> i64 {
    // Bit 0 set: the hoisted loop pointer of a byte-packed `[u8]` (MIR
    // lowering tags it; seed_jit_u8_array_into_i64_array_param_reads_zero).
    if data_ptr & 1 != 0 {
        return unsafe { *(((data_ptr & !1) as *const u8).add(index as usize)) as i64 };
    }
    unsafe {
        let raw = *((data_ptr as *const RuntimeValue).add(index as usize));
        decode_typed_u64_slot(raw)
    }
}

#[no_mangle]
pub extern "C" fn rt_typed_words_u64_data_at_checked(header_ptr: i64, data_ptr: i64, index: i64) -> i64 {
    if header_ptr == 0 || data_ptr == 0 || index < 0 {
        return 0;
    }
    unsafe {
        let arr = (header_ptr & !7) as *const RuntimeArray;
        if (*arr).is_byte_packed() {
            return *(((data_ptr & !1) as *const u8).add(index as usize)) as i64;
        }
        if (*arr).is_u64_packed() {
            return *((data_ptr as *const u64).add(index as usize)) as i64;
        }
        rt_typed_words_u64_data_at(data_ptr, index)
    }
}

#[no_mangle]
pub extern "C" fn rt_typed_words_u64_raw_data_at(data_ptr: i64, index: i64) -> i64 {
    if data_ptr == 0 || index < 0 {
        return 0;
    }
    // Bit 0 set: the hoisted loop pointer of a byte-packed `[u8]` (MIR
    // lowering tags it; seed_jit_u8_array_into_i64_array_param_reads_zero).
    if data_ptr & 1 != 0 {
        return unsafe { *(((data_ptr & !1) as *const u8).add(index as usize)) as i64 };
    }
    unsafe { *((data_ptr as *const u64).add(index as usize)) as i64 }
}

#[no_mangle]
pub extern "C" fn rt_bytes_u32_le_at(array: RuntimeValue, index: i64) -> i64 {
    let arr = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe {
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx + 4 > len {
            return 0;
        }
        if (*arr).is_byte_packed() {
            let ptr = ((*arr).data as *const u8).add(idx as usize);
            return u32::from_le_bytes([*ptr, *ptr.add(1), *ptr.add(2), *ptr.add(3)]) as i64;
        }
        let mut value = 0u64;
        for offset in 0..4 {
            let raw = (*arr).as_slice()[(idx + offset) as usize];
            let byte = slot_word(raw) & 0xff;
            value |= (byte as u64) << (offset * 8);
        }
        value as i64
    }
}

#[no_mangle]
pub extern "C" fn rt_bytes_u64_le_at(array: RuntimeValue, index: i64) -> i64 {
    let arr = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe {
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx + 8 > len {
            return 0;
        }
        if (*arr).is_byte_packed() {
            let ptr = ((*arr).data as *const u8).add(idx as usize);
            return u64::from_le_bytes([
                *ptr,
                *ptr.add(1),
                *ptr.add(2),
                *ptr.add(3),
                *ptr.add(4),
                *ptr.add(5),
                *ptr.add(6),
                *ptr.add(7),
            ]) as i64;
        }
        let mut value = 0u64;
        for offset in 0..8 {
            let raw = (*arr).as_slice()[(idx + offset) as usize];
            let byte = slot_word(raw) & 0xff;
            value |= (byte as u64) << (offset * 8);
        }
        value as i64
    }
}

/// Write a single byte into a `[u8]`-style runtime array without generic index dispatch.
#[no_mangle]
pub extern "C" fn rt_bytes_u8_set(array: RuntimeValue, index: i64, value: i64) -> bool {
    let arr = as_typed_ptr!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            return false;
        }
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        if (*arr).is_byte_packed() {
            *((*arr).data as *mut u8).add(idx as usize) = (value & 0xff) as u8;
            return true;
        }
        (*arr).as_mut_slice()[idx as usize] = RuntimeValue::from_int(value & 0xFF);
        true
    }
}

/// A typed word write (`[i64]` / `[u64]` / `[u32]` parameter) that receives a
/// byte-packed `[u8]` has no 8-byte slot to store into. Writing one would
/// overrun the byte buffer and refusing it silently drops the value, so it is a
/// runtime error (owner decision). Reads decode the byte instead. The report
/// and exit status match the C lane, whose `rt_typed_words_byte_write_trap`
/// (runtime_native.c) calls `spl_panic` (runtime.c: `PANIC: <msg>`, exit 1).
/// Bug: seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27
fn typed_words_byte_write_trap() -> ! {
    eprintln!(
        "PANIC: typed word write: a [u8] array cannot be written through a word-typed array parameter ([i64]/[u64]/[u32])"
    );
    crate::sandbox_exit::before_fatal();
    std::process::exit(1);
}

/// Cold-branch entry for the JIT's inlined typed word writers.
#[no_mangle]
pub extern "C" fn rt_typed_words_byte_write_trap() {
    typed_words_byte_write_trap();
}

/// Cold-branch entry for the JIT's inlined `a[i]` read: an index outside the
/// array is a runtime error, reported as the interpreter reports it
/// (`interpreter/expr/collections.rs`), exit 1. The read used to yield nil
/// and the program ran on.
/// Bug: doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_trap_index_oob(array: RuntimeValue, index: i64) {
    report_index_oob(index, rt_array_len_safe(array));
}

pub(super) fn report_index_oob(index: i64, len: i64) -> ! {
    eprintln!("error: semantic: array index out of bounds: index is {index} but length is {len}");
    crate::sandbox_exit::before_fatal();
    std::process::exit(1);
}

/// Out-of-line `a[i]` readers (`rt_index_get` on an array, `rt_typed_f64_at`),
/// `rt_array_remove` and `rt_array_insert`
/// report the same error while seed-JIT code runs (`rt_is_jit_runtime`); every
/// other lane keeps the reader's absent value.
#[cold]
fn report_index_oob_under_jit(array: RuntimeValue, index: i64) {
    if super::sffi::config::rt_is_jit_runtime() {
        rt_trap_index_oob(array, index);
    }
}

/// `t[i]` outside a tuple, read through `rt_index_get`: the interpreter's error
/// (`interpreter/expr/collections.rs`) and exit 1 while seed-JIT code runs; the
/// read used to yield nil and the program ran on. Every other lane keeps nil.
/// Bug: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 3)
#[cold]
fn report_tuple_index_oob_under_jit(index: i64, len: i64) {
    if super::sffi::config::rt_is_jit_runtime() {
        eprintln!("error: semantic: tuple index out of bounds: index is {index} but length is {len}");
        crate::sandbox_exit::before_fatal();
        std::process::exit(1);
    }
}

/// `rt_any_div` / `rt_any_mod` on a zero integer divisor: the interpreter's
/// error while seed-JIT or sandboxed code runs, the lanes' shared answer 0 otherwise.
#[cold]
fn report_div_zero_under_jit(is_modulo: i64) {
    if super::sffi::config::rt_is_jit_runtime() || crate::sandbox_exit::thread_armed() {
        rt_trap_div_zero(is_modulo);
    }
}

/// Cold-branch entry for the JIT's integer `/` and `%`: a zero divisor is a
/// runtime error with the interpreter's report and exit 1. Compiled code used
/// to answer 0 (aarch64 `sdiv`) or die on SIGILL/SIGFPE.
/// Bug: doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_trap_div_zero(is_modulo: i64) {
    crate::sandbox_exit::before_fatal_div_zero();
    if is_modulo != 0 {
        eprintln!("error: semantic: modulo by zero");
    } else {
        eprintln!("error[E2001]: division by zero\n  = help: check the divisor before dividing");
    }
    std::process::exit(1);
}

/// Cold-branch entry for the JIT's and AOT backends' integer `**`: a negative
/// exponent is a runtime error with the interpreter's report and exit 1.
/// Compiled code used to run an empty loop and answer 1.
/// Bug: doc/08_tracking/bug/int_pow_negative_exponent_lanes_differ_2026-12-09.md
#[no_mangle]
pub extern "C" fn rt_trap_negative_exponent() {
    crate::sandbox_exit::before_fatal();
    eprintln!("error: semantic: invalid operation: negative exponent not supported for integers");
    std::process::exit(1);
}

/// Write a u32 element into a `[u32]`-style runtime array without generic index dispatch.
#[no_mangle]
pub extern "C" fn rt_typed_words_u32_set(array: RuntimeValue, index: i64, value: i64) -> bool {
    let arr = as_typed_ptr!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if (*arr).is_byte_packed() {
            typed_words_byte_write_trap();
        }
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            return false;
        }
        (*arr).as_mut_slice()[idx as usize] = RuntimeValue::from_int(value & 0xFFFF_FFFF);
        true
    }
}

/// Write a u64 element into a `[u64]`-style runtime array without generic index dispatch.
#[no_mangle]
pub extern "C" fn rt_typed_words_u64_set(array: RuntimeValue, index: i64, value: i64) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if (*arr).is_byte_packed() {
            typed_words_byte_write_trap();
        }
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            return false;
        }
        if (*arr).is_u64_packed() {
            *((*arr).data as *mut u64).add(idx as usize) = value as u64;
        } else {
            (*arr).as_mut_slice()[idx as usize] = encode_unpacked_u64_slot(value);
        }
        true
    }
}

/// Read a signed word from a `[i64]`-style runtime array without boxing.
///
/// Unlike `rt_typed_words_u64_at` this also decodes a heap-boxed wide integer in
/// a tagged slot. Works on the tagged and the packed layout.
#[no_mangle]
pub extern "C" fn rt_typed_words_i64_at(array: RuntimeValue, index: i64) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);
    unsafe {
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            return 0;
        }
        // A byte-packed `[u8]` reached through an untyped caller holds bytes,
        // not word slots (seed_jit_u8_array_into_i64_array_param_reads_zero).
        if (*arr).is_byte_packed() {
            return *((*arr).data as *const u8).add(idx as usize) as i64;
        }
        if (*arr).is_u64_packed() {
            return *((*arr).data as *const i64).add(idx as usize);
        }
        slot_word(*(*arr).data.add(idx as usize))
    }
}

/// Write a signed word into a `[i64]`-style runtime array.
///
/// A value that fits the inline 61-bit payload is stored tagged, exactly as
/// before. A wider value would need a heap box per store that nothing ever
/// frees (~48 bytes each), so the first one packs the array in place and the
/// word is stored raw from then on. An array that cannot be packed (it holds a
/// non-integer slot) falls back to the boxed store.
#[no_mangle]
pub extern "C" fn rt_typed_words_i64_set(array: RuntimeValue, index: i64, value: i64) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        let len = (*arr).len as i64;
        let idx = normalize_index(index, len);
        if idx < 0 || idx >= len {
            return false;
        }
        if (*arr).is_byte_packed() {
            typed_words_byte_write_trap();
        }
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        if !(*arr).is_u64_packed() && RuntimeValue::fits_inline_int(value) {
            *(*arr).data.add(idx as usize) = RuntimeValue::from_int(value);
            return true;
        }
        if (*arr).is_u64_packed() || pack_tagged_words_in_place(arr) {
            *((*arr).data as *mut i64).add(idx as usize) = value;
        } else {
            *(*arr).data.add(idx as usize) = RuntimeValue::from_int(value);
        }
        true
    }
}

/// Append a signed word to a `[i64]`-style runtime array (grows as needed).
/// Packs the array in place on the first value outside the inline range, like
/// `rt_typed_words_i64_set`. When packing is unavailable, stores signed `HeapInt`.
#[no_mangle]
pub extern "C" fn rt_typed_words_i64_push(array: RuntimeValue, value: i64) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if (*arr).is_byte_packed() {
            typed_words_byte_write_trap();
        }
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        if !(*arr).is_u64_packed() && !RuntimeValue::fits_inline_int(value) {
            pack_tagged_words_in_place(arr);
        }
    }
    typed_words_push_word(array, value, RuntimeValue::from_int)
}

/// Push an element to an array (no grow, returns false if full)
/// A non-float value stored into a packed `[f64]` array is a runtime type
/// error (owner decision 2026-12-01): the array is never de-specialised and an
/// integer is not converted. Report and exit status are the C lane's
/// `rt_typed_f64_store_type_trap` (the `rt_refuse_*` shape: message, exit 70).
fn typed_f64_store_type_trap() -> ! {
    eprintln!(
        "Runtime error: f64 array store: only a float can be stored into a packed [f64] array (an integer is not converted). Refusing to store another type."
    );
    crate::sandbox_exit::before_fatal();
    std::process::exit(70);
}

/// Checked float extraction at a statically floating array assignment boundary.
/// Decided 2026-12-25 (Fable): `any` never converts an integer implicitly; only
/// a runtime float value is accepted (`v as f64` is required for erased ints).
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_float_array_numeric_input(value: RuntimeValue, bits: i64) -> f64 {
    if value.is_float() {
        let f = value.as_float();
        return if bits == 32 { f64::from(f as f32) } else { f };
    }
    typed_f64_store_type_trap();
}

/// Checked integer-or-float widening for statically typed integer arrays
/// (`word_hint != 0`) extended into a `[f32]` / `[f64]` array.
fn float_array_typed_int_input(value: RuntimeValue, bits: i64) -> f64 {
    if value.is_float() {
        let f = value.as_float();
        return if bits == 32 { f64::from(f as f32) } else { f };
    }
    if let Some(u) = value.as_heap_u64() {
        return if bits == 32 { f64::from(u as f32) } else { u as f64 };
    }
    if let Some(i) = value.as_heap_i64().or_else(|| value.is_int().then(|| value.as_int())) {
        return if bits == 32 { f64::from(i as f32) } else { i as f64 };
    }
    typed_f64_store_type_trap();
}

/// A packed `[f64]` source extended into a `[u64]` destination (reachable
/// only through `any`/unsafe). Same report and exit status as the C lane's
/// `spl_core_f64_into_words_trap`.
fn f64_into_words_trap() -> ! {
    eprintln!(
        "Runtime error: array extend: a packed [f64] array cannot be copied into a [u64] array (a float is not converted). Refusing to copy."
    );
    crate::sandbox_exit::before_fatal();
    std::process::exit(70);
}

/// An element that is no integer, stored or extended into a packed list of integers.
fn int_list_extend_trap() -> ! {
    eprintln!("Runtime error: array extend: a list of integers takes only integers. Refusing to copy.");
    crate::sandbox_exit::before_fatal();
    std::process::exit(70);
}

/// `extend` called with a source or destination that is not an array.
fn array_extend_non_array_trap() -> ! {
    eprintln!("Runtime error: array extend expects an array argument.");
    crate::sandbox_exit::before_fatal();
    std::process::exit(70);
}

/// Entry for compiled code that detects a non-float store into a packed
/// `[f64]` array itself.
#[no_mangle]
pub extern "C" fn rt_typed_f64_store_type_trap() {
    typed_f64_store_type_trap();
}

/// Empty packed `[f64]` array: `data` holds raw doubles
/// (`gc_flags::F64_PACKED`, always together with `U64_PACKED`).
#[no_mangle]
pub extern "C" fn rt_array_new_with_cap_f64(cap: i64) -> RuntimeValue {
    array_new_uninit_u64_like(cap.max(0) as u64, gc_flags::F64_PACKED)
}

/// Read element `index` (raw i64, negative counts from the end) of an
/// `[f64]`-typed array as a raw double. Out of bounds is the index error under
/// the JIT and 0.0 elsewhere. A packed array answers from `data`; any other
/// value takes the boxed path `rt_value_as_float(rt_array_get(..))`, since the
/// static type does not prove the representation.
#[no_mangle]
pub extern "C" fn rt_typed_f64_at(array: RuntimeValue, index: i64) -> f64 {
    if let Some(arr) = get_typed_ptr_packed::<RuntimeArray>(array, HeapObjectType::Array) {
        unsafe {
            // Checked before the layout: a boxed `[f64]` has the same range.
            let len = (*arr).len as i64;
            let idx = normalize_index(index, len);
            if idx < 0 || idx >= len {
                report_index_oob_under_jit(array, index);
                return 0.0;
            }
            if (*arr).is_f64_packed() {
                return (*arr).f64_at(idx as usize);
            }
        }
    }
    rt_array_get(array, index).as_float()
}

/// Store a raw double at `index` of an `[f64]`-typed array: raw into a packed
/// array, as a boxed float through `rt_array_set` otherwise. False when out of
/// bounds or not an array.
#[no_mangle]
pub extern "C" fn rt_typed_f64_set(array: RuntimeValue, index: i64, value: f64) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if (*arr).is_f64_packed() {
            let len = (*arr).len as i64;
            let idx = normalize_index(index, len);
            if idx < 0 || idx >= len {
                return false;
            }
            *((*arr).data as *mut f64).add(idx as usize) = value;
            return true;
        }
    }
    rt_array_set(array, index, RuntimeValue::from_float(value))
}

/// Append a raw double to an `[f64]`-typed array: raw into a packed array, as
/// a boxed float through `rt_array_push` otherwise.
#[no_mangle]
pub extern "C" fn rt_typed_f64_push(array: RuntimeValue, value: f64) -> bool {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, false);
    if unsafe { (*arr).is_f64_packed() } {
        return push_raw_word(array, value.to_bits() as i64, RuntimeValue::from_int);
    }
    rt_array_push(array, RuntimeValue::from_float(value))
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_push(array: RuntimeValue, value: RuntimeValue) -> bool {
    rt_array_push_grow(array, value)
}

#[no_mangle]
pub extern "C" fn rt_array_push_i64_raw(array: RuntimeValue, value: i64) -> bool {
    rt_array_push_grow(array, RuntimeValue::from_raw(value as u64))
}

/// Push a raw byte into a `[u8]`-style runtime array without RuntimeValue boxing.
#[no_mangle]
pub extern "C" fn rt_typed_bytes_u8_push(array: RuntimeValue, value: i64) -> bool {
    let arr = as_typed_ptr!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        if (*arr).len >= (*arr).capacity {
            let old_cap = (*arr).capacity;
            let new_cap = (old_cap * 2).max(4);
            let old_layout = if (*arr).is_byte_packed() {
                byte_array_data_layout(old_cap)
            } else {
                array_data_layout(old_cap)
            };
            let new_layout = if (*arr).is_byte_packed() {
                byte_array_data_layout(new_cap)
            } else {
                array_data_layout(new_cap)
            };
            let new_size = new_layout.size();
            let new_data = if (*arr).data.is_null() {
                crate::oom::alloc_zeroed("array growth", new_layout) as *mut RuntimeValue
            } else {
                crate::oom::realloc("array growth", (*arr).data as *mut u8, old_layout, new_size) as *mut RuntimeValue
            };
            let old_bytes = if (*arr).is_byte_packed() {
                old_cap as usize
            } else {
                old_cap as usize * std::mem::size_of::<RuntimeValue>()
            };
            if new_size > old_bytes {
                std::ptr::write_bytes((new_data as *mut u8).add(old_bytes), 0, new_size - old_bytes);
            }
            note_array_data_swap((*arr).data, old_layout.size(), new_size);
            (*arr).data = new_data;
            (*arr).capacity = new_cap;
        }

        if (*arr).is_byte_packed() {
            *((*arr).data as *mut u8).add((*arr).len as usize) = (value & 0xff) as u8;
        } else {
            *(*arr).data.add((*arr).len as usize) = RuntimeValue::from_int(value & 0xff);
        }
        (*arr).len += 1;
        true
    }
}

/// Push a raw u32 into a `[u32]`-style runtime array without RuntimeValue boxing.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_typed_words_u32_push(array: RuntimeValue, value: i64) -> bool {
    let arr = as_typed_ptr!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if (*arr).is_byte_packed() {
            typed_words_byte_write_trap();
        }
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        if (*arr).len >= (*arr).capacity {
            let old_cap = (*arr).capacity;
            let new_cap = (old_cap * 2).max(4);
            let old_layout = array_data_layout(old_cap);
            let new_size = array_data_layout(new_cap).size();
            let new_data = if (*arr).data.is_null() {
                crate::oom::alloc_zeroed("array growth", array_data_layout(new_cap)) as *mut RuntimeValue
            } else {
                crate::oom::realloc("array growth", (*arr).data as *mut u8, old_layout, new_size) as *mut RuntimeValue
            };
            let old_len_bytes = old_cap as usize * std::mem::size_of::<RuntimeValue>();
            if new_size > old_len_bytes {
                std::ptr::write_bytes((new_data as *mut u8).add(old_len_bytes), 0, new_size - old_len_bytes);
            }
            note_array_data_swap((*arr).data, old_layout.size(), new_size);
            (*arr).data = new_data;
            (*arr).capacity = new_cap;
        }

        *(*arr).data.add((*arr).len as usize) = RuntimeValue::from_int(value & 0xFFFF_FFFF);
        (*arr).len += 1;
        true
    }
}

fn typed_words_push_word(array: RuntimeValue, value: i64, encode_unpacked: fn(i64) -> RuntimeValue) -> bool {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, false);
    if unsafe { (*arr).is_f64_packed() } {
        // an integer word is not a float
        typed_f64_store_type_trap();
    }
    push_raw_word(array, value, encode_unpacked)
}

/// Append one raw 8-byte word (the caller owns the meaning of the bits).
fn push_raw_word(array: RuntimeValue, value: i64, encode_unpacked: fn(i64) -> RuntimeValue) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if (*arr).is_byte_packed() {
            typed_words_byte_write_trap();
        }
        if (*arr).len >= (*arr).capacity {
            let old_cap = (*arr).capacity;
            let new_cap = (old_cap * 2).max(4);
            let old_layout = array_data_layout(old_cap);
            let new_size = array_data_layout(new_cap).size();
            let new_data = if (*arr).data.is_null() {
                crate::oom::alloc_zeroed("array growth", array_data_layout(new_cap)) as *mut RuntimeValue
            } else {
                crate::oom::realloc("array growth", (*arr).data as *mut u8, old_layout, new_size) as *mut RuntimeValue
            };
            let old_len_bytes = old_cap as usize * std::mem::size_of::<RuntimeValue>();
            if new_size > old_len_bytes {
                std::ptr::write_bytes((new_data as *mut u8).add(old_len_bytes), 0, new_size - old_len_bytes);
            }
            note_array_data_swap((*arr).data, old_layout.size(), new_size);
            (*arr).data = new_data;
            (*arr).capacity = new_cap;
        }

        if (*arr).is_u64_packed() {
            *((*arr).data as *mut u64).add((*arr).len as usize) = value as u64;
        } else {
            *(*arr).data.add((*arr).len as usize) = encode_unpacked(value);
        }
        (*arr).len += 1;
        true
    }
}

/// Push a raw u64 into a `[u64]`-style runtime array without signed RuntimeValue boxing.
#[no_mangle]
pub extern "C" fn rt_typed_words_u64_push(array: RuntimeValue, value: i64) -> bool {
    typed_words_push_word(array, value, encode_unpacked_u64_slot)
}

/// Store a typed u32 at a caller-proven append slot and update length.
#[no_mangle]
pub extern "C" fn rt_typed_words_u32_push_known_at(array: RuntimeValue, index: i64, value: i64) -> bool {
    let arr = as_typed_ptr!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if (*arr).is_byte_packed() {
            typed_words_byte_write_trap();
        }
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        if index < 0 || index as u64 >= (*arr).capacity {
            return false;
        }
        *(*arr).data.add(index as usize) = RuntimeValue::from_int(value & 0xFFFF_FFFF);
        (*arr).len = (index as u64 + 1).max((*arr).len);
        true
    }
}

/// Store a typed u64 at a caller-proven append slot and update length.
#[no_mangle]
pub extern "C" fn rt_typed_words_u64_push_known_at(array: RuntimeValue, index: i64, value: i64) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if (*arr).is_byte_packed() {
            typed_words_byte_write_trap();
        }
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        if index < 0 || index as u64 >= (*arr).capacity {
            return false;
        }
        if (*arr).is_u64_packed() {
            *((*arr).data as *mut u64).add(index as usize) = value as u64;
        } else {
            *(*arr).data.add(index as usize) = encode_unpacked_u64_slot(value);
        }
        (*arr).len = (index as u64 + 1).max((*arr).len);
        true
    }
}

/// Store a typed u32 through hoisted array pointers and update length.
#[no_mangle]
pub extern "C" fn rt_typed_words_u32_push_known_data_at(
    header_ptr: i64,
    data_ptr: i64,
    index: i64,
    value: i64,
) -> bool {
    if header_ptr == 0 || data_ptr == 0 || index < 0 {
        return false;
    }
    unsafe {
        let arr = header_ptr as *mut RuntimeArray;
        if (*arr).is_byte_packed() {
            typed_words_byte_write_trap();
        }
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        if index as u64 >= (*arr).capacity {
            return false;
        }
        *((data_ptr as *mut RuntimeValue).add(index as usize)) = RuntimeValue::from_int(value & 0xFFFF_FFFF);
        (*arr).len = (index as u64 + 1).max((*arr).len);
        true
    }
}

/// Store a typed u64 through hoisted array pointers and update length.
#[no_mangle]
pub extern "C" fn rt_typed_words_u64_push_known_data_at(
    header_ptr: i64,
    data_ptr: i64,
    index: i64,
    value: i64,
) -> bool {
    if header_ptr == 0 || data_ptr == 0 || index < 0 {
        return false;
    }
    unsafe {
        let arr = header_ptr as *mut RuntimeArray;
        if (*arr).is_byte_packed() {
            typed_words_byte_write_trap();
        }
        if (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        if index as u64 >= (*arr).capacity {
            return false;
        }
        if (*arr).is_u64_packed() {
            *((data_ptr as *mut u64).add(index as usize)) = value as u64;
        } else {
            *((data_ptr as *mut RuntimeValue).add(index as usize)) = encode_unpacked_u64_slot(value);
        }
        (*arr).len = (index as u64 + 1).max((*arr).len);
        true
    }
}

/// Store a typed u32 through a hoisted data pointer without updating length.
#[no_mangle]
pub extern "C" fn rt_typed_words_u32_store_known_data_at(
    _header_ptr: i64,
    data_ptr: i64,
    index: i64,
    value: i64,
) -> bool {
    if data_ptr == 0 || index < 0 {
        return false;
    }
    unsafe {
        // An integer word is not a float (owner decision 2026-12-01), as in
        // the u64 twin below.
        let arr = _header_ptr as *const RuntimeArray;
        if _header_ptr != 0 && (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        *((data_ptr as *mut RuntimeValue).add(index as usize)) = RuntimeValue::from_int(value & 0xFFFF_FFFF);
        true
    }
}

/// Store a typed u64 through a hoisted data pointer without updating length.
#[no_mangle]
pub extern "C" fn rt_typed_words_u64_store_known_data_at(
    _header_ptr: i64,
    data_ptr: i64,
    index: i64,
    value: i64,
) -> bool {
    if data_ptr == 0 || index < 0 {
        return false;
    }
    unsafe {
        let arr = _header_ptr as *const RuntimeArray;
        if _header_ptr != 0 && (*arr).is_f64_packed() {
            typed_f64_store_type_trap();
        }
        if _header_ptr != 0 && (*arr).is_u64_packed() {
            *((data_ptr as *mut u64).add(index as usize)) = value as u64;
        } else {
            *((data_ptr as *mut RuntimeValue).add(index as usize)) = encode_unpacked_u64_slot(value);
        }
        true
    }
}

/// Push an element to an array, growing the array if necessary.
/// This is the default push behavior - arrays automatically grow.
///
/// The `RuntimeArray` header lives in a stable allocation; only the element
/// buffer (`data`) is reallocated on grow. The caller's array pointer stays
/// valid.
#[no_mangle]
pub extern "C" fn rt_array_push_grow(array: RuntimeValue, value: RuntimeValue) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        unpack_for_foreign_value(arr, value);
        if (*arr).is_byte_packed() {
            // Validate before growing so a trapped push leaves the array untouched.
            let byte = int_store_word(value) as u8;
            if (*arr).len >= (*arr).capacity {
                let old_cap = (*arr).capacity;
                let new_cap = (old_cap * 2).max(4);
                let old_layout = byte_array_data_layout(old_cap);
                let new_size = byte_array_data_layout(new_cap).size();
                let new_data = if (*arr).data.is_null() {
                    crate::oom::alloc_zeroed("array growth", byte_array_data_layout(new_cap)) as *mut RuntimeValue
                } else {
                    crate::oom::realloc("array growth", (*arr).data as *mut u8, old_layout, new_size) as *mut RuntimeValue
                };
                let new_tail_bytes = new_size - old_cap as usize;
                if new_tail_bytes > 0 {
                    std::ptr::write_bytes((new_data as *mut u8).add(old_cap as usize), 0, new_tail_bytes);
                }
                note_array_data_swap((*arr).data, old_layout.size(), new_size);
                (*arr).data = new_data;
                (*arr).capacity = new_cap;
            }
            *((*arr).data as *mut u8).add((*arr).len as usize) = byte;
            (*arr).len += 1;
            return true;
        }

        if (*arr).is_u64_packed() {
            // Validate before growing so a trapped push leaves the array untouched.
            let word = packed_store_word(arr, value);
            if (*arr).len >= (*arr).capacity {
                let old_cap = (*arr).capacity;
                let new_cap = (old_cap * 2).max(4);
                let old_layout = array_data_layout(old_cap);
                let new_size = array_data_layout(new_cap).size();
                let new_data = if (*arr).data.is_null() {
                    crate::oom::alloc_zeroed("array growth", array_data_layout(new_cap)) as *mut RuntimeValue
                } else {
                    crate::oom::realloc("array growth", (*arr).data as *mut u8, old_layout, new_size) as *mut RuntimeValue
                };
                let old_len_bytes = old_cap as usize * std::mem::size_of::<RuntimeValue>();
                if new_size > old_len_bytes {
                    std::ptr::write_bytes((new_data as *mut u8).add(old_len_bytes), 0, new_size - old_len_bytes);
                }
                note_array_data_swap((*arr).data, old_layout.size(), new_size);
                (*arr).data = new_data;
                (*arr).capacity = new_cap;
            }
            *((*arr).data as *mut u64).add((*arr).len as usize) = word;
            (*arr).len += 1;
            return true;
        }

        if (*arr).len >= (*arr).capacity {
            let old_cap = (*arr).capacity;
            let new_cap = (old_cap * 2).max(4);
            let old_layout = array_data_layout(old_cap);
            let new_size = array_data_layout(new_cap).size();
            let new_data = if (*arr).data.is_null() {
                crate::oom::alloc_zeroed("array growth", array_data_layout(new_cap)) as *mut RuntimeValue
            } else {
                crate::oom::realloc("array growth", (*arr).data as *mut u8, old_layout, new_size) as *mut RuntimeValue
            };
            // Zero-init the newly grown tail so later reads of unwritten slots
            // return NIL instead of leaked memory.
            let old_len_bytes = old_cap as usize * std::mem::size_of::<RuntimeValue>();
            let new_tail_bytes = new_size - old_len_bytes;
            if new_tail_bytes > 0 {
                std::ptr::write_bytes((new_data as *mut u8).add(old_len_bytes), 0, new_tail_bytes);
            }
            note_array_data_swap((*arr).data, old_layout.size(), new_size);
            (*arr).data = new_data;
            (*arr).capacity = new_cap;
        }

        *(*arr).data.add((*arr).len as usize) = value;
        (*arr).len += 1;
        true
    }
}

/// Bulk-append `count` elements from `src` array into `dst` array.
///
/// Copies `count` `RuntimeValue` slots (8 bytes each) from `src.data` into
/// `dst`, growing `dst` as needed.  This bypasses the SplValue slot layout
/// limitation for SIMD packed-byte bulk copy (bug_simd_bulk_copy_blocked_by_spl_array_layout
/// workaround Option B).
///
/// Negative count sentinel for `rt_array_extend_i64`: like any `count < 0` it
/// appends all elements of `src`, and when `dst` is empty, distinct from `src`,
/// layouts match, neither array is lazy-packed/pinned, and `src` is not
/// RC-rooted, moves `src`'s backing buffer into `dst` in O(1) by swapping
/// `(data, capacity, len)` without copying elements.
pub const RT_ARRAY_EXTEND_STEAL_EMPTY_DST: i64 = -2147483647;

/// Returns `false` if either pointer is invalid or allocation fails.
#[no_mangle]
pub extern "C" fn rt_array_extend_i64(dst: RuntimeValue, src: RuntimeValue, count: i64) -> bool {
    let Some(dst_arr) = get_typed_ptr_mut::<RuntimeArray>(dst, HeapObjectType::Array) else {
        array_extend_non_array_trap()
    };
    let Some(src_arr) = get_typed_ptr_mut::<RuntimeArray>(src, HeapObjectType::Array) else {
        array_extend_non_array_trap()
    };
    if count == 0 {
        return true;
    }
    unsafe {
        let src_len = (*src_arr).len;
        let n = if count < 0 { src_len } else { count as u64 };
        if n == 0 {
            return true;
        }
        if n > src_len {
            return false;
        }
        let layout =
            |arr: *const RuntimeArray| ((*arr).is_byte_packed(), (*arr).is_u64_packed(), (*arr).is_f64_packed());
        if count == RT_ARRAY_EXTEND_STEAL_EMPTY_DST
            && dst_arr != src_arr
            && (*dst_arr).len == 0
            && src_len > 0
            && !(*src_arr).data.is_null()
            && layout(dst_arr) == layout(src_arr)
            && (((*dst_arr).header.gc_flags | (*src_arr).header.gc_flags)
                & (gc_flags::LAZY_WORDS | gc_flags::PINNED))
                == 0
            && !super::rc_graph::rc_is_rooted(src)
        {
            std::mem::swap(&mut (*dst_arr).data, &mut (*src_arr).data);
            std::mem::swap(&mut (*dst_arr).capacity, &mut (*src_arr).capacity);
            (*dst_arr).len = src_len;
            (*src_arr).len = 0;
            return true;
        }
        if layout(dst_arr) != layout(src_arr) {
            // `[1u8]` holds raw bytes, a typed `[u64]` raw words, `text.bytes()`
            // or a mapped list tagged values: re-encode element by element, as
            // the C runtime does. A packed destination checks every element
            // first, so a refusal leaves it unchanged; it stops the program,
            // because no caller looks at a `false`.
            let src_f64 = (*src_arr).is_f64_packed();
            if src_f64 && (*dst_arr).is_int_word_packed() {
                f64_into_words_trap();
            }
            for i in 0..n as usize {
                if (*dst_arr).is_f64_packed() {
                    f64_store_bits((*src_arr).element_at(i));
                } else if ((*dst_arr).is_byte_packed() || (*dst_arr).is_u64_packed())
                    && !slot_is_int_like((*src_arr).element_at(i))
                {
                    int_list_extend_trap();
                }
            }
            for i in 0..n as usize {
                if !rt_array_push_grow(dst, (*src_arr).element_at(i)) {
                    return false;
                }
            }
            return true;
        }
        if (*dst_arr).is_byte_packed() {
            let needed = (*dst_arr).len + n;
            if needed > (*dst_arr).capacity {
                let old_cap = (*dst_arr).capacity;
                let new_cap = needed.max(old_cap * 2).max(4);
                let old_layout = byte_array_data_layout(old_cap);
                let new_size = byte_array_data_layout(new_cap).size();
                let new_data = if (*dst_arr).data.is_null() {
                    crate::oom::alloc_zeroed("array growth", byte_array_data_layout(new_cap)) as *mut RuntimeValue
                } else {
                    crate::oom::realloc("array growth", (*dst_arr).data as *mut u8, old_layout, new_size) as *mut RuntimeValue
                };
                let new_tail_bytes = new_size - old_cap as usize;
                if new_tail_bytes > 0 {
                    std::ptr::write_bytes((new_data as *mut u8).add(old_cap as usize), 0, new_tail_bytes);
                }
                note_array_data_swap((*dst_arr).data, old_layout.size(), new_size);
                (*dst_arr).data = new_data;
                (*dst_arr).capacity = new_cap;
            }
            std::ptr::copy_nonoverlapping(
                (*src_arr).data as *const u8,
                ((*dst_arr).data as *mut u8).add((*dst_arr).len as usize),
                n as usize,
            );
            (*dst_arr).len += n;
            return true;
        }

        let needed = (*dst_arr).len + n;
        if needed > (*dst_arr).capacity {
            let old_cap = (*dst_arr).capacity;
            let new_cap = needed.max(old_cap * 2).max(4);
            let old_layout = array_data_layout(old_cap);
            let new_size = array_data_layout(new_cap).size();
            let new_data = if (*dst_arr).data.is_null() {
                crate::oom::alloc_zeroed("array growth", array_data_layout(new_cap)) as *mut RuntimeValue
            } else {
                crate::oom::realloc("array growth", (*dst_arr).data as *mut u8, old_layout, new_size) as *mut RuntimeValue
            };
            let old_len_bytes = old_cap as usize * std::mem::size_of::<RuntimeValue>();
            let new_tail_bytes = new_size - old_len_bytes;
            if new_tail_bytes > 0 {
                std::ptr::write_bytes((new_data as *mut u8).add(old_len_bytes), 0, new_tail_bytes);
            }
            note_array_data_swap((*dst_arr).data, old_layout.size(), new_size);
            (*dst_arr).data = new_data;
            (*dst_arr).capacity = new_cap;
        }
        std::ptr::copy_nonoverlapping(
            (*src_arr).data,
            (*dst_arr).data.add((*dst_arr).len as usize),
            n as usize,
        );
        (*dst_arr).len += n;
        true
    }
}

/// Extend a statically floating array, validating the complete source before
/// changing the destination. A negative word hint means signed, positive means
/// unsigned, and zero recovers the packed source's own storage convention.
#[no_mangle]
pub extern "C" fn rt_float_array_extend(
    dst: RuntimeValue, src: RuntimeValue, bits: i64, word_hint: i64,
) -> bool {
    fn bad_array() -> ! {
        eprintln!("Runtime error: floating array extend expects an array argument and a floating destination.");
        crate::sandbox_exit::before_fatal();
        std::process::exit(70);
    }
    let Some(dst_arr) = get_typed_ptr_mut_packed::<RuntimeArray>(dst, HeapObjectType::Array) else { bad_array() };
    let Some(src_arr) = get_typed_ptr_packed::<RuntimeArray>(src, HeapObjectType::Array) else { bad_array() };
    unsafe {
        if !matches!(bits, 32 | 64) || (*dst_arr).is_byte_packed() || (*dst_arr).is_int_word_packed() {
            bad_array();
        }
        let n = (*src_arr).len;
        let first = (*dst_arr).len;
        if first.saturating_add(n) > (isize::MAX as u64 / 8) { return false; }
        if n == 0 { return true; }
        let floats = (*src_arr).is_f64_packed();
        let words = (*src_arr).is_int_word_packed();
        let bytes = (*src_arr).is_byte_packed();
        // An erased (`any` / `[any]`) source has `word_hint == 0`: only
        // runtime float elements are accepted; integer lists behind `any` trap.
        if (words || bytes) && word_hint == 0 {
            typed_f64_store_type_trap();
        }
        let signed = word_hint < 0;
        if !floats && !words && !bytes {
            for i in 0..n as usize {
                let elem = *(*src_arr).data.add(i);
                if word_hint != 0 {
                    float_array_typed_int_input(elem, bits);
                } else {
                    rt_float_array_numeric_input(elem, bits);
                }
            }
        }
        if !rt_array_reserve(dst, n as i64) { return false; }
        // The reserve may have moved the data buffer of a self-extension.
        let src_data = (*src_arr).data;
        let dst_data = (*dst_arr).data.add(first as usize);
        let packed_dst = (*dst_arr).is_f64_packed();
        if floats && packed_dst && bits == 64 {
            std::ptr::copy(src_data, dst_data, n as usize);
        } else {
            for i in 0..n as usize {
                let value = if floats {
                    let f = *src_data.cast::<f64>().add(i);
                    if bits == 32 { (f as f32) as f64 } else { f }
                } else if bytes {
                    *src_data.cast::<u8>().add(i) as f64
                } else if words && signed {
                    let word = *src_data.cast::<i64>().add(i);
                    if bits == 32 { (word as f32) as f64 } else { word as f64 }
                } else if words {
                    let word = *src_data.cast::<u64>().add(i);
                    if bits == 32 { (word as f32) as f64 } else { word as f64 }
                } else if word_hint != 0 {
                    float_array_typed_int_input(*src_data.add(i), bits)
                } else {
                    rt_float_array_numeric_input(*src_data.add(i), bits)
                };
                if packed_dst {
                    *dst_data.cast::<f64>().add(i) = value;
                } else {
                    *dst_data.add(i) = RuntimeValue::from_float(value);
                }
            }
        }
        (*dst_arr).len = first + n;
        true
    }
}

/// Push element without grow (legacy behavior)
#[no_mangle]
pub extern "C" fn rt_array_push_no_grow(array: RuntimeValue, value: RuntimeValue) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        unpack_for_foreign_value(arr, value);
        if (*arr).len >= (*arr).capacity || (*arr).data.is_null() {
            return false;
        }
        if (*arr).is_byte_packed() {
            *((*arr).data as *mut u8).add((*arr).len as usize) = int_store_word(value) as u8;
            (*arr).len += 1;
            return true;
        }
        if (*arr).is_u64_packed() {
            *((*arr).data as *mut u64).add((*arr).len as usize) = packed_store_word(arr, value);
            (*arr).len += 1;
            return true;
        }
        *(*arr).data.add((*arr).len as usize) = value;
        (*arr).len += 1;
        true
    }
}

#[no_mangle]
pub extern "C" fn rt_array_new_with_cap_i64(cap: i64) -> RuntimeValue {
    rt_array_new_uninit(cap as u64)
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_new_with_cap(cap: i64) -> RuntimeValue {
    rt_array_new_uninit(cap as u64)
}

#[no_mangle]
pub extern "C" fn rt_array_new_with_cap_u64(cap: i64) -> RuntimeValue {
    rt_array_new_uninit_u64(cap as u64)
}

#[no_mangle]
pub extern "C" fn rt_array_new_with_cap_text(cap: i64) -> RuntimeValue {
    rt_array_new_uninit(cap as u64)
}

#[no_mangle]
pub extern "C" fn rt_array_new_with_cap_js_value(cap: i64) -> RuntimeValue {
    rt_array_new_uninit(cap as u64)
}

#[no_mangle]
pub extern "C" fn rt_array_new_with_cap_bool(cap: i64) -> RuntimeValue {
    rt_array_new_uninit(cap as u64)
}

/// Pop an element from an array
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_pop(array: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        if (*arr).len == 0 || (*arr).data.is_null() {
            return RuntimeValue::NIL;
        }
        (*arr).len -= 1;
        if (*arr).is_byte_packed() {
            return RuntimeValue::from_int(*((*arr).data as *const u8).add((*arr).len as usize) as i64);
        }
        if (*arr).is_f64_packed() {
            return RuntimeValue::from_float((*arr).f64_at((*arr).len as usize));
        }
        if (*arr).is_u64_packed() {
            return (*arr).word_to_value(*((*arr).data as *const u64).add((*arr).len as usize));
        }
        *(*arr).data.add((*arr).len as usize)
    }
}

/// Remove the element at `index` from an array IN PLACE and return THAT ELEMENT.
///
/// This function did not exist until 2026-08-08, even though
/// `method_registry/builtins.rs` had declared array `remove` as
/// `RuntimeFn::Simple("rt_array_remove")` all along — the symbol was referenced
/// by the registry and implemented nowhere. Codegen's name-keyed method table
/// therefore mapped a bare `.remove(i)` to `rt_dict_remove` for EVERY receiver,
/// and `rt_dict_remove` type-checks its receiver as a Dict: on an Array it took
/// the `as_typed_ptr!` early-out, returned NIL, and mutated nothing. So
/// `arr.remove(1)` was a complete no-op on the compiled lane that also discarded
/// the element it was supposed to return.
/// See doc/08_tracking/bug/array_remove_returns_mutated_array_not_removed_element_2026-07-20.md
///
/// CONTRACT — returns the REMOVED ELEMENT, mutates the receiver in place. This
/// matches the sibling `rt_array_pop` directly above (in-place, returns the
/// element, declared `is_mutating: true`) and `rt_dict_remove` (removes the
/// entry, returns the VALUE). Returning the mutated array — what the AST
/// interpreter used to do — had no runtime implementation, no HIR type, and no
/// spec behind it.
///
/// An index outside the array removes nothing: while seed-JIT code runs it is
/// the runtime error of `a[i]` (exit 1); every other lane gets NIL. A negative
/// index does not count from the end.
/// Bug: seed_jit_drops_out_of_range_write_remove_insert_2026-12-23
/// It must never panic: this is `extern "C"` and unwinding
/// across the FFI boundary from JIT-compiled code is undefined behaviour.
///
/// All three storage layouts are handled, exactly as `rt_array_pop` does. Byte-
/// and u64-packed arrays store raw scalars rather than tagged `RuntimeValue`s,
/// so their element must be read through the correctly-sized pointer and
/// re-tagged with `from_int`; reading a packed array as `RuntimeValue` would
/// hand back a raw, untagged integer that the caller then misdecodes.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_remove(array: RuntimeValue, index: i64) -> RuntimeValue {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        let len = (*arr).len;
        if (*arr).data.is_null() || index < 0 || (index as u64) >= len {
            report_index_oob_under_jit(array, index);
            return RuntimeValue::NIL;
        }
        let idx = index as usize;
        let last = (len - 1) as usize;

        if (*arr).is_byte_packed() {
            let base = (*arr).data as *mut u8;
            let removed = *base.add(idx) as i64;
            // Shift the tail down one slot. `copy` (memmove) is required, not
            // `copy_nonoverlapping`: source and destination overlap by design.
            std::ptr::copy(base.add(idx + 1), base.add(idx), last - idx);
            (*arr).len -= 1;
            return RuntimeValue::from_int(removed);
        }
        if (*arr).is_u64_packed() {
            let base = (*arr).data as *mut u64;
            let removed = *base.add(idx);
            std::ptr::copy(base.add(idx + 1), base.add(idx), last - idx);
            (*arr).len -= 1;
            if (*arr).is_f64_packed() {
                return RuntimeValue::from_float(f64::from_bits(removed));
            }
            return (*arr).word_to_value(removed);
        }
        let base = (*arr).data;
        let removed = *base.add(idx);
        std::ptr::copy(base.add(idx + 1), base.add(idx), last - idx);
        (*arr).len -= 1;
        removed
    }
}

/// Insert `value` BEFORE `index` IN PLACE (`index == len` appends). Returns
/// true when inserted. A negative index or `index > len` inserts nothing: while
/// seed-JIT code runs it is the runtime error of `a[i]` (exit 1), as in the
/// interpreter; every other lane gets false, and so does a non-array receiver.
/// Never panics (extern "C").
/// Bug: seed_jit_drops_out_of_range_write_remove_insert_2026-12-23
///
/// Built on `rt_array_push` + `rt_array_get`/`rt_array_set` so growth and all
/// three storage layouts (tagged, byte-packed, u64-packed) are handled by the
/// existing primitives. The C lane twin in runtime_native.c is identical.
#[no_mangle]
pub extern "C" fn rt_array_insert(array: RuntimeValue, index: i64, value: RuntimeValue) -> bool {
    let len = rt_array_len(array);
    if len < 0 {
        return false;
    }
    if index < 0 || index > len {
        report_index_oob_under_jit(array, index);
        return false;
    }
    if !rt_array_push(array, value) {
        return false;
    }
    if index == len {
        return true;
    }
    // One overlapping copy shifts the tail (inherent O(n), no per-element
    // calls); the new slot is then written through rt_array_set so packed
    // layouts store the value exactly as push did.
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        let elem = if (*arr).is_byte_packed() {
            1usize
        } else if (*arr).is_u64_packed() {
            std::mem::size_of::<u64>()
        } else {
            std::mem::size_of::<RuntimeValue>()
        };
        let base = (*arr).data as *mut u8;
        let idx = index as usize;
        std::ptr::copy(base.add(idx * elem), base.add((idx + 1) * elem), (len as usize - idx) * elem);
    }
    rt_array_set(array, index, value)
}

/// `remove`: receiver-dispatched, so a bare `.remove(k)` is safe on an untyped
/// receiver.
///
/// Codegen's method table is keyed on the METHOD NAME ALONE and carries no
/// receiver type (see `is_bare_builtin_collection_method` in
/// codegen/instr/closures_structs.rs, where `("remove", 1)` is already listed
/// as an erased-receiver hazard). Routing that name straight to
/// `rt_dict_remove` is what silently broke every array `.remove(i)` on the
/// compiled lane. This dispatcher inspects the receiver's heap type at runtime
/// and picks the right implementation, the same shape already used by
/// `rt_pop`, `rt_reverse` and `rt_index_of`.
///
/// A non-Array, non-Dict receiver falls through to `rt_dict_remove`, preserving
/// the previous behaviour for every receiver that is not an array — this change
/// only ever ADDS the array case.
///
/// NAMED `rt_collection_remove`, NOT `rt_remove`. `rt_remove` is already taken,
/// by the POSIX file-deletion wrapper `int64_t rt_remove(const char *path)` in
/// `src/runtime/runtime_hosted_fs.c` (and `src/runtime/runtime.c`). Defining a
/// second `rt_remove` produced a hard `rust-lld: error: duplicate symbol` —
/// which is the GOOD outcome. The repo builds some link steps with `-z muldefs`
/// (see reference: "muldefs makes duplicate symbols silent, not fatal"), and
/// under that flag the linker would silently pick one definition: every
/// `arr.remove(i)` would have called `unlink()` on a pointer-shaped index, or
/// every file delete would have gone to the collection helper.
#[no_mangle]
pub extern "C" fn rt_collection_remove(receiver: RuntimeValue, key: RuntimeValue) -> RuntimeValue {
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        // Array indices arrive as TAGGED ints; `as_int` untags (an arithmetic
        // shift). It is explicitly documented as UNDEFINED on a non-int, so the
        // `is_int` test is required, not defensive padding — calling it on, say,
        // a heap pointer would yield a garbage index. A non-integer index on an
        // array is out of range by definition, and `rt_array_remove` treats a
        // negative index as a no-op.
        let index = if key.is_int() { key.as_int() } else { -1 };
        return rt_array_remove(receiver, index);
    }
    crate::value::dict::rt_dict_remove(receiver, key)
}

/// `set`: receiver-dispatched for erased collection receivers.
///
/// The interpreter has implemented `[T].set(i, v)` since 2026-11-03 — bool
/// result, negative index counts from the end, out-of-range returns false with
/// no mutation, exactly `rt_array_set` (see
/// doc/08_tracking/bug/array_set_missing_on_interpreter_2026-08-18.md). The
/// erased compiled-lane dispatch lands here for ANY receiver, so an Array must
/// take those same semantics rather than fail closed: before this arm,
/// `a.set(0, 9)` on the JIT/native lanes aborted with "Method 'set' not found
/// on type 'Array'" while the interpreter accepted it.
///
/// Dict keeps its fluent receiver result; Tuple and every other receiver keep
/// the loud method-not-found path (the interpreter has no `tuple.set` either).
#[no_mangle]
pub extern "C" fn rt_collection_set(receiver: RuntimeValue, key: RuntimeValue, value: RuntimeValue) -> RuntimeValue {
    if get_typed_ptr::<crate::value::dict::RuntimeDict>(receiver, HeapObjectType::Dict).is_some() {
        let _ = crate::value::dict::rt_dict_set(receiver, key, value);
        return receiver;
    }
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        // Array indices arrive TAGGED; `as_index_i64` decodes every integer
        // representation the tag uses — the same decode `rt_index_set` applies.
        // A non-integer key is out of range by definition and must return FALSE
        // with NO mutation: substituting -1 here would normalize to `len-1` and
        // silently overwrite the last element.
        let Some(index) = key.as_index_i64() else {
            return RuntimeValue::FALSE;
        };
        return RuntimeValue::from_bool(rt_array_set(receiver, index, value));
    }

    let type_name = collection_set_missing_type(receiver);
    unsafe { crate::value::rt_method_not_found(type_name.as_ptr(), type_name.len() as u64, b"set".as_ptr(), 3) }
}

fn collection_set_missing_type(receiver: RuntimeValue) -> &'static [u8] {
    match receiver.heap_type() {
        Some(HeapObjectType::Array) => b"Array",
        Some(HeapObjectType::Tuple) => b"Tuple",
        _ => b"<unknown type>",
    }
}

#[cfg(test)]
mod collection_set_tests {
    use super::{
        collection_set_missing_type, rt_array_len, rt_array_new, rt_array_push, rt_collection_set, rt_index_get,
        rt_string_new, rt_tuple_new,
    };
    use crate::value::dict::{rt_dict_get, rt_dict_new};
    use crate::value::RuntimeValue;

    #[test]
    fn erased_dict_set_mutates_and_returns_the_receiver() {
        let dict = rt_dict_new(0);
        let key = RuntimeValue::from_int(7);
        let value = RuntimeValue::from_int(99);
        assert_eq!(rt_collection_set(dict, key, value), dict);
        assert_eq!(rt_dict_get(dict, key), value);
    }

    #[test]
    fn tuple_keeps_its_method_not_found_identity() {
        // Arrays no longer reach `collection_set_missing_type` (`.set` is a real
        // array method since 2026-11-05); Tuple and unknown receivers still fail
        // closed through it.
        assert_eq!(collection_set_missing_type(rt_tuple_new(3)), b"Tuple");
    }

    // doc/08_tracking/bug/array_set_missing_on_interpreter_2026-08-18.md: the
    // interpreter gained `[T].set(i, v)` (bool result, `rt_array_set`
    // semantics) but the erased compiled-lane dispatch still funneled
    // `a.set(i, v)` into `rt_collection_set`, which aborted with
    // "Method 'set' not found on type 'Array'". This child-process test is the
    // JIT/native-lane regression: pre-fix the child aborts (exit 70), post-fix
    // it exits 0 having asserted the full `rt_array_set` contract.
    #[test]
    fn erased_array_set_mutates_in_place_and_returns_bool() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("--exact")
            .arg("value::collections::collection_set_tests::erased_array_set_accepts_child")
            .arg("--nocapture")
            .env("SIMPLE_COLLECTION_SET_ACCEPT_CHILD", "1")
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(0),
            "array.set through rt_collection_set must succeed (pre-fix it loudly \
             rejected arrays): stderr={}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    #[test]
    fn erased_array_set_accepts_child() {
        if std::env::var_os("SIMPLE_COLLECTION_SET_ACCEPT_CHILD").is_none() {
            return;
        }
        let arr = rt_array_new(0);
        rt_array_push(arr, RuntimeValue::from_int(5));
        rt_array_push(arr, RuntimeValue::from_int(3));
        rt_array_push(arr, RuntimeValue::from_int(1));

        // In range: returns TRUE and mutates in place.
        let ok = rt_collection_set(arr, RuntimeValue::from_int(0), RuntimeValue::from_int(99));
        assert!(ok.as_bool(), "in-range array set must return true");
        assert_eq!(rt_index_get(arr, RuntimeValue::from_int(0)).as_int(), 99);

        // Negative index counts from the end (`rt_array_set` contract).
        let ok_neg = rt_collection_set(arr, RuntimeValue::from_int(-1), RuntimeValue::from_int(7));
        assert!(ok_neg.as_bool(), "negative-index array set must return true");
        assert_eq!(rt_index_get(arr, RuntimeValue::from_int(2)).as_int(), 7);

        // Out of range on either side: returns FALSE, no mutation.
        let oob = rt_collection_set(arr, RuntimeValue::from_int(10), RuntimeValue::from_int(1));
        assert!(!oob.as_bool());
        let oob_neg = rt_collection_set(arr, RuntimeValue::from_int(-10), RuntimeValue::from_int(1));
        assert!(!oob_neg.as_bool());
        assert_eq!(rt_array_len(arr), 3);
        assert_eq!(rt_index_get(arr, RuntimeValue::from_int(1)).as_int(), 3);

        // Non-integer keys (text, float) must be rejected with NO mutation:
        // `rt_index_set`'s Array contract is `as_index_i64() == None => false`.
        // An earlier version of this arm substituted -1 for a non-int key,
        // which `normalize_index` turned into len-1 and silently overwrote
        // the LAST element (parallel-review P1, 2026-11-05).
        let text_key = rt_string_new(b"k".as_ptr(), 1);
        let text_res = rt_collection_set(arr, text_key, RuntimeValue::from_int(42));
        assert!(!text_res.as_bool(), "text key must return false, not overwrite the last element");
        let float_res = rt_collection_set(arr, RuntimeValue::from_float(1.5), RuntimeValue::from_int(42));
        assert!(!float_res.as_bool(), "float key must return false, not overwrite the last element");
        assert_eq!(rt_array_len(arr), 3);
        assert_eq!(
            rt_index_get(arr, RuntimeValue::from_int(2)).as_int(),
            7,
            "last element must be intact after non-integer-key rejections"
        );
    }

    fn assert_rejected_child(kind: &str) {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("--exact")
            .arg(format!(
                "value::collections::collection_set_tests::{kind}_set_rejection_child"
            ))
            .arg("--nocapture")
            .env("SIMPLE_COLLECTION_SET_REJECTION_CHILD", "1")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(70), "{kind}.set must fail loudly");
        let stderr = String::from_utf8_lossy(&output.stderr);
        let type_name = if kind == "array" { "Array" } else { "Tuple" };
        assert!(
            stderr.contains(type_name),
            "missing receiver type in diagnostic: {stderr}"
        );
        assert!(stderr.contains("set"), "missing method in diagnostic: {stderr}");
    }

    #[test]
    fn tuple_set_rejection_is_loud() {
        assert_rejected_child("tuple");
    }

    #[test]
    fn tuple_set_rejection_child() {
        if std::env::var_os("SIMPLE_COLLECTION_SET_REJECTION_CHILD").is_some() {
            rt_collection_set(rt_tuple_new(0), RuntimeValue::from_int(1), RuntimeValue::from_int(2));
        }
    }
}

/// Clear all elements from an array
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_clear(array: RuntimeValue) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        (*arr).len = 0;
        true
    }
}

/// Ensure the array can hold `len + additional` elements without regrowing.
///
/// `[T].reserve(additional)` is a capacity hint, exactly like the pure-Simple
/// core's `array_reserve` (src/runtime/simple_core/core_array.spl): it never
/// changes `len` or any element; it only reallocates the backing buffer when
/// the current capacity is insufficient. The `RuntimeArray` header stays at a
/// stable address across the grow (only `data` may move), so callers holding
/// the array handle need no rebind. A grow that fails stops the process.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_reserve(array: RuntimeValue, additional: i64) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if additional <= 0 {
            return true;
        }
        let len = (*arr).len;
        let needed = len.saturating_add(additional as u64);
        if needed <= (*arr).capacity {
            return true;
        }
        let old_cap = (*arr).capacity;
        let new_cap = needed.max((old_cap.saturating_mul(2)).max(4));
        if (*arr).is_byte_packed() {
            let old_layout = byte_array_data_layout(old_cap);
            let new_size = byte_array_data_layout(new_cap).size();
            let new_data = if (*arr).data.is_null() {
                crate::oom::alloc_zeroed("array growth", byte_array_data_layout(new_cap)) as *mut RuntimeValue
            } else {
                crate::oom::realloc("array growth", (*arr).data as *mut u8, old_layout, new_size) as *mut RuntimeValue
            };
            let new_tail_bytes = new_size - old_cap as usize;
            if new_tail_bytes > 0 {
                std::ptr::write_bytes((new_data as *mut u8).add(old_cap as usize), 0, new_tail_bytes);
            }
            note_array_data_swap((*arr).data, old_layout.size(), new_size);
            (*arr).data = new_data;
            (*arr).capacity = new_cap;
            return true;
        }
        let old_layout = array_data_layout(old_cap);
        let new_size = array_data_layout(new_cap).size();
        let new_data = if (*arr).data.is_null() {
            crate::oom::alloc_zeroed("array growth", array_data_layout(new_cap)) as *mut RuntimeValue
        } else {
            crate::oom::realloc("array growth", (*arr).data as *mut u8, old_layout, new_size) as *mut RuntimeValue
        };
        // Zero-init the newly grown tail so later reads of unwritten slots
        // return NIL instead of leaked memory.
        let old_len_bytes = old_cap as usize * std::mem::size_of::<RuntimeValue>();
        let new_tail_bytes = new_size - old_len_bytes;
        if new_tail_bytes > 0 {
            std::ptr::write_bytes((new_data as *mut u8).add(old_len_bytes), 0, new_tail_bytes);
        }
        note_array_data_swap((*arr).data, old_layout.size(), new_size);
        (*arr).data = new_data;
        (*arr).capacity = new_cap;
        true
    }
}

/// Reclaim flat-parser scratch heap objects after conversion creates owned
/// frontend values. Each parser thread owns at most one scope.
extern "C" {
    fn rt_transient_raw_scope_begin() -> i32;
    /// Todo 1149: 1 = the live transient scope reclaims the raw block, 0 = a
    /// registered block no scope owns, -1 = not a registered raw block.
    fn spl_raw_block_scope_owner_v1(ptr: usize) -> i32;
    fn spl_object_release_ok_v1(token: i64, live_scope_id: i64) -> i64;
    fn rt_transient_raw_scope_pause() -> i32;
    fn rt_transient_raw_scope_end() -> i32;
    fn rt_transient_raw_words(value: i64, words: *mut *const usize, canonical_ptr: *mut usize) -> i64;
    /// `rt_transient_raw_words` plus the block's pointer map (src/runtime/rt_ptrmap.h):
    /// bit i set = word i is walked; `u64::MAX` for an unmapped block.
    fn spl_transient_raw_words_ptrmap_v1(
        value: i64,
        words: *mut *const usize,
        canonical_ptr: *mut usize,
        ptrmap: *mut u64,
    ) -> i64;
    fn spl_transient_ptrmap_mode_v1(mode: i32) -> i32;
    fn spl_transient_ptrmap_recorded_v1(value: i64) -> u64;
    fn spl_transient_ptrmap_census_note_v1(block: usize, words: u64, map: u64, slot: u64, word: u64);
    fn spl_transient_raw_promote_all_v1(ptrs: *const usize, count: i64) -> i32;
}

/// `SIMPLE_TRANSIENT_PTRMAP=census`: the walk stays conservative and reports
/// every declared-scalar word that holds a live reference. The C side reports
/// raw-block targets; this reports runtime heap objects (an array, dict or
/// text handle kept in an `i64` field), which only this walker can classify.
fn transient_ptrmap_census_enabled() -> bool {
    unsafe { spl_transient_ptrmap_mode_v1(-1) == 2 }
}

fn transient_ptrmap_census_heap_words(block: usize, raw_words: &[usize]) {
    let recorded = unsafe { spl_transient_ptrmap_recorded_v1(block as i64) };
    if recorded == u64::MAX {
        return;
    }
    for (index, word) in raw_words.iter().enumerate().take(30) {
        if (recorded >> index) & 1 == 0 && RuntimeValue(*word as u64).heap_type().is_some() {
            unsafe {
                spl_transient_ptrmap_census_note_v1(block, raw_words.len() as u64, recorded, index as u64, *word as u64)
            };
        }
    }
}

/// Words of a raw block that the promote/adopt walk follows. A word whose
/// bit is clear in `ptrmap` is a declared scalar: an integer there may equal
/// a live block start and must not be taken for a reference.
fn transient_raw_walked_words(raw_words: &[usize], ptrmap: u64) -> impl Iterator<Item = RuntimeValue> + '_ {
    raw_words
        .iter()
        .enumerate()
        .filter(move |(index, _)| ptrmap == u64::MAX || *index >= 30 || (ptrmap >> *index) & 1 == 1)
        .map(|(_, word)| RuntimeValue(*word as u64))
}

#[no_mangle]
pub extern "C" fn rt_transient_array_scope_begin() -> bool {
    TRANSIENT_HEAP_SCOPE.with(|slot| {
        let mut slot = slot.borrow_mut();
        if slot.is_some() {
            return false;
        }
        let Some(id) = next_transient_scope_identity(&TRANSIENT_HEAP_NEXT_ID) else {
            return false;
        };
        if unsafe { rt_transient_raw_scope_begin() } == 0 {
            return false;
        }
        let inbox = Arc::new(ForeignUntrackInbox::new());
        let inbox_reg = register_foreign_untrack_inbox(&inbox);
        *slot = Some(TransientHeapScope {
            id,
            paused: false,
            objects: Vec::new(),
            by_ptr: Default::default(),
            indexed: 0,
            index_ambiguous: false,
            promoted: Default::default(),
            inbox,
            inbox_reg: Some(inbox_reg),
        });
        true
    })
}

/// Test hook: force the ambiguous-index fallback on this thread's scope.
#[cfg(test)]
pub(crate) fn transient_scope_force_index_ambiguous() {
    TRANSIENT_HEAP_SCOPE.with(|slot| {
        if let Some(scope) = slot.borrow_mut().as_mut() {
            scope.sync_index();
            scope.index_ambiguous = true;
        }
    });
}

/// Read this thread's actual scope; no mutation, allocation or lease grant.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_transient_array_scope_state_v1() -> i64 {
    TRANSIENT_HEAP_SCOPE.with(|slot| match slot.borrow().as_ref() {
        None => 0,
        Some(scope) if scope.paused => 2,
        Some(_) => 1,
    })
}

fn next_transient_scope_identity(counter: &std::sync::atomic::AtomicU32) -> Option<u32> {
    use std::sync::atomic::Ordering as AtomicOrdering;
    simple_common::atomic_update::update_u32(counter, AtomicOrdering::Relaxed, AtomicOrdering::Relaxed, |next| {
        if next == 0 {
            None
        } else {
            Some(next.checked_add(1).unwrap_or(0))
        }
    })
    .ok()
}

/// Current-thread allocator identity; observing it never opens or claims a scope.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_transient_array_scope_identity_v1() -> i64 {
    TRANSIENT_HEAP_SCOPE.with(|slot| slot.borrow().as_ref().map_or(0, |scope| i64::from(scope.id)))
}

/// Actual new-object owner, with disjoint signed domains; observation only.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_allocation_owner_identity_v1() -> i64 {
    TRANSIENT_HEAP_SCOPE.with(|scope| {
        let scope = scope.borrow();
        let running = scope.as_ref().is_some_and(|scope| !scope.paused);
        SESSION_HEAP.with(|session| {
            if let Some(session) = session.borrow().as_ref() {
                if allocation_uses_session_v1(session.alloc_depth, running) {
                    return -i64::from(session.id);
                }
            }
            if running { i64::from(scope.as_ref().unwrap().id) } else { 0 }
        })
    })
}

#[cfg(test)]
#[path = "transient_scope_state_tests.rs"]
mod transient_scope_state_tests;

#[no_mangle]
pub extern "C" fn rt_transient_array_scope_pause() -> bool {
    TRANSIENT_HEAP_SCOPE.with(|slot| {
        let mut slot = slot.borrow_mut();
        let Some(scope) = slot.as_mut() else {
            return false;
        };
        if unsafe { rt_transient_raw_scope_pause() } == 0 {
            return false;
        }
        scope.drain_pending();
        scope.paused = true;
        true
    })
}

fn transient_heap_children(value: RuntimeValue) -> Option<Vec<RuntimeValue>> {
    if !value.is_heap() {
        return Some(Vec::new());
    }
    match value.heap_type()? {
        HeapObjectType::Array => {
            let ptr = get_typed_ptr_packed::<RuntimeArray>(value, HeapObjectType::Array)?;
            unsafe {
                let array = &*ptr;
                // Same validated-bound contract as the Dict arm: `as_slice`
                // iterates `len` element words, so refuse a header whose len
                // exceeds its capacity instead of overrunning the buffer.
                // Valid constructors and mutators always keep len <= capacity
                // (including the packed lanes, where len/capacity count bytes
                // or u64 words respectively), so a disagreement here means
                // corruption; the diagnostic makes the rare fire observable.
                if array.len > array.capacity {
                    eprintln!(
                        "rt_transient_heap_promote: rejecting corrupt array header \
                         (len={} capacity={} value=0x{:x})",
                        array.len,
                        array.capacity,
                        value.0
                    );
                    return None;
                }
                if array.is_byte_packed() || array.is_u64_packed() {
                    Some(Vec::new())
                } else {
                    Some(array.as_slice().to_vec())
                }
            }
        }
        HeapObjectType::Tuple => {
            let ptr = get_typed_ptr::<RuntimeTuple>(value, HeapObjectType::Tuple)?;
            unsafe { Some((*ptr).as_slice().to_vec()) }
        }
        HeapObjectType::Dict => {
            let ptr = get_typed_ptr::<RuntimeDict>(value, HeapObjectType::Dict)?;
            unsafe {
                let dict = &*ptr;
                // Validate the open-addressing header BEFORE any slot word is
                // used as an iteration bound: a corrupt or inflated bound turns
                // every promote pass into an unbounded walk of the raw entries
                // allocation (stage3 promotion-registry rewalk livelock,
                // doc/08_tracking/bug/stage3_promotion_registry_rewalk_livelock_
                // 2026-10-17.md), so reject the header instead of walking
                // garbage. The slot table is a raw side allocation owned by
                // the dict, not a heap container: the walk must never emit its
                // words as generic elements, and it must never rewrite
                // `len`/`capacity`/`data` — only occupied (key, value) pairs
                // are promoted. Iteration is clamped to the validated table
                // size, and `len` is used only to size the child buffer.
                // A null table with a live header is the EMPTY dict (previous
                // contract, unchanged); len/capacity disagreement can only
                // mean memory corruption, and the loud diagnostic exists so a
                // lane can prove or rule out this guard from its logs instead
                // of silently dropping children.
                if dict.data.is_null() {
                    return Some(Vec::new());
                }
                if dict.len > dict.capacity || dict.capacity > (1u64 << 32) {
                    eprintln!(
                        "rt_transient_heap_promote: rejecting corrupt dict header \
                         (len={} capacity={} value=0x{:x})",
                        dict.len,
                        dict.capacity,
                        value.0
                    );
                    return None;
                }
                let mut children = Vec::with_capacity(dict.len as usize * 2);
                for index in 0..dict.capacity as usize {
                    let key = *dict.data.add(index * 2);
                    if key.is_nil() {
                        continue;
                    }
                    children.push(key);
                    children.push(*dict.data.add(index * 2 + 1));
                }
                Some(children)
            }
        }
        HeapObjectType::Object => {
            let ptr = get_typed_ptr::<RuntimeObject>(value, HeapObjectType::Object)?;
            unsafe { Some((*ptr).fields().to_vec()) }
        }
        HeapObjectType::Closure => {
            let ptr = get_typed_ptr::<RuntimeClosure>(value, HeapObjectType::Closure)?;
            unsafe { Some((*ptr).captures().to_vec()) }
        }
        HeapObjectType::Enum => {
            let ptr = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum)?;
            unsafe {
                if ((*ptr).header.reserved & super::objects::RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 {
                    Some(Vec::new())
                } else {
                    Some(vec![(*ptr).payload])
                }
            }
        }
        HeapObjectType::Unit => {
            let ptr = get_typed_ptr::<super::heap::HeapUnit>(value, HeapObjectType::Unit)?;
            unsafe { Some(vec![(*ptr).inner_tagged_val]) }
        }
        _ => Some(Vec::new()),
    }
}

pub(crate) fn free_transient_heap(value: RuntimeValue) {
    if value.is_heap() && super::objects::heap_pin_defer_free(value.as_heap_ptr() as usize) {
        return; // pinned by a pending consumer; its last release frees it
    }
    match value.heap_type() {
        Some(HeapObjectType::String) => {
            let _ = rt_string_free(value);
        }
        Some(HeapObjectType::Array) => rt_array_free(value),
        Some(HeapObjectType::Tuple) => rt_tuple_free(value),
        Some(HeapObjectType::Dict) => super::dict::rt_dict_free(value),
        Some(
            HeapObjectType::Object
            | HeapObjectType::Closure
            | HeapObjectType::Enum
            | HeapObjectType::Unit
            | HeapObjectType::Float
            | HeapObjectType::UInt
            | HeapObjectType::Int,
        ) => unsafe {
            let ptr = value.as_heap_ptr();
            let size = (*ptr).size as usize;
            if let Ok(layout) = std::alloc::Layout::from_size_align(size, 8) {
                if unregister_heap_ptr_checked(ptr) {
                    std::alloc::dealloc(ptr as *mut u8, layout);
                }
            }
        },
        _ => (),
    }
}

/// Keep transient heap objects reachable from a retained graph when the scope ends.
/// True only if all of them are kept: a heap object that the scope or session of
/// another thread frees gives false, and then nothing was changed. Raw blocks of
/// another thread's open scope are taken over.
#[no_mangle]
pub extern "C" fn rt_transient_heap_promote(value: RuntimeValue) -> bool {
    // Only persistent leaves can skip traversal. Persistent containers may
    // acquire current-scope children without a write barrier. In particular,
    // MIR builds its temporary owner-root arrays AFTER pausing the scope;
    // skipping those roots frees their transient MirError records and turns a
    // nonfatal warning into a corrupted fatal diagnostic (f07 Result/?).
    // Keep the no-op contract for already-persistent immutable leaves, but
    // always walk registered arrays/dicts/objects/enums/closures below.
    if matches!(
        value.heap_type(),
        Some(HeapObjectType::String | HeapObjectType::Float | HeapObjectType::Int | HeapObjectType::UInt)
    ) {
        let root_ptr = value.as_heap_ptr();
        // Scope-owned registered roots are walked, never treated as persistent:
        // doc/08_tracking/bug/stage2_hir_worker_layer_eq_registry_segv_2026-10-23.md
        let scope_owned = TRANSIENT_HEAP_SCOPE.with(|slot| {
            slot.borrow_mut()
                .as_mut()
                .is_some_and(|scope| scope.owns_heap_ptr(root_ptr))
        });
        if !scope_owned && super::heap::is_registered_heap_ptr(root_ptr) {
            if heap_owned_elsewhere_possible() && heap_owned_elsewhere(value) {
                return false;
            }
            // An unowned root can still hold scope-owned children: allocations
            // made while the scope is paused are never tracked, so e.g. a
            // fresh `Some(batch)` built in reverse_reference_module_seal_v1
            // wraps a batch whose arrays the scope owns. Walk it whenever a
            // paused scope exists and the root has walkable children;
            // otherwise it is persistent and opaque, a valid no-op.
            let paused_scope = TRANSIENT_HEAP_SCOPE
                .with(|slot| slot.borrow().as_ref().is_some_and(|scope| scope.paused));
            if !paused_scope || value.heap_type().is_none() {
                return true;
            }
        }
    }
    let mut root_words = std::ptr::null();
    let mut root_ptr = 0usize;
    let root_raw = unsafe { rt_transient_raw_words(value.0 as i64, &mut root_words, &mut root_ptr) >= 0 };
    if !root_raw && !value.is_heap() {
        // Scalars, nil optionals and by-value struct copies (e.g. Span.empty()
        // through the generic T extern) own no transient heap state: there is
        // no scope-owned tag to retag, so promotion is a no-op success, not a
        // failure. 2026-10-22: without this, every file with no
        // @representation block failed
        // representation_parser_promote_transient_owner_v1 (nil pending
        // optional + empty span) and the retained parse panicked
        // "transient retained parser ownership failed" in the stage2 sanity.
        // Mirrors the C runtime exemption (runtime_native.c
        // rt_transient_heap_promote). Unknown heap kinds stay fail-closed
        // below: they may own state this walk cannot understand.
        return true;
    }
    // Cached once: an env lookup takes a lock and allocates, too costly per call.
    static RAW_PROMOTE_DEBUG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let raw_debug = *RAW_PROMOTE_DEBUG.get_or_init(|| {
        std::env::var_os("SIMPLE_TRANSIENT_RAW_PROMOTE_DEBUG").is_some_and(|v| v != "0")
    });
    if !root_raw && value.heap_type().is_none() {
        if raw_debug {
            eprintln!("[raw-promote] false exit=unknown-heap-kind word={:#x} is_heap={} heap_type={:?}", value.0, value.is_heap(), value.heap_type());
        }
        return false;
    }
    TRANSIENT_HEAP_SCOPE.with(|slot| {
        let mut slot = slot.borrow_mut();
        let Some(scope) = slot.as_mut() else {
            if raw_debug {
                eprintln!("[raw-promote] false exit=no-scope word={:#x}", value.0);
            }
            return false;
        };
        if !scope.paused {
            if raw_debug {
                eprintln!("[raw-promote] false exit=not-paused word={:#x}", value.0);
            }
            return false;
        }

        let census = transient_ptrmap_census_enabled();
        let mut pending = vec![value];
        let mut reachable_heap = super::heap::HeapPtrSet::<u64>::default();
        let mut reachable_raw = super::heap::HeapPtrSet::<usize>::default();
        let elsewhere_possible = heap_owned_elsewhere_possible();
        // The root is always walked; only reached children may be skipped as
        // committed earlier in an open share window.
        let mut is_root = true;
        while let Some(current) = pending.pop() {
            let may_skip = !std::mem::replace(&mut is_root, false);
            let mut words = std::ptr::null();
            let mut canonical_ptr = 0usize;
            let mut ptrmap = u64::MAX;
            let word_count =
                unsafe { spl_transient_raw_words_ptrmap_v1(current.0 as i64, &mut words, &mut canonical_ptr, &mut ptrmap) };
            if word_count >= 0 {
                if may_skip && transient_promote_share_committed(false, canonical_ptr) {
                    continue;
                }
                if !reachable_raw.insert(canonical_ptr) {
                    continue;
                }
                if word_count > 0 {
                    if words.is_null() {
                        if raw_debug {
                            eprintln!("[raw-promote] false exit=words-null current={:#x} canonical={:#x} count={}", current.0, canonical_ptr, word_count);
                        }
                        return false;
                    }
                    let raw_words = unsafe { std::slice::from_raw_parts(words, word_count as usize) };
                    if census {
                        transient_ptrmap_census_heap_words(canonical_ptr, raw_words);
                    }
                    pending.extend(transient_raw_walked_words(raw_words, ptrmap));
                }
                continue;
            }
            if may_skip && current.is_heap() && transient_promote_share_committed(true, current.as_heap_ptr() as usize) {
                continue;
            }
            if !reachable_heap.insert(current.0) {
                continue;
            }
            if elsewhere_possible
                && current.heap_type().is_some()
                && !scope.owns_heap_ptr(current.as_heap_ptr())
                && heap_owned_elsewhere(current)
            {
                if raw_debug {
                    eprintln!("[raw-promote] false exit=owned-elsewhere current={:#x} root_word={:#x}", current.0, value.0);
                }
                return false;
            }
            if let Some(children) = transient_heap_children(current) {
                pending.extend(children);
            }
        }
        if !promote_raw_blocks(&reachable_raw) {
            if raw_debug {
                eprintln!("[raw-promote] false exit=promote-refused root_word={:#x} raw_len={}", value.0, reachable_raw.len());
            }
            return false;
        }
        // BSM compatibility alias (design §4): with a live session, the
        // module-owned nodes move to the SESSION instead of becoming
        // permanent. The walk above stays FULL (no I2 pruning): legacy
        // callers may still violate I1 (e8152c252ad unowned roots holding
        // module-owned children). With no session this is unchanged.
        if SESSION_HEAP.with(|slot| slot.borrow().is_some()) {
            let mut released = Vec::new();
            scope.release_reachable(&reachable_heap, Some(&mut released));
            SESSION_HEAP.with(|slot| {
                if let Some(session) = slot.borrow_mut().as_mut() {
                    for value in released {
                        session.adopt(value);
                    }
                }
            });
        } else {
            scope.release_reachable(&reachable_heap, None);
        }
        // Fully committed: record it for later calls in an open share window.
        TRANSIENT_PROMOTE_SHARE.with(|share| {
            if let Some(share) = share.borrow_mut().as_mut() {
                share.heap.extend(
                    reachable_heap
                        .iter()
                        .map(|bits| RuntimeValue(*bits))
                        .filter(|value| value.is_heap())
                        .map(|value| value.as_heap_ptr() as usize),
                );
                share.raw.extend(reachable_raw.iter().copied());
            }
        });
        true
    })
}

/// All of them or, on false, none.
fn promote_raw_blocks(blocks: &super::heap::HeapPtrSet<usize>) -> bool {
    let blocks: Vec<usize> = blocks.iter().copied().collect();
    unsafe { spl_transient_raw_promote_all_v1(blocks.as_ptr(), blocks.len() as i64) != 0 }
}

fn transient_promote_share_committed(heap: bool, addr: usize) -> bool {
    TRANSIENT_PROMOTE_SHARE.with(|share| {
        share.borrow().as_ref().is_some_and(|share| {
            if heap {
                share.heap.contains(&addr)
            } else {
                share.raw.contains(&addr)
            }
        })
    })
}

/// Open a promotion share window over this thread's paused scope. Twin of the
/// C runtime's `rt_transient_heap_promote_share_begin` (runtime_native.c),
/// which documents the contract: inside the window the caller only promotes
/// and releases temporary root carriers (there is no write barrier), so a node
/// committed by an earlier call is not re-walked and the promoted set is
/// identical to unshared promotion. Returns false (no window) without a paused
/// scope.
#[no_mangle]
pub extern "C" fn rt_transient_heap_promote_share_begin() -> bool {
    if !transient_heap_scope_paused() {
        return false;
    }
    TRANSIENT_PROMOTE_SHARE.with(|share| *share.borrow_mut() = Some(TransientPromoteShare::default()));
    true
}

/// Close the promotion share window; true when one was open.
#[no_mangle]
pub extern "C" fn rt_transient_heap_promote_share_end() -> bool {
    TRANSIENT_PROMOTE_SHARE.with(|share| share.borrow_mut().take().is_some())
}

#[no_mangle]
pub extern "C" fn rt_transient_array_scope_end() -> bool {
    // A promotion share window never outlives its scope.
    TRANSIENT_PROMOTE_SHARE.with(|share| share.borrow_mut().take());
    let scope = TRANSIENT_HEAP_SCOPE.with(|slot| slot.borrow_mut().take());
    let Some(mut scope) = scope else {
        return false;
    };
    scope.inbox_reg.take();
    scope.drain_pending();
    // The ONE deferred compaction (BSM P0): drop objects promoted while the
    // index was ambiguous. The common path already tombstoned them to NIL.
    if !scope.promoted.is_empty() {
        let promoted = std::mem::take(&mut scope.promoted);
        scope.objects.retain(|object| !promoted.contains(&object.0));
    }
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    let live_before = super::heap::rt_heap_live_bytes()
        .saturating_add(super::heap::rt_heap_aux_live_bytes());
    free_transient_objects(&scope.objects);
    // Retire the scope's Vec/HashSets and the C raw scratch owner before
    // returning unused allocator pages. Promoted/session roots remain live.
    drop(scope);
    let ended = unsafe { rt_transient_raw_scope_end() != 0 };
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    if ended {
        let live_after = super::heap::rt_heap_live_bytes()
            .saturating_add(super::heap::rt_heap_aux_live_bytes());
        // A coarse reclamation threshold avoids a process-wide libc sweep
        // for tiny scratch scopes. These approximate process counters affect
        // only this advisory optimization, never ownership or admission.
        if live_before.saturating_sub(live_after) >= 16 * 1024 * 1024 {
            unsafe { libc::malloc_trim(0); }
        }
    }
    ended
}

/// Free every still-registered object in `objects` (module-scope end and
/// `rt_session_heap_end`, BSM I4 — one sweep).
fn free_transient_objects(objects: &[RuntimeValue]) {
    // One shard lock per 64K of that shard's objects (see `unregister_heap_ptrs_batch`):
    // the old per-object `free_transient_heap` took the registry mutex twice
    // per object, and each erase bumped the free epoch, so the next object's
    // validation always missed its cache and probed the process-wide set cold.
    // Exactly the objects `free_transient_heap` would free are erased here;
    // shared strings stay registered, as `rt_string_free` leaves them, and
    // closures and pinned objects take the per-object path below, where a
    // pinned one is orphaned (`heap_pin_defer_free`) rather than freed. An
    // isolated thread's argument copies are pinned by the thread that owns
    // this scope, so none can become pinned while the sweep runs.
    let mut erased = Vec::with_capacity(objects.len());
    let mut single = Vec::new();
    let pinned = super::objects::heap_pinned_addrs();
    super::heap::unregister_heap_ptrs_batch(
        objects,
        |value, ptr| unsafe {
            if pinned.as_ref().is_some_and(|addrs| addrs.contains(&(ptr as usize))) {
                single.push(value);
                return false;
            }
            match (*ptr).object_type {
                HeapObjectType::String => {
                    let shared = (*ptr).reserved & RT_STRING_FLAG_SHARED != 0;
                    if shared {
                        set_scope_owned(value, false);
                    }
                    !shared
                }
                HeapObjectType::Array | HeapObjectType::Tuple | HeapObjectType::Dict => true,
                HeapObjectType::Object
                | HeapObjectType::Enum
                | HeapObjectType::Unit
                | HeapObjectType::Float
                | HeapObjectType::UInt
                | HeapObjectType::Int => std::alloc::Layout::from_size_align((*ptr).size as usize, 8).is_ok(),
                HeapObjectType::Closure => {
                    single.push(value);
                    false
                }
                _ => false,
            }
        },
        &mut erased,
    );
    // Every erase is complete (all chunks) before the first free below.
    for (ptr, kind) in erased {
        unsafe { dealloc_erased_transient(ptr, kind) };
    }
    for value in single {
        free_transient_heap(value);
    }
}

// ============================================================================
// Build session heap (BSM T1) — design §3 I2-I4, §4. Twin of runtime_native.c.
// ============================================================================

fn module_scope_state() -> Option<bool> {
    TRANSIENT_HEAP_SCOPE.with(|slot| slot.borrow().as_ref().map(|scope| scope.paused))
}

/// 0 on failure: a session is already live on this thread, a module scope is
/// active on this thread, or the id space is exhausted.
#[no_mangle]
pub extern "C" fn rt_session_heap_begin() -> u32 {
    if module_scope_state().is_some() {
        return 0;
    }
    SESSION_HEAP.with(|slot| {
        let mut slot = slot.borrow_mut();
        if slot.is_some() {
            return 0;
        }
        use std::sync::atomic::Ordering::Relaxed;
        let mut id = SESSION_HEAP_NEXT_ID.load(Relaxed);
        while id != 0 {
            match SESSION_HEAP_NEXT_ID.compare_exchange_weak(id, id.wrapping_add(1), Relaxed, Relaxed) {
                Ok(_) => break,
                Err(current) => id = current,
            }
        }
        if id == 0 {
            return 0;
        }
        let inbox = Arc::new(ForeignUntrackInbox::new());
        let inbox_reg = register_foreign_untrack_inbox(&inbox);
        *slot = Some(SessionHeap {
            id,
            alloc_depth: 0,
            owned: Default::default(),
            inbox,
            inbox_reg: Some(inbox_reg),
        });
        id
    })
}

/// Frees every object the session still owns in ONE sweep (I4). Refused
/// while a module scope is active on this thread or for a non-live id.
#[no_mangle]
pub extern "C" fn rt_session_heap_end(session: u32) -> bool {
    if session == 0 || module_scope_state().is_some() {
        return false;
    }
    let taken = SESSION_HEAP.with(|slot| {
        let mut slot = slot.borrow_mut();
        if slot.as_ref().is_some_and(|live| live.id == session) {
            slot.take()
        } else {
            None
        }
    });
    let Some(heap) = taken else {
        return false;
    };
    // An entry `rt_array_free` already freed was erased from `owned`
    // (`transient_untrack_freed`); its address may now belong to an object
    // this session does not own.
    let mut heap = heap;
    heap.inbox_reg.take();
    heap.drain_pending();
    let objects = heap.take_owned_objects();
    free_transient_objects(&objects);
    drop(objects);
    // Release the session's own allocations before asking libc to
    // return unused arena pages. The TLS borrow and object registry locks are
    // already released; no live object ownership changes at this boundary.
    drop(heap);
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    unsafe {
        // The native-all runtime uses Rust's system allocator. Other global
        // allocators may not use glibc; trimming then remains harmless/advisory.
        libc::malloc_trim(0);
    }
    true
}

/// Depth-counted: while > 0, new objects belong to the session even inside a
/// running module scope (I3: session containers grow under the session).
#[no_mangle]
pub extern "C" fn rt_session_alloc_begin() -> bool {
    SESSION_HEAP.with(|slot| match slot.borrow_mut().as_mut() {
        Some(session) if session.alloc_depth < i32::MAX => {
            session.alloc_depth += 1;
            true
        }
        _ => false,
    })
}

#[no_mangle]
pub extern "C" fn rt_session_alloc_end() -> bool {
    SESSION_HEAP.with(|slot| match slot.borrow_mut().as_mut() {
        Some(session) if session.alloc_depth > 0 => {
            session.alloc_depth -= 1;
            true
        }
        _ => false,
    })
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_session_heap_id() -> u32 {
    SESSION_HEAP.with(|slot| slot.borrow().as_ref().map_or(0, |session| session.id))
}

// ============================================================================
// Sandbox heaps (JIT sandbox, compiler/src/interpreter_extern/jit_sandbox_native.rs)
// ============================================================================

/// A session heap that belongs to a JIT sandbox instance rather than to a
/// thread. The instance installs it as this thread's session heap while its
/// compiled code runs, so every object that code allocates is owned by the
/// instance, and frees all of them when the instance is cleaned up.
/// `alloc_depth` is 1, so objects go to it even inside a running module scope.
pub struct SandboxHeap(SessionHeap);

/// A new, empty sandbox heap; `None` when the session id space is exhausted.
pub fn sandbox_heap_new() -> Option<SandboxHeap> {
    use std::sync::atomic::Ordering::Relaxed;
    let mut id = SESSION_HEAP_NEXT_ID.load(Relaxed);
    while id != 0 {
        match SESSION_HEAP_NEXT_ID.compare_exchange_weak(id, id.wrapping_add(1), Relaxed, Relaxed) {
            Ok(_) => break,
            Err(current) => id = current,
        }
    }
    if id == 0 {
        return None;
    }
    let inbox = Arc::new(ForeignUntrackInbox::new());
    let inbox_reg = register_foreign_untrack_inbox(&inbox);
    Some(SandboxHeap(SessionHeap {
        id,
        alloc_depth: 1,
        owned: Default::default(),
        inbox,
        inbox_reg: Some(inbox_reg),
    }))
}

/// Make `heap` this thread's session heap (or none) and return the one it
/// replaces, which may be the host's own session or another instance's heap.
/// Every install is undone by a later swap with the returned value.
pub fn sandbox_heap_swap(heap: Option<SandboxHeap>) -> Option<SandboxHeap> {
    SESSION_HEAP.with(|slot| {
        let mut slot = slot.borrow_mut();
        std::mem::replace(&mut *slot, heap.map(|heap| heap.0)).map(SandboxHeap)
    })
}

/// Free every object `heap` still owns, in one sweep (like
/// `rt_session_heap_end`). Strings shared with process-wide caches and pinned
/// closures are left alone, as there.
pub fn sandbox_heap_free(heap: SandboxHeap) {
    let mut heap = heap.0;
    heap.inbox_reg.take();
    heap.drain_pending();
    let objects = heap.take_owned_objects();
    free_transient_objects(&objects);
    drop(heap);
}

/// Set or clear `RT_STRING_FLAG_SHARED` on a per-sandbox-instance cached literal
/// string so `rt_string_free` refuses to drop it while the instance lives, while
/// `rt_jit_sandbox_cleanup` can clear the flag right before `sandbox_heap_free`
/// sweeps and reclaims all instance-owned objects.
pub fn sandbox_string_set_shared(value: RuntimeValue, shared: bool) {
    let Some(ptr) = get_typed_ptr_mut::<RuntimeString>(value, HeapObjectType::String) else {
        return;
    };
    unsafe {
        if shared {
            (*ptr).header.reserved |= RT_STRING_FLAG_SHARED;
        } else {
            (*ptr).header.reserved &= !RT_STRING_FLAG_SHARED;
        }
    }
}

/// Move the module-owned part of `value`'s graph to the live session: nodes
/// the ACTIVE paused module scope owns leave its list and join the session;
/// the walk stops at any node the module scope does not own (I2), so the cost
/// is O(nodes the module allocated), never O(session). Root rules as in
/// `rt_transient_heap_promote`: scalars and registered non-module roots are a
/// no-op success. Raw struct blocks are always walked (their ownership is not
/// visible here) and promoted to permanent, as promote does — v1 sessions do
/// not own raw blocks. False without a live session or a paused module scope.
#[no_mangle]
pub extern "C" fn rt_transient_heap_adopt(value: RuntimeValue) -> bool {
    SESSION_ADOPT_VISITS.with(|visits| visits.set(0));
    if rt_session_heap_id() == 0 || module_scope_state() != Some(true) {
        return false;
    }
    let mut root_words = std::ptr::null();
    let mut root_ptr = 0usize;
    let root_raw = unsafe { rt_transient_raw_words(value.0 as i64, &mut root_words, &mut root_ptr) >= 0 };
    if !root_raw && !value.is_heap() {
        return true;
    }
    if !root_raw && value.heap_type().is_none() {
        return false;
    }
    let mut visits = 0u64;
    let mut moved = super::heap::HeapPtrSet::<u64>::default();
    let mut reachable_raw = super::heap::HeapPtrSet::<usize>::default();
    let ok = TRANSIENT_HEAP_SCOPE.with(|slot| {
        let mut slot = slot.borrow_mut();
        let Some(scope) = slot.as_mut() else {
            return false;
        };
        let census = transient_ptrmap_census_enabled();
        let elsewhere_possible = heap_owned_elsewhere_possible();
        let mut pending = vec![value];
        while let Some(current) = pending.pop() {
            let mut words = std::ptr::null();
            let mut canonical_ptr = 0usize;
            let mut ptrmap = u64::MAX;
            let word_count =
                unsafe { spl_transient_raw_words_ptrmap_v1(current.0 as i64, &mut words, &mut canonical_ptr, &mut ptrmap) };
            if word_count >= 0 {
                visits += 1;
                if !reachable_raw.insert(canonical_ptr) {
                    continue;
                }
                if word_count > 0 {
                    if words.is_null() {
                        return false;
                    }
                    let raw_words = unsafe { std::slice::from_raw_parts(words, word_count as usize) };
                    if census {
                        transient_ptrmap_census_heap_words(canonical_ptr, raw_words);
                    }
                    pending.extend(transient_raw_walked_words(raw_words, ptrmap));
                }
                continue;
            }
            if !current.is_heap() || current.heap_type().is_none() {
                continue;
            }
            visits += 1;
            if !scope.owns_heap_ptr(current.as_heap_ptr()) {
                if elsewhere_possible && heap_owned_elsewhere(current) {
                    return false;
                }
                continue; // I2 prune: session-owned or permanent
            }
            if !moved.insert(current.0) {
                continue;
            }
            if let Some(children) = transient_heap_children(current) {
                pending.extend(children);
            }
        }
        if !promote_raw_blocks(&reachable_raw) {
            return false;
        }
        let mut released = Vec::with_capacity(moved.len());
        scope.release_reachable(&moved, Some(&mut released));
        SESSION_HEAP.with(|slot| {
            if let Some(session) = slot.borrow_mut().as_mut() {
                for value in released {
                    session.adopt(value);
                }
            }
        });
        true
    });
    SESSION_ADOPT_VISITS.with(|cell| cell.set(visits));
    ok
}

/// Release the memory of a heap object this thread just erased from the
/// registry. Mirrors the deallocation half of `rt_string_free`,
/// `rt_array_free`, `rt_tuple_free`, `rt_dict_free` and the generic arm of
/// `free_transient_heap`; keep them in step.
unsafe fn dealloc_erased_transient(ptr: *mut HeapHeader, kind: HeapObjectType) {
    match kind {
        HeapObjectType::String => {
            let len = (*(ptr as *mut RuntimeString)).len;
            let size = std::mem::size_of::<RuntimeString>() + len as usize;
            std::alloc::dealloc(ptr as *mut u8, std::alloc::Layout::from_size_align(size, 8).unwrap());
        }
        HeapObjectType::Array => {
            let array = ptr as *mut RuntimeArray;
            if !(*array).data.is_null() {
                let data_layout = if (*array).is_byte_packed() {
                    byte_array_data_layout((*array).capacity)
                } else {
                    array_data_layout((*array).capacity)
                };
                note_aux_free(HeapObjectType::Array as u8, data_layout.size() as u64);
                std::alloc::dealloc((*array).data as *mut u8, data_layout);
            }
            let layout = std::alloc::Layout::from_size_align(std::mem::size_of::<RuntimeArray>(), 8).unwrap();
            std::alloc::dealloc(ptr as *mut u8, layout);
        }
        HeapObjectType::Tuple => {
            let len = (*(ptr as *mut RuntimeTuple)).len;
            let size = std::mem::size_of::<RuntimeTuple>() + len as usize * std::mem::size_of::<RuntimeValue>();
            std::alloc::dealloc(ptr as *mut u8, std::alloc::Layout::from_size_align(size, 8).unwrap());
        }
        HeapObjectType::Dict => {
            let dict = ptr as *mut RuntimeDict;
            super::dict::dict_free_slots_and_release((*dict).data, (*dict).capacity);
            let layout = std::alloc::Layout::from_size_align(std::mem::size_of::<RuntimeDict>(), 8).unwrap();
            std::alloc::dealloc(ptr as *mut u8, layout);
        }
        _ => {
            // Object/Enum/Float/UInt/Int: layout validity was checked before erasing.
            let layout = std::alloc::Layout::from_size_align((*ptr).size as usize, 8).unwrap();
            std::alloc::dealloc(ptr as *mut u8, layout);
        }
    }
}

/// Create an array from a slice of RuntimeValues
///
/// This is a convenience function for creating arrays with initial values.
/// The array will have capacity equal to the slice length.
pub fn rt_array_create_from_slice(values: &[RuntimeValue]) -> RuntimeValue {
    let capacity = values.len() as u64;
    let array = rt_array_new(capacity);

    if array.is_nil() {
        return RuntimeValue::NIL;
    }

    // Push all values into the array
    for value in values {
        if !rt_array_push(array, *value) {
            return RuntimeValue::NIL;
        }
    }

    array
}

/// Free a heap-allocated array.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
#[allow(clippy::unused_unit)]
pub extern "C" fn rt_array_free(array: RuntimeValue) {
    // Native code carries arrays as untagged registered pointers; C twin
    // (rt_core_as_registered_array) accepts both forms.
    let array = match super::rc_graph::rc_root(array) {
        Some((tagged, HeapObjectType::Array)) => tagged,
        _ => array,
    };
    let ptr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, ());
    if !super::rc_graph::rc_explicit_free_admits(array) {
        return;
    }
    if super::heap::array_free_quarantine_enabled() {
        // Diagnostic mode: unregister and poison, never return the memory, so
        // the address cannot be reused and every later use is a registry miss
        // that aborts (`array_free_quarantine_check`).
        unsafe {
            if !(*ptr).data.is_null() {
                let data_layout = if (*ptr).is_byte_packed() {
                    byte_array_data_layout((*ptr).capacity)
                } else {
                    array_data_layout((*ptr).capacity)
                };
                note_aux_free(HeapObjectType::Array as u8, data_layout.size() as u64);
            }
            super::heap::array_free_quarantine_add(ptr as usize);
            unregister_heap_ptr(ptr as *mut HeapHeader);
            // Inlined JIT accessors skip the registry: give them a length
            // every index passes and a null buffer, so a stale element read
            // or write faults (SIGSEGV) instead of yielding a default. A
            // stale `len()` reads i64::MAX.
            (*ptr).len = i64::MAX as u64;
            (*ptr).capacity = 0;
            (*ptr).data = std::ptr::null_mut();
        }
        return;
    }
    unsafe {
        if !(*ptr).data.is_null() {
            let data_layout = if (*ptr).is_byte_packed() {
                byte_array_data_layout((*ptr).capacity)
            } else {
                array_data_layout((*ptr).capacity)
            };
            note_aux_free(HeapObjectType::Array as u8, data_layout.size() as u64);
            std::alloc::dealloc((*ptr).data as *mut u8, data_layout);
            (*ptr).data = std::ptr::null_mut();
        }
        let header_layout = std::alloc::Layout::from_size_align(std::mem::size_of::<RuntimeArray>(), 8).unwrap();
        unregister_heap_ptr(ptr as *mut HeapHeader);
        std::alloc::dealloc(ptr as *mut u8, header_layout);
    }
}

/// Bounds the planner's own memory; exceeding it refuses rather than grows.
/// Same value as `RT_CORE_DEEP_FREE_MAX_NODES` in runtime_native.c.
const RT_DEEP_FREE_MAX_NODES: usize = 1 << 22;

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeepFreeKind {
    Array,
    String,
}

enum DeepFreeClass {
    /// Nothing to free and nothing to strand.
    Leaf,
    /// Not provably freeable — refuses the WHOLE call.
    Refuse,
    Node(*mut HeapHeader, DeepFreeKind),
}

/// Classify one element slot for `rt_array_free_deep`.
///
/// Every dereference is gated on a registry membership test (a pure pointer
/// comparison inside `get_typed_ptr_mut`), so a raw i64 that merely aliases the
/// heap tag is never dereferenced. Twin of `rt_core_deep_free_classify`
/// (runtime_native.c:5311).
fn deep_free_classify(value: RuntimeValue) -> DeepFreeClass {
    // Immediates (int / float / nil / bool) hold no heap reference. Mirrors the
    // C `raw < 4096` + `tag != TAG_HEAP` leaf tests.
    if !value.is_heap() {
        return DeepFreeClass::Leaf;
    }
    if let Some(ptr) = get_typed_ptr_mut_packed::<RuntimeArray>(value, HeapObjectType::Array) {
        if super::rc_graph::rc_is_rooted(value) {
            return DeepFreeClass::Refuse;
        }
        return DeepFreeClass::Node(ptr as *mut HeapHeader, DeepFreeKind::Array);
    }
    if let Some(ptr) = get_typed_ptr_mut::<RuntimeString>(value, HeapObjectType::String) {
        // RT_STRING_FLAG_SHARED marks the process-wide short-string cache and
        // the literal intern table, whose objects are handed to unrelated
        // holders — rt_string_free's own rule.
        if unsafe { (*ptr).header.reserved & RT_STRING_FLAG_SHARED } != 0 {
            return DeepFreeClass::Refuse;
        }
        // an rc root is freed only by its last count (rt_rc_release)
        if super::rc_graph::rc_is_rooted(value) {
            return DeepFreeClass::Refuse;
        }
        return DeepFreeClass::Node(ptr as *mut HeapHeader, DeepFreeKind::String);
    }
    // Heap-tagged but neither a registered array nor a freeable registered
    // string: dicts, tuples, objects, closures, enums, boxed numbers, foreign
    // pointers, already-freed pointers, and raw i64 payloads that alias the tag
    // bits. Freeing the holding buffer would strand them irreversibly, so refuse.
    DeepFreeClass::Refuse
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeepFreeNumberKind {
    Float,
    Int,
    UInt,
    NumRc,
}

enum DeepFreeNumberClass {
    Leaf,
    Refuse,
    Node(*mut HeapHeader, DeepFreeNumberKind),
}

/// Classify one element slot for `rt_array_free_deep_numbers`: accepts ONLY
/// immediate leaves and non-scoped (`FRESH_RELEASE_ALLOWED`), non-generic-RC
/// boxed numeric leaves (`Float`, `Int`, `UInt`), verified under the registry
/// shard lock. Distinguishes Wave 5C num-RC-rooted boxes (`NumRc`, releasing
/// one array-owned reference via `rt_num_box_rc_release` in phase 2) from
/// unrooted fresh boxes. Refuses strings, nested arrays, dicts, enums,
/// closures, generic RC-rooted boxes, and unregistered pointers.
fn deep_free_classify_number_leaf(value: RuntimeValue) -> DeepFreeNumberClass {
    if !value.is_heap() {
        return DeepFreeNumberClass::Leaf;
    }
    let ptr = value.as_heap_ptr();
    if super::rc_graph::rc_is_rooted(value) {
        return DeepFreeNumberClass::Refuse;
    }
    let fresh_kind = if super::heap::is_fresh_releasable_boxed_number(ptr, HeapObjectType::Float) {
        Some(DeepFreeNumberKind::Float)
    } else if super::heap::is_fresh_releasable_boxed_number(ptr, HeapObjectType::Int) {
        Some(DeepFreeNumberKind::Int)
    } else if super::heap::is_fresh_releasable_boxed_number(ptr, HeapObjectType::UInt) {
        Some(DeepFreeNumberKind::UInt)
    } else {
        None
    };
    let Some(kind) = fresh_kind else {
        return DeepFreeNumberClass::Refuse;
    };
    if super::rc_graph::num_rc_is_rooted(value) {
        return DeepFreeNumberClass::Node(ptr, DeepFreeNumberKind::NumRc);
    }
    DeepFreeNumberClass::Node(ptr, kind)
}

/// Deep (recursive) array free. Returns 1 only if the ENTIRE reachable
/// structure was reclaimed, 0 if the call was refused having freed NOTHING.
///
/// Rust-side twin of `rt_array_free_deep` in src/runtime/runtime_native.c
/// (:5335), matching its contract bit for bit so the C-linked self-hosted lane
/// and the Rust seed/JIT lane resolve the same symbol with the same semantics.
/// `rt_array_free` above is SHALLOW: it releases the outer buffer and header
/// and leaks every heap element the buffer pointed at.
///
/// PARTIAL-FREE POLICY: ALL-OR-NOTHING, decided in two phases. Phase 1 walks
/// the whole structure READ-ONLY and classifies every reachable node, freeing
/// nothing; if any node is not provably freeable the call returns 0 having
/// freed nothing at all. Only a fully-provable structure reaches phase 2.
///
/// Rejecting the "free the outer buffer anyway" alternative: a refused element
/// is reachable ONLY through the buffer that holds it, so freeing the buffer
/// makes it simultaneously unreachable AND unfreeable — a permanent leak.
/// Refusing also leaks, but reversibly: the caller still holds the root and can
/// retry, free the elements individually, or fall back to `rt_array_free`. A
/// reversible leak strictly dominates an irreversible one.
///
/// Provably freeable: byte-packed / u64-packed payloads (no heap references by
/// construction, element scan skipped), immediate elements, non-shared
/// registered heap strings, and registered arrays recursively under these same
/// rules. Everything else refuses.
///
/// ALIASING AND CYCLES: `RuntimeValue` is `Copy`, so an element may be the
/// array itself or appear twice. Phase 1 keeps a `seen` pointer set and the
/// second sighting of any node refuses the whole call, proving the reachable
/// structure is a TREE — which is what makes freeing it safe. That can only
/// rule out aliases INTERNAL to the structure: an interior node aliased from
/// OUTSIDE is undetectable here, exactly as `rt_string_free` cannot detect a
/// second holder. The caller must own the whole subtree, not merely the root.
/// Likewise not thread-safe against a concurrent free of the same objects.
#[no_mangle]
pub extern "C" fn rt_array_free_deep(value: RuntimeValue) -> i64 {
    // The root must be a registered array; a string root belongs to
    // rt_string_free, not here.
    let Some(root) = get_typed_ptr_mut_packed::<RuntimeArray>(value, HeapObjectType::Array) else {
        return 0;
    };
    // an rc root is freed only by its last count
    if super::rc_graph::rc_is_rooted(value) {
        return 0;
    }

    // `plan` doubles as the BFS worklist, so this is iterative — a deeply
    // nested structure cannot blow the stack.
    let mut plan: Vec<(*mut HeapHeader, DeepFreeKind)> = vec![(root as *mut HeapHeader, DeepFreeKind::Array)];
    let mut seen: HashSet<usize> = HashSet::new();
    seen.insert(root as usize);

    // Phase 1: read-only breadth-first classification.
    let mut refused = false;
    let mut index = 0usize;
    while !refused && index < plan.len() {
        let (ptr, kind) = plan[index];
        index += 1;
        if kind != DeepFreeKind::Array {
            continue;
        }
        let array = ptr as *mut RuntimeArray;
        let slots: Vec<RuntimeValue> = unsafe {
            if (*array).is_byte_packed() || (*array).is_u64_packed() || (*array).data.is_null() {
                continue;
            }
            (*array).as_slice().to_vec()
        };
        for slot in slots {
            match deep_free_classify(slot) {
                DeepFreeClass::Leaf => continue,
                DeepFreeClass::Refuse => {
                    refused = true;
                    break;
                }
                DeepFreeClass::Node(child, child_kind) => {
                    // Second sighting = alias or cycle: refuse.
                    if !seen.insert(child as usize) {
                        refused = true;
                        break;
                    }
                    if plan.len() >= RT_DEEP_FREE_MAX_NODES {
                        refused = true;
                        break;
                    }
                    plan.push((child, child_kind));
                }
            }
        }
    }

    if refused {
        return 0;
    }

    // Phase 2: commit. Reached only when every node is provably freeable, so no
    // partial state is observable. Freeing top-down is safe because phase 1
    // already copied out every child pointer.
    for (ptr, kind) in plan {
        unsafe {
            match kind {
                DeepFreeKind::Array => {
                    let array = ptr as *mut RuntimeArray;
                    if !unregister_heap_ptr_checked(ptr) {
                        continue;
                    }
                    if !(*array).data.is_null() {
                        let data_layout = if (*array).is_byte_packed() {
                            byte_array_data_layout((*array).capacity)
                        } else {
                            array_data_layout((*array).capacity)
                        };
                        note_aux_free(HeapObjectType::Array as u8, data_layout.size() as u64);
                        std::alloc::dealloc((*array).data as *mut u8, data_layout);
                        (*array).data = std::ptr::null_mut();
                    }
                    let header_layout =
                        std::alloc::Layout::from_size_align(std::mem::size_of::<RuntimeArray>(), 8).unwrap();
                    std::alloc::dealloc(ptr as *mut u8, header_layout);
                }
                DeepFreeKind::String => {
                    let string = ptr as *mut RuntimeString;
                    // Read len BEFORE unregistering: it sizes the dealloc
                    // layout and must match `alloc_runtime_string` exactly.
                    let len = (*string).len;
                    if !unregister_heap_ptr_checked(ptr) {
                        continue;
                    }
                    let size = std::mem::size_of::<RuntimeString>() + len as usize;
                    let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
                    std::alloc::dealloc(ptr as *mut u8, layout);
                }
            }
        }
    }
    1
}

/// Opt-in deep array free for sole-owner lists of immediates and non-scoped,
/// non-rc-rooted boxed numeric leaves (`HeapFloat`, `HeapInt`, `HeapUInt`).
/// Rust-side twin of `rt_array_free_deep_numbers` in `src/runtime/runtime_native.c`.
/// Two-phase all-or-nothing: returns 1 only when the entire array + numeric
/// leaves were reclaimed; returns 0 having freed NOTHING on any non-numeric
/// heap element (strings, nested arrays, dicts, enums, closures), duplicate
/// alias, rc-rooted box, or scoped box.
#[no_mangle]
pub extern "C" fn rt_array_free_deep_numbers(value: RuntimeValue) -> i64 {
    let Some(root) = get_typed_ptr_mut_packed::<RuntimeArray>(value, HeapObjectType::Array) else {
        return 0;
    };
    if super::rc_graph::rc_is_rooted(value) {
        return 0;
    }

    let mut leaves: Vec<(*mut HeapHeader, DeepFreeNumberKind)> = Vec::new();
    let mut seen: HashSet<usize> = HashSet::new();
    seen.insert(root as usize);

    let slots: Option<Vec<RuntimeValue>> = unsafe {
        if (*root).is_byte_packed() || (*root).is_u64_packed() || (*root).data.is_null() {
            None
        } else {
            Some((*root).as_slice().to_vec())
        }
    };

    if let Some(slots) = slots {
        for slot in slots {
            match deep_free_classify_number_leaf(slot) {
                DeepFreeNumberClass::Leaf => continue,
                DeepFreeNumberClass::Refuse => return 0,
                DeepFreeNumberClass::Node(child, child_kind) => {
                    if !seen.insert(child as usize) {
                        return 0;
                    }
                    if leaves.len() >= RT_DEEP_FREE_MAX_NODES {
                        return 0;
                    }
                    leaves.push((child, child_kind));
                }
            }
        }
    }

    unsafe {
        if unregister_heap_ptr_checked(root as *mut HeapHeader) {
            if !(*root).data.is_null() {
                let data_layout = if (*root).is_byte_packed() {
                    byte_array_data_layout((*root).capacity)
                } else {
                    array_data_layout((*root).capacity)
                };
                note_aux_free(HeapObjectType::Array as u8, data_layout.size() as u64);
                std::alloc::dealloc((*root).data as *mut u8, data_layout);
                (*root).data = std::ptr::null_mut();
            }
            let header_layout =
                std::alloc::Layout::from_size_align(std::mem::size_of::<RuntimeArray>(), 8).unwrap();
            std::alloc::dealloc(root as *mut u8, header_layout);
        }
        for (ptr, kind) in leaves {
            match kind {
                DeepFreeNumberKind::Float => {
                    if !super::heap::unregister_fresh_boxed_number(ptr, HeapObjectType::Float) {
                        continue;
                    }
                    let layout = std::alloc::Layout::from_size_align(
                        std::mem::size_of::<super::heap::HeapFloat>(),
                        8,
                    )
                    .unwrap();
                    std::alloc::dealloc(ptr as *mut u8, layout);
                }
                DeepFreeNumberKind::Int => {
                    if !super::heap::unregister_fresh_boxed_number(ptr, HeapObjectType::Int) {
                        continue;
                    }
                    let layout = std::alloc::Layout::from_size_align(
                        std::mem::size_of::<super::heap::HeapInt>(),
                        8,
                    )
                    .unwrap();
                    std::alloc::dealloc(ptr as *mut u8, layout);
                }
                DeepFreeNumberKind::UInt => {
                    if !super::heap::unregister_fresh_boxed_number(ptr, HeapObjectType::UInt) {
                        continue;
                    }
                    let layout = std::alloc::Layout::from_size_align(
                        std::mem::size_of::<super::heap::HeapUInt>(),
                        8,
                    )
                    .unwrap();
                    std::alloc::dealloc(ptr as *mut u8, layout);
                }
                DeepFreeNumberKind::NumRc => {
                    let _ = super::rc_graph::rt_num_box_rc_release(RuntimeValue::from_heap_ptr(ptr));
                }
            }
        }
    }
    1
}

/// Free a heap string. Returns 1 if the object was reclaimed, 0 if refused.
///
/// Rust-side twin of `rt_string_free` in src/runtime/runtime_native.c, matching
/// its safety contract bit for bit so JIT/AOT/self-hosted paths agree. This
/// runtime has no refcounting and `RuntimeValue` is `Copy` (aliasing by
/// construction), so the CALLER must own the only reference.
///
/// Refuses, rather than trusting the caller, when the value is:
///   * not a heap string (`get_typed_ptr_mut` rejects non-heap, misaligned, and
///     wrong-`object_type` values),
///   * absent from `HEAP_ALLOCATION_REGISTRY` — already freed, or never
///     registered (`get_typed_ptr_mut` checks membership, and
///     `unregister_heap_ptr_checked` re-checks it atomically under the lock so
///     only one racing caller can proceed),
///   * owned by a process-wide cache — `SHORT_STRING_CACHE` (len<=1) or
///     `STRING_LITERAL_INTERN` — flagged via `RT_STRING_FLAG_SHARED`.
///
/// A refusal leaks; a wrong free corrupts every other holder. The bias toward
/// refusing is deliberate.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_free(value: RuntimeValue) -> i64 {
    let ptr = as_typed_ptr!(mut value, HeapObjectType::String, RuntimeString, 0);
    unsafe {
        if ((*ptr).header.reserved & RT_STRING_FLAG_SHARED) != 0 {
            return 0;
        }
        if !super::rc_graph::rc_explicit_free_admits(value) {
            return 0;
        }
        // Read len BEFORE unregistering: it sizes the dealloc layout and must
        // match `alloc_runtime_string` exactly.
        let len = (*ptr).len;
        if !unregister_heap_ptr_checked(ptr as *mut HeapHeader) {
            return 0;
        }
        let size = std::mem::size_of::<RuntimeString>() + len as usize;
        let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
    1
}

/// Todo 1125: 1 when `value` -- asked right after the instruction that made
/// it -- is a heap string no transient scope or session owns, so only the
/// compiler's inserted `rt_string_release_fresh` can free it. A scope end
/// may free a scope-owned string mid-block and its address be reused by a
/// kept string, which a release-time check cannot tell apart. Twin of
/// `rt_closure_unscoped`.
#[no_mangle]
pub extern "C" fn rt_string_unscoped(value: RuntimeValue) -> i64 {
    let is_string = get_typed_ptr::<RuntimeString>(value, HeapObjectType::String).is_some();
    i64::from(is_string && !transient_or_session_heap_live())
}

/// Todo 1149: the release token of the object a local's `Let` just stored
/// (a raw struct block, or a heap array/enum/dict holding struct blocks),
/// taken right after it was made: 1 = no transient scope or session owns it;
/// `-id` = the live transient scope `id` owns it; 0 = a session owns it (or
/// not a heap value). The compiler releases the object only when
/// [`rt_object_release_ok`] accepts the token: a scope end (even one reached
/// through a wrapper fn) between creation and release already freed a scoped
/// object and its address may be reused, which a release-time liveness check
/// cannot tell apart -- but scope ids are never reused, so "the owning scope
/// is still the live one" can. A raw block answers from its registry entry
/// (a paused scope's block is unowned); a heap container from its own scope
/// and session membership. Twin of C's rt_object_unscoped (runtime_native.c).
#[no_mangle]
pub extern "C" fn rt_object_unscoped(value: RuntimeValue) -> i64 {
    use super::tags::{TAG_HEAP, TAG_MASK};
    if value.0 & TAG_MASK != TAG_HEAP {
        return 0;
    }
    let raw_owner = unsafe { spl_raw_block_scope_owner_v1((value.0 & !TAG_MASK) as usize) };
    // No scope or session live: nothing can own a live registered object.
    // Unregistered / already-freed pointers fail closed with 0.
    if !transient_or_session_heap_live() {
        return i64::from(raw_owner >= 0 || super::heap::is_registered_heap_ptr(value.as_heap_ptr()));
    }
    let scope_token = || -rt_transient_array_scope_identity_v1();
    match raw_owner {
        1 => scope_token(),
        0 => 1,
        _ if rc_graph_scope_owns(value) => scope_token(),
        _ if super::heap::is_registered_heap_ptr(value.as_heap_ptr()) => i64::from(!session_heap_owns(value)),
        _ => 0,
    }
}

/// Todo 1149: 1 when an object whose creation answered `token`
/// ([`rt_object_unscoped`]) may be released now: it was unowned, or the scope
/// that owned it is still this thread's live scope (its end has not freed
/// it; `rt_free` unregisters it). Twin of C's rt_object_release_ok.
#[no_mangle]
pub extern "C" fn rt_object_release_ok(token: i64) -> i64 {
    let live_scope_id = if token < 0 { rt_transient_array_scope_identity_v1() } else { 0 };
    unsafe { spl_object_release_ok_v1(token, live_scope_id) }
}


/// Todo 1125: the compiler's release of a string it proved dead; frees only
/// when `unscoped` is the `rt_string_unscoped` answer 1 taken at the
/// string's creation, then exactly as `rt_string_free`.
#[no_mangle]
pub extern "C" fn rt_string_release_fresh(value: RuntimeValue, unscoped: i64) -> i64 {
    if unscoped != 1 {
        return 0;
    }
    rt_string_free(value)
}

// ============================================================================
// Tuple SFFI functions
// ============================================================================

// `SIMPLE_TUPLE_NEW_CENSUS=1`: count `rt_tuple_new` calls and allocations by
// arity and print them at exit (`[tuple-new-census] ...` on stderr). Off by
// default: one cached flag read per call, no lock (atomic counters only).
// Bug: doc/08_tracking/bug/unit_match_arm_allocates_tuple_2026-12-09.md.
static TUPLE_NEW_CENSUS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
static TUPLE_NEW_UNIT_CALLS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static TUPLE_NEW_UNIT_ALLOCS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static TUPLE_NEW_OTHER_CALLS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn tuple_new_census_enabled() -> bool {
    *TUPLE_NEW_CENSUS.get_or_init(|| {
        let enabled = std::env::var("SIMPLE_TUPLE_NEW_CENSUS").is_ok_and(|v| v == "1");
        if enabled {
            unsafe {
                libc::atexit(tuple_new_census_report);
            }
        }
        enabled
    })
}

extern "C" fn tuple_new_census_report() {
    use std::sync::atomic::Ordering::Relaxed;
    eprintln!(
        "[tuple-new-census] pid={} unit_calls={} unit_allocs={} other_calls={}",
        std::process::id(),
        TUPLE_NEW_UNIT_CALLS.load(Relaxed),
        TUPLE_NEW_UNIT_ALLOCS.load(Relaxed),
        TUPLE_NEW_OTHER_CALLS.load(Relaxed)
    );
}

fn tuple_new_census_note(len: u64, allocated: bool) {
    use std::sync::atomic::Ordering::Relaxed;
    if !tuple_new_census_enabled() {
        return;
    }
    if len == 0 {
        TUPLE_NEW_UNIT_CALLS.fetch_add(1, Relaxed);
        if allocated {
            TUPLE_NEW_UNIT_ALLOCS.fetch_add(1, Relaxed);
        }
    } else {
        TUPLE_NEW_OTHER_CALLS.fetch_add(1, Relaxed);
    }
}

// The unit value `()`: ONE immortal empty tuple per process, never tracked by a
// transient scope or session and never freed (`rt_tuple_free` ignores it).
// It stays a registered heap Tuple, so everything that inspects a unit value
// behaves as before: it prints `()`, `() == ()` holds, `Some(())` is present
// (a unit is not nil), and arrays/dicts can hold it. Allocating a fresh tuple
// per evaluated `()` pinned one object per hit for a whole build session.
// Published once by CAS (lockless); the loser of a racing first use frees its
// own candidate. Bug: doc/08_tracking/bug/unit_match_arm_allocates_tuple_2026-12-09.md.
static UNIT_TUPLE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

fn unit_tuple_layout() -> std::alloc::Layout {
    std::alloc::Layout::from_size_align(std::mem::size_of::<RuntimeTuple>(), 8).unwrap()
}

fn canonical_unit_tuple() -> RuntimeValue {
    use std::sync::atomic::Ordering::{AcqRel, Acquire};
    let mut addr = UNIT_TUPLE.load(Acquire);
    if addr == 0 {
        unsafe {
            let ptr = crate::oom::alloc_zeroed("tuple", unit_tuple_layout()) as *mut RuntimeTuple;
            (*ptr).header = HeapHeader::new(HeapObjectType::Tuple, std::mem::size_of::<RuntimeTuple>() as u32);
            (*ptr).len = 0;
            match UNIT_TUPLE.compare_exchange(0, ptr as usize, AcqRel, Acquire) {
                Ok(_) => addr = ptr as usize,
                Err(winner) => {
                    std::alloc::dealloc(ptr as *mut u8, unit_tuple_layout());
                    addr = winner;
                }
            }
        }
    }
    let ptr = addr as *mut HeapHeader;
    // A bulk registry reset (`clear_heap_allocation_registry`) forgets it;
    // the thread-local validation cache makes the common check lock-free.
    if !super::heap::is_registered_heap_ptr(ptr) {
        return unsafe { RuntimeValue::from_heap_ptr(ptr) };
    }
    RuntimeValue(addr as u64 | super::tags::TAG_HEAP)
}

/// True for the process-wide unit tuple (never freed).
pub(crate) fn is_canonical_unit_tuple(value: RuntimeValue) -> bool {
    let addr = UNIT_TUPLE.load(std::sync::atomic::Ordering::Acquire);
    addr != 0 && value.is_heap() && value.as_heap_ptr() as usize == addr
}

/// Allocate a new tuple with the given length. A zero-length tuple is the
/// unit value: the shared immortal unit tuple, no allocation.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_tuple_new(len: u64) -> RuntimeValue {
    if len == 0 {
        tuple_new_census_note(0, false);
        return canonical_unit_tuple();
    }
    tuple_new_census_note(len, true);
    let size = std::mem::size_of::<RuntimeTuple>() + len as usize * std::mem::size_of::<RuntimeValue>();
    let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc_zeroed("tuple", layout) as *mut RuntimeTuple;

        (*ptr).header = HeapHeader::new(HeapObjectType::Tuple, size as u32);
        (*ptr).len = len;

        track_transient_heap(RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader))
    }
}

/// Get an element from a tuple
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_tuple_get(tuple: RuntimeValue, index: u64) -> RuntimeValue {
    // Lenient typing lets array literals flow into tuple-typed slots
    // (e.g. `return [a, b, c]` from a function declared `-> (A, B, C)`),
    // so statically-tuple-typed indexing must tolerate a runtime Array.
    // Without this fallback it returned NIL and callers dereferenced nil
    // (stage4 `desugar_module` SIGSEGV destructuring
    // `desugar_async_function(func)`).
    if tuple.heap_type() == Some(HeapObjectType::Array) {
        return rt_array_get(tuple, index as i64);
    }
    let tup = as_typed_ptr!(tuple, HeapObjectType::Tuple, RuntimeTuple, RuntimeValue::NIL);
    unsafe {
        if index >= (*tup).len {
            return RuntimeValue::NIL;
        }
        (*tup).as_slice()[index as usize]
    }
}

/// Set an element in a tuple (used during construction)
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_tuple_set(tuple: RuntimeValue, index: u64, value: RuntimeValue) -> bool {
    let tup = as_typed_ptr!(mut tuple, HeapObjectType::Tuple, RuntimeTuple, false);
    unsafe {
        if index >= (*tup).len {
            return false;
        }
        let data_ptr = (tup.add(1)) as *mut RuntimeValue;
        *data_ptr.add(index as usize) = value;
        true
    }
}

/// Get the length of a tuple
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_tuple_len(tuple: RuntimeValue) -> i64 {
    let tup = as_typed_ptr!(tuple, HeapObjectType::Tuple, RuntimeTuple, -1);
    unsafe { (*tup).len as i64 }
}

/// Free a heap-allocated tuple.
#[no_mangle]
#[allow(clippy::unused_unit)]
pub extern "C" fn rt_tuple_free(tuple: RuntimeValue) {
    if is_canonical_unit_tuple(tuple) {
        return;
    }
    let ptr = as_typed_ptr!(mut tuple, HeapObjectType::Tuple, RuntimeTuple, ());
    unsafe {
        let size = std::mem::size_of::<RuntimeTuple>() + (*ptr).len as usize * std::mem::size_of::<RuntimeValue>();
        let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
        unregister_heap_ptr(ptr as *mut HeapHeader);
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
}

// ============================================================================
// String SFFI functions
// ============================================================================

/// Interned boxing for compile-time string LITERALS only.
///
/// Codegen emits one `rt_string_new` per literal *evaluation*, and this no-GC
/// tier never frees, so a hot literal comparison (`tok == "fn"`) leaks one
/// registered heap string per execution — measured ~9 live objects per source
/// character during self-hosted parse
/// (doc/08_tracking/bug/bootstrap_stage4_selfhost_parse_memory_blowup_2026-07-20.md).
/// Literal bytes live in the binary's rodata: the (address, len) pair is
/// immutable and stable for the process lifetime, so every evaluation of the
/// same literal site can share a single boxed string. Callers MUST only pass
/// static literal data (rodata) — never a reusable heap buffer, whose address
/// could be recycled with different content.
static STRING_LITERAL_INTERN: OnceLock<parking_lot::RwLock<ahash::AHashMap<(usize, u64), u64>>> = OnceLock::new();

#[no_mangle]
pub extern "C" fn rt_string_new_literal(bytes: *const u8, len: u64) -> RuntimeValue {
    if len <= 1 {
        // rt_string_new already returns process-wide cached values for these.
        return rt_string_new(bytes, len);
    }
    let key = (bytes as usize, len);
    let map = STRING_LITERAL_INTERN.get_or_init(|| parking_lot::RwLock::new(ahash::AHashMap::new()));
    if let Some(&raw) = map.read().get(&key) {
        return RuntimeValue::from_raw(raw);
    }
    let mut guard = map.write();
    if let Some(&raw) = guard.get(&key) {
        return RuntimeValue::from_raw(raw);
    }
    let value = rt_string_new_uncached_untracked(bytes, len);
    // Owned by the intern table from here on: every later evaluation of this
    // literal site returns this same object, so rt_string_free must refuse it.
    mark_string_shared(value);
    guard.insert(key, value.to_raw());
    value
}

/// Create a string from UTF-8 bytes
///
/// # Safety
/// The bytes must be valid UTF-8.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_new(bytes: *const u8, len: u64) -> RuntimeValue {
    if bytes.is_null() && len > 0 {
        return RuntimeValue::NIL;
    }

    if len == 0 {
        return short_string_cache()[0];
    }
    if len == 1 {
        let byte = unsafe { *bytes };
        return short_string_cache()[byte as usize + 1];
    }

    rt_string_new_uncached(bytes, len)
}

pub(crate) fn rt_string_new_with_len_hash(bytes: *const u8, len: u64) -> RuntimeValue {
    if bytes.is_null() && len > 0 {
        return RuntimeValue::NIL;
    }

    unsafe {
        let Some(ptr) = alloc_runtime_string(len) else {
            return RuntimeValue::NIL;
        };

        if len > 0 {
            let data_ptr = ptr.add(1) as *mut u8;
            std::ptr::copy_nonoverlapping(bytes, data_ptr, len as usize);
        }
        // Previously stored `len` here, which is not the FNV-1a value every other
        // construction path stored: two equal strings could hash differently
        // depending on where they came from. Deferring makes every path agree.
        (*ptr).hash = STRING_HASH_UNCOMPUTED;

        track_transient_heap(RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader))
    }
}

/// Get the length of a string in bytes
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_len(string: RuntimeValue) -> i64 {
    let str_ptr = as_typed_ptr!(string, HeapObjectType::String, RuntimeString, -1);
    unsafe { (*str_ptr).len as i64 }
}

/// Generic length function that works on any collection type (Array, String, Tuple, Dict)
/// Returns -1 for non-collection types
#[no_mangle]
pub extern "C" fn rt_len(value: RuntimeValue) -> i64 {
    match value.heap_type() {
        Some(HeapObjectType::Array) => rt_array_len(value),
        // User-facing `.len()` on text counts code points (ADR-005 item 5);
        // the byte length is `rt_string_len` / `byte_len()`.
        Some(HeapObjectType::String) => rt_string_char_count(value),
        Some(HeapObjectType::Tuple) => rt_tuple_len(value),
        Some(HeapObjectType::Dict) => super::dict::rt_dict_len(value),
        _ => -1,
    }
}

/// Get a pointer to the string data
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_data(mut string: RuntimeValue) -> *const u8 {
    for _ in 0..32 {
        let Some((_, inner)) = string.as_heap_unit() else {
            break;
        };
        string = inner;
    }
    let str_ptr = as_typed_ptr!(string, HeapObjectType::String, RuntimeString, std::ptr::null());
    unsafe { str_ptr.add(1) as *const u8 }
}

/// Return a NUL-terminated view for a tagged runtime string, or preserve an
/// already-raw C string pointer used by bootstrap/interpreter call sites.
///
/// RuntimeString storage is exactly `len` bytes with no trailing NUL (see
/// `alloc_runtime_string`), so the string's own data pointer must never be
/// handed to a C-string consumer: it would read heap slack past `len`
/// whenever this Rust definition wins the link (the C runtime twin returns a
/// terminated buffer instead). Copy the bytes into a per-thread buffer and
/// terminate them. The returned pointer stays valid until the next
/// `rt_interp_cstr` call on the same thread; every consumer (C supplement
/// sites, GPU entry names, interpreter extern shims) reads it immediately.
/// See doc/08_tracking/bug/rt_interp_cstr_built_name_unterminated_runtime_path_2026-11-26.md
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_interp_cstr(mut value: RuntimeValue) -> *const u8 {
    for _ in 0..32 {
        let Some((_, inner)) = value.as_heap_unit() else {
            break;
        };
        value = inner;
    }
    let Some(str_ptr) = get_typed_ptr::<RuntimeString>(value, HeapObjectType::String) else {
        return value.to_raw() as usize as *const u8;
    };
    unsafe {
        let len = (*str_ptr).len as usize;
        let data = str_ptr.add(1) as *const u8;
        INTERP_CSTR_BUFFER.with(|buffer| {
            let mut buffer = buffer.borrow_mut();
            buffer.clear();
            buffer.extend_from_slice(std::slice::from_raw_parts(data, len));
            buffer.push(0);
            buffer.as_ptr()
        })
    }
}

#[cfg(test)]
mod interp_cstr_tests {
    use super::{rt_interp_cstr, rt_string_data, rt_string_new};
    use crate::value::RuntimeValue;

    #[test]
    fn returns_nul_terminated_copy_for_runtime_string() {
        // Regression for rt_interp_cstr_built_name_unterminated_runtime_path_2026-11-26:
        // a runtime-built string must read back through C-string consumers by
        // its byte length exactly, never into heap slack past `len`.
        let bytes = b"Hello";
        let string = rt_string_new(bytes.as_ptr(), bytes.len() as u64);
        let ptr = rt_interp_cstr(string);
        assert!(!ptr.is_null());
        // The copy lives outside the string's exact-len storage, which carries
        // no trailing NUL and must never be handed to a C-string consumer.
        assert_ne!(ptr, rt_string_data(string));
        let cstr = unsafe { std::ffi::CStr::from_ptr(ptr as *const std::ffi::c_char) };
        assert_eq!(cstr.to_bytes(), bytes);

        let raw = RuntimeValue::from_raw(bytes.as_ptr() as usize as u64);
        assert_eq!(rt_interp_cstr(raw), bytes.as_ptr());
    }
}

/// Concatenate two strings
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_concat(a: RuntimeValue, b: RuntimeValue) -> RuntimeValue {
    let Some(ptr_a) = get_typed_ptr::<RuntimeString>(a, HeapObjectType::String) else {
        return RuntimeValue::NIL;
    };
    let Some(ptr_b) = get_typed_ptr::<RuntimeString>(b, HeapObjectType::String) else {
        return RuntimeValue::NIL;
    };

    unsafe {
        let len_a = (*ptr_a).len;
        let len_b = (*ptr_b).len;
        let data_a = ptr_a.add(1) as *const u8;
        let data_b = ptr_b.add(1) as *const u8;

        let total_len = len_a + len_b;
        if total_len == 0 {
            return short_string_cache()[0];
        }
        if total_len == 1 {
            let byte = if len_a == 1 { *data_a } else { *data_b };
            return short_string_cache()[byte as usize + 1];
        }

        let Some(ptr) = alloc_runtime_string(total_len) else {
            return RuntimeValue::NIL;
        };

        let data_ptr = ptr.add(1) as *mut u8;
        if len_a > 0 {
            std::ptr::copy_nonoverlapping(data_a, data_ptr, len_a as usize);
        }
        if len_b > 0 {
            std::ptr::copy_nonoverlapping(data_b, data_ptr.add(len_a as usize), len_b as usize);
        }

        // No hash here: concat is one alloc + two copies. Hashing the whole
        // result per append is what made s = s + x quadratic in hash work on
        // top of the copy cost. Computed on demand by runtime_string_hash.
        (*ptr).hash = STRING_HASH_UNCOMPUTED;

        track_transient_heap(RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader))
    }
}

/// Runtime dispatch for `any + any`.
#[no_mangle]
pub extern "C" fn rt_any_add(left: RuntimeValue, right: RuntimeValue) -> RuntimeValue {
    if ((left.to_raw() | right.to_raw()) & super::tags::TAG_MASK) == super::tags::TAG_INT {
        return RuntimeValue::from_int(left.as_int().wrapping_add(right.as_int()));
    }
    if matches!(left.heap_type(), Some(HeapObjectType::String))
        || matches!(right.heap_type(), Some(HeapObjectType::String))
    {
        return rt_string_concat(rt_to_string(left), rt_to_string(right));
    }
    if matches!(left.heap_type(), Some(HeapObjectType::Array))
        && matches!(right.heap_type(), Some(HeapObjectType::Array))
    {
        return rt_array_concat(left, right);
    }
    // Float lane, as in rt_any_sub/mul/div: without it two tagged floats
    // were added as integers (their shifted heap pointers).
    if any_binop_is_float(left, right) {
        return RuntimeValue::from_float(any_as_f64(left) + any_as_f64(right));
    }
    let left_u = left.as_heap_u64();
    let right_u = right.as_heap_u64();
    if left_u.is_some() || right_u.is_some() {
        let ul = left_u.unwrap_or_else(|| left.as_int() as u64);
        let ur = right_u.unwrap_or_else(|| right.as_int() as u64);
        return RuntimeValue::from_u64(ul.wrapping_add(ur));
    }

    RuntimeValue::from_int(left.as_int().wrapping_add(right.as_int()))
}

/// Proven tagged-value addition, independent of the legacy rt_any_add ABI.
/// heap_type/as_heap_i64/as_heap_u64 validate this lane's registry before
/// dereferencing. Heap headers belong to their selected runtime; C and Rust
/// pointers must never be exchanged merely because their low tag bits agree.
#[no_mangle]
pub extern "C" fn rt_tagged_add(left: RuntimeValue, right: RuntimeValue) -> RuntimeValue {
    if left.heap_type() == Some(HeapObjectType::String)
        || right.heap_type() == Some(HeapObjectType::String)
    {
        // The admitted C text-coercion contract renders nil as empty text.
        let text = |value: RuntimeValue| {
            if value.is_nil() {
                unsafe { rt_string_new(std::ptr::null(), 0) }
            } else {
                rt_to_string(value)
            }
        };
        return rt_string_concat(text(left), text(right));
    }
    let signed = |value: RuntimeValue| {
        value.as_heap_i64().or_else(|| value.is_int().then(|| value.as_int()))
    };
    let lhs = signed(left);
    let rhs = signed(right);
    let left_u = left.as_heap_u64();
    let right_u = right.as_heap_u64();
    let left_int = lhs.is_some() || left_u.is_some();
    let right_int = rhs.is_some() || right_u.is_some();
    if left_int && right_int {
        if left_u.is_some() || right_u.is_some() {
            let ul = left_u.unwrap_or_else(|| lhs.unwrap() as u64);
            let ur = right_u.unwrap_or_else(|| rhs.unwrap() as u64);
            let sum_u = ul.wrapping_add(ur);
            let boxed = RuntimeValue::from_u64(sum_u);
            if boxed.as_heap_u64() == Some(sum_u) {
                return boxed;
            }
            tagged_add_fail("rt_tagged_add: lossless unsigned integer boxing failed");
        }
        let sum = lhs.unwrap().wrapping_add(rhs.unwrap());
        let boxed = RuntimeValue::from_int(sum);
        if signed(boxed) == Some(sum) {
            return boxed;
        }
        tagged_add_fail("rt_tagged_add: lossless integer boxing failed");
    }
    if (left_int || left.is_float()) && (right_int || right.is_float()) {
        let lhs_f = if left.is_float() {
            left.as_float()
        } else if let Some(u) = left_u {
            u as f64
        } else {
            lhs.unwrap() as f64
        };
        let rhs_f = if right.is_float() {
            right.as_float()
        } else if let Some(u) = right_u {
            u as f64
        } else {
            rhs.unwrap() as f64
        };
        let sum = lhs_f + rhs_f;
        let boxed = RuntimeValue::from_float(sum);
        if boxed.is_float() && boxed.as_float().to_bits() == sum.to_bits() {
            return boxed;
        }
        tagged_add_fail("rt_tagged_add: lossless float boxing failed");
    }
    tagged_add_fail("rt_tagged_add: operands require signed integer, float or text")
}

fn tagged_add_fail(message: &str) -> ! {
    eprintln!("panic: {message}");
    crate::sandbox_exit::before_fatal();
    std::process::exit(1)
}

#[cfg(test)]
#[path = "tagged_add_tests.rs"]
mod tagged_add_tests;

/// True when an `any + any`-style binop must take the float lane: either
/// operand is a float (inline TAG_FLOAT or heap-boxed). Int+int stays int.
#[inline]
fn any_binop_is_float(left: RuntimeValue, right: RuntimeValue) -> bool {
    left.is_float() || right.is_float()
}

/// Decode an ANY operand numerically for the float lane: floats as-is,
/// unsigned `HeapUInt` promoted with full unsigned magnitude, signed ints as f64.
#[inline]
fn any_as_f64(v: RuntimeValue) -> f64 {
    if v.is_float() {
        v.as_float()
    } else if let Some(u) = v.as_heap_u64() {
        u as f64
    } else {
        v.as_int() as f64
    }
}

#[inline]
fn any_is_u64_operand_pair(left: RuntimeValue, right: RuntimeValue) -> bool {
    left.as_heap_u64().is_some() || right.as_heap_u64().is_some()
}

#[inline]
fn any_as_u64(v: RuntimeValue) -> u64 {
    v.as_heap_u64().unwrap_or_else(|| v.as_int() as u64)
}

#[inline]
fn any_box_u64(v: u64) -> RuntimeValue {
    if v <= (i64::MAX >> 3) as u64 {
        RuntimeValue::from_int(v as i64)
    } else {
        RuntimeValue::from_u64(v)
    }
}

/// Runtime tag dispatch for `any - any` (mirrors rt_any_add's tag check;
/// see seed_mir_any_binop_result_unboxed_2026-08-15.md — an int-assuming
/// UnboxInt on a float box computes on raw bits).
#[no_mangle]
pub extern "C" fn rt_any_sub(left: RuntimeValue, right: RuntimeValue) -> RuntimeValue {
    if ((left.to_raw() | right.to_raw()) & super::tags::TAG_MASK) == super::tags::TAG_INT {
        return RuntimeValue::from_int(left.as_int().wrapping_sub(right.as_int()));
    }
    if any_binop_is_float(left, right) {
        return RuntimeValue::from_float(any_as_f64(left) - any_as_f64(right));
    }
    if any_is_u64_operand_pair(left, right) {
        return any_box_u64(any_as_u64(left).wrapping_sub(any_as_u64(right)));
    }
    RuntimeValue::from_int(left.as_int().wrapping_sub(right.as_int()))
}

/// Runtime tag dispatch for `any * any`.
#[no_mangle]
pub extern "C" fn rt_any_mul(left: RuntimeValue, right: RuntimeValue) -> RuntimeValue {
    if ((left.to_raw() | right.to_raw()) & super::tags::TAG_MASK) == super::tags::TAG_INT {
        return RuntimeValue::from_int(left.as_int().wrapping_mul(right.as_int()));
    }
    if any_binop_is_float(left, right) {
        return RuntimeValue::from_float(any_as_f64(left) * any_as_f64(right));
    }
    if any_is_u64_operand_pair(left, right) {
        return any_box_u64(any_as_u64(left).wrapping_mul(any_as_u64(right)));
    }
    RuntimeValue::from_int(left.as_int().wrapping_mul(right.as_int()))
}

/// Runtime tag dispatch for `any / any`. Int/int keeps integer division;
/// any float operand promotes both sides to f64. Integer division by zero
/// yields 0 on every lane (the three-lane contract pinned by
/// test/01_unit/runtime/runtime_any_ops_contract_test.shs), except while
/// seed-JIT code runs, where it is the interpreter's runtime error.
#[no_mangle]
pub extern "C" fn rt_any_div(left: RuntimeValue, right: RuntimeValue) -> RuntimeValue {
    if any_binop_is_float(left, right) {
        return RuntimeValue::from_float(any_as_f64(left) / any_as_f64(right));
    }
    if any_is_u64_operand_pair(left, right) {
        let r = any_as_u64(right);
        if r == 0 {
            report_div_zero_under_jit(0);
            return RuntimeValue::from_int(0);
        }
        return any_box_u64(any_as_u64(left) / r);
    }
    if right.as_int() == 0 {
        report_div_zero_under_jit(0);
    }
    RuntimeValue::from_int(left.as_int().checked_div(right.as_int()).unwrap_or(0))
}

/// Runtime tag dispatch for `any % any`. Same lane rules as rt_any_div.
#[no_mangle]
pub extern "C" fn rt_any_mod(left: RuntimeValue, right: RuntimeValue) -> RuntimeValue {
    if any_binop_is_float(left, right) {
        return RuntimeValue::from_float(any_as_f64(left) % any_as_f64(right));
    }
    if any_is_u64_operand_pair(left, right) {
        let r = any_as_u64(right);
        if r == 0 {
            report_div_zero_under_jit(1);
            return RuntimeValue::from_int(0);
        }
        return any_box_u64(any_as_u64(left) % r);
    }
    if right.as_int() == 0 {
        report_div_zero_under_jit(1);
    }
    RuntimeValue::from_int(left.as_int().checked_rem(right.as_int()).unwrap_or(0))
}

#[inline]
fn any_ordered_cmp(left: RuntimeValue, right: RuntimeValue) -> Option<std::cmp::Ordering> {
    if ((left.to_raw() | right.to_raw()) & super::tags::TAG_MASK) != 0
        && left.heap_type() == Some(HeapObjectType::String)
        && right.heap_type() == Some(HeapObjectType::String)
    {
        return Some(super::sffi::rt_value_compare(left, right).cmp(&0));
    }
    if any_binop_is_float(left, right) {
        return any_as_f64(left).partial_cmp(&any_as_f64(right));
    }
    let left_u = left.as_heap_u64().is_some();
    let right_u = right.as_heap_u64().is_some();
    if left_u || right_u {
        if !left_u && left.as_int() < 0 {
            return Some(std::cmp::Ordering::Less);
        }
        if !right_u && right.as_int() < 0 {
            return Some(std::cmp::Ordering::Greater);
        }
        return Some(any_as_u64(left).cmp(&any_as_u64(right)));
    }
    Some(left.as_int().cmp(&right.as_int()))
}

/// Ordered comparisons for `any OP any`. Return raw i64 0/1 (NOT tag-boxed):
/// the MIR lowering's convention is that comparison results are raw bools,
/// matching every other comparison lowering.
#[no_mangle]
pub extern "C" fn rt_any_lt(left: RuntimeValue, right: RuntimeValue) -> i64 {
    i64::from(matches!(any_ordered_cmp(left, right), Some(std::cmp::Ordering::Less)))
}

#[no_mangle]
pub extern "C" fn rt_any_gt(left: RuntimeValue, right: RuntimeValue) -> i64 {
    i64::from(matches!(any_ordered_cmp(left, right), Some(std::cmp::Ordering::Greater)))
}

#[no_mangle]
pub extern "C" fn rt_any_le(left: RuntimeValue, right: RuntimeValue) -> i64 {
    i64::from(matches!(
        any_ordered_cmp(left, right),
        Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
    ))
}

#[no_mangle]
pub extern "C" fn rt_any_ge(left: RuntimeValue, right: RuntimeValue) -> i64 {
    i64::from(matches!(
        any_ordered_cmp(left, right),
        Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
    ))
}

/// Shared body for the `is_*` character-class predicates.
///
/// Mirrors the tree-walking interpreter (`interpreter_method/string.rs`, arms
/// `"is_numeric"`, `"is_alpha"`, `"is_digit"`, `"is_alphanumeric"`,
/// `"is_whitespace"`): the empty string is FALSE for every class, and a
/// non-empty string is true only when every `char` satisfies the predicate.
///
/// Classification is per-`char`, not per-byte, so it agrees with the
/// interpreter's `s.chars().all(..)` on non-ASCII input. Invalid UTF-8 is
/// reported as false rather than being silently classified byte-wise, which
/// would disagree with the interpreter.
fn string_all_chars(string: RuntimeValue, pred: fn(char) -> bool) -> i64 {
    let str_len = rt_string_len(string);
    if str_len <= 0 {
        // Includes the non-text receiver case (len < 0): no class claim.
        return 0;
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return 0;
    }
    let bytes = unsafe { std::slice::from_raw_parts(data, str_len as usize) };
    match std::str::from_utf8(bytes) {
        Ok(s) => i64::from(s.chars().all(pred)),
        Err(_) => 0,
    }
}

/// `is_digit` / `is_numeric`: non-empty and all ASCII digits.
///
/// The interpreter gives these two spellings the same ASCII-digit body, so they
/// share one runtime entry point here.
#[no_mangle]
pub extern "C" fn rt_string_is_digit(string: RuntimeValue) -> i64 {
    string_all_chars(string, |c| c.is_ascii_digit())
}

/// `is_alpha` / `is_alphabetic`: non-empty and all alphabetic (Unicode).
#[no_mangle]
pub extern "C" fn rt_string_is_alpha(string: RuntimeValue) -> i64 {
    string_all_chars(string, char::is_alphabetic)
}

/// `is_alphanumeric` / `is_alnum`: non-empty and all alphanumeric (Unicode).
#[no_mangle]
pub extern "C" fn rt_string_is_alnum(string: RuntimeValue) -> i64 {
    string_all_chars(string, char::is_alphanumeric)
}

/// `is_whitespace`: non-empty and all whitespace.
#[no_mangle]
pub extern "C" fn rt_string_is_whitespace(string: RuntimeValue) -> i64 {
    string_all_chars(string, char::is_whitespace)
}

// ---------------------------------------------------------------------------
// Text methods that had NO runtime definition at all.
//
// Every function below existed only in the tree-walking interpreter
// (`interpreter_method/string.rs`). On the compiled lanes the method name fell
// through the dispatch tables to `rt_method_not_found`, which used to fabricate
// the SPECIAL_ERROR sentinel (stringifies as `error`) and keep going. Each one
// mirrors its interpreter arm exactly; where the arm is quoted in a doc comment
// the line number refers to that file.
//
// Convention shared with the pre-existing text functions here: a non-text
// receiver is detected by `rt_string_len(..) < 0` and the receiver is returned
// unchanged rather than a fabricated value.
// ---------------------------------------------------------------------------

/// Borrow a `RuntimeValue` as `&str`, or `None` when it is not valid UTF-8 text.
///
/// `None` also covers the non-text receiver (`rt_string_len` returns a negative
/// length for anything that is not a heap string), which every caller below
/// turns into "return the receiver unchanged".
///
/// # Safety
/// The returned slice borrows the runtime string's buffer. Runtime strings are
/// registered with the collector and outlive the call, matching what the
/// surrounding `from_utf8_unchecked` call sites already assume.
fn string_as_str<'a>(string: RuntimeValue) -> Option<&'a str> {
    let len = rt_string_len(string);
    if len < 0 {
        return None;
    }
    if len == 0 {
        return Some("");
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return Some("");
    }
    let bytes = unsafe { std::slice::from_raw_parts(data, len as usize) };
    std::str::from_utf8(bytes).ok()
}

/// Allocate a new runtime string from a Rust `str`.
fn new_string(s: &str) -> RuntimeValue {
    rt_string_new(s.as_ptr(), s.len() as u64)
}

/// Borrow a raw byte slice from `(data, len)` without dereferencing null on
/// zero-length or missing buffers.
unsafe fn raw_bytes_slice<'a>(data: *const u8, len: i64) -> &'a [u8] {
    if len <= 0 || data.is_null() {
        &[]
    } else {
        std::slice::from_raw_parts(data, len as usize)
    }
}

/// Count characters produced by lossy UTF-8 decoding (`utf8_chunks`), emitting
/// one replacement character per maximal invalid subsequence.
fn count_lossy_chars(bytes: &[u8]) -> usize {
    bytes
        .utf8_chunks()
        .map(|chunk| chunk.valid().chars().count() + usize::from(!chunk.invalid().is_empty()))
        .sum()
}

/// Push single-character runtime strings for `bytes` decoded lossily via
/// `utf8_chunks()`, substituting `'\u{FFFD}'` for each maximal invalid sequence.
fn push_lossy_chars(result: RuntimeValue, bytes: &[u8]) {
    let mut buf = [0u8; 4];
    for chunk in bytes.utf8_chunks() {
        for c in chunk.valid().chars() {
            let cs = c.encode_utf8(&mut buf);
            rt_array_push(result, rt_string_new(cs.as_ptr(), cs.len() as u64));
        }
        if !chunk.invalid().is_empty() {
            let cs = '\u{FFFD}'.encode_utf8(&mut buf);
            rt_array_push(result, rt_string_new(cs.as_ptr(), cs.len() as u64));
        }
    }
}

/// Code-point count of UTF-8 `bytes` (ADR-005 item 5). ASCII fast path:
/// `is_ascii` is a word-at-a-time scan, so ASCII text costs one pass and no
/// decode; non-ASCII text counts the non-continuation bytes.
#[inline]
pub(crate) fn text_cp_len_bytes(bytes: &[u8]) -> usize {
    if bytes.is_ascii() {
        return bytes.len();
    }
    bytes.iter().filter(|b| (**b & 0xC0) != 0x80).count()
}

/// Byte offset of code-point index `cp` in `bytes`; `bytes.len()` past the end.
#[inline]
pub(crate) fn text_cp_to_byte(bytes: &[u8], cp: usize) -> usize {
    if bytes.is_ascii() {
        return cp.min(bytes.len());
    }
    let mut seen = 0usize;
    for (i, b) in bytes.iter().enumerate() {
        if (*b & 0xC0) != 0x80 {
            if seen == cp {
                return i;
            }
            seen += 1;
        }
    }
    bytes.len()
}

/// Memoized ASCII test for a heap text value: `RT_STRING_FLAG_ASCII` is set the
/// first time a scan proves the bytes are ASCII (heap text is immutable, so it
/// never goes stale), making every later `len()` / slice / find on ASCII text
/// O(1) again instead of a rescan. Shared with `rt_string_char_code_at`.
///
/// The header `reserved` flag word is shared by every thread holding the
/// string, so the memo bit is read and set with atomics (lockless; a plain
/// `|=` is a read-modify-write that can drop a bit set concurrently).
#[inline]
pub(crate) unsafe fn header_flag_is_set(hdr: *mut HeapHeader, flag: u16) -> bool {
    let cell = &*(std::ptr::addr_of!((*hdr).reserved) as *const std::sync::atomic::AtomicU16);
    cell.load(std::sync::atomic::Ordering::Relaxed) & flag != 0
}

#[inline]
pub(crate) unsafe fn header_flag_set(hdr: *mut HeapHeader, flag: u16) {
    let cell = &*(std::ptr::addr_of!((*hdr).reserved) as *const std::sync::atomic::AtomicU16);
    cell.fetch_or(flag, std::sync::atomic::Ordering::Relaxed);
}

#[inline]
pub(crate) unsafe fn header_flag_clear(hdr: *mut HeapHeader, flag: u16) {
    let cell = &*(std::ptr::addr_of!((*hdr).reserved) as *const std::sync::atomic::AtomicU16);
    cell.fetch_and(!flag, std::sync::atomic::Ordering::Relaxed);
}

#[inline]
pub(crate) fn text_is_ascii_memo(string: RuntimeValue, bytes: &[u8]) -> bool {
    let hdr = string.as_heap_ptr();
    unsafe {
        if !hdr.is_null() && header_flag_is_set(hdr, RT_STRING_FLAG_ASCII) {
            return true;
        }
        if bytes.is_ascii() {
            if !hdr.is_null() {
                header_flag_set(hdr, RT_STRING_FLAG_ASCII);
            }
            return true;
        }
    }
    false
}

#[inline]
pub(crate) fn text_cp_len_memo(string: RuntimeValue, bytes: &[u8]) -> usize {
    if let Some(str_ptr) = get_typed_ptr::<RuntimeString>(string, HeapObjectType::String) {
        unsafe {
            let cached = (*str_ptr).cp_len.load(std::sync::atomic::Ordering::Relaxed);
            if cached >= 0 {
                return cached as usize;
            }
            let cp = if text_is_ascii_memo(string, bytes) {
                bytes.len()
            } else {
                bytes.iter().filter(|b| (**b & 0xC0) != 0x80).count()
            };
            if let Ok(cp_i64) = i64::try_from(cp) {
                (*str_ptr).cp_len.store(cp_i64, std::sync::atomic::Ordering::Relaxed);
            }
            return cp;
        }
    }
    if text_is_ascii_memo(string, bytes) {
        return bytes.len();
    }
    bytes.iter().filter(|b| (**b & 0xC0) != 0x80).count()
}

/// User-facing text length (ADR-005 item 5): number of Unicode scalar values.
/// `len()`, `char_count()`, the `s[i]` bound and `rt_len`'s text arm all route
/// here; `rt_string_len` stays the BYTE primitive (`byte_len()`, the
/// `(data, len)` text extern ABI, every internal caller). Returns -1 for a
/// non-text receiver, matching `rt_string_len` and `rt_len`.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_char_count(string: RuntimeValue) -> i64 {
    let str_ptr = as_typed_ptr!(string, HeapObjectType::String, RuntimeString, -1);
    unsafe {
        let cached = (*str_ptr).cp_len.load(std::sync::atomic::Ordering::Relaxed);
        if cached >= 0 {
            return cached;
        }
        let len = (*str_ptr).len;
        if len == 0 {
            (*str_ptr).cp_len.store(0, std::sync::atomic::Ordering::Relaxed);
            return 0;
        }
        // Count lead bytes on the RAW bytes, like the C runtime's
        // `spl_core_string_cp_len`: a byte-offset `substring`/`slice` that cuts
        // inside a code point yields text that is not valid UTF-8, and its
        // `len()` must not be the -1 "not text" answer.
        let bytes = (*str_ptr).as_bytes();
        let cp = if text_is_ascii_memo(string, bytes) {
            bytes.len()
        } else {
            bytes.iter().filter(|b| (**b & 0xC0) != 0x80).count()
        };
        if let Ok(cp_i64) = i64::try_from(cp) {
            (*str_ptr).cp_len.store(cp_i64, std::sync::atomic::Ordering::Relaxed);
            return cp_i64;
        }
        cp as i64
    }
}

/// `to_digit` on a one-character text (ADR-005): `Some(0..=9)` for an ASCII
/// decimal digit, `None` for anything else (non-digit, empty, multi-character,
/// non-text). Twin of the interpreter arm in interpreter_method/string.rs; it is
/// never a silent 0.
#[no_mangle]
pub extern "C" fn rt_string_to_digit(string: RuntimeValue) -> RuntimeValue {
    if let Some(ch) = string.as_char() {
        return match ch.to_digit(10) {
            Some(d) => rt_option_some(RuntimeValue::from_int(d as i64)),
            None => rt_option_none(),
        };
    }
    let Some(s) = string_as_str(string) else {
        return rt_option_none();
    };
    let mut chars = s.chars();
    match (chars.next(), chars.next()) {
        (Some(c), None) => match c.to_digit(10) {
            Some(d) => rt_option_some(RuntimeValue::from_int(d as i64)),
            None => rt_option_none(),
        },
        _ => rt_option_none(),
    }
}

/// `capitalize`: uppercase the first character, lowercase the rest.
#[no_mangle]
pub extern "C" fn rt_string_capitalize(string: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return new_string("");
    };
    let mut out: String = first.to_uppercase().collect();
    for c in chars {
        out.extend(c.to_lowercase());
    }
    new_string(&out)
}

/// `swapcase`: uppercase characters become lowercase and vice versa.
#[no_mangle]
pub extern "C" fn rt_string_swapcase(string: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if c.is_uppercase() {
            out.extend(c.to_lowercase());
        } else {
            out.extend(c.to_uppercase());
        }
    }
    new_string(&out)
}

/// `title` / `titlecase`: uppercase the first character of each word.
///
/// A word boundary is whitespace OR ASCII punctuation, exactly as the
/// interpreter's arm defines it -- not Unicode punctuation, so `"a-b"` titles
/// to `"A-B"` while `"a\u{2010}b"` (non-ASCII hyphen) titles to `"A\u{2010}b"`.
#[no_mangle]
pub extern "C" fn rt_string_title(string: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    let mut out = String::with_capacity(s.len());
    let mut capitalize_next = true;
    for c in s.chars() {
        if c.is_whitespace() || c.is_ascii_punctuation() {
            out.push(c);
            capitalize_next = true;
        } else if capitalize_next {
            out.extend(c.to_uppercase());
            capitalize_next = false;
        } else {
            out.extend(c.to_lowercase());
        }
    }
    new_string(&out)
}

/// `chomp`: strip ONE trailing line terminator -- `\r\n`, `\n`, or `\r`.
#[no_mangle]
pub extern "C" fn rt_string_chomp(string: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    let out = s
        .strip_suffix("\r\n")
        .or_else(|| s.strip_suffix('\n'))
        .or_else(|| s.strip_suffix('\r'))
        .unwrap_or(s);
    new_string(out)
}

/// `trim_start_matches`: repeatedly strip `pattern` from the front.
#[no_mangle]
pub extern "C" fn rt_string_trim_start_matches(string: RuntimeValue, pattern: RuntimeValue) -> RuntimeValue {
    let (Some(s), Some(p)) = (string_as_str(string), string_as_str(pattern)) else {
        return string;
    };
    new_string(s.trim_start_matches(p))
}

/// `trim_end_matches`: repeatedly strip `pattern` from the end.
#[no_mangle]
pub extern "C" fn rt_string_trim_end_matches(string: RuntimeValue, pattern: RuntimeValue) -> RuntimeValue {
    let (Some(s), Some(p)) = (string_as_str(string), string_as_str(pattern)) else {
        return string;
    };
    new_string(s.trim_end_matches(p))
}

/// `removeprefix` / `remove_prefix`: strip `prefix` ONCE if present.
#[no_mangle]
pub extern "C" fn rt_string_remove_prefix(string: RuntimeValue, prefix: RuntimeValue) -> RuntimeValue {
    let (Some(s), Some(p)) = (string_as_str(string), string_as_str(prefix)) else {
        return string;
    };
    match s.strip_prefix(p) {
        Some(rest) => new_string(rest),
        None => string,
    }
}

/// `removesuffix` / `remove_suffix`: strip `suffix` ONCE if present.
#[no_mangle]
pub extern "C" fn rt_string_remove_suffix(string: RuntimeValue, suffix: RuntimeValue) -> RuntimeValue {
    let (Some(s), Some(p)) = (string_as_str(string), string_as_str(suffix)) else {
        return string;
    };
    match s.strip_suffix(p) {
        Some(rest) => new_string(rest),
        None => string,
    }
}

/// `squeeze`: collapse runs of the same adjacent character.
///
/// The optional argument restricts the collapse to characters in that set. The
/// dispatch site pads a missing argument with tagged nil (bit pattern 3), which
/// is not a heap string, so `string_as_str` yields `None` -- that is exactly the
/// "no argument, squeeze everything" case. A caller who passes an explicit
/// empty string gets `Some("")`, which squeezes nothing, matching the
/// interpreter's `set.contains(c)` against an empty set.
#[no_mangle]
pub extern "C" fn rt_string_squeeze(string: RuntimeValue, set: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    if s.is_empty() {
        return new_string("");
    }
    let set = string_as_str(set);
    let mut out = String::with_capacity(s.len());
    let mut prev: Option<char> = None;
    for c in s.chars() {
        let squeezable = match set {
            Some(set) => set.contains(c),
            None => true,
        };
        if !squeezable || Some(c) != prev {
            out.push(c);
        }
        prev = Some(c);
    }
    new_string(&out)
}

/// `replace_first`: replace only the FIRST occurrence of `pattern`.
#[no_mangle]
pub extern "C" fn rt_string_replace_first(
    string: RuntimeValue,
    pattern: RuntimeValue,
    replacement: RuntimeValue,
) -> RuntimeValue {
    let (Some(s), Some(p), Some(r)) = (
        string_as_str(string),
        string_as_str(pattern),
        string_as_str(replacement),
    ) else {
        return string;
    };
    new_string(&s.replacen(p, r, 1))
}

/// The character a pad-family method should use when the caller omitted the
/// optional pad argument.
///
/// `adapt_args_to_signature` pads a missing argument with tagged nil (bit
/// pattern 3), which is not a heap string, so `string_as_str` yields `None`.
/// That is unambiguous here because the parameter is a TEXT slot -- unlike an
/// INT slot, where tagged nil and the integer 3 are the same 64 bits.
///
/// A supplied argument contributes its FIRST character, matching the
/// interpreter's `.chars().next().unwrap_or(' ')`.
fn pad_char_or_space(pad: RuntimeValue) -> char {
    string_as_str(pad).and_then(|s| s.chars().next()).unwrap_or(' ')
}

/// `pad_left` / `pad_start`: left-pad to `width` CHARACTERS.
///
/// Width is a character count, not a byte count, matching the interpreter's
/// `s.chars().count()`. A width at or below the current length returns the
/// receiver unchanged, so a negative width is a no-op rather than a panic --
/// the interpreter reached this through `eval_arg_usize`, which used to cast
/// `-5` to `18446744073709551611` and PANIC with "capacity overflow".
#[no_mangle]
pub extern "C" fn rt_string_pad_left(string: RuntimeValue, width: i64, pad: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    let current = s.chars().count() as i64;
    if width <= current {
        return string;
    }
    let c = pad_char_or_space(pad);
    let mut out = String::new();
    for _ in 0..(width - current) {
        out.push(c);
    }
    out.push_str(s);
    new_string(&out)
}

/// `pad_right` / `pad_end`: right-pad to `width` CHARACTERS.
#[no_mangle]
pub extern "C" fn rt_string_pad_right(string: RuntimeValue, width: i64, pad: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    let current = s.chars().count() as i64;
    if width <= current {
        return string;
    }
    let c = pad_char_or_space(pad);
    let mut out = String::from(s);
    for _ in 0..(width - current) {
        out.push(c);
    }
    new_string(&out)
}

/// `center`: pad both sides to `width` CHARACTERS, extra character on the RIGHT.
#[no_mangle]
pub extern "C" fn rt_string_center(string: RuntimeValue, width: i64, pad: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    let current = s.chars().count() as i64;
    if width <= current {
        return string;
    }
    let total = width - current;
    let left = total / 2;
    let c = pad_char_or_space(pad);
    let mut out = String::new();
    for _ in 0..left {
        out.push(c);
    }
    out.push_str(s);
    for _ in 0..(total - left) {
        out.push(c);
    }
    new_string(&out)
}

/// `zfill`: left-pad with `0` to `width` CHARACTERS, keeping a leading sign in
/// front of the zeros (`"-7".zfill(4)` is `"-007"`, not `"00-7"`).
#[no_mangle]
pub extern "C" fn rt_string_zfill(string: RuntimeValue, width: i64) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    let current = s.chars().count() as i64;
    if width <= current {
        return string;
    }
    let (sign, rest) = match s.as_bytes().first() {
        Some(b'+') | Some(b'-') => s.split_at(1),
        _ => ("", s),
    };
    let mut out = String::from(sign);
    for _ in 0..(width - current) {
        out.push('0');
    }
    out.push_str(rest);
    new_string(&out)
}

/// `find_all` / `find_indices`: BYTE offsets of every non-overlapping match.
///
/// Byte offsets, matching `find`/`index_of`/`rfind` in both engines. An empty
/// needle yields an empty array rather than an offset per position, matching the
/// interpreter's explicit empty-needle guard.
#[no_mangle]
pub extern "C" fn rt_string_find_all(string: RuntimeValue, needle: RuntimeValue) -> RuntimeValue {
    let (Some(s), Some(n)) = (string_as_str(string), string_as_str(needle)) else {
        return rt_array_new(0);
    };
    if n.is_empty() {
        return rt_array_new(0);
    }
    let result = rt_array_new(0);
    for (idx, _) in s.match_indices(n) {
        rt_array_push(result, RuntimeValue::from_int(idx as i64));
    }
    result
}

/// `substr(start, length)`: CHARACTER-indexed substring by start and length.
///
/// Deliberately NOT `rt_slice`: that one is byte-indexed (and `slice`/
/// `substring` keep those semantics on purpose), while the interpreter's
/// `substr` walks `chars()`. Routing `substr` to `rt_slice` would have been a
/// silent JIT-vs-interpreter divergence on any multi-byte receiver.
///
/// Negative `start` or `length` clamps to 0, matching the saturating
/// `eval_arg_usize` the interpreter now uses.
#[no_mangle]
pub extern "C" fn rt_string_substr(string: RuntimeValue, start: i64, length: i64) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    let start = start.max(0) as usize;
    let length = length.max(0) as usize;
    let out: String = s.chars().skip(start).take(length).collect();
    new_string(&out)
}

/// `substr(start)`: CHARACTER-indexed substring from `start` to the end.
///
/// A separate entry point rather than a default argument: the omitted-argument
/// slot is padded with tagged nil, whose bit pattern IS the integer 3, so an
/// integer parameter cannot tell "absent" from "3". The dispatch site therefore
/// selects between the two symbols on the argument count.
#[no_mangle]
pub extern "C" fn rt_string_substr_from(string: RuntimeValue, start: i64) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        return string;
    };
    let start = start.max(0) as usize;
    let out: String = s.chars().skip(start).collect();
    new_string(&out)
}

/// Refuse a non-text receiver LOUDLY.
///
/// The dispatch tables in `codegen/instr/{calls,closures_structs}.rs` are keyed
/// on the method NAME only -- they have no receiver type -- so a name shared
/// with an array or dict method reaches the text entry point with the wrong
/// receiver. Returning a plausible-looking value there is how this whole bug
/// started: it trades a loud failure for a silent wrong answer. These names had
/// no compiled implementation at all before, so exiting here is exactly as loud
/// as the behaviour it replaces, and never quieter.
///
/// A raw 0 receiver is reported separately from a dispatch gap. TAG_INT is 0,
/// so raw 0 is ambiguous: it is either the integer 0 or storage that was never
/// written -- typically a module global whose `__module_init_*` never ran
/// (doc/08_tracking/bug/windows_cranelift_weak_module_initializer_2026-10-04.md).
/// Name both possibilities rather than claiming either, and print the receiver
/// like the C runtime's twin does.
fn refuse_non_text_receiver(method: &str, receiver: RuntimeValue) -> ! {
    let raw = receiver.to_raw();
    if raw == 0 {
        eprintln!(
            "Runtime error: str.{method} received a null receiver (0x0). Raw 0 is \
             either the integer 0 or storage that was never written (for example a \
             module global whose initializer never ran); neither is text. Refusing \
             to substitute a value. receiver=0x0"
        );
    } else {
        eprintln!(
            "Runtime error: str.{method} was called on a receiver that is not text. \
             This method has no compiled implementation for that receiver type -- a \
             code-generation dispatch gap, not a program error. Refusing to \
             substitute a value. receiver={raw:#x}"
        );
    }
    crate::sandbox_exit::before_fatal();
    std::process::exit(70);
}

/// `rev` / `reversed`: reverse by CHARACTER for text, by ELEMENT for an array.
///
/// Receiver-dispatched, following the `rt_at`/`rt_array_at` precedent: the
/// dispatch table cannot tell the two receivers apart, so the runtime must.
///
/// `reverse` now routes here too, on every type-blind dispatch table. It used
/// to route to `rt_array_reverse`, which reverses IN PLACE and returns a
/// `bool`, for EVERY receiver including text — so text got the `false`
/// receiver-mismatch answer, and an array got its receiver MUTATED. The
/// interpreter is the spec and it mutates nothing: `interpreter_method/
/// collections.rs` `"rev" | "reverse"` copies then reverses
/// (`Value::array(new_arr)`), `interpreter_method/string.rs` `"rev" |
/// "reverse"` builds a new text, and the tuple arm builds a new tuple. This
/// function matches that: a NEW array (via `rt_array_reversed`), a NEW text, or
/// a loud refusal on any other receiver. `rt_array_reverse` keeps its in-place
/// semantics for callers that ask for it by name; nothing dispatches `reverse`
/// to it any more.
#[no_mangle]
pub extern "C" fn rt_reverse(receiver: RuntimeValue) -> RuntimeValue {
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        return rt_array_reversed(receiver);
    }
    match string_as_str(receiver) {
        Some(s) => new_string(&s.chars().rev().collect::<String>()),
        None => refuse_non_text_receiver("rev", receiver),
    }
}

/// `reverse`: the MUTATING spelling. Reverses an ARRAY in place and returns
/// that same array.
///
/// `reverse` and `rev`/`reversed` are NOT synonyms in this language, and that
/// is the whole reason this function exists separately from `rt_reverse`.
/// `interpreter_method/mod.rs` lists `"reverse"` in `MUTATING_METHODS` and
/// deliberately does NOT list `"rev"` or `"reversed"`, so the interpreter
/// writes the result back to the receiver binding for `reverse` only. The two
/// spellings share one arm in `interpreter_method/collections.rs`, which is why
/// reading that arm alone makes them look identical — they are not. Measured:
///
/// ```text
/// var a = [1, 2, 3]
/// a.reverse()   # -> [3,2,1] AND a == [3,2,1]   (mutating spelling)
/// a.rev()       # -> [3,2,1] AND a == [1,2,3]   (pure spelling)
/// ```
///
/// Routing `reverse` to the copying `rt_reverse` therefore left the receiver
/// unmodified under JIT/native while the interpreter rebound it — a silent
/// wrong answer on the aliasing axis. `rt_reverse` itself is CORRECT; it is
/// the `rev`/`reversed` helper and keeps every one of its guarantees.
///
/// TEXT is passed through to the copying behaviour unchanged. The interpreter
/// currently also rebinds a text receiver here, but that contradicts its own
/// documented rule that "strings in Simple are value types with NO mutating
/// methods" (`interpreter_method/mod.rs`), and the same rebinding affects
/// string `push`/`pop`/`clear` too. That is a separate, larger defect recorded
/// in the bug tracker rather than decided here — this change deliberately
/// leaves text behaviour byte-for-byte as it was.
#[no_mangle]
pub extern "C" fn rt_reverse_mut(receiver: RuntimeValue) -> RuntimeValue {
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        rt_array_reverse(receiver);
        return receiver;
    }
    match string_as_str(receiver) {
        Some(s) => new_string(&s.chars().rev().collect::<String>()),
        None => refuse_non_text_receiver("reverse", receiver),
    }
}

/// A receiver `sort` has no compiled implementation for. Loud, never a value.
///
/// Distinct from `refuse_non_text_receiver` because `sort` is the opposite
/// shape: text is the INVALID receiver here, not the valid one.
fn refuse_non_array_sort_receiver() -> ! {
    eprintln!(
        "Runtime error: sort() was called on a receiver that is not an array. \
         The interpreter refuses this outright (\"method `sort` not found on \
         type `str`\"), so there is no correct value to return. Refusing to \
         substitute one."
    );
    crate::sandbox_exit::before_fatal();
    std::process::exit(70);
}

/// `sort`: sort an ARRAY in place and return that same array.
///
/// The interpreter is the spec, and the spec is NOT what reading
/// `interpreter_method/collections.rs` alone suggests. That arm builds a copy
/// (`arr.to_vec()` -> `Value::array(new_arr)`), but `interpreter_method/mod.rs`
/// then WRITES THE RESULT BACK to the receiver binding, because `"sort"` is in
/// its `MUTATING_METHODS` list. Measured end to end on the interpreter:
///
/// ```text
/// var a = [3, 1, 2]
/// val b = a.sort()     // b = [1, 2, 3]  AND  a = [1, 2, 3]
/// "cba".sort()         // error: method `sort` not found on type `str`  (rc=1)
/// ```
///
/// So `sort` must (a) leave the receiver sorted and (b) evaluate to the sorted
/// array, and (c) refuse a text receiver rather than inventing an answer.
/// Returning a fresh copy and leaving the receiver alone would satisfy only
/// (b) — a silent wrong answer on the aliasing axis.
///
/// What was actually broken about `"sort" => rt_array_sort`:
///   * `rt_array_sort` returns a `bool`, not a collection, so the value was
///     only correct while `sort` sat in the codegen `in_place` set that
///     substitutes the receiver vreg.
///   * On a TEXT receiver it returned `false` and the `in_place` substitution
///     handed back the unsorted receiver — silently, where the interpreter
///     errors.
///   * `runtime_native.c` has never defined `rt_array_sort`, so `arr.sort()`
///     did not link at all on the native lane.
///
/// `rt_sort` fixes all three and returns the right value on its own, which is
/// why `sort` is also removed from the `in_place` set: with `rt_sort` the
/// substitution would defeat the text refusal.
#[no_mangle]
pub extern "C" fn rt_sort(receiver: RuntimeValue) -> RuntimeValue {
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        rt_array_sort(receiver);
        return receiver;
    }
    refuse_non_array_sort_receiver()
}

/// `push`: append to an ARRAY in place, or build a NEW text.
///
/// Receiver-dispatched, same shape as `rt_reverse_mut` / `rt_sort` / `rt_at`.
/// The type-blind dispatch tables used to send every `push` to
/// `rt_array_push`, which `as_typed_ptr!`-fails closed on a text receiver and
/// returns `false` — so `var t = "abc"; t.push("d")` evaluated to `0` on the
/// compiled lane while the interpreter answered `"abcd"`. Measured before this
/// helper existed (JIT / interpreter): `0` / `"abcd"`.
///
/// TEXT IS A VALUE TYPE, so the text branch returns a new text and never
/// touches the receiver — the rule `interpreter_method/mod.rs` states and that
/// `interpreter_method/string.rs`'s own `push` arm has always implemented
/// ("Returns a new string with the character appended (strings are
/// immutable)"). The array branch keeps the measured array contract exactly:
/// the receiver is mutated AND the expression evaluates to that same array.
///
/// The concatenation goes through `rt_string_concat` so a non-text argument is
/// rendered exactly as `push_str` already renders it (`push_str` has always
/// dispatched to `rt_string_concat`).
#[no_mangle]
pub extern "C" fn rt_push(receiver: RuntimeValue, value: RuntimeValue) -> RuntimeValue {
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        rt_array_push(receiver, value);
        return receiver;
    }
    if string_as_str(receiver).is_some() {
        return rt_string_concat(receiver, value);
    }
    refuse_non_text_receiver("push", receiver)
}

/// `pop`: remove and return the last ELEMENT of an array, or return the last
/// CHARACTER of a text without modifying it.
///
/// Receiver-dispatched. `rt_array_pop` fails closed to nil on a text receiver,
/// so `var t = "abc"; t.pop()` evaluated to `nil` on the compiled lane while
/// the interpreter answered `Option::Some("c")` — two different wrong answers
/// (measured JIT / interpreter: `nil` / `Option::Some(c)`).
///
/// The return shape is the ELEMENT, not an `Option`: measured on BOTH engines,
/// `[1, 2, 3].pop()` evaluates to `3`, never `Some(3)`. Text was the only
/// `pop` in the language that wrapped, and that wrapping was unreachable from
/// any compiled lane (the JIT has no Option constructor for text). The
/// interpreter's text arm now returns the bare character too.
///
/// An empty text has no last character and yields the empty text. That is
/// unambiguous — no real character is ever the empty text — and it mirrors
/// popping an empty array, which is a no-op on both engines.
#[no_mangle]
pub extern "C" fn rt_pop(receiver: RuntimeValue) -> RuntimeValue {
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        return rt_array_pop(receiver);
    }
    match string_as_str(receiver) {
        Some(s) => match s.chars().last() {
            Some(c) => new_string(&c.to_string()),
            None => new_string(""),
        },
        None => refuse_non_text_receiver("pop", receiver),
    }
}

/// `clear`: empty an ARRAY or a DICT in place, or return the empty text.
///
/// THE DICT BRANCH IS LOAD-BEARING FOR THE SELF-HOST. The dispatch tables in
/// `codegen/instr/{calls,closures_structs}.rs` route `.clear()` here by NAME
/// with no receiver type, so `Dict.clear()` lands in this function. Until
/// 2026-08-17 there was no Dict arm at all: a dict receiver fell straight
/// through to `refuse_non_text_receiver`, and before that refusal was added it
/// was a SILENT no-op. Either way `SymbolTable.reset_module()`
/// (`src/compiler/20.hir/hir_types.spl:242`) — which is eight `Dict.clear()`
/// calls plus two scalar resets — cleared nothing while `next_symbol_id = 0`
/// and `next_scope_id = 1` still took effect. Symbol NAMES from every
/// previously-lowered module therefore survived into the next module while
/// symbol IDS restarted at 0, so `lookup_or_invalid(name)` returned a stale id
/// that the new module had already reused for an unrelated symbol. That is the
/// whole "enum payload dependency ... resolved to non-type binding" family in
/// the Stage 3 log, and it is why the trace showed a STABLE key->id map
/// against ~9.5 different symbol records per id: the id was stale, not the
/// fetch. The `d[k]` bracket read on a class-field `Dict<i64, HirSymbol>` is
/// NOT implicated — it measures correct natively.
///
/// Receiver-dispatched. `rt_array_clear` fails closed to `false` on a text
/// receiver, and `clear` also sat in the LLVM `in_place` set that substitutes
/// the receiver vreg for the call result — so `var t = "abc"; t.clear()`
/// handed back the UNCLEARED receiver `"abc"` (measured on the JIT), which is
/// the worst shape available: a plausible value that is silently wrong.
///
/// TEXT IS A VALUE TYPE: the text branch returns the empty text and leaves the
/// receiver alone, exactly as `interpreter_method/string.rs`'s `clear` arm
/// already documented ("Returns empty string (strings are immutable)"). The
/// array branch keeps the measured array contract: receiver emptied AND the
/// expression evaluates to that same (now empty) array.
#[no_mangle]
pub extern "C" fn rt_clear(receiver: RuntimeValue) -> RuntimeValue {
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        rt_array_clear(receiver);
        return receiver;
    }
    if get_typed_ptr::<crate::value::dict::RuntimeDict>(receiver, HeapObjectType::Dict).is_some() {
        crate::value::dict::rt_dict_clear(receiver);
        return receiver;
    }
    if string_as_str(receiver).is_some() {
        return new_string("");
    }
    refuse_non_text_receiver("clear", receiver)
}

/// `take` / `taken`: first `n` CHARACTERS of text, or first `n` ELEMENTS of an
/// array. Receiver-dispatched. A negative `n` yields an empty result, matching
/// the saturating `eval_arg_usize` the interpreter now uses.
#[no_mangle]
pub extern "C" fn rt_take(receiver: RuntimeValue, n: i64) -> RuntimeValue {
    let n = n.max(0);
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        let len = rt_array_len(receiver);
        let take = n.min(len.max(0));
        let out = rt_array_new(take.max(0) as u64);
        for i in 0..take {
            rt_array_push(out, rt_array_get(receiver, i));
        }
        return out;
    }
    match string_as_str(receiver) {
        Some(s) => new_string(&s.chars().take(n as usize).collect::<String>()),
        None => refuse_non_text_receiver("take", receiver),
    }
}

/// `drop` / `dropped` / `skip`: all but the first `n` CHARACTERS of text, or all
/// but the first `n` ELEMENTS of an array. Receiver-dispatched.
#[no_mangle]
pub extern "C" fn rt_drop(receiver: RuntimeValue, n: i64) -> RuntimeValue {
    let n = n.max(0);
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        let len = rt_array_len(receiver).max(0);
        let start = n.min(len);
        let out = rt_array_new((len - start).max(0) as u64);
        for i in start..len {
            rt_array_push(out, rt_array_get(receiver, i));
        }
        return out;
    }
    match string_as_str(receiver) {
        Some(s) => new_string(&s.chars().skip(n as usize).collect::<String>()),
        None => refuse_non_text_receiver("drop", receiver),
    }
}

/// `sorted` on TEXT: the receiver's characters in codepoint order.
///
/// TEXT ONLY, on purpose. `sorted` is also an array method, but ordering an
/// array means ordering tag-boxed values of mixed type, and the C runtime has no
/// such comparator (nor an `rt_array_sorted`). Implementing it in the Rust
/// runtime alone would make the two lanes disagree on `arr.sorted()`; declining
/// loudly keeps them identical and leaves array `sorted` exactly as unwired as
/// it is today.
#[no_mangle]
pub extern "C" fn rt_string_sorted(string: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        refuse_non_text_receiver("sorted", string);
    };
    let mut chars: Vec<char> = s.chars().collect();
    if crate::sandbox_exit::thread_armed() {
        sandbox_polled_sort(&mut chars, char::cmp);
    } else {
        chars.sort_unstable();
    }
    new_string(&chars.into_iter().collect::<String>())
}

/// Shared body for `partition` / `rpartition`: `[before, separator, after]`.
///
/// An empty separator, or a separator that does not occur, yields the receiver
/// in ONE of the three slots and two empty strings -- first slot for
/// `partition`, LAST slot for `rpartition`, matching the interpreter arms.
fn string_partition_at(s: &str, sep: &str, from_end: bool) -> RuntimeValue {
    let hit = if sep.is_empty() {
        None
    } else if from_end {
        s.rfind(sep)
    } else {
        s.find(sep)
    };
    let out = rt_array_new(3);
    match hit {
        Some(idx) => {
            rt_array_push(out, new_string(&s[..idx]));
            rt_array_push(out, new_string(sep));
            rt_array_push(out, new_string(&s[idx + sep.len()..]));
        }
        None if from_end => {
            rt_array_push(out, new_string(""));
            rt_array_push(out, new_string(""));
            rt_array_push(out, new_string(s));
        }
        None => {
            rt_array_push(out, new_string(s));
            rt_array_push(out, new_string(""));
            rt_array_push(out, new_string(""));
        }
    }
    out
}

/// `partition`: split at the FIRST occurrence into `[before, sep, after]`.
///
/// TEXT ONLY. `partition` is also an array method, but the array form takes a
/// PREDICATE and returns `[passing, failing]` -- a different arity, a different
/// argument type and a different result shape. Guessing between them from a
/// tagged value would be a silent wrong answer; the array form additionally
/// needs to invoke a closure, which this runtime cannot do from here.
#[no_mangle]
pub extern "C" fn rt_string_partition(string: RuntimeValue, sep: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        refuse_non_text_receiver("partition", string);
    };
    let sep = string_as_str(sep).unwrap_or("");
    string_partition_at(s, sep, false)
}

/// `rpartition`: split at the LAST occurrence into `[before, sep, after]`.
#[no_mangle]
pub extern "C" fn rt_string_rpartition(string: RuntimeValue, sep: RuntimeValue) -> RuntimeValue {
    let Some(s) = string_as_str(string) else {
        refuse_non_text_receiver("rpartition", string);
    };
    let sep = string_as_str(sep).unwrap_or("");
    string_partition_at(s, sep, true)
}

/// Check if string starts with prefix
/// Returns 1 if true, 0 if false
#[no_mangle]
pub extern "C" fn rt_string_starts_with(string: RuntimeValue, prefix: RuntimeValue) -> i64 {
    let str_len = rt_string_len(string);
    let prefix_len = rt_string_len(prefix);

    if str_len < 0 || prefix_len < 0 {
        return 0;
    }

    if prefix_len > str_len {
        return 0;
    }

    if prefix_len == 0 {
        return 1; // Empty prefix always matches
    }

    let str_data = rt_string_data(string);
    let prefix_data = rt_string_data(prefix);

    if str_data.is_null() || prefix_data.is_null() {
        return 0;
    }

    unsafe {
        let str_slice = std::slice::from_raw_parts(str_data, prefix_len as usize);
        let prefix_slice = std::slice::from_raw_parts(prefix_data, prefix_len as usize);
        if str_slice == prefix_slice {
            1
        } else {
            0
        }
    }
}

/// Check if string ends with suffix
/// Returns 1 if true, 0 if false
#[no_mangle]
pub extern "C" fn rt_string_ends_with(string: RuntimeValue, suffix: RuntimeValue) -> i64 {
    let str_len = rt_string_len(string);
    let suffix_len = rt_string_len(suffix);

    if str_len < 0 || suffix_len < 0 {
        return 0;
    }

    if suffix_len > str_len {
        return 0;
    }

    if suffix_len == 0 {
        return 1; // Empty suffix always matches
    }

    let str_data = rt_string_data(string);
    let suffix_data = rt_string_data(suffix);

    if str_data.is_null() || suffix_data.is_null() {
        return 0;
    }

    unsafe {
        let start_offset = (str_len - suffix_len) as usize;
        let str_slice = std::slice::from_raw_parts(str_data.add(start_offset), suffix_len as usize);
        let suffix_slice = std::slice::from_raw_parts(suffix_data, suffix_len as usize);
        if str_slice == suffix_slice {
            1
        } else {
            0
        }
    }
}

/// Check if two strings are equal
/// Returns 1 if true, 0 if false
#[no_mangle]
pub extern "C" fn rt_string_eq(string1: RuntimeValue, string2: RuntimeValue) -> i64 {
    let len1 = rt_string_len(string1);
    if len1 < 0 {
        return 0;
    }
    if string1 == string2 {
        return 1;
    }
    let len2 = rt_string_len(string2);
    if len2 < 0 {
        return 0;
    }

    if len1 != len2 {
        return 0;
    }

    if len1 == 0 {
        return 1; // Both empty strings are equal
    }

    let data1 = rt_string_data(string1);
    let data2 = rt_string_data(string2);

    if data1.is_null() || data2.is_null() {
        return 0;
    }

    unsafe {
        let slice1 = std::slice::from_raw_parts(data1, len1 as usize);
        let slice2 = std::slice::from_raw_parts(data2, len2 as usize);
        if slice1 == slice2 {
            1
        } else {
            0
        }
    }
}

/// P0 fix (2026-07-22): lexicographic (byte-wise) ordering comparison for two
/// strings. Backs native `<`/`<=`/`>`/`>=` on text operands -- mirrors
/// rt_string_eq just above (which backs `==`/`!=` for the same
/// codegen/instr/core.rs vreg_is_text fast path). Returns a strcmp-style
/// signed result: <0 if string1 < string2, 0 if equal, >0 if string1 >
/// string2 (shorter-common-prefix sorts first, matching runtime_native.c's
/// C-side rt_text_cmp_any used by the self-hosted .spl MIR lowering path --
/// see doc/08_tracking/bug/sspec_test_path_false_green_undercount_2026-07-20.md).
/// Before this fix, `<`/`>` on text fell through to a raw pointer/handle
/// `icmp`, comparing heap ADDRESSES instead of content.
#[no_mangle]
pub extern "C" fn rt_text_cmp_any(string1: RuntimeValue, string2: RuntimeValue) -> i64 {
    let len1 = rt_string_len(string1);
    let len2 = rt_string_len(string2);

    if len1 <= 0 && len2 <= 0 {
        return 0;
    }
    if len1 <= 0 {
        return -1;
    }
    if len2 <= 0 {
        return 1;
    }

    let data1 = rt_string_data(string1);
    let data2 = rt_string_data(string2);

    if data1.is_null() && data2.is_null() {
        return 0;
    }
    if data1.is_null() {
        return -1;
    }
    if data2.is_null() {
        return 1;
    }

    unsafe {
        let slice1 = std::slice::from_raw_parts(data1, len1 as usize);
        let slice2 = std::slice::from_raw_parts(data2, len2 as usize);
        match slice1.cmp(slice2) {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Equal => 0,
            std::cmp::Ordering::Greater => 1,
        }
    }
}

/// JIT-resolvable backing for `rt_text_eq_any` (bug
/// jit_silent_interpreter_fallback_on_unresolved_extern_2026_11_03).
/// MIR lowering emits this for text `==`/`!=`; before this existed the JIT
/// had no symbol for it and dropped the whole module to the interpreter.
/// Rust twin of runtime_native.c `rt_text_eq_any`: nil sentinel aware, tagged
/// strings compared by content, a raw aligned C-string pointer is accepted
/// (`rt_interp_cstr` semantics). Any other word (int/float/special) is never
/// equal to text. Returns 1 if equal, else 0.
#[no_mangle]
pub extern "C" fn rt_text_eq_any(left: RuntimeValue, right: RuntimeValue) -> i64 {
    if left.is_nil() || right.is_nil() {
        return i64::from(left.to_raw() == right.to_raw());
    }
    unsafe fn bytes_of<'a>(v: RuntimeValue) -> Option<&'a [u8]> {
        let len = rt_string_len(v);
        if len >= 0 {
            let data = rt_string_data(v);
            if data.is_null() {
                return None;
            }
            return Some(std::slice::from_raw_parts(data, len as usize));
        }
        let raw = v.to_raw();
        if raw & 0x7 != 0 || raw < 0x10000 {
            return None;
        }
        Some(std::ffi::CStr::from_ptr(raw as usize as *const std::ffi::c_char).to_bytes())
    }
    unsafe {
        match (bytes_of(left), bytes_of(right)) {
            (Some(a), Some(b)) => i64::from(a == b),
            _ => 0,
        }
    }
}

#[cfg(test)]
mod text_eq_any_tests {
    use super::*;

    fn s(t: &str) -> RuntimeValue {
        rt_string_new(t.as_ptr(), t.len() as u64)
    }

    #[test]
    fn compares_content_nil_and_non_text() {
        assert_eq!(rt_text_eq_any(s("abc"), s("abc")), 1);
        assert_eq!(rt_text_eq_any(s("abc"), s("abd")), 0);
        assert_eq!(rt_text_eq_any(s(""), s("")), 1);
        assert_eq!(rt_text_eq_any(RuntimeValue::NIL, RuntimeValue::NIL), 1);
        assert_eq!(rt_text_eq_any(s("abc"), RuntimeValue::NIL), 0);
        assert_eq!(rt_text_eq_any(s("abc"), RuntimeValue::from_int(5)), 0);
    }
}

/// Get a single character from a string at the given index.
/// Returns the character as a new single-character string (RuntimeValue).
/// Returns nil (TAG_SPECIAL 3) if index is out of bounds.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_char_at(string: RuntimeValue, index: i64) -> RuntimeValue {
    let len = rt_string_len(string);
    if len < 0 {
        // Receiver is not a text value at all — that stays NIL.
        return RuntimeValue::NIL;
    }
    if index >= len {
        // `index >= len` is a permissive fast reject: the byte length
        // upper-bounds the character count, and chars().nth enforces the
        // real character bound below.
        //
        // Forward over-run returns EMPTY TEXT, not NIL. The tree-walk
        // interpreter (interpreter_method/string.rs `"char_at" | "at"`)
        // returns `""` here, so the pervasive loop-termination idiom
        // `if ch == "": break` was FAIL-OPEN on the compiled path only —
        // `nil == ""` is false, so the guard never fired and the loop ran
        // past the end. Divergence measured 2026-08-06:
        // `"Café".char_at(99) == ""` was false on JIT, true on interpret.
        // See doc/08_tracking/bug/text_byte_len_vs_codepoint_index_family_2026-08-06.md.
        return new_string("");
    }

    let data = rt_string_data(string);
    if data.is_null() {
        return RuntimeValue::NIL;
    }

    unsafe {
        let bytes = raw_bytes_slice(data, len);
        // Find the character at the given index (lossily UTF-8 aware so raw
        // byte-sliced fragments never trigger `from_utf8_unchecked` UB).
        let s = String::from_utf8_lossy(bytes);
        // Negative index counts from the end in CHARACTERS (Python-style),
        // matching the tree-walking interpreter and the documented
        // negative-indexing family rule. Previously any negative index
        // returned NIL, so `v[-2]` was nil under the default engine while
        // the interpreter returned the character.
        let idx = if index < 0 {
            let adjusted = s.chars().count() as i64 + index;
            if adjusted < 0 {
                return RuntimeValue::NIL;
            }
            adjusted as usize
        } else {
            index as usize
        };
        if let Some(c) = s.chars().nth(idx) {
            let mut buf = [0u8; 4];
            let char_str = c.encode_utf8(&mut buf);
            rt_string_new(char_str.as_ptr(), char_str.len() as u64)
        } else {
            // Real CHARACTER-bound over-run (index passed the byte-length fast
            // reject above but is >= the codepoint count — the common case for
            // non-ASCII text, e.g. `"Café".char_at(4)`, 5 bytes / 4 chars).
            // Same contract as the fast reject: empty text, not NIL, so
            // `if ch == "": break` terminates on the compiled path too.
            // A negative index cannot reach here: `adjusted >= 0` implies
            // `adjusted < chars().count()`.
            new_string("")
        }
    }
}

/// Byte offset of the first byte >= 0x80, or `bytes.len()` when all-ASCII.
/// Word-at-a-time so an all-ASCII document costs ~len/8 iterations.
fn first_non_ascii(bytes: &[u8]) -> usize {
    let mut i = 0usize;
    while i + 8 <= bytes.len() {
        let w = u64::from_ne_bytes(bytes[i..i + 8].try_into().unwrap());
        if w & 0x8080_8080_8080_8080 != 0 {
            break;
        }
        i += 8;
    }
    while i < bytes.len() && bytes[i] < 0x80 {
        i += 1;
    }
    i
}

/// Return the Unicode code point at the given character index, or 0 if missing.
///
/// SEMANTICS ARE UNCHANGED: `index` is a CHARACTER (codepoint) index, and the
/// `index >= len` bound still uses the BYTE length exactly as before. Only the
/// cost changed.
///
/// The old body was `s.chars().nth(index)` -- a codepoint walk from byte 0 on
/// every call, i.e. O(index). That made every `while i < s.len(): char_code_at(i)`
/// loop in the codebase O(n^2); the web renderer's hand-rolled `find_from` /
/// `text_matches_at` scanners rest entirely on this primitive.
///
/// Within an ASCII prefix a character index IS a byte index, so we answer
/// directly out of the buffer:
///   - flag cached          -> O(1) direct byte read
///   - whole string ASCII   -> cache the flag, O(1) read
///   - `index` inside prefix-> O(1) read
///   - otherwise            -> the exact original codepoint walk
///
/// The fallback never costs more than the old code did, so no input regresses.
/// The cached flag is sound because Simple strings are immutable and the flag is
/// positive-only (set => proven ASCII, unset => unknown), so a missed cache costs
/// a rescan, never a wrong answer.
#[derive(Clone, Copy, Default)]
struct StringCharCursor {
    hdr: usize,
    data: usize,
    len: usize,
    sig: u64,
    char_index: usize,
    byte_index: usize,
}

thread_local! {
    static STRING_CHAR_CURSORS: std::cell::RefCell<([StringCharCursor; 4], usize)> =
        std::cell::RefCell::new(([StringCharCursor::default(); 4], 0));
}

#[inline]
fn string_cursor_sig(bytes: &[u8]) -> u64 {
    let n = bytes.len();
    ((bytes[0] as u64)
        | ((bytes[n >> 1] as u64) << 8)
        | ((bytes[n - 1] as u64) << 16)
        | ((bytes[n >> 2] as u64) << 24)
        | ((bytes[(n * 3) >> 2] as u64) << 32))
        ^ ((n as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
}

#[no_mangle]
pub extern "C" fn rt_string_char_code_at(string: RuntimeValue, index: i64) -> i64 {
    let len = rt_string_len(string);
    if len < 0 || index < 0 || index >= len {
        return 0;
    }

    let data = rt_string_data(string);
    if data.is_null() {
        return 0;
    }

    unsafe {
        let bytes = std::slice::from_raw_parts(data, len as usize);
        let idx = index as usize;

        let hdr = string.as_heap_ptr();
        if !hdr.is_null() && header_flag_is_set(hdr, RT_STRING_FLAG_ASCII) {
            return bytes[idx] as i64;
        }

        let first_hi = first_non_ascii(bytes);
        if first_hi == bytes.len() {
            // Whole string is ASCII: character index == byte index, permanently.
            if !hdr.is_null() {
                header_flag_set(hdr, RT_STRING_FLAG_ASCII);
            }
            return bytes[idx] as i64;
        }
        if first_hi > idx {
            // `index` lies strictly inside the ASCII prefix.
            return bytes[idx] as i64;
        }

        let hdr_addr = hdr as usize;
        let data_addr = data as usize;
        let mut byte_index = first_hi;
        let mut char_index = first_hi;
        let mut hit_slot: Option<usize> = None;
        let sig = if hdr_addr != 0 { string_cursor_sig(bytes) } else { 0 };

        if hdr_addr != 0 {
            STRING_CHAR_CURSORS.with(|cell| {
                let (slots, _) = &*cell.borrow();
                for (slot_i, c) in slots.iter().enumerate() {
                    if c.hdr == hdr_addr && c.data == data_addr && c.len == bytes.len() && c.sig == sig {
                        hit_slot = Some(slot_i);
                        if c.byte_index <= bytes.len() && idx >= c.char_index && c.char_index >= char_index {
                            char_index = c.char_index;
                            byte_index = c.byte_index;
                        }
                        break;
                    }
                }
            });
        }

        let save_cursor = |c_idx: usize, b_idx: usize| {
            if hdr_addr != 0 {
                STRING_CHAR_CURSORS.with(|cell| {
                    let (slots, next) = &mut *cell.borrow_mut();
                    let dst = hit_slot.unwrap_or_else(|| {
                        let d = *next & 3;
                        *next = next.wrapping_add(1);
                        d
                    });
                    slots[dst] = StringCharCursor {
                        hdr: hdr_addr,
                        data: data_addr,
                        len: bytes.len(),
                        sig,
                        char_index: c_idx,
                        byte_index: b_idx,
                    };
                });
            }
        };

        while byte_index < bytes.len() {
            let (code, width) = if bytes[byte_index] < 0x80 {
                (bytes[byte_index] as i64, 1usize)
            } else {
                let end = (byte_index + 4).min(bytes.len());
                let window = &bytes[byte_index..end];
                match std::str::from_utf8(window) {
                    Ok(valid) => {
                        let ch = valid.chars().next().unwrap();
                        (ch as i64, ch.len_utf8())
                    }
                    Err(e) if e.valid_up_to() > 0 => {
                        let valid = std::str::from_utf8_unchecked(&window[..e.valid_up_to()]);
                        let ch = valid.chars().next().unwrap();
                        (ch as i64, ch.len_utf8())
                    }
                    Err(e) => {
                        let w = e.error_len().unwrap_or(window.len()).max(1);
                        ('\u{FFFD}' as i64, w)
                    }
                }
            };
            if char_index == idx {
                save_cursor(char_index, byte_index);
                return code;
            }
            byte_index += width;
            char_index += 1;
        }
        save_cursor(char_index, byte_index);
        0
    }
}

/// Return the raw BYTE at the given BYTE index, or 0 if out of range.
///
/// Deliberately NOT `rt_string_char_code_at`: that one is CHARACTER-indexed
/// and the two disagree on any non-ASCII text (`"café,".byte_at(3)` is 195,
/// the 0xC3 lead byte, while `char_code_at(3)` is 233 for 'é'). Byte-framing
/// callers (e.g. the web renderer's `browser_renderer_protocol.spl` scanning
/// for byte 10 `\n` / 44 `,`) index the raw UTF-8 buffer directly, so a
/// character index would desync the frame at the first multi-byte codepoint.
/// O(1): straight buffer read, no codepoint walk needed.
#[no_mangle]
pub extern "C" fn rt_string_byte_at(string: RuntimeValue, index: i64) -> i64 {
    if index < 0 {
        return 0;
    }
    // The validated string owns both the byte length and the inline buffer.
    let str_ptr = as_typed_ptr!(string, HeapObjectType::String, RuntimeString, 0);
    unsafe {
        let string = &*str_ptr;
        if index >= string.len as i64 {
            return 0;
        }
        i64::from(string.as_bytes()[index as usize])
    }
}

/// Compiled symbol for `text.from_char_code(code)`.
///
/// NOTE: currently dead code on main -- codegen for `.chr()` / `.to_char()`
/// routes to the pure-Simple side (see
/// doc/08_tracking/bug/char_from_code_non_ascii_unsupported_2026-07-20.md),
/// so this function is not reached by a normal build today. Fixed anyway
/// for class completeness in case it is ever brought back into service.
#[no_mangle]
pub extern "C" fn text_dot_from_char_code(code: i64) -> RuntimeValue {
    // `code as u32` truncates without this guard: a value like
    // 0x1_0000_0041 (outside i64's low 32 bits) would silently truncate to
    // 0x41 ('A') instead of being rejected, because the truncation happens
    // *before* char::from_u32 ever sees the value. Reject out-of-range
    // codepoints on the untruncated i64 first; char::from_u32 still handles
    // the UTF-16 surrogate range (U+D800..U+DFFF) rejection on its own.
    if !(0..=0x10FFFF).contains(&code) {
        return RuntimeValue::NIL;
    }
    let Some(ch) = char::from_u32(code as u32) else {
        return RuntimeValue::NIL;
    };
    let mut buf = [0u8; 4];
    let s = ch.encode_utf8(&mut buf);
    unsafe { rt_string_new(s.as_ptr(), s.len() as u64) }
}

/// Canonical raw-i64 ABI used by integer `.chr()`/`.to_char()` MIR lowering.
/// Keep it on the same scalar-validation and UTF-8 allocation path as the
/// legacy Text method symbol so the seed JIT can retain compiled execution.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_char_from_code(code: i64) -> RuntimeValue {
    text_dot_from_char_code(code)
}

#[no_mangle]
pub extern "C" fn rt_text_find(haystack: RuntimeValue, needle: RuntimeValue, start: i64) -> i64 {
    // Negative start clamps to 0 (the two-arg index_of contract; matches the
    // C native runtime and simple_core impls).
    let start = start.max(0);
    let hay_len = rt_string_len(haystack);
    let needle_len = rt_string_len(needle);
    if needle_len < 0 || hay_len < 0 {
        return -1;
    }
    let hay_ptr = rt_string_data(haystack);
    let needle_ptr = rt_string_data(needle);
    if hay_ptr.is_null() || needle_ptr.is_null() {
        return -1;
    }

    unsafe {
        let hay = std::slice::from_raw_parts(hay_ptr, hay_len as usize);
        let needle_bytes = std::slice::from_raw_parts(needle_ptr, needle_len as usize);
        // `start` and the answer are BYTE offsets (owner decision 2026-11-07,
        // ADR-005 "Staging"): `index_of` is in the named byte family with
        // `byte_at`/`substring`, bounded by `byte_len()`.
        if needle_len == 0 {
            return start.min(hay_len);
        }
        if start >= hay_len || needle_len > hay_len {
            return -1;
        }
        (collection_providers().byte_find)(hay, needle_bytes, start as usize)
            .map(|idx| idx as i64)
            .unwrap_or(-1)
    }
}

/// Create a string from a null-terminated C string
///
/// # Safety
/// The pointer must be a valid null-terminated C string (or null).
/// The string data must be valid UTF-8.
#[no_mangle]
pub unsafe extern "C" fn rt_cstring_to_text(cstr: *const std::os::raw::c_char) -> RuntimeValue {
    if cstr.is_null() {
        return rt_string_new(std::ptr::null(), 0);
    }

    // Calculate length using strlen
    let len = {
        let mut p = cstr;
        let mut count = 0u64;
        while *p != 0 {
            p = p.add(1);
            count += 1;
        }
        count
    };

    rt_string_new(cstr as *const u8, len)
}

/// Split a string by a delimiter, returning an array of strings
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_split(string: RuntimeValue, delimiter: RuntimeValue) -> RuntimeValue {
    let str_len = rt_string_len(string);
    let del_len = rt_string_len(delimiter);
    if str_len < 0 || del_len < 0 {
        return rt_array_new(0);
    }

    let str_data = rt_string_data(string);
    let del_data = rt_string_data(delimiter);
    if str_data.is_null() || (del_len > 0 && del_data.is_null()) {
        return rt_array_new(0);
    }

    unsafe {
        let str_bytes = raw_bytes_slice(str_data, str_len);
        let del_bytes = raw_bytes_slice(del_data, del_len);
        if del_bytes.is_empty() {
            if let Ok(s) = std::str::from_utf8(str_bytes) {
                let parts = (collection_providers().byte_split)(s, "");
                let result = rt_array_new(parts.len() as u64);
                for (start, end) in parts {
                    // Byte ranges: text is byte-sliced, so a delimiter can be part of
                    // one UTF-8 character and `&s[start..end]` would panic.
                    let part = &str_bytes[start..end];
                    let part_rv = rt_string_new(part.as_ptr(), part.len() as u64);
                    rt_array_push(result, part_rv);
                }
                return result;
            }
            let _ = collection_providers();
            let result = rt_array_new((count_lossy_chars(str_bytes) + 1) as u64);
            push_lossy_chars(result, str_bytes);
            rt_array_push(result, rt_string_new(std::ptr::null(), 0));
            return result;
        }
        let byte_find = collection_providers().byte_find;
        let mut ranges = Vec::new();
        let mut start = 0usize;
        while let Some(found) = byte_find(str_bytes, del_bytes, start) {
            ranges.push((start, found));
            start = found + del_bytes.len();
        }
        ranges.push((start, str_bytes.len()));
        let result = rt_array_new(ranges.len() as u64);
        for (start, end) in ranges {
            let part = &str_bytes[start..end];
            let part_rv = rt_string_new(part.as_ptr(), part.len() as u64);
            rt_array_push(result, part_rv);
        }
        result
    }
}

/// Non-overlapping occurrence count of `delimiter` in `string` (the JIT's
/// `s.count(needle)`), computed without allocating the `rt_string_split`
/// parts array. Empty delimiter matches `rt_string_split(s, "").len() - 1`
/// (`rt_string_char_count`). Twin of C `rt_string_count` (runtime_native.c).
#[no_mangle]
pub extern "C" fn rt_string_count(string: RuntimeValue, delimiter: RuntimeValue) -> i64 {
    let str_len = rt_string_len(string);
    let del_len = rt_string_len(delimiter);
    if str_len < 0 || del_len < 0 {
        return 0;
    }
    if del_len == 0 {
        return rt_string_char_count(string);
    }
    let str_data = rt_string_data(string);
    let del_data = rt_string_data(delimiter);
    if str_data.is_null() || del_data.is_null() {
        return 0;
    }
    unsafe {
        let str_bytes = raw_bytes_slice(str_data, str_len);
        let del_bytes = raw_bytes_slice(del_data, del_len);
        let byte_find = collection_providers().byte_find;
        let mut count = 0i64;
        let mut start = 0usize;
        while let Some(found) = byte_find(str_bytes, del_bytes, start) {
            count += 1;
            start = found + del_bytes.len();
        }
        count
    }
}

/// Split a string at most `limit - 1` times, preserving the remainder.
#[no_mangle]
pub extern "C" fn rt_string_split_limit(string: RuntimeValue, delimiter: RuntimeValue, limit: i64) -> RuntimeValue {
    if limit <= 0 {
        return rt_string_split(string, delimiter);
    }
    let str_len = rt_string_len(string);
    let del_len = rt_string_len(delimiter);
    if str_len < 0 || del_len < 0 {
        return rt_array_new(0);
    }
    let str_data = rt_string_data(string);
    let del_data = rt_string_data(delimiter);
    if str_data.is_null() || (del_len > 0 && del_data.is_null()) {
        return rt_array_new(0);
    }
    unsafe {
        let str_bytes = raw_bytes_slice(str_data, str_len);
        let del_bytes = raw_bytes_slice(del_data, del_len);
        let result = rt_array_new(limit.max(1) as u64);
        if limit == 1 {
            rt_array_push(result, string);
            return result;
        }
        if del_bytes.is_empty() {
            // Codepoint units, matching the interpreter's bounded arm
            // (interpreter_method/string.rs "split"): the first `limit - 1`
            // characters, then the remainder. Lossy decoding ensures byte-sliced
            // fragments never violate `&str` invariants.
            let s = String::from_utf8_lossy(str_bytes);
            let mut start = 0usize;
            for (taken, ch) in s.chars().enumerate() {
                if taken as i64 >= limit - 1 {
                    break;
                }
                let end = start + ch.len_utf8();
                rt_array_push(result, rt_string_new(s[start..end].as_ptr(), (end - start) as u64));
                start = end;
            }
            rt_array_push(result, rt_string_new(s[start..].as_ptr(), (s.len() - start) as u64));
            return result;
        }
        let mut start = 0usize;
        let mut count = 1i64;
        // Byte offsets, as in `rt_string_split`: a byte-sliced delimiter can
        // end inside a UTF-8 character, and `s[start..]` would panic there.
        while count < limit {
            let Some(end) = scalar_byte_find(str_bytes, del_bytes, start) else { break };
            rt_array_push(result, rt_string_new(str_bytes.as_ptr().add(start), (end - start) as u64));
            start = end + del_bytes.len();
            count += 1;
        }
        rt_array_push(
            result,
            rt_string_new(str_bytes.as_ptr().add(start), (str_bytes.len() - start) as u64),
        );
        result
    }
}

/// Return the UTF-8 bytes of a string as an array of ints (one per byte).
/// Mirrors the interpreter's `text.bytes()` (`interpreter_method/string.rs`)
/// so JIT/native code can call `.bytes()` instead of only the interpreter.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_bytes(string: RuntimeValue) -> RuntimeValue {
    let str_len = rt_string_len(string);
    if str_len <= 0 {
        return rt_array_new(0);
    }
    let str_data = rt_string_data(string);
    if str_data.is_null() {
        return rt_array_new(0);
    }
    unsafe {
        let bytes = std::slice::from_raw_parts(str_data, str_len as usize);
        // Bulk fill: capacity is exact, so write the element slots directly
        // and publish len once. The previous per-byte rt_array_push paid a
        // call + capacity check per element and measured ~28 ns/byte from
        // JIT code — 66% of crc32_text's whole 7.6x-vs-C gap (bug:
        // jit_module_val_array_indexing_15x_slow_2026-08-18, follow-up
        // section "complete crc32 cost model").
        let result = rt_array_new(bytes.len() as u64);
        let arr = as_typed_ptr!(mut result, HeapObjectType::Array, RuntimeArray, result);
        let data = (*arr).data;
        for (i, &b) in bytes.iter().enumerate() {
            *data.add(i) = RuntimeValue::from_int(b as i64);
        }
        (*arr).len = bytes.len() as u64;
        result
    }
}

/// Split a string into lines, returning an array of strings.
///
/// Mirrors the interpreter's `text.lines()` / `text.split_lines()`
/// (`interpreter_method/string.rs`, which delegates to Rust's `str::lines`) so
/// JIT/native code can call `.lines()` instead of only the interpreter. Before
/// this existed the method had NO codegen mapping at all and every compiled
/// call died with `Runtime error: Function 'str.lines' not found`, after which
/// `.len()` on the nil result yielded `-1`.
///
/// `str::lines` semantics, which this deliberately inherits: a final trailing
/// newline does NOT produce a trailing empty line (`"a\n"` -> 1), the empty
/// string yields 0 lines, and a `\r\n` terminator has its `\r` stripped.
#[no_mangle]
pub extern "C" fn rt_string_lines(string: RuntimeValue) -> RuntimeValue {
    let str_len = rt_string_len(string);
    if str_len <= 0 {
        return rt_array_new(0);
    }
    let str_data = rt_string_data(string);
    if str_data.is_null() {
        return rt_array_new(0);
    }
    let bytes = unsafe { raw_bytes_slice(str_data, str_len) };
    let s = String::from_utf8_lossy(bytes);
    let result = rt_array_new(0);
    for line in s.lines() {
        let line_rv = rt_string_new(line.as_ptr(), line.len() as u64);
        rt_array_push(result, line_rv);
    }
    result
}

/// Return the characters of a string as an array of single-character strings.
/// Mirrors the interpreter's `text.chars()` (`interpreter_method/string.rs`
/// and `interpreter_method/mod.rs`'s lossy `StrBytes` boundary).
#[no_mangle]
pub extern "C" fn rt_string_chars(string: RuntimeValue) -> RuntimeValue {
    let str_len = rt_string_len(string);
    if str_len <= 0 {
        return rt_array_new(0);
    }
    let str_data = rt_string_data(string);
    if str_data.is_null() {
        return rt_array_new(0);
    }
    // Decode raw byte slices lossily via `utf8_chunks()` instead of
    // `std::str::from_utf8_unchecked(...).chars()`: a byte slice ending inside
    // a UTF-8 sequence (e.g. `"héllo".slice(2, 3)` == `[0xA9]`) violates
    // `&str`'s invariant and triggers UB / unbounded allocation in optimized
    // builds (TODO 705).
    let bytes = unsafe { raw_bytes_slice(str_data, str_len) };
    let result = rt_array_new(count_lossy_chars(bytes) as u64);
    push_lossy_chars(result, bytes);
    result
}

/// Replace all occurrences of a pattern in a string
#[no_mangle]
pub extern "C" fn rt_string_replace(
    string: RuntimeValue,
    pattern: RuntimeValue,
    replacement: RuntimeValue,
) -> RuntimeValue {
    let str_len = rt_string_len(string);
    let pat_len = rt_string_len(pattern);
    let rep_len = rt_string_len(replacement);
    if str_len < 0 {
        return string;
    }
    if pat_len < 0 || rep_len < 0 {
        // Todo 1125: a text receiver always gets a string of its own back
        // (the seed JIT frees a confirmed `replace` result, so it must
        // never be the receiver).
        return rt_string_new(rt_string_data(string), str_len as u64);
    }

    let str_data = rt_string_data(string);
    let pat_data = rt_string_data(pattern);
    let rep_data = rt_string_data(replacement);

    let s_bytes = unsafe { raw_bytes_slice(str_data, str_len) };
    let p_bytes = unsafe { raw_bytes_slice(pat_data, pat_len) };
    let r_bytes = unsafe { raw_bytes_slice(rep_data, rep_len) };
    if let (Ok(s), Ok(p), Ok(r)) = (
        std::str::from_utf8(s_bytes),
        std::str::from_utf8(p_bytes),
        std::str::from_utf8(r_bytes),
    ) {
        let result = s.replace(p, r);
        return rt_string_new(result.as_ptr(), result.len() as u64);
    }
    if p_bytes.is_empty() {
        let s = String::from_utf8_lossy(s_bytes);
        let r = String::from_utf8_lossy(r_bytes);
        let result = s.replace("", &r);
        return rt_string_new(result.as_ptr(), result.len() as u64);
    }
    let mut out = Vec::with_capacity(s_bytes.len());
    let mut start = 0usize;
    while let Some(found) = scalar_byte_find(s_bytes, p_bytes, start) {
        out.extend_from_slice(&s_bytes[start..found]);
        out.extend_from_slice(r_bytes);
        start = found + p_bytes.len();
    }
    out.extend_from_slice(&s_bytes[start..]);
    rt_string_new(out.as_ptr(), out.len() as u64)
}

/// Repeat a string `count` times.
///
/// Mirrors the tree-walking interpreter (`interpreter_method/string.rs`, arm
/// `"repeat"`) and the pure-Simple `str_repeat` in
/// `src/lib/common/string_core.spl`: a non-positive `count` yields the empty
/// string.
///
/// This function had no definition in EITHER runtime, so the Cranelift JIT's
/// method table had nothing to route `.repeat()` to. `" ".repeat(n)` therefore
/// raised `Function 'str.repeat' not found` and substituted the SPECIAL_ERROR
/// sentinel, which stringifies as `error` -- silently corrupting every
/// indentation string built that way (notably EasyFix replacement text).
#[no_mangle]
pub extern "C" fn rt_string_repeat(string: RuntimeValue, count: i64) -> RuntimeValue {
    let str_len = rt_string_len(string);
    if str_len < 0 {
        // Not a text receiver: preserve the value rather than fabricating one.
        return string;
    }
    if count <= 0 || str_len == 0 {
        return rt_string_new(b"".as_ptr(), 0);
    }
    if count == 1 {
        return string;
    }

    let data = rt_string_data(string);
    if data.is_null() {
        return rt_string_new(b"".as_ptr(), 0);
    }

    // Refuse an allocation that cannot be expressed, instead of wrapping and
    // returning a short string that would silently truncate caller output.
    let total = match (str_len as u64).checked_mul(count as u64) {
        Some(total) if total <= isize::MAX as u64 => total as usize,
        _ => {
            eprintln!("Runtime error: str.repeat overflow (len={str_len}, count={count})");
            crate::sandbox_exit::before_fatal_memory();
            std::process::exit(70);
        }
    };

    unsafe {
        let bytes = std::slice::from_raw_parts(data, str_len as usize);
        let mut out = Vec::with_capacity(total);
        let mut poller = crate::sandbox_exit::Poller::new();
        for _ in 0..count {
            out.extend_from_slice(bytes);
            poller.tick();
        }
        rt_string_new(out.as_ptr(), out.len() as u64)
    }
}

/// Never hands back a heap string it was given: an empty receiver yields the
/// shared cached empty string (`rt_string_new`, len 0), so the seed JIT may
/// free a text result as fresh (todo 1125). A non-string comes back as is
/// (`rt_string_free` refuses anything but a heap string).
fn trim_string_with(string: RuntimeValue, trim_fn: fn(&str) -> &str) -> RuntimeValue {
    let len = rt_string_len(string);
    if len < 0 {
        return string;
    }
    if len == 0 {
        return rt_string_new(std::ptr::null(), 0);
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return string;
    }
    let bytes = unsafe { raw_bytes_slice(data, len) };
    let s = String::from_utf8_lossy(bytes);
    let trimmed = trim_fn(&s);
    rt_string_new(trimmed.as_ptr(), trimmed.len() as u64)
}

/// Trim whitespace from both ends of a string
#[no_mangle]
pub extern "C" fn rt_string_trim(string: RuntimeValue) -> RuntimeValue {
    trim_string_with(string, str::trim)
}

/// Trim whitespace from the start of a string
#[no_mangle]
pub extern "C" fn rt_string_trim_start(string: RuntimeValue) -> RuntimeValue {
    trim_string_with(string, str::trim_start)
}

/// Trim whitespace from the end of a string
#[no_mangle]
pub extern "C" fn rt_string_trim_end(string: RuntimeValue) -> RuntimeValue {
    trim_string_with(string, str::trim_end)
}

/// Join an array of strings with a separator (Decision 39: text elements only)
/// Called as array.join(separator) so array is first arg
#[no_mangle]
pub extern "C" fn rt_string_join(array: RuntimeValue, separator: RuntimeValue) -> RuntimeValue {
    let arr_len = rt_array_len(array);
    if arr_len <= 0 {
        return rt_string_new(std::ptr::null(), 0);
    }

    let sep_len = rt_string_len(separator);
    let sep_data = rt_string_data(separator);
    let sep_bytes = unsafe { raw_bytes_slice(sep_data, sep_len) };

    let mut result = Vec::<u8>::new();
    for i in 0..arr_len {
        if i > 0 && !sep_bytes.is_empty() {
            result.extend_from_slice(sep_bytes);
        }
        // Decision 39: `join` takes text elements only. A non-text element
        // stops with the same message as the self-hosted interpreter and
        // native lowering instead of silently formatting ints/options/nil.
        let elem = rt_array_get(array, i);
        if elem.heap_type() != Some(HeapObjectType::String) {
            crate::sandbox_exit::before_fatal();
            eprintln!("error: runtime: join needs text elements");
            std::process::exit(1);
        }
        let elem_len = rt_string_len(elem);
        if elem_len > 0 {
            let elem_data = rt_string_data(elem);
            result.extend_from_slice(unsafe { raw_bytes_slice(elem_data, elem_len) });
        }
    }
    rt_string_new(result.as_ptr(), result.len() as u64)
}

/// Convert a string to uppercase
#[no_mangle]
pub extern "C" fn rt_string_to_upper(string: RuntimeValue) -> RuntimeValue {
    let len = rt_string_len(string);
    if len < 0 {
        return string;
    }
    if len == 0 {
        // Shared empty string, never the receiver (see `trim_string_with`).
        return rt_string_new(std::ptr::null(), 0);
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return string;
    }
    let bytes = unsafe { raw_bytes_slice(data, len) };
    let upper = String::from_utf8_lossy(bytes).to_uppercase();
    rt_string_new(upper.as_ptr(), upper.len() as u64)
}

/// Convert a string to lowercase
#[no_mangle]
pub extern "C" fn rt_string_to_lower(string: RuntimeValue) -> RuntimeValue {
    let len = rt_string_len(string);
    if len < 0 {
        return string;
    }
    if len == 0 {
        // Shared empty string, never the receiver (see `trim_string_with`).
        return rt_string_new(std::ptr::null(), 0);
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return string;
    }
    let bytes = unsafe { raw_bytes_slice(data, len) };
    let lower = String::from_utf8_lossy(bytes).to_lowercase();
    rt_string_new(lower.as_ptr(), lower.len() as u64)
}

/// Convert a string to an integer, returns 0 on failure
///
/// Single-character fallback: `for ch in text` yields one-character strings,
/// and the interpreter arm (`interpreter_method/string.rs`,
/// `"to_int" | "to_i64" | "to_i32" | "to_i16" | "to_i8"`, fixed 2026-08-26 in
/// 8d100a8aa81) returns that character's CODEPOINT when the parse fails. This
/// runtime entry is what the JIT/native lanes dispatch for the same methods,
/// so it must answer identically — before this fallback every
/// `ch.to_i32()`-per-character checksum folded 0 for every non-digit character
/// under the default (JIT) execution mode while the interpreter folded the
/// codepoint. Multi-character non-numeric text still yields 0, exactly as the
/// interpreter. Bug row:
/// jit_to_i32_returns_zero_and_leaks_mistagged_value_2026-08-26.md
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_to_int(string: RuntimeValue) -> i64 {
    let len = rt_string_len(string);
    if len <= 0 {
        return 0;
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return 0;
    }
    let bytes = unsafe { raw_bytes_slice(data, len) };
    let s = String::from_utf8_lossy(bytes);
    match s.trim().parse::<i64>() {
        Ok(n) => n,
        Err(_) => {
            let mut chars = s.chars();
            match (chars.next(), chars.next()) {
                (Some(only), None) => only as i64,
                _ => 0,
            }
        }
    }
}

/// Receiver-dispatched `.to_i64()` / `.to_int()` for the native lanes when the
/// receiver TYPE WAS ERASED. Twin of the C runtime's `rt_to_int_dynamic`
/// (`src/runtime/runtime_native.c`); both must exist, because a natively built
/// program links exactly one of the two runtimes and the compiler emits this
/// call without knowing which.
///
/// The LLVM codegen used to match `to_i64`/`to_int` in an unconditional
/// integer-cast block and emit a coercion to i64. A `text` handle IS an i64 in
/// this ABI, so that coercion was the IDENTITY and `text.to_i64()` evaluated to
/// the handle's own word. Measured 2026-09-07 on the aarch64 Stage 2 candidate:
/// `native_build_shard_threads` compiled all three of its
/// `args[i].to_i64() ?? 0` sites to no call at all, so `--threads 1` became a
/// heap address and the build fanned out to 79 shard workers for a single unit.
///
/// Routing bare `to_i64` unconditionally to `rt_string_to_int` is NOT the fix:
/// that returns 0 for a non-string, which would silently zero every erased
/// NUMERIC `.to_i64()`. Dispatch on the receiver instead, with an IDENTITY
/// fallback that is byte-identical to the cast block's previous behaviour for
/// everything that is not a heap string — so the genuinely-i64 case is
/// bit-for-bit unchanged.
#[no_mangle]
pub extern "C" fn rt_to_int_dynamic(value: RuntimeValue) -> i64 {
    match value.heap_type() {
        Some(HeapObjectType::String) => rt_string_to_int(value),
        _ => value.to_raw() as i64,
    }
}

/// `x.to_i64()` / `x.to_int()` on an ERASED (tagged) receiver: text parses like
/// `rt_to_int_dynamic`, a float truncates, every other value is decoded
/// tag-aware (`rt_value_unbox_int`). `rt_to_int_dynamic` returns a non-text
/// value VERBATIM, which for a tagged int is `n << 3`: under the JIT the
/// pure-Simple inflate decoder read every byte 8x too large and failed on every
/// PNG. Only valid for a value KNOWN to be tagged (a raw i64 with low bits 0
/// would be shifted). Twin: `src/runtime/runtime_native.c`.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_any_to_int(mut value: RuntimeValue) -> i64 {
    for depth in 0..32 {
        let Some((uid, inner)) = value.as_heap_unit() else {
            break;
        };
        if (uid & crate::value::heap::UNIT_TYPE_ID_NONSCALAR_BIT) != 0 || depth == 31 {
            crate::sandbox_exit::before_fatal();
            eprintln!("error: semantic: type mismatch: cannot cast unit to i64");
            std::process::exit(1);
        }
        value = inner;
    }
    if value.heap_type() == Some(HeapObjectType::String) {
        return rt_string_to_int(value);
    }
    if value.is_float() {
        return value.as_float() as i64;
    }
    crate::value::sffi::value_ops::rt_value_unbox_int(value)
}

/// Erased-receiver text-aware `.to_int()` (owner decision 2026-12-04): TAGGED
/// result matching the interpreter. Text -> `Some(n)` (the tagged int) or NIL
/// (`None`) exactly like `rt_string_parse_int`; every other tagged value ->
/// its tagged int (a float truncates). `.to_i64()` keeps `rt_any_to_int`.
/// Twin: `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_any_to_int_opt(value: RuntimeValue) -> RuntimeValue {
    if value.heap_type() == Some(HeapObjectType::String) {
        return rt_string_parse_int(value);
    }
    RuntimeValue::from_int(rt_any_to_int(value))
}

/// `v as <int>` with `v: any` (MIR `lower_cast_expr`). Same as
/// `rt_any_to_int` except TEXT, which takes the CAST contract of
/// `rt_value_as_int` (one code point -> that code point, longer text ->
/// lenient parse) instead of the `.to_i64()` parse: `s.char_at(i) as i64`
/// lands here because `char_at` has no static return type, and the parse
/// turned every ASCII digit into its numeric value under the JIT.
/// doc/08_tracking/bug/char_at_as_i64_parses_digit_jit_ppm_header_2026-11-23.md
/// Twin: `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_any_cast_int(value: RuntimeValue) -> i64 {
    if value.heap_type() == Some(HeapObjectType::String) {
        return crate::value::sffi::value_ops::rt_value_as_int(value);
    }
    rt_any_to_int(value)
}

/// `v as <int>` where `v` is text or `any`. Text must be exactly one character
/// and gives its code point; other text and `nil` are the interpreter's type
/// error. `target` is the width of the integer type, negative for an unsigned
/// one.
/// Bug: doc/08_tracking/bug/db/text_cast_to_int_differs_by_lane_2026-12-25.sdn
/// Bug: doc/08_tracking/bug/db/nil_as_int_does_not_stop_in_compiled_lanes_2026-12-25.sdn
/// Twin: `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_any_cast_int_checked(mut value: RuntimeValue, target: i64) -> i64 {
    for depth in 0..32 {
        let Some((uid, inner)) = value.as_heap_unit() else {
            break;
        };
        if (uid & crate::value::heap::UNIT_TYPE_ID_NONSCALAR_BIT) != 0 || depth == 31 {
            crate::sandbox_exit::before_fatal();
            eprintln!(
                "error: semantic: type mismatch: cannot cast unit to {}{}",
                if target < 0 { 'u' } else { 'i' },
                target.unsigned_abs()
            );
            std::process::exit(1);
        }
        value = inner;
    }
    if value.is_nil() {
        crate::sandbox_exit::before_fatal();
        eprintln!(
            "error: semantic: type mismatch: cannot cast nil to {}{}",
            if target < 0 { 'u' } else { 'i' },
            target.unsigned_abs()
        );
        std::process::exit(1);
    }
    if let Some(ch) = value.as_char() {
        return ch as i64;
    }
    if value.heap_type() == Some(HeapObjectType::Enum) {
        let eid = crate::value::rt_enum_id(value);
        if eid == crate::value::objects::OPTION_ENUM_ID as i64 {
            crate::sandbox_exit::before_fatal();
            eprintln!(
                "error: semantic: type mismatch: cannot cast an optional `T?` to {}{}",
                if target < 0 { 'u' } else { 'i' },
                target.unsigned_abs()
            );
            std::process::exit(1);
        }
        return crate::value::rt_enum_discriminant(value);
    }
    if target == -64 && value.is_float() {
        let f = value.as_float();
        return if f >= 0.0 { f as u64 as i64 } else { f as i64 };
    }
    if value.heap_type() != Some(HeapObjectType::String) {
        return rt_any_to_int(value);
    }
    let (data, len) = (rt_string_data(value), rt_string_len(value));
    if len > 0 && !data.is_null() {
        let bytes = unsafe { raw_bytes_slice(data, len) };
        let mut chars = std::str::from_utf8(bytes).unwrap_or("").chars();
        if let (Some(c), None) = (chars.next(), chars.next()) {
            return c as i64;
        }
    }
    crate::sandbox_exit::before_fatal();
    eprintln!(
        "error: semantic: type mismatch: cannot cast str to {}{}",
        if target < 0 { 'u' } else { 'i' },
        target.unsigned_abs()
    );
    std::process::exit(1);
}

/// `v as f64` / `v as f32` where `v` is `any`:
/// - `bits > 0` (`32`/`64`, explicit cast): accepts float, signed/unsigned int
///   (including heap-boxed wide u64), and bool (`1.0`/`0.0`); stops on text/nil.
/// - `bits < 0` (`-32`/`-64`, implicit scalar slot conversion): accepts float,
///   signed/unsigned int (including wide u64); stops on bool/text/nil.
/// Bugs:
/// - doc/08_tracking/bug/db/seed_any_cast_to_f64_accepts_text_and_nil_2026-12-25.sdn
/// - doc/08_tracking/bug/db/seed_jit_any_into_f64_scalar_reads_zero_2026-12-25.sdn
/// Twin: `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_any_cast_float_checked(mut value: RuntimeValue, bits: i64) -> RuntimeValue {
    let allow_bool = bits > 0;
    for depth in 0..32 {
        let Some((uid, inner)) = value.as_heap_unit() else {
            break;
        };
        if (uid & crate::value::heap::UNIT_TYPE_ID_NONSCALAR_BIT) != 0 || depth == 31 {
            let verb = if allow_bool { "cast" } else { "convert" };
            crate::sandbox_exit::before_fatal();
            eprintln!(
                "error: semantic: type mismatch: cannot {} unit to f{}",
                verb,
                bits.unsigned_abs()
            );
            std::process::exit(1);
        }
        value = inner;
    }
    if value.is_float() {
        return value;
    }
    if let Some(u) = value.as_heap_u64() {
        return RuntimeValue::from_float(u as f64);
    }
    if let Some(i) = value.as_heap_i64() {
        return RuntimeValue::from_float(i as f64);
    }
    if value.is_int() {
        return RuntimeValue::from_float(value.as_int() as f64);
    }
    if allow_bool && value.is_bool() {
        return RuntimeValue::from_float(if value.as_bool() { 1.0 } else { 0.0 });
    }
    let kind = if value.is_nil() {
        "nil"
    } else if value.is_bool() {
        "bool"
    } else if value.heap_type() == Some(HeapObjectType::String) {
        "str"
    } else {
        "any"
    };
    let verb = if allow_bool { "cast" } else { "convert" };
    crate::sandbox_exit::before_fatal();
    eprintln!(
        "error: semantic: type mismatch: cannot {} {} to f{}",
        verb,
        kind,
        bits.unsigned_abs()
    );
    std::process::exit(1);
}

/// Convert a `char`-typed runtime value to a single-character UTF-8 string.
/// Accepts the current seed representation (1-char heap string), an ADR-005
/// `TAG_SPECIAL` char box, or a raw Unicode scalar value.
/// Bug: doc/08_tracking/bug/db/seed_jit_char_result_and_conversions_wrong_2026-12-25.sdn
/// Twin: `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_char_to_string(value: RuntimeValue) -> RuntimeValue {
    if value.is_nil() {
        return RuntimeValue::NIL;
    }
    if value.heap_type() == Some(HeapObjectType::String) {
        // Always return an owned handle (shared cache for len <= 1, fresh
        // allocation for multi-byte UTF-8) so callers such as `is_string_add`
        // may safely Drop the result without freeing a live char binding.
        return unsafe { rt_string_new(rt_string_data(value), rt_string_len(value) as u64) };
    }
    if let Some(ch) = value.as_char() {
        let mut buf = [0u8; 4];
        let s = ch.encode_utf8(&mut buf);
        return unsafe { rt_string_new(s.as_ptr(), s.len() as u64) };
    }
    let raw = value.to_raw();
    if value.is_int() && raw <= 0x10FFFF {
        return rt_char_from_code(raw as i64);
    }
    if (value.tag() == super::tags::TAG_FLOAT || value.tag() == super::tags::TAG_HEAP)
        && value.heap_type().is_none()
        && raw <= 0x10FFFF
    {
        // Defensive fallback for an untagged raw Unicode scalar code point.
        return rt_char_from_code(raw as i64);
    }
    RuntimeValue::NIL
}
thread_local! {
    /// Final values of `&mut` parameters, by parameter position.
    static MUT_PARAM_VALUES: std::cell::RefCell<Vec<Option<RuntimeValue>>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The callee leaves the final value of its `&mut` parameter `index`, right
/// before it returns. The caller takes it before any other call.
/// Twin: `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_mut_param_set(index: i64, value: RuntimeValue) {
    MUT_PARAM_VALUES.with(|cell| {
        let mut values = cell.borrow_mut();
        let index = index as usize;
        if values.len() <= index {
            values.resize(index + 1, None);
        }
        values[index] = Some(value);
    });
}

/// The value left by `rt_mut_param_set`, once. No value means that the callee
/// wrote in the caller's own block and the caller did not know it: stop, the
/// value of an earlier call must never be stored.
/// Twin: `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_mut_param_take(index: i64) -> RuntimeValue {
    if let Some(value) = take_mut_param(index) {
        return value;
    }
    crate::sandbox_exit::before_fatal();
    eprintln!(
        "Runtime error: the called function left no new value for `&mut` parameter {}.",
        index + 1
    );
    std::process::exit(70);
}

fn take_mut_param(index: i64) -> Option<RuntimeValue> {
    MUT_PARAM_VALUES.with(|cell| cell.borrow_mut().get_mut(index as usize).and_then(Option::take))
}

#[cfg(test)]
mod mut_param_tests {
    use super::{rt_mut_param_set, rt_mut_param_take, take_mut_param, RuntimeValue};

    #[test]
    fn a_value_is_taken_only_once() {
        assert!(take_mut_param(2).is_none());
        rt_mut_param_set(2, RuntimeValue::from_int(5));
        rt_mut_param_set(0, RuntimeValue::NIL);
        assert_eq!(rt_mut_param_take(2).as_int(), 5);
        assert!(take_mut_param(2).is_none());
        assert!(rt_mut_param_take(0).is_nil());
        assert!(take_mut_param(0).is_none());
    }
}

/// Task #118 canonical `int(text)` semantics: a TOTAL, non-erroring,
/// leading-numeric-prefix parse — never fails. Skips leading whitespace, an
/// optional `+`/`-` sign, then reads the longest run of leading ASCII
/// decimal digits and stops at the first non-digit (so "4.2" -> 4,
/// truncating at '.'; "4x2" -> 4). Returns 0 if no digits are found at all
/// ("abc", ""). This mirrors the C runtime's strtoll-based
/// `rt_string_to_int()` (src/runtime/runtime_native.c and
/// src/runtime/simple_core/core_string.spl) — those two implementations
/// already had the correct lenient semantics; this Rust-native crate's
/// `rt_string_to_int` above is strict (whole-string `str::parse`) because it
/// backs `.to_int()`/`.parse_int()`/`to_i64()` method calls, which are meant
/// to reject partial matches. `int(text_expr)` / `int(x)` casts route through
/// this sibling function instead so the generic `int()` builtin agrees with
/// the flat-AST interpreter (`eval_int_parse_lenient` in eval_builtins.spl)
/// and the seed's tree-walk interpreter (`parse_int_lenient` in
/// interpreter_call/builtins.rs). See
/// doc/07_guide/quick_reference/syntax_quick_reference.md "int(text)
/// Semantics" for the full matrix.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_to_int_lenient(string: RuntimeValue) -> i64 {
    let len = rt_string_len(string);
    if len <= 0 {
        return 0;
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return 0;
    }
    let bytes = unsafe { raw_bytes_slice(data, len) };
    let s = String::from_utf8_lossy(bytes);
    let t = s.trim();
    let mut chars = t.chars().peekable();
    let mut negative = false;
    if let Some(&c) = chars.peek() {
        if c == '-' || c == '+' {
            negative = c == '-';
            chars.next();
        }
    }
    let mut result: i64 = 0;
    let mut any_digit = false;
    for c in chars {
        match c.to_digit(10) {
            Some(d) => {
                any_digit = true;
                result = result.saturating_mul(10).saturating_add(d as i64);
            }
            None => break,
        }
    }
    if !any_digit {
        return 0;
    }
    if negative {
        -result
    } else {
        result
    }
}

/// Convert a string to a float (f64), returns the float as RuntimeValue.
/// Returns the float RuntimeValue on success, RuntimeValue::NIL on failure.
/// Callers can check `result != nil` to distinguish success from failure.
#[no_mangle]
pub extern "C" fn rt_string_to_float(string: RuntimeValue) -> RuntimeValue {
    let len = rt_string_len(string);
    if len <= 0 {
        return RuntimeValue::NIL;
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return RuntimeValue::NIL;
    }
    let bytes = unsafe { raw_bytes_slice(data, len) };
    let s = String::from_utf8_lossy(bytes);
    match s.trim().parse::<f64>() {
        Ok(f) => RuntimeValue::from_float(f),
        Err(_) => RuntimeValue::NIL,
    }
}

/// `parse_int` / `parse_i32` / `parse_i64`: parse a string to an integer,
/// returning a TAGGED `RuntimeValue` — the integer on success, `NIL` on
/// failure — so the absent case is representable.
///
/// This is the integer twin of `rt_string_to_float` above, and exists for the
/// same reason. It is deliberately NOT `rt_string_to_int`: that function
/// returns a bare `i64` and answers `0` for both `"0"` and `"abc"`, which
/// cannot express `None`. The `parse_*` methods are specified to return
/// `Option`, and the seed lanes were all aliasing them onto that bare-i64
/// symbol, so `"42".parse_int()` evaluated to the plain integer `42` and
/// `.is_some()` on it failed with `Function 'i64.is_some' not found` — the
/// Option was silently erased at the type level. `to_int` / `to_i64` keep
/// using `rt_string_to_int`: those are specified to be total and yield `0` on
/// failure, so a bare i64 is correct for them.
///
/// See doc/08_tracking/bug/parse_family_strips_option_jit_native_2026-08-02.md
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_parse_int(string: RuntimeValue) -> RuntimeValue {
    let len = rt_string_len(string);
    if len <= 0 {
        return RuntimeValue::NIL;
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return RuntimeValue::NIL;
    }
    let bytes = unsafe { raw_bytes_slice(data, len) };
    let s = String::from_utf8_lossy(bytes);
    match s.trim().parse::<i64>() {
        // from_int, not a raw `<< 3`: wide values must heap-box rather
        // than silently truncate to the 61-bit inline payload.
        Ok(n) => RuntimeValue::from_int(n),
        Err(_) => RuntimeValue::NIL,
    }
}

/// Find first occurrence of needle in string
/// Returns the byte index, or -1 if not found
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_find(string: RuntimeValue, needle: RuntimeValue) -> i64 {
    let str_len = rt_string_len(string);
    let needle_len = rt_string_len(needle);

    if str_len < 0 || needle_len < 0 {
        return -1;
    }

    if needle_len == 0 {
        return 0;
    }

    if needle_len > str_len {
        return -1;
    }

    let str_data = rt_string_data(string);
    let needle_data = rt_string_data(needle);

    if str_data.is_null() || needle_data.is_null() {
        return -1;
    }

    unsafe {
        let haystack = std::slice::from_raw_parts(str_data, str_len as usize);
        let needle_bytes = std::slice::from_raw_parts(needle_data, needle_len as usize);
        // The answer is a BYTE offset (owner decision 2026-11-07), so it
        // composes with `byte_len()` / `byte_at` / `substring`.
        let found = if needle_bytes.len() == 1 {
            haystack.iter().position(|byte| *byte == needle_bytes[0])
        } else {
            (collection_providers().byte_find)(haystack, needle_bytes, 0)
        };
        found.map(|idx| idx as i64).unwrap_or(-1)
    }
}

#[no_mangle]
pub extern "C" fn rt_string_contains(string: RuntimeValue, needle: RuntimeValue) -> i64 {
    (rt_string_find(string, needle) >= 0) as i64
}

/// Find last occurrence of needle in string
/// Returns the byte index, or -1 if not found
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_string_rfind(string: RuntimeValue, needle: RuntimeValue) -> i64 {
    // Seed objects share this ABI for text rfind and array last_index_of.
    if string.heap_type() == Some(HeapObjectType::Array) {
        return rt_array_last_index_of(string, needle);
    }
    let str_len = rt_string_len(string);
    let needle_len = rt_string_len(needle);

    if str_len < 0 || needle_len < 0 {
        return -1;
    }

    if needle_len == 0 {
        return str_len;
    }

    if needle_len > str_len {
        return -1;
    }

    let str_data = rt_string_data(string);
    let needle_data = rt_string_data(needle);

    if str_data.is_null() || needle_data.is_null() {
        return -1;
    }

    unsafe {
        let haystack = std::slice::from_raw_parts(str_data, str_len as usize);
        let needle_bytes = std::slice::from_raw_parts(needle_data, needle_len as usize);
        // BYTE offset, like `index_of`/`find`.
        let found = if needle_bytes.len() == 1 {
            haystack.iter().rposition(|byte| *byte == needle_bytes[0])
        } else {
            (collection_providers().byte_rfind)(haystack, needle_bytes)
        };
        found.map(|idx| idx as i64).unwrap_or(-1)
    }
}

#[no_mangle]
pub extern "C" fn rt_simd_str_search(haystack: RuntimeValue, needle: RuntimeValue) -> i64 {
    rt_string_find(haystack, needle)
}

#[no_mangle]
pub extern "C" fn rt_simd_str_last_index_of(haystack: RuntimeValue, needle: RuntimeValue) -> i64 {
    rt_string_rfind(haystack, needle)
}

#[no_mangle]
pub extern "C" fn rt_simd_str_equal(a: RuntimeValue, b: RuntimeValue) -> bool {
    if a == b {
        return true;
    }

    let a_len = rt_string_len(a);
    let b_len = rt_string_len(b);
    if a_len < 0 || b_len < 0 || a_len != b_len {
        return false;
    }

    if a_len == 0 {
        return true;
    }

    let a_data = rt_string_data(a);
    let b_data = rt_string_data(b);
    if a_data.is_null() || b_data.is_null() {
        return false;
    }

    unsafe {
        let a_bytes = std::slice::from_raw_parts(a_data, a_len as usize);
        let b_bytes = std::slice::from_raw_parts(b_data, b_len as usize);
        a_bytes == b_bytes
    }
}

#[no_mangle]
pub extern "C" fn rt_text_to_lower_ascii(value: RuntimeValue) -> RuntimeValue {
    let len = rt_string_len(value);
    if len < 0 {
        return RuntimeValue::NIL;
    }
    let data = rt_string_data(value);
    if data.is_null() {
        return RuntimeValue::NIL;
    }

    unsafe {
        let bytes = std::slice::from_raw_parts(data, len as usize);
        let lowered: Vec<u8> = bytes.iter().map(|b| b.to_ascii_lowercase()).collect();
        rt_string_new(lowered.as_ptr(), lowered.len() as u64)
    }
}

#[no_mangle]
pub extern "C" fn rt_text_to_upper_ascii(value: RuntimeValue) -> RuntimeValue {
    let len = rt_string_len(value);
    if len < 0 {
        return RuntimeValue::NIL;
    }
    let data = rt_string_data(value);
    if data.is_null() {
        return RuntimeValue::NIL;
    }

    unsafe {
        let bytes = std::slice::from_raw_parts(data, len as usize);
        let uppered: Vec<u8> = bytes.iter().map(|b| b.to_ascii_uppercase()).collect();
        rt_string_new(uppered.as_ptr(), uppered.len() as u64)
    }
}

/// Find index of a substring in a string
/// Returns Option<i64> as enum: Some(index) or None
#[no_mangle]
pub extern "C" fn rt_string_index_of(string: RuntimeValue, needle: RuntimeValue) -> RuntimeValue {
    let str_len = rt_string_len(string);
    let needle_len = rt_string_len(needle);

    if str_len < 0 || needle_len < 0 {
        return super::objects::rt_option_none();
    }

    if needle_len == 0 {
        // Empty needle: return Some(0)
        return super::objects::rt_option_some(RuntimeValue::from_int(0));
    }

    if needle_len > str_len {
        return super::objects::rt_option_none();
    }

    let str_data = rt_string_data(string);
    let needle_data = rt_string_data(needle);

    if str_data.is_null() || needle_data.is_null() {
        return super::objects::rt_option_none();
    }

    unsafe {
        let haystack = raw_bytes_slice(str_data, str_len);
        let needle_bytes = raw_bytes_slice(needle_data, needle_len);
        let found = if needle_bytes.len() == 1 {
            haystack.iter().position(|byte| *byte == needle_bytes[0])
        } else {
            (collection_providers().byte_find)(haystack, needle_bytes, 0)
        };
        match found {
            Some(idx) => super::objects::rt_option_some(RuntimeValue::from_int(idx as i64)),
            None => super::objects::rt_option_none(),
        }
    }
}

/// Hash a text string and return as i64
///
/// Canonical algorithm: FNV-1a 64-bit (offset basis `14695981039346656037`,
/// prime `1099511628211`) — MUST match the C runtime
/// (`src/runtime/runtime_native.c` `rt_hash_text`), the interpreter extern
/// (`src/compiler_rust/compiler/src/interpreter_extern/conversion.rs`
/// `rt_hash_text`), and the pure-Simple twin
/// (`src/runtime/simple_core/core_string.spl` `rt_hash_text`). Previously
/// DJB2, which silently diverged from the C oracle — see
/// doc/08_tracking/bug/rt_hash_text_cross_lane_disagreement_2026-09-07.md.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_hash_text(string: RuntimeValue) -> i64 {
    let len = rt_string_len(string);
    if len < 0 {
        return 0;
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return 0;
    }
    let mut hash = 14695981039346656037u64;
    unsafe {
        for byte in std::slice::from_raw_parts(data, len as usize) {
            hash ^= *byte as u64;
            hash = hash.wrapping_mul(1099511628211u64);
        }
    }
    hash as i64
}

#[no_mangle]
pub extern "C" fn rt_str_hash(string: RuntimeValue) -> i64 {
    rt_hash_text(string)
}

/// Convert any value to a string representation
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_to_string(value: RuntimeValue) -> RuntimeValue {
    use super::sffi::io_print::rt_value_to_string;
    rt_value_to_string(value)
}

// Dict SFFI functions are in dict.rs module

// ============================================================================
// Generic collection operations
// ============================================================================

/// Normalize a for-loop iterable for index-based iteration.
/// Dicts become an array of (key, value) tuples (matching interpreter
/// dict-iteration semantics); every other value passes through unchanged.
/// Compiled `for item in <expr>` loops call this before taking the length.
#[no_mangle]
pub extern "C" fn rt_for_iterable(collection: RuntimeValue) -> RuntimeValue {
    match collection.heap_type() {
        Some(HeapObjectType::Dict) => super::dict::rt_dict_entries(collection),
        _ => collection,
    }
}

/// Index into a collection (array, tuple, string, dict)
/// Returns NIL if out of bounds or wrong type
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_index_get(collection: RuntimeValue, index: RuntimeValue) -> RuntimeValue {
    match collection.heap_type() {
        Some(HeapObjectType::Array) => match index.as_index_i64() {
            Some(idx) => {
                let value = rt_array_get(collection, idx);
                if value.is_nil() {
                    // A nil element is legal; an index outside the array is
                    // the interpreter's runtime error on a JIT run.
                    let len = rt_array_len(collection);
                    let normalized = normalize_index(idx, len);
                    if normalized < 0 || normalized >= len {
                        report_index_oob_under_jit(collection, idx);
                    }
                }
                value
            }
            None => RuntimeValue::NIL,
        },
        Some(HeapObjectType::Tuple) => match index.as_index_i64() {
            Some(idx) => {
                // A negative index counts from the end, as on an array and in
                // the interpreter. An index outside the tuple is the
                // interpreter's runtime error on a JIT run, nil elsewhere.
                let len = rt_tuple_len(collection);
                let normalized = normalize_index(idx, len);
                if normalized < 0 || normalized >= len {
                    report_tuple_index_oob_under_jit(idx, len);
                    return RuntimeValue::NIL;
                }
                rt_tuple_get(collection, normalized as u64)
            }
            None => RuntimeValue::NIL,
        },
        Some(HeapObjectType::String) => {
            // `s[i]` (ADR-005): per code point, negative from the end, and an
            // out-of-range index is a runtime error, matching the interpreter
            // (`indexed_string_char`). It used to return "" / nil through
            // rt_string_char_at, so the JIT ran on where the interpreter stopped.
            // `char_at` keeps its own "" over-run policy.
            match index.as_index_i64() {
                Some(idx) => match string_index_checked(collection, idx) {
                    Some(v) => v,
                    None => {
                        let msg = format!("error: string index {idx} out of bounds");
                        unsafe { super::sffi::contracts::rt_panic(msg.as_ptr(), msg.len() as u64) };
                        crate::sandbox_exit::before_fatal();
                        std::process::abort();
                    }
                },
                None => RuntimeValue::NIL,
            }
        }
        Some(HeapObjectType::Dict) => super::dict::rt_dict_get(collection, index),
        _ => RuntimeValue::NIL,
    }
}

/// `.get(i)` method entry: receiver-dispatched like `rt_at`. An ARRAY
/// receiver answers a real `Option` (`Some(elem)` in range, `None` for a
/// negative or past-the-end index), per the owner decision that `a.get(i)`
/// returns `T?` on every lane while `a[i]` stays the direct form
/// (doc/08_tracking/bug/array_get_contract_drift_crypto_2026-10-18.md).
/// Every other receiver keeps `rt_index_get`'s answer, so dict/text `.get`
/// is unchanged. A TUPLE receiver keeps nil for an index outside the tuple
/// or below zero, as on the interpreter: `t.get(i)` is not `t[i]`, whose
/// out-of-range read `rt_index_get` reports on a JIT run. The index arrives
/// as a tagged RuntimeValue, exactly as for `rt_index_get`, so the codegen
/// boxing rules are shared.
#[no_mangle]
pub extern "C" fn rt_get(collection: RuntimeValue, index: RuntimeValue) -> RuntimeValue {
    match collection.heap_type() {
        Some(HeapObjectType::Array) => match index.as_index_i64() {
            Some(idx) => rt_array_at(collection, idx),
            None => rt_option_none(),
        },
        Some(HeapObjectType::Tuple) => match index.as_index_i64() {
            Some(idx) if idx >= 0 => rt_tuple_get(collection, idx as u64),
            _ => RuntimeValue::NIL,
        },
        _ => rt_index_get(collection, index),
    }
}

#[cfg(test)]
mod rt_get_optional_tests {
    use super::*;
    use crate::value::objects::{rt_enum_payload, rt_is_none};

    #[test]
    fn array_get_is_optional() {
        let arr = rt_array_new(4);
        rt_array_push(arr, RuntimeValue::from_int(10));
        rt_array_push(arr, RuntimeValue::from_int(20));
        let hit = rt_get(arr, RuntimeValue::from_int(1));
        assert!(!rt_is_none(hit));
        assert_eq!(rt_enum_payload(hit), RuntimeValue::from_int(20));
        assert!(rt_is_none(rt_get(arr, RuntimeValue::from_int(2))));
        assert!(rt_is_none(rt_get(arr, RuntimeValue::from_int(-1))));
        assert!(rt_is_none(rt_get(arr, RuntimeValue::NIL)));
    }
}

/// Set a value in a collection (array, dict)
/// Returns true on success, false on error
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_index_set(collection: RuntimeValue, index: RuntimeValue, value: RuntimeValue) -> bool {
    match collection.heap_type() {
        Some(HeapObjectType::Array) => match index.as_index_i64() {
            Some(idx) => rt_array_set(collection, idx, value),
            None => false,
        },
        Some(HeapObjectType::Dict) => super::dict::rt_dict_set(collection, index, value),
        _ => false,
    }
}

/// Slice a collection (array, tuple, string)
/// Returns a new collection with elements from start to end (exclusive)
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_slice(collection: RuntimeValue, start: i64, end: i64, step: i64) -> RuntimeValue {
    if step == 0 {
        return RuntimeValue::NIL;
    }

    // Negative step (Python-style `s[::-1]`/`s[9:0:-1]`) is not part of the
    // language: negative INDICES (Ruby-style, count from the end) remain
    // fully supported, but reversal must always be an explicit `.reversed()`
    // call, never an index trick. See
    // doc/04_architecture/language/slicing/+adr/negative_step_not_supported_2026-07-30.md.
    // Before this check, every negative-step form silently returned an EMPTY
    // result here (the string branch below unconditionally treated any
    // `step != 1` as "return empty", and the array branch below actually
    // implemented Python-style negative-step reversal correctly) -- neither
    // was intentional language behavior, and the two diverged from each
    // other and from the interpreter (which, before its own companion fix,
    // silently implemented full Python semantics). A hard abort matches the
    // established native-lane error-raise idiom (`rt_panic`, same crate) --
    // there is no `Result`-returning path back through JIT/native-compiled
    // code to a catchable Simple-level error for this expression form.
    if step < 0 {
        eprintln!(
            "error: negative slice step is not supported -- use .reversed() to reverse a string, array, or tuple"
        );
        crate::sandbox_exit::before_fatal();
        std::process::abort();
    }

    match collection.heap_type() {
        Some(HeapObjectType::Array) => {
            let Some(arr) = get_typed_ptr_packed::<RuntimeArray>(collection, HeapObjectType::Array) else {
                return RuntimeValue::NIL;
            };
            unsafe {
                let len = (*arr).len as i64;

                // Normalize start and end
                let start = if start < 0 {
                    (len + start).max(0)
                } else {
                    start.min(len)
                };
                let end = if end < 0 { (len + end).max(0) } else { end.min(len) };

                if step > 0 && start >= end {
                    return rt_array_new(0);
                }
                if step < 0 && start <= end {
                    return rt_array_new(0);
                }

                // Calculate result length
                let result_len = if step > 0 {
                    ((end - start + step - 1) / step) as u64
                } else {
                    ((start - end - step - 1) / (-step)) as u64
                };

                // PACKED arrays store raw bytes/words, not tagged slots (see
                // rt_array_concat). `as_slice()` read a byte-packed `[u8]` as
                // `len` 8-byte slots — garbage elements AND an 8x out-of-bounds
                // read; under the JIT h1_client's header/body split of a fetched
                // response came back scrambled. Keep the source layout.
                if (*arr).is_byte_packed() || (*arr).is_u64_packed() {
                    let bytes = (*arr).is_byte_packed();
                    let result = if bytes {
                        rt_byte_array_new(result_len.max(1))
                    } else {
                        array_new_uninit_u64_like(result_len.max(1), (*arr).header.gc_flags)
                    };
                    if result.is_nil() {
                        return result;
                    }
                    let dst = as_typed_ptr_packed!(mut result, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
                    let mut idx = start;
                    let mut out = 0usize;
                    while idx < end {
                        if bytes {
                            *((*dst).data as *mut u8).add(out) = *((*arr).data as *const u8).add(idx as usize);
                        } else {
                            *((*dst).data as *mut u64).add(out) = *((*arr).data as *const u64).add(idx as usize);
                        }
                        out += 1;
                        idx += step;
                    }
                    (*dst).len = out as u64;
                    return result;
                }

                let result = rt_array_new(result_len);
                if result.is_nil() {
                    return result;
                }

                let src_slice = (*arr).as_slice();
                let mut idx = start;
                while (step > 0 && idx < end) || (step < 0 && idx > end) {
                    rt_array_push(result, src_slice[idx as usize]);
                    idx += step;
                }

                result
            }
        }
        Some(HeapObjectType::Tuple) => {
            let Some(tup) = get_typed_ptr::<RuntimeTuple>(collection, HeapObjectType::Tuple) else {
                return RuntimeValue::NIL;
            };
            unsafe {
                let len = (*tup).len as i64;
                let start = if start < 0 {
                    (len + start).max(0)
                } else {
                    start.min(len)
                };
                let end = if end < 0 { (len + end).max(0) } else { end.min(len) };
                if start >= end {
                    return rt_tuple_new(0);
                }
                let result_len = ((end - start + step - 1) / step) as u64;
                let result = rt_tuple_new(result_len);
                if result.is_nil() {
                    return result;
                }
                let src_slice = (*tup).as_slice();
                let mut idx = start;
                let mut out = 0u64;
                while idx < end {
                    rt_tuple_set(result, out, src_slice[idx as usize]);
                    out += 1;
                    idx += step;
                }
                result
            }
        }
        Some(HeapObjectType::String) => {
            let Some(str_ptr) = get_typed_ptr::<RuntimeString>(collection, HeapObjectType::String) else {
                return RuntimeValue::NIL;
            };
            unsafe {
                let byte_len = (*str_ptr).len as i64;
                let data = str_ptr.add(1) as *const u8;
                let src = std::slice::from_raw_parts(data, byte_len as usize);
                // Indices are CODE POINTS (ADR-005 item 5), the unit `len()`,
                // `s[i]` and `index_of` use. ASCII text (one word-wise scan)
                // keeps byte == code point, so the copy below is unchanged.
                let ascii = text_is_ascii_memo(collection, src);
                let len = if ascii { byte_len } else { text_cp_len_memo(collection, src) as i64 };
                let start = normalize_index(start, len).max(0).min(len);
                let end = normalize_index(end, len).max(0).min(len);

                if step != 1 || start >= end {
                    return rt_string_new(std::ptr::null(), 0);
                }

                // Identity fast path: full-string slice with step 1 returns the same heap object.
                // Mark-sweep GC keeps it alive as long as any pointer remains reachable.
                if start == 0 && end == len {
                    return collection;
                }

                let (start, end, len) = if ascii {
                    (start, end, byte_len)
                } else {
                    let s_byte = text_cp_to_byte(src, start as usize);
                    let e_byte = s_byte + text_cp_to_byte(&src[s_byte..], (end - start) as usize);
                    (s_byte as i64, e_byte as i64, byte_len)
                };

                // UTF-8 slice audit, stage 1 (COUNTING ONLY, default off).
                // This range is copied RAW, so a boundary that falls inside a
                // multi-byte codepoint stores invalid bytes and only the byte
                // length betrays it -- stdout's sanitizer renders valid and
                // invalid identically. Record it; do not fail. See
                // simple_runtime::text_slice_audit.
                if crate::text_slice_audit::enabled() {
                    let src = std::slice::from_raw_parts(data, len as usize);
                    crate::text_slice_audit::note(
                        crate::text_slice_audit::site::RT_SLICE_RUST,
                        start,
                        end,
                        src,
                        &src[start as usize..end as usize],
                    );
                }
                rt_string_new(data.add(start as usize), (end - start) as u64)
            }
        }
        _ => RuntimeValue::NIL,
    }
}

/// `.slice(a, b)` / `.substring(a, b)` METHOD entry: same ABI as `rt_slice`,
/// but a text receiver is cut at BYTE offsets clamped to `0..=byte_len()`
/// (owner decision 2026-11-07; ADR-005 "Staging";
/// doc/05_design/language/text/text_len_counts_characters_2026-11-07.md).
/// `rt_slice` itself serves the `s[a:b]` operator and stays code-point indexed.
/// A range that splits a multi-byte code point is copied RAW, like
/// `spl_str_slice` in the C runtime: no snapping and no U+FFFD. Every other
/// receiver (array, tuple) is `rt_slice`.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_slice_text_bytes(collection: RuntimeValue, start: i64, end: i64, step: i64) -> RuntimeValue {
    let Some(str_ptr) = get_typed_ptr::<RuntimeString>(collection, HeapObjectType::String) else {
        return rt_slice(collection, start, end, step);
    };
    if step < 1 {
        // Zero / negative step keep `rt_slice`'s own nil / hard-error policy.
        return rt_slice(collection, start, end, step);
    }
    unsafe {
        let len = (*str_ptr).len as i64;
        let end = end.max(0).min(len);
        let start = start.max(0).min(end);
        if step != 1 || start >= end {
            return rt_string_new(std::ptr::null(), 0);
        }
        // Identity fast path, as in `rt_slice`.
        if start == 0 && end == len {
            return collection;
        }
        let data = str_ptr.add(1) as *const u8;
        // UTF-8 slice audit, stage 1 (COUNTING ONLY, default off).
        if crate::text_slice_audit::enabled() {
            let src = std::slice::from_raw_parts(data, len as usize);
            crate::text_slice_audit::note(
                crate::text_slice_audit::site::RT_SLICE_RUST,
                start,
                end,
                src,
                &src[start as usize..end as usize],
            );
        }
        rt_string_new(data.add(start as usize), (end - start) as u64)
    }
}

/// Todo 1125: `rt_slice_text_bytes` twin for the JIT release lane that NEVER
/// returns its string receiver (not even for a whole-string `substring(0)`),
/// so the caller can own and release the result. Non-string receivers and
/// `step < 1` keep `rt_slice_text_bytes`'s behavior.
#[no_mangle]
pub extern "C" fn rt_string_slice_fresh(collection: RuntimeValue, start: i64, end: i64, step: i64) -> RuntimeValue {
    let Some(str_ptr) = get_typed_ptr::<RuntimeString>(collection, HeapObjectType::String) else {
        return rt_slice_text_bytes(collection, start, end, step);
    };
    if step != 1 {
        return rt_slice_text_bytes(collection, start, end, step);
    }
    unsafe {
        let len = (*str_ptr).len as i64;
        let finish = end.max(0).min(len);
        let begin = start.max(0).min(finish);
        if begin >= finish {
            return rt_string_new(std::ptr::null(), 0);
        }
        let data = str_ptr.add(1) as *const u8;
        if crate::text_slice_audit::enabled() {
            let src = std::slice::from_raw_parts(data, len as usize);
            crate::text_slice_audit::note(
                crate::text_slice_audit::site::RT_SLICE_RUST,
                begin,
                finish,
                src,
                &src[begin as usize..finish as usize],
            );
        }
        rt_string_new(data.add(begin as usize), (finish - begin) as u64)
    }
}

// ============================================================================
// Array Higher-Order and Utility Functions
// ============================================================================

/// Reverse an array in place
///
/// # Examples
/// - [1, 2, 3] → [3, 2, 1]
#[no_mangle]
pub extern "C" fn rt_array_reverse(array: RuntimeValue) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        // A packed array's buffer holds `len` raw 1-byte / 8-byte elements;
        // `as_mut_slice()` over a `[u8]` swapped 8-byte slots far past the
        // buffer (heap corruption: the JIT crashed or printed foreign bytes).
        let len = (*arr).len as usize;
        if (*arr).is_byte_packed() {
            if len > 0 && !(*arr).data.is_null() {
                std::slice::from_raw_parts_mut((*arr).data as *mut u8, len).reverse();
            }
            return true;
        }
        if (*arr).is_u64_packed() {
            if len > 0 && !(*arr).data.is_null() {
                std::slice::from_raw_parts_mut((*arr).data as *mut u64, len).reverse();
            }
            return true;
        }
        let slice = (*arr).as_mut_slice();
        slice.reverse();
        true
    }
}

/// Create a new reversed copy of an array
///
/// # Examples
/// - reversed([1, 2, 3]) → [3, 2, 1]
#[no_mangle]
pub extern "C" fn rt_array_reversed(array: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        if (*arr).is_byte_packed() || (*arr).is_u64_packed() {
            // Keep the packed layout (as the C twin does): copy, then reverse.
            let result = rt_array_copy(array);
            if !result.is_nil() {
                rt_array_reverse(result);
            }
            return result;
        }
        let len = (*arr).len;
        let result = rt_array_new(len);
        if result.is_nil() {
            return result;
        }
        let src_slice = (*arr).as_slice();
        for i in (0..len as usize).rev() {
            rt_array_push(result, src_slice[i]);
        }
        result
    }
}

/// Sort an array in place (ascending order)
/// Works with integers and floats. Mixed types are sorted with ints first.
///
/// Byte-packed and u64-packed arrays store raw, untagged elements (see
/// `rt_array_get`/`rt_array_set` above), so they cannot go through the
/// tagged-`RuntimeValue` comparator path below — that would misinterpret the
/// raw bits as a boxed/tagged value, exactly the divergence the C runtime's
/// `rt_array_sort` avoids by branching on `RT_CORE_ARRAY_FLAG_BYTES` /
/// `RT_CORE_ARRAY_FLAG_U64_PACKED` before calling `qsort` with
/// `rt_sorted_byte_cmp`/`rt_sorted_u64_cmp`. These two branches are the
/// Rust-lane twin of that: same ascending order, built on the existing
/// per-element accessors so no new unsafe raw-buffer reinterpretation is
/// introduced.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_sort(array: RuntimeValue) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        let polled = crate::sandbox_exit::thread_armed();
        if (*arr).is_lazy_words() {
            // Packed `[i64]`: the raw words are signed, sort them as such.
            let len = (*arr).len as usize;
            if len > 1 && !(*arr).data.is_null() {
                let words = std::slice::from_raw_parts_mut((*arr).data as *mut i64, len);
                if polled {
                    sandbox_polled_sort(words, i64::cmp);
                } else {
                    words.sort_unstable();
                }
            }
            return true;
        }
        if (*arr).is_f64_packed() {
            if polled {
                // `total_cmp`, the order `primitive_sort::sort_f64` gives the
                // boxed mirrors below, with deadline polls.
                let len = (*arr).len as usize;
                let doubles = std::slice::from_raw_parts_mut((*arr).data as *mut f64, len);
                sandbox_polled_sort(doubles, f64::total_cmp);
                return true;
            }
            // Order boxed mirrors with the boxed array's own sorter, then store
            // the doubles back: the same order a boxed `[f64]` gets.
            let mut boxed: Vec<RuntimeValue> = (*arr).elements().collect();
            let providers = collection_providers();
            let report = primitive_sort::sort_runtime_values(&mut boxed, providers.simd_tier);
            if report.fallback.is_some() {
                (providers.array_sort)(&mut boxed);
            }
            for (i, value) in boxed.iter().enumerate() {
                *((*arr).data as *mut f64).add(i) = value.as_float();
            }
            return true;
        }
        if (*arr).is_byte_packed() {
            let len = (*arr).len as usize;
            let mut bytes: Vec<u8> = (0..len).map(|i| rt_array_get(array, i as i64).as_int() as u8).collect();
            if polled {
                sandbox_polled_sort(&mut bytes, rt_sorted_byte_cmp);
            } else {
                bytes.sort_by(rt_sorted_byte_cmp);
            }
            for (i, b) in bytes.into_iter().enumerate() {
                rt_array_set(array, i as i64, RuntimeValue::from_int(b as i64));
            }
            return true;
        }
        if (*arr).is_u64_packed() {
            let len = (*arr).len as usize;
            let words = std::slice::from_raw_parts_mut((*arr).data as *mut u64, len);
            if polled {
                sandbox_polled_sort(words, rt_sorted_u64_cmp);
            } else {
                words.sort_by(rt_sorted_u64_cmp);
            }
            return true;
        }
        let slice = (*arr).as_mut_slice();
        if polled {
            if sorted_value_order_is_total(slice) {
                sandbox_polled_sort(slice, rt_sorted_value_cmp);
            } else {
                let mut poller = crate::sandbox_exit::Poller::new();
                stable_merge_sort(slice, |a, b| {
                    poller.tick();
                    rt_sorted_value_cmp(a, b)
                });
            }
            return true;
        }
        let providers = collection_providers();
        let report = primitive_sort::sort_runtime_values(slice, providers.simd_tier);
        if report.fallback.is_some() {
            (providers.array_sort)(slice);
        }
        true
    }
}

/// Create a new sorted copy of an array (ascending order)
#[no_mangle]
pub extern "C" fn rt_array_sorted(array: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        if (*arr).is_byte_packed() || (*arr).is_u64_packed() {
            // Keep the packed layout: `as_slice()` read a `[u8]` as 8-byte
            // slots (past its buffer) and pushed them as tagged values.
            let result = rt_array_copy(array);
            if !result.is_nil() {
                rt_array_sort(result);
            }
            return result;
        }
        let len = (*arr).len;
        let result = rt_array_new(len);
        if result.is_nil() {
            return result;
        }
        // Copy elements
        let src_slice = (*arr).as_slice();
        for item in src_slice {
            rt_array_push(result, *item);
        }
        // Sort in place
        rt_array_sort(result);
        result
    }
}

/// Sort array in descending order
#[no_mangle]
pub extern "C" fn rt_array_sort_desc(array: RuntimeValue) -> bool {
    if !rt_array_sort(array) {
        return false;
    }
    rt_array_reverse(array)
}

/// Get the first element of an array
/// Returns NIL if array is empty
#[no_mangle]
pub extern "C" fn rt_array_first(array: RuntimeValue) -> RuntimeValue {
    rt_array_get(array, 0)
}

/// Create a half-open integer range [start, end) as an array of ints.
#[no_mangle]
pub extern "C" fn rt_range(start: i64, end: i64) -> RuntimeValue {
    if end <= start {
        return rt_array_new(0);
    }

    let len = (end - start) as u64;
    let result = rt_array_new(len);
    if result.is_nil() {
        return result;
    }

    for value in start..end {
        rt_array_push(result, RuntimeValue::from_int(value));
    }

    result
}

/// Create an inclusive integer range [start, end] as an array of ints.
#[no_mangle]
pub extern "C" fn rt_range_inclusive(start: i64, end: i64) -> RuntimeValue {
    if end < start {
        return rt_array_new(0);
    }

    let len = (end - start + 1) as u64;
    let result = rt_array_new(len);
    if result.is_nil() {
        return result;
    }

    for value in start..=end {
        rt_array_push(result, RuntimeValue::from_int(value));
    }

    result
}

/// Get the last element of an array
/// Returns NIL if array is empty
#[no_mangle]
pub extern "C" fn rt_array_last(array: RuntimeValue) -> RuntimeValue {
    rt_array_get(array, -1)
}

/// Return elements for which the closure predicate returns a truthy value.
#[no_mangle]
pub extern "C" fn rt_array_filter(array: RuntimeValue, closure: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    let result = rt_array_new(0);
    if result.is_nil() {
        return result;
    }

    let func_ptr = rt_closure_func_ptr(closure);
    if func_ptr.is_null() {
        return result;
    }

    let func: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue = unsafe { std::mem::transmute(func_ptr) };
    let facts = ClosureCallFacts::of(closure, 1);
    unsafe {
        for item in (*arr).elements() {
            // Todo 1124: an element of a packed `[f64]` is a fresh box.
            let fresh_item = (*arr).is_f64_packed();
            let verdict = func(closure, item);
            let keep = verdict.truthy();
            if facts.fresh_result() {
                rt_float_release_fresh(verdict);
            }
            if keep {
                rt_array_push(result, item);
            }
            if fresh_item && facts.consumes(0) && (!keep || is_packed_f64_array(result)) {
                rt_float_release_fresh(item);
            }
        }
    }
    result
}

/// Todo 1124: `array` is a packed `[f64]`: reading an element answers a
/// fresh box, and a float pushed into it is stored by value (the pushed box
/// is no longer referenced).
fn is_packed_f64_array(array: RuntimeValue) -> bool {
    get_typed_ptr_packed::<RuntimeArray>(array, HeapObjectType::Array).is_some_and(|a| unsafe { (*a).is_f64_packed() })
}

/// Return the first element for which the closure predicate is truthy.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_find(array: RuntimeValue, closure: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    let func_ptr = rt_closure_func_ptr(closure);
    if func_ptr.is_null() {
        return RuntimeValue::NIL;
    }

    let func: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue = unsafe { std::mem::transmute(func_ptr) };
    let facts = ClosureCallFacts::of(closure, 1);
    unsafe {
        for item in (*arr).elements() {
            // Todo 1124: an element of a packed `[f64]` is a fresh box.
            let fresh_item = (*arr).is_f64_packed();
            let verdict = func(closure, item);
            let hit = verdict.truthy();
            if facts.fresh_result() {
                rt_float_release_fresh(verdict);
            }
            if hit {
                return item;
            }
            if fresh_item && facts.consumes(0) {
                rt_float_release_fresh(item);
            }
        }
    }
    RuntimeValue::NIL
}

/// Receiver-polymorphic `find`, in the same shape as the in-tree `rt_at`,
/// `rt_index_of` and `rt_map` precedents — with ONE difference that is stated
/// here rather than hidden: the two receivers return DIFFERENT SHAPES in the
/// same machine word.
///
/// - ARRAY receiver AND a callable closure argument → `rt_array_find`, i.e. the
///   matching ELEMENT as a tagged `RuntimeValue`, or tagged NIL when no element
///   matches.
/// - EVERYTHING ELSE → `rt_string_find`, i.e. a RAW `i64` byte index, or -1.
///   Text behaviour is bit-for-bit what it was before this symbol existed.
///
/// The dual shape is not a new design choice, it is the PRE-EXISTING contract:
/// `hir/lower/expr/mod.rs` types `find` as `TypeId::I64` only inside its
/// `if is_string` arm, and the array arm gives `find` no type at all, so the
/// consumer's interpretation is already derived from the receiver's static
/// type. Returning one tagged shape for both would therefore have CHANGED text
/// `find`, which is exactly what this fix must not do.
///
/// Why the symbol is needed: `codegen/instr/calls.rs` and the type-blind table
/// in `codegen/llvm/functions.rs` each contained TWO `"find"` arms in one
/// `match` — `"find" | "find_str" => rt_string_find` and, further down,
/// `"find" => rt_array_find`. Rust `match` is first-match-wins, so the array
/// arm was UNREACHABLE; `instr/closures_structs.rs` and `llvm/emitter.rs`
/// mapped the bare name to `rt_string_find` with no array arm at all. Every
/// `arr.find(pred)` on a type-blind path therefore answered the `-1`
/// receiver-mismatch sentinel — including when the match sat at index 0 —
/// while the type-AWARE LLVM table answered with the element. Same source, two
/// answers per backend, no error, exit 0.
///
/// The array branch requires BOTH an array receiver and a callable closure, so
/// an array receiver with a non-closure argument keeps its exact previous
/// answer instead of silently acquiring a new one.
#[no_mangle]
pub extern "C" fn rt_find(receiver: RuntimeValue, arg: RuntimeValue) -> i64 {
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() && !rt_closure_func_ptr(arg).is_null() {
        return rt_array_find(receiver, arg).to_raw() as i64;
    }
    rt_string_find(receiver, arg)
}

/// Apply `closure` to every element and return a NEW array of the results.
///
/// Codegen contract: the LLVM backend maps `("Array"|"array", "map")` to this
/// symbol (`codegen/llvm/functions.rs`) and emits `receiver + args` verbatim, so
/// the call shape is exactly `rt_array_map(array, closure)`. Before this
/// existed, any `arr.map(f)` compiled under the LLVM backend failed at LINK time
/// with `undefined reference to 'rt_array_map'`.
///
/// Closure ABI matches `rt_array_filter` / `rt_array_find` / `rt_option_map`:
/// the lifted target takes the closure handle as its first argument so it can
/// reach its captures, then the element.
///
/// Iteration is by INDEX rather than over a borrowed slice: the closure is
/// arbitrary user code and may push to or clear the receiver, which would
/// invalidate a slice taken once up front. `rt_array_get` re-reads the header
/// each call and returns NIL past the end, so a shrinking receiver terminates
/// instead of reading freed memory.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_map(array: RuntimeValue, closure: RuntimeValue) -> RuntimeValue {
    let _ = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    let result = rt_array_new(0);
    if result.is_nil() {
        return result;
    }

    let func_ptr = rt_closure_func_ptr(closure);
    if func_ptr.is_null() {
        return result;
    }

    let func: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue = unsafe { std::mem::transmute(func_ptr) };
    let facts = ClosureCallFacts::of(closure, 1);
    let mut i: i64 = 0;
    while i < rt_array_len(array) {
        // Todo 1124: an element of a packed `[f64]` is a fresh box, and a
        // fresh result pushed into a packed result is stored by value.
        let fresh_item = facts.consumes(0) && is_packed_f64_array(array);
        let item = rt_array_get(array, i);
        let item_token = fresh_item.then(|| rt_float_unscoped_token(item));
        let mapped = func(closure, item);
        rt_array_push(result, mapped);
        if let Some(token) = item_token {
            rt_float_release_fresh(token);
        }
        if facts.fresh_result() && is_packed_f64_array(result) {
            rt_float_release_fresh(mapped);
        }
        i += 1;
    }
    result
}

/// Receiver-dispatching `map`, in the same shape as `rt_at` and `rt_index_of`.
///
/// The two type-BLIND dispatch tables — the Cranelift
/// `codegen/instr/closures_structs.rs` `"map"` arm and the LLVM
/// `codegen/llvm/emitter.rs` `runtime_method_name` table — mapped the method
/// name `map` straight to `rt_option_map` with no receiver test. A comment at
/// the Cranelift site claimed this "also works for arrays since rt_option_map
/// checks if the value is an enum with Some/None". It does not, and the claim
/// was wrong in a way that produced a silent wrong answer rather than an error:
///
///   * `rt_is_none(array)` is false — an array is not an Option enum — so the
///     early return does not fire;
///   * `rt_enum_payload(array)` takes the `get_typed_ptr::<RuntimeEnum>(_,
///     HeapObjectType::Enum)` path, which fails on an Array and returns NIL;
///   * the closure is then invoked EXACTLY ONCE, on that NIL, and the result is
///     wrapped in `Some`.
///
/// So `[1,2,3].map(f)` yielded `Some(f(nil))` — one call instead of three, on a
/// value that was never in the receiver, boxed in an Option that the source
/// never asked for. No error, no crash, exit 0.
///
/// The test is done here, at runtime, rather than at the two codegen sites
/// because those sites dispatch purely on the method name and have no reliable
/// static receiver type available (`try_compile_builtin_method_call` does not
/// even take one). The type-AWARE LLVM table in `codegen/llvm/functions.rs`
/// already routed `("Array", "map")` to `rt_array_map` and is left untouched.
///
/// Option behaviour is intentionally unchanged: a non-array receiver still goes
/// to `rt_option_map`, including its `Some` wrap and None/nil pass-through.
/// Result receivers preserve `Err` and wrap mapped payloads in `Ok`.
#[no_mangle]
pub extern "C" fn rt_map(receiver: RuntimeValue, closure: RuntimeValue) -> RuntimeValue {
    if get_typed_ptr_packed::<RuntimeArray>(receiver, HeapObjectType::Array).is_some() {
        return rt_array_map(receiver, closure);
    }
    rt_option_map(receiver, closure)
}

/// Apply `closure` to every element for its side effects and return the
/// RECEIVER, so `arr.each(f)` is chainable and never yields nil.
///
/// Codegen contract: the LLVM backend maps both `each` and `for_each` to this
/// symbol and emits `rt_array_each(array, closure)`. The call site is typed as
/// returning i64 unconditionally, which is why the receiver is returned rather
/// than a unit/nil value — a nil there would be indistinguishable from failure.
#[no_mangle]
pub extern "C" fn rt_array_each(array: RuntimeValue, closure: RuntimeValue) -> RuntimeValue {
    let _ = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    let func_ptr = rt_closure_func_ptr(closure);
    if func_ptr.is_null() {
        return array;
    }

    let func: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue = unsafe { std::mem::transmute(func_ptr) };
    let facts = ClosureCallFacts::of(closure, 1);
    let mut i: i64 = 0;
    while i < rt_array_len(array) {
        // Todo 1124: an element of a packed `[f64]` is a fresh box.
        let fresh_item = facts.consumes(0) && is_packed_f64_array(array);
        let item = rt_array_get(array, i);
        let answered = func(closure, item);
        if facts.fresh_result() {
            rt_float_release_fresh(answered);
        }
        if fresh_item {
            rt_float_release_fresh(item);
        }
        i += 1;
    }
    array
}

/// Left fold: seed the accumulator with `init` and combine each element with
/// `closure(acc, item)`.
///
/// Codegen contract: the LLVM backend maps both `reduce` and `fold` to this
/// symbol and emits `receiver + args` verbatim, so the call shape is
/// `rt_array_reduce(array, init, closure)` — matching the interpreter, where
/// `reduce`/`fold` take `(init, func)` in that order
/// (`interpreter_method/collections.rs`) and invoke the function as
/// `(acc, item)` (`interpreter_helpers/collections.rs`). Getting that order
/// wrong would be a silently wrong answer for any non-commutative combiner, so
/// it is pinned to the interpreter rather than guessed.
///
/// The lifted closure target therefore has THREE parameters: the closure handle
/// (for captures), the accumulator, and the element.
#[no_mangle]
pub extern "C" fn rt_array_reduce(array: RuntimeValue, init: RuntimeValue, closure: RuntimeValue) -> RuntimeValue {
    let _ = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, init);
    let func_ptr = rt_closure_func_ptr(closure);
    if func_ptr.is_null() {
        return init;
    }

    let func: extern "C" fn(RuntimeValue, RuntimeValue, RuntimeValue) -> RuntimeValue =
        unsafe { std::mem::transmute(func_ptr) };
    // Todo 1124: an element of a packed `[f64]` is a fresh box; an
    // accumulator the closure answered fresh is this loop's own (never
    // `init`, never the answer handed back) and dies when the next call
    // consumes it.
    let facts = ClosureCallFacts::of(closure, 2);
    let mut acc = init;
    let mut acc_owned = false;
    let mut i: i64 = 0;
    while i < rt_array_len(array) {
        let fresh_item = facts.consumes(1) && is_packed_f64_array(array);
        let item = rt_array_get(array, i);
        let item_token = fresh_item.then(|| rt_float_unscoped_token(item));
        let next = func(closure, acc, item);
        if acc_owned && facts.consumes(0) {
            rt_float_release_fresh(acc);
        }
        if let Some(token) = item_token {
            rt_float_release_fresh(token);
        }
        acc = next;
        acc_owned = facts.fresh_result();
        i += 1;
    }
    acc
}

/// Element equality for tagged `rt_array_index_of` / `contains`:
/// bridges `nil` <-> `Option::None` and bare `x` <-> `Option::Some(x)` (one
/// layer, including `RT_ENUM_FLAG_RAW_F64_PAYLOAD`) while keeping `rt_value_eq`
/// strict between unwrapped values (so `Int(1) != Float(1.0)` and
/// `Some(None) != None`).
fn array_index_elem_eq(a: RuntimeValue, b: RuntimeValue) -> bool {
    use super::objects::{
        rt_is_none, rt_option_float_tagged, rt_unwrap_or_self, RuntimeEnum, OPTION_ENUM_ID,
        RT_ENUM_FLAG_RAW_F64_PAYLOAD,
    };
    use super::sffi::rt_value_eq;

    let is_nil_like = |v: RuntimeValue| v.is_nil() || rt_is_none(v);
    if is_nil_like(a) || is_nil_like(b) {
        return is_nil_like(a) && is_nil_like(b);
    }
    let unwrap_one_some = |v: RuntimeValue| -> RuntimeValue {
        if let Some(p) = get_typed_ptr::<RuntimeEnum>(v, HeapObjectType::Enum) {
            if unsafe { (*p).enum_id } == OPTION_ENUM_ID {
                if (unsafe { (*p).header.reserved } & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 {
                    return rt_option_float_tagged(v);
                }
                return rt_unwrap_or_self(v);
            }
        }
        v
    };
    rt_value_eq(unwrap_one_some(a), unwrap_one_some(b)) != 0
}

/// Find the index of a value in an array
/// Returns -1 if not found
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_index_of(array: RuntimeValue, value: RuntimeValue) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, -1);
    unsafe {
        if let Some(doubles) = (*arr).packed_f64s() {
            let Some(want) = f64_store_value(value) else { return -1 };
            return doubles.iter().position(|&d| d == want).map_or(-1, |i| i as i64);
        }
        if let Some(words) = (*arr).packed_words() {
            let Some(want) = words.needle(value) else { return -1 };
            return words.position(want, false).map_or(-1, |i| i as i64);
        }
        let view = (*arr).tagged_view();
        let slice = &view[..];
        for (i, item) in slice.iter().enumerate() {
            if array_index_elem_eq(*item, value) {
                return i as i64;
            }
        }
        -1
    }
}

/// Receiver-polymorphic `index_of`: works on both arrays and text.
///
/// ROOT FIX (array_index_of_always_minus_one_2026-07-28): codegen mapped the
/// `index_of` method name unconditionally to `rt_string_find`, so
/// `[T].index_of(v)` called a *string* search on an array receiver.
/// `rt_string_find` bails with -1 when `rt_string_len` reports a non-string, so
/// EVERY array `index_of` returned -1 — including when the element was present
/// at index 0. `rt_array_index_of` already existed and was correct, but was
/// never wired into codegen. (The `"find" => rt_array_find` arm sitting below
/// `"index_of" | "find" | "find_str" => rt_string_find` in those same match
/// tables was likewise unreachable.)
///
/// Dispatch is by trial rather than a kind test because both callees are total
/// and return -1 on receiver-type mismatch: an array receiver makes
/// `rt_string_find` return -1, and a text receiver makes `rt_array_index_of`
/// return -1. Array is tried first so a text receiver never hits the array path.
#[no_mangle]
pub extern "C" fn rt_index_of(haystack: RuntimeValue, needle: RuntimeValue) -> i64 {
    let as_array = rt_array_index_of(haystack, needle);
    if as_array >= 0 {
        return as_array;
    }
    rt_string_find(haystack, needle)
}

/// Find the last index of a value in an array
/// Returns -1 if not found
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_last_index_of(array: RuntimeValue, value: RuntimeValue) -> i64 {
    use super::sffi::rt_value_eq;

    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, -1);
    unsafe {
        if let Some(doubles) = (*arr).packed_f64s() {
            let Some(want) = f64_store_value(value) else { return -1 };
            return doubles.iter().rposition(|&d| d == want).map_or(-1, |i| i as i64);
        }
        if let Some(words) = (*arr).packed_words() {
            let Some(want) = words.needle(value) else { return -1 };
            return words.position(want, true).map_or(-1, |i| i as i64);
        }
        let view = (*arr).tagged_view();
        let slice = &view[..];
        for (i, item) in slice.iter().enumerate().rev() {
            if rt_value_eq(*item, value) != 0 {
                return i as i64;
            }
        }
        -1
    }
}

/// Concatenate two arrays into a new array
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_concat(a: RuntimeValue, b: RuntimeValue) -> RuntimeValue {
    let arr_a = as_typed_ptr_packed!(a, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    let arr_b = as_typed_ptr_packed!(b, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);

    unsafe {
        let len_a = (*arr_a).len;
        let len_b = (*arr_b).len;

        // PACKED arrays store raw element words/bytes, not tagged RuntimeValues
        // (see rt_array_copy below). The generic loop read a byte-packed
        // `[u8]` as tagged words, so `head + tail` of a SPIR-V blob came back
        // as garbage under the JIT ([3 2 35 7 ...] -> [3 45 43 160 ...]) and
        // the Vulkan font pipeline rejected it as invalid SPIR-V. Same-layout
        // operands keep their layout; mixed layouts decode each element the
        // way rt_array_get does into a generic (tagged) result.
        let a_bytes = (*arr_a).is_byte_packed();
        let b_bytes = (*arr_b).is_byte_packed();
        let a_words = (*arr_a).is_u64_packed();
        let b_words = (*arr_b).is_u64_packed();
        if a_bytes && b_bytes {
            let total = len_a + len_b;
            let result = rt_byte_array_new(total.max(1));
            if result.is_nil() {
                return result;
            }
            let dst = as_typed_ptr_packed!(mut result, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
            if len_a > 0 {
                std::ptr::copy_nonoverlapping((*arr_a).data as *const u8, (*dst).data as *mut u8, len_a as usize);
            }
            if len_b > 0 {
                std::ptr::copy_nonoverlapping(
                    (*arr_b).data as *const u8,
                    ((*dst).data as *mut u8).add(len_a as usize),
                    len_b as usize,
                );
            }
            (*dst).len = total;
            return result;
        }
        // Two word arrays share a raw copy only when both hold integers of the
        // same signedness (`LAZY_WORDS` `[i64]` vs unsigned `[u64]`) or both
        // hold doubles; a mix is rebuilt element by element below.
        if a_words
            && b_words
            && (*arr_a).is_f64_packed() == (*arr_b).is_f64_packed()
            && (*arr_a).is_lazy_words() == (*arr_b).is_lazy_words()
        {
            let total = len_a + len_b;
            let result = array_new_uninit_u64_like(total.max(1), (*arr_a).header.gc_flags | (*arr_b).header.gc_flags);
            if result.is_nil() {
                return result;
            }
            let dst = as_typed_ptr_packed!(mut result, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
            if len_a > 0 {
                std::ptr::copy_nonoverlapping((*arr_a).data as *const u64, (*dst).data as *mut u64, len_a as usize);
            }
            if len_b > 0 {
                std::ptr::copy_nonoverlapping(
                    (*arr_b).data as *const u64,
                    ((*dst).data as *mut u64).add(len_a as usize),
                    len_b as usize,
                );
            }
            (*dst).len = total;
            return result;
        }

        let result = rt_array_new(len_a + len_b);
        if result.is_nil() {
            return result;
        }
        if a_bytes || b_bytes || a_words || b_words {
            for i in 0..len_a as i64 {
                rt_array_push(result, rt_array_get(a, i));
            }
            for i in 0..len_b as i64 {
                rt_array_push(result, rt_array_get(b, i));
            }
            return result;
        }

        // Copy from first array
        for item in (*arr_a).as_slice() {
            rt_array_push(result, *item);
        }
        // Copy from second array
        for item in (*arr_b).as_slice() {
            rt_array_push(result, *item);
        }
        result
    }
}

/// `left.concat(right)` where the compiler does not know that `right` is an
/// array, or knows that the result is a list of floats (`floats != 0`). Another
/// argument, or a non-float for a list of floats, is a runtime type error;
/// `rt_array_concat` answers nil for the one and a mixed list for the other.
#[no_mangle]
pub extern "C" fn rt_array_concat_checked(left: RuntimeValue, right: RuntimeValue, floats: i64) -> RuntimeValue {
    let (Some(a), Some(b)) = (
        get_typed_ptr_packed::<RuntimeArray>(left, HeapObjectType::Array),
        get_typed_ptr_packed::<RuntimeArray>(right, HeapObjectType::Array),
    ) else {
        eprintln!("Runtime error: array concat expects an array argument.");
        crate::sandbox_exit::before_fatal();
        std::process::exit(70);
    };
    unsafe {
        if (floats != 0 || (*a).is_f64_packed()) && !(*b).is_f64_packed() {
            for i in 0..(*b).len as usize {
                f64_store_bits((*b).element_at(i));
            }
        }
    }
    rt_array_concat(left, right)
}

/// Create a shallow copy of an array
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_copy(array: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        let len = (*arr).len;

        // PACKED arrays store RAW element words, not tagged RuntimeValues, so
        // the generic `as_slice()` + `rt_array_push` loop below is wrong for
        // them twice over: it reinterprets each raw word as a tagged value,
        // and it produces an UNPACKED result whose reader then untags what it
        // finds. The untag is a `>> 3`, so every element came back divided by
        // eight -- 5 copied as 0, and 1234567890123456789 as 154320986265432098.
        // A `[u64]` array reaching this path is not exotic: `val b = a` on any
        // array-typed binding lowers to rt_array_copy (see
        // compiler/src/mir/lower/lowering_stmt.rs), which is how a zeroed x_3
        // silently broke the X25519 ladder.
        //
        // Reproduce the source layout instead of flattening it. `data` slots
        // are 8 bytes wide for both the packed-u64 and the generic layout, and
        // one byte wide for the byte-packed layout.
        if (*arr).is_u64_packed() {
            let result = array_new_uninit_u64_like(len.max(1), (*arr).header.gc_flags);
            if result.is_nil() {
                return result;
            }
            let dst = as_typed_ptr_packed!(mut result, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
            if len > 0 && !(*arr).data.is_null() && !(*dst).data.is_null() {
                std::ptr::copy_nonoverlapping((*arr).data as *const u64, (*dst).data as *mut u64, len as usize);
            }
            (*dst).len = len;
            return result;
        }

        if (*arr).is_byte_packed() {
            let result = rt_byte_array_new(len.max(1));
            if result.is_nil() {
                return result;
            }
            let dst = as_typed_ptr_packed!(mut result, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
            if len > 0 && !(*arr).data.is_null() && !(*dst).data.is_null() {
                std::ptr::copy_nonoverlapping((*arr).data as *const u8, (*dst).data as *mut u8, len as usize);
            }
            (*dst).len = len;
            return result;
        }

        // GENERIC (tagged) layout. This is NOT a rare path: `[0u32; n]` lowers
        // to rt_array_repeat -> rt_array_new, which sets neither U64_PACKED nor
        // BYTE_PACKED, so every `[u32]`/`[i64]`/`[f64]`/class array binding
        // reaches here -- the two packed branches above are near-dead for
        // source-level `val b = a`.
        //
        // The old body pushed element-by-element through `rt_array_push`. That
        // is one non-inlined extern call, one heap-handle untag, one capacity
        // compare and one length store PER ELEMENT: measured 12.8 ms for a
        // 480,000-element `[u32]` versus 3.9 ms for a hand-written Simple
        // `while` loop, i.e. the runtime's own copy was 3.2x SLOWER than
        // interpreted/JIT-ed source (engine2d perf register defect #7, which is
        // why `backend_vulkan.spl:1504` still carries a hand loop).
        //
        // Bulk-copy the tagged words instead. This is semantics-preserving:
        // `rt_array_push`'s generic branch is exactly `*data.add(len) = value;
        // len += 1` after a capacity check (see rt_array_push_grow) -- no
        // retain, no write barrier, no GC bookkeeping -- and `rt_array_new(len)`
        // pre-allocates capacity `len`, so the growth branch could never fire
        // for this loop anyway. Heap-pointer elements stay shared, which is what
        // "shallow copy" already meant.
        let result = rt_array_new(len);
        if result.is_nil() {
            return result;
        }
        let dst = as_typed_ptr_packed!(mut result, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
        if len > 0 && !(*arr).data.is_null() && !(*dst).data.is_null() {
            debug_assert!((*dst).capacity >= len);
            std::ptr::copy_nonoverlapping((*arr).data, (*dst).data, len as usize);
            (*dst).len = len;
        }
        result
    }
}

/// Sum all numeric elements in an array
/// Returns 0 for empty arrays, NIL for non-numeric elements
#[no_mangle]
pub extern "C" fn rt_array_sum(array: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        if let Some(words) = (*arr).packed_words() {
            // Raw elements, summed with wrapping i64 arithmetic and without
            // boxing any of them. This is a fix, not a re-spelling: the
            // tagged view of a [u64] silently dropped words >= 2^60 (they
            // are heap-boxed, so `is_int()` is false) and used a
            // non-wrapping `+=`.
            return RuntimeValue::from_int(words.sum());
        }
        let view = (*arr).tagged_view();
        let slice = &view[..];
        if slice.is_empty() {
            return RuntimeValue::from_int(0);
        }

        let mut int_sum: i64 = 0;
        let mut float_sum: f64 = 0.0;
        let mut has_float = false;

        for item in slice {
            if item.is_int() {
                int_sum += item.as_int();
            } else if item.is_float() {
                has_float = true;
                float_sum += item.as_float();
            }
        }

        if has_float {
            RuntimeValue::from_float(int_sum as f64 + float_sum)
        } else {
            RuntimeValue::from_int(int_sum)
        }
    }
}

/// Integer value of a tagged immediate or a heap-boxed wide int.
fn array_int_value(v: RuntimeValue) -> Option<i64> {
    if v.is_int() {
        Some(v.as_int())
    } else {
        v.as_heap_i64()
    }
}

/// Find the minimum element in an array
/// Returns NIL for empty arrays
#[no_mangle]
pub extern "C" fn rt_array_min(array: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        if (*arr).is_lazy_words() {
            // Packed `[i64]`: raw SIGNED words, compared as such.
            let len = (*arr).len as usize;
            if len == 0 || (*arr).data.is_null() {
                return RuntimeValue::NIL;
            }
            let words = std::slice::from_raw_parts((*arr).data as *const i64, len);
            return RuntimeValue::from_int(*words.iter().min().unwrap_or(&0));
        }
        // Packed `[u8]` / `[u64]` hold raw unsigned elements: compare those
        // directly (`as_slice()` read a `[u8]` past its buffer, and a word of
        // 2^63 or more is negative once tagged).
        let len = (*arr).len as usize;
        if (*arr).is_byte_packed() || (*arr).is_int_word_packed() {
            if len == 0 || (*arr).data.is_null() {
                return RuntimeValue::NIL;
            }
            let best = if (*arr).is_byte_packed() {
                std::slice::from_raw_parts((*arr).data as *const u8, len).iter().copied().min().map(u64::from)
            } else {
                std::slice::from_raw_parts((*arr).data as *const u64, len).iter().copied().min()
            };
            return best.map_or(RuntimeValue::NIL, |w| (*arr).word_to_value(w));
        }
        let view = (*arr).tagged_view();
        let slice = &view[..];
        if slice.is_empty() {
            return RuntimeValue::NIL;
        }

        let mut min_val = slice[0];
        for item in &slice[1..] {
            // Wide integers (>= 2^60) are heap-boxed; they are still ints.
            let cmp = if let (Some(a), Some(b)) = (array_int_value(*item), array_int_value(min_val)) {
                a < b
            } else if min_val.is_float() && item.is_float() {
                item.as_float() < min_val.as_float()
            } else if min_val.is_int() && item.is_float() {
                item.as_float() < min_val.as_int() as f64
            } else if min_val.is_float() && item.is_int() {
                (item.as_int() as f64) < min_val.as_float()
            } else {
                false
            };
            if cmp {
                min_val = *item;
            }
        }
        min_val
    }
}

/// Find the maximum element in an array
/// Returns NIL for empty arrays
#[no_mangle]
pub extern "C" fn rt_array_max(array: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    unsafe {
        if (*arr).is_lazy_words() {
            // Packed `[i64]`: raw SIGNED words, compared as such.
            let len = (*arr).len as usize;
            if len == 0 || (*arr).data.is_null() {
                return RuntimeValue::NIL;
            }
            let words = std::slice::from_raw_parts((*arr).data as *const i64, len);
            return RuntimeValue::from_int(*words.iter().max().unwrap_or(&0));
        }
        // Packed `[u8]` / `[u64]` hold raw unsigned elements: compare those
        // directly (`as_slice()` read a `[u8]` past its buffer, and a word of
        // 2^63 or more is negative once tagged).
        let len = (*arr).len as usize;
        if (*arr).is_byte_packed() || (*arr).is_int_word_packed() {
            if len == 0 || (*arr).data.is_null() {
                return RuntimeValue::NIL;
            }
            let best = if (*arr).is_byte_packed() {
                std::slice::from_raw_parts((*arr).data as *const u8, len).iter().copied().max().map(u64::from)
            } else {
                std::slice::from_raw_parts((*arr).data as *const u64, len).iter().copied().max()
            };
            return best.map_or(RuntimeValue::NIL, |w| (*arr).word_to_value(w));
        }
        let view = (*arr).tagged_view();
        let slice = &view[..];
        if slice.is_empty() {
            return RuntimeValue::NIL;
        }

        let mut max_val = slice[0];
        for item in &slice[1..] {
            // Wide integers (>= 2^60) are heap-boxed; they are still ints.
            let cmp = if let (Some(a), Some(b)) = (array_int_value(*item), array_int_value(max_val)) {
                a > b
            } else if max_val.is_float() && item.is_float() {
                item.as_float() > max_val.as_float()
            } else if max_val.is_int() && item.is_float() {
                item.as_float() > max_val.as_int() as f64
            } else if max_val.is_float() && item.is_int() {
                (item.as_int() as f64) > max_val.as_float()
            } else {
                false
            };
            if cmp {
                max_val = *item;
            }
        }
        max_val
    }
}

/// Count occurrences of a value in an array
#[no_mangle]
pub extern "C" fn rt_array_count(array: RuntimeValue, value: RuntimeValue) -> i64 {
    use super::sffi::rt_value_eq;

    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, -1);
    unsafe {
        if let Some(doubles) = (*arr).packed_f64s() {
            let Some(want) = f64_store_value(value) else { return 0 };
            return doubles.iter().filter(|&&d| d == want).count() as i64;
        }
        if let Some(words) = (*arr).packed_words() {
            let Some(want) = words.needle(value) else { return 0 };
            return words.count(want) as i64;
        }
        let view = (*arr).tagged_view();
        let slice = &view[..];
        let mut count = 0i64;
        for item in slice {
            if rt_value_eq(*item, value) != 0 {
                count += 1;
            }
        }
        count
    }
}

/// Zip two arrays together into an array of tuples
/// The result length is the minimum of the two input lengths
#[no_mangle]
pub extern "C" fn rt_array_zip(a: RuntimeValue, b: RuntimeValue) -> RuntimeValue {
    let arr_a = as_typed_ptr!(a, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);
    let arr_b = as_typed_ptr!(b, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);

    unsafe {
        let len_a = (*arr_a).len;
        let len_b = (*arr_b).len;
        let result_len = len_a.min(len_b);

        let result = rt_array_new(result_len);
        if result.is_nil() {
            return result;
        }


        for i in 0..result_len as usize {
            // Create a tuple for each pair
            let tuple = rt_tuple_new(2);
            if tuple.is_nil() {
                return RuntimeValue::NIL;
            }
            rt_tuple_set(tuple, 0, (*arr_a).element_at(i));
            rt_tuple_set(tuple, 1, (*arr_b).element_at(i));
            rt_array_push(result, tuple);
        }
        result
    }
}

/// Enumerate an array, returning array of (index, value) tuples
#[no_mangle]
pub extern "C" fn rt_array_enumerate(array: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);

    unsafe {
        let len = (*arr).len;
        let result = rt_array_new(len);
        if result.is_nil() {
            return result;
        }

        for (i, item) in (*arr).elements().enumerate() {
            let tuple = rt_tuple_new(2);
            if tuple.is_nil() {
                return RuntimeValue::NIL;
            }
            rt_tuple_set(tuple, 0, RuntimeValue::from_int(i as i64));
            rt_tuple_set(tuple, 1, item);
            rt_array_push(result, tuple);
        }
        result
    }
}

/// Flatten a nested array one level deep
/// [[1, 2], [3, 4]] → [1, 2, 3, 4]
#[no_mangle]
pub extern "C" fn rt_array_flatten(array: RuntimeValue) -> RuntimeValue {
    let arr = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);

    unsafe {

        // First pass: count total elements
        let mut total_len = 0u64;
        for item in (*arr).elements() {
            if let Some(inner) = get_typed_ptr::<RuntimeArray>(item, HeapObjectType::Array) {
                total_len += (*inner).len;
                continue;
            }
            total_len += 1;
        }

        let result = rt_array_new(total_len);
        if result.is_nil() {
            return result;
        }

        // Second pass: copy elements
        for item in (*arr).elements() {
            if let Some(inner) = get_typed_ptr::<RuntimeArray>(item, HeapObjectType::Array) {
                for inner_item in (*inner).elements() {
                    rt_array_push(result, inner_item);
                }
                continue;
            }
            rt_array_push(result, item);
        }
        result
    }
}

/// Remove duplicate values from array (keeps first occurrence)
/// Returns a new array
#[no_mangle]
pub extern "C" fn rt_array_unique(array: RuntimeValue) -> RuntimeValue {
    use super::sffi::rt_value_eq;

    let arr = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);

    unsafe {
        let result = rt_array_new((*arr).len);
        if result.is_nil() {
            return result;
        }

        let result_arr = get_typed_ptr::<RuntimeArray>(result, HeapObjectType::Array).unwrap();

        // Quadratic: the sandbox deadline is read once per element.
        for item in (*arr).elements() {
            // Check if item already exists in result
            crate::sandbox_exit::poll();
            let mut found = false;
            for existing in (*result_arr).as_slice() {
                if rt_value_eq(*existing, item) != 0 {
                    found = true;
                    break;
                }
            }
            if !found {
                rt_array_push(result, item);
            }
        }
        result
    }
}

/// Take first n elements from array
#[no_mangle]
pub extern "C" fn rt_array_take(array: RuntimeValue, n: i64) -> RuntimeValue {
    let arr = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);

    unsafe {
        let len = (*arr).len as i64;
        let take_count = n.max(0).min(len) as u64;

        let result = rt_array_new(take_count);
        if result.is_nil() {
            return result;
        }

        for item in (*arr).elements().take(take_count as usize) {
            rt_array_push(result, item);
        }
        result
    }
}

/// Drop first n elements from array
#[no_mangle]
pub extern "C" fn rt_array_drop(array: RuntimeValue, n: i64) -> RuntimeValue {
    let arr = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);

    unsafe {
        let len = (*arr).len as i64;
        let skip_count = n.max(0).min(len) as usize;
        let result_len = (len - skip_count as i64) as u64;

        let result = rt_array_new(result_len);
        if result.is_nil() {
            return result;
        }

        for item in (*arr).elements().take(len as usize).skip(skip_count) {
            rt_array_push(result, item);
        }
        result
    }
}

/// Join array elements into a string with separator
#[no_mangle]
pub extern "C" fn rt_array_join(array: RuntimeValue, separator: RuntimeValue) -> RuntimeValue {
    use super::sffi::rt_value_to_string;

    let arr = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, RuntimeValue::NIL);

    unsafe {
        let mut items = (*arr).elements();
        let Some(first) = items.next() else {
            return rt_string_new(std::ptr::null(), 0);
        };

        // Get separator string
        let sep_len = rt_string_len(separator);
        let sep_data = if sep_len > 0 {
            rt_string_data(separator)
        } else {
            std::ptr::null()
        };

        // Build result by concatenating
        let mut result = rt_value_to_string(first);

        for item in items {
            if sep_len > 0 {
                result = rt_string_concat(result, separator);
            }
            let item_str = rt_value_to_string(item);
            result = rt_string_concat(result, item_str);
        }

        result
    }
}

/// Check if all elements satisfy a condition (all non-falsy)
/// Returns 1 if all elements are truthy, 0 otherwise
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_all_truthy(array: RuntimeValue) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);

    unsafe {
        if let Some(doubles) = (*arr).packed_f64s() {
            return doubles.iter().all(|&d| d != 0.0) as i64;
        }
        if let Some(words) = (*arr).packed_words() {
            return words.all_nonzero() as i64;
        }
        let view = (*arr).tagged_view();
        let slice = &view[..];
        for item in slice {
            // Check if falsy: nil, false, 0, 0.0
            if item.is_nil() {
                return 0;
            }
            if item.is_bool() && !item.as_bool() {
                return 0;
            }
            if item.is_int() && item.as_int() == 0 {
                return 0;
            }
            if item.as_heap_u64() == Some(0) {
                return 0;
            }
            if item.is_float() && item.as_float() == 0.0 {
                return 0;
            }
        }
        1
    }
}

/// `arr.all(pred)`: true when `pred` is truthy for EVERY element.
///
/// Codegen contract: all four backend dispatch sites — `codegen/llvm/
/// functions.rs` (both the type-blind fallback table and the
/// `("Array", "all")` table), `codegen/llvm/emitter.rs` and the Cranelift
/// `codegen/instr/{calls,closures_structs}.rs` — map `all` here and emit
/// `receiver + args` verbatim, i.e. `rt_array_all(array, closure)`. This
/// function previously took only `(array)` and forwarded to
/// `rt_array_all_truthy`, so the predicate operand was accepted by the ABI and
/// then DISCARDED: `[1,2,3].all(x => x > 10)` answered `true` (every element is
/// truthy) instead of `false`, and the predicate was never invoked even once.
///
/// Semantics are pinned to the interpreter (`interpreter_helpers/collections.rs`
/// `eval_array_all`), not guessed: the predicate is called with the element
/// alone, iteration SHORT-CIRCUITS on the first falsy result, and an empty
/// receiver is vacuously `true`.
///
/// The zero-predicate spelling is a SEPARATE symbol, not a defaulted argument:
/// `arr.all_truthy()` lowers to `rt_array_all_truthy(array)` via its own MIR arm
/// (`mir/lower/lowering_expr_method.rs`), so no caller reaches this function
/// with one operand. A non-closure `closure` (nil, or a value that is not a
/// registered closure) therefore still degrades to element truthiness rather
/// than calling through an unvalidated address — the same bail-out
/// `rt_array_filter`/`rt_array_find`/`rt_array_map` use.
#[no_mangle]
pub extern "C" fn rt_array_all(array: RuntimeValue, closure: RuntimeValue) -> i64 {
    let _ = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, 0);
    let func_ptr = rt_closure_func_ptr(closure);
    if func_ptr.is_null() {
        return rt_array_all_truthy(array);
    }

    let func: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue = unsafe { std::mem::transmute(func_ptr) };
    let mut i: i64 = 0;
    let facts = ClosureCallFacts::of(closure, 1);
    while i < rt_array_len(array) {
        if !call_predicate_releasing(func, closure, array, i, facts) {
            return 0;
        }
        i += 1;
    }
    1
}

/// Todo 1124: `func(closure, array[i]).truthy()`, freeing the element box
/// (fresh when `array` is a packed `[f64]`) and the verdict box when the
/// closure's facts say they die with the call.
fn call_predicate_releasing(
    func: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue,
    closure: RuntimeValue,
    array: RuntimeValue,
    i: i64,
    facts: ClosureCallFacts,
) -> bool {
    let fresh_item = facts.consumes(0) && is_packed_f64_array(array);
    let item = rt_array_get(array, i);
    let verdict = func(closure, item);
    let truthy = verdict.truthy();
    if facts.fresh_result() {
        rt_float_release_fresh(verdict);
    }
    if fresh_item {
        rt_float_release_fresh(item);
    }
    truthy
}

/// Check if any element is truthy
/// Returns 1 if any element is truthy, 0 otherwise
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_array_any_truthy(array: RuntimeValue) -> i64 {
    let arr = as_typed_ptr_packed!(array, HeapObjectType::Array, RuntimeArray, 0);

    unsafe {
        if let Some(doubles) = (*arr).packed_f64s() {
            return doubles.iter().any(|&d| d != 0.0) as i64;
        }
        if let Some(words) = (*arr).packed_words() {
            return words.any_nonzero() as i64;
        }
        let view = (*arr).tagged_view();
        let slice = &view[..];
        for item in slice {
            // Check if truthy: not (nil, false, 0, 0.0)
            if item.is_nil() {
                continue;
            }
            if item.is_bool() && !item.as_bool() {
                continue;
            }
            if item.is_int() && item.as_int() == 0 {
                continue;
            }
            if item.as_heap_u64() == Some(0) {
                continue;
            }
            if item.is_float() && item.as_float() == 0.0 {
                continue;
            }
            return 1;
        }
        0
    }
}

/// `arr.any(pred)`: true when `pred` is truthy for AT LEAST ONE element.
///
/// See `rt_array_all` for the full codegen contract and the arity divergence
/// this fixes; the two are the same defect. Semantics pinned to
/// `eval_array_any` (`interpreter_helpers/collections.rs`): the predicate takes
/// the element alone, iteration SHORT-CIRCUITS on the first truthy result, and
/// an empty receiver is `false`.
#[no_mangle]
pub extern "C" fn rt_array_any(array: RuntimeValue, closure: RuntimeValue) -> i64 {
    let _ = as_typed_ptr!(array, HeapObjectType::Array, RuntimeArray, 0);
    let func_ptr = rt_closure_func_ptr(closure);
    if func_ptr.is_null() {
        return rt_array_any_truthy(array);
    }

    let func: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue = unsafe { std::mem::transmute(func_ptr) };
    let mut i: i64 = 0;
    let facts = ClosureCallFacts::of(closure, 1);
    while i < rt_array_len(array) {
        if call_predicate_releasing(func, closure, array, i, facts) {
            return 1;
        }
        i += 1;
    }
    0
}

/// Fill array with a value (in place)
#[no_mangle]
pub extern "C" fn rt_array_fill(array: RuntimeValue, value: RuntimeValue) -> bool {
    let arr = as_typed_ptr_packed!(mut array, HeapObjectType::Array, RuntimeArray, false);
    unsafe {
        if (*arr).is_byte_packed() || (*arr).is_u64_packed() {
            // Raw-element layouts: store through the layout-aware setter.
            for i in 0..(*arr).len as i64 {
                rt_array_set(array, i, value);
            }
            return true;
        }
        let slice = (*arr).as_mut_slice();
        for item in slice {
            *item = value;
        }
        true
    }
}

/// Bulk in-place span copy: dst[dst_off..dst_off+count] = src[src_off..src_off+count].
///
/// JIT/native counterpart of the interpreter's `arr.write_span(src, dst_off,
/// src_off, count)` mutating method (compiler interpreter_method/collections.rs
/// `array_write_span`), added for
/// doc/08_tracking/bug/engine2d_interpreter_span_kernel_marshalling_perf_gap_2026-08-14.md.
/// Semantics mirror the interpreter kernel: count <= 0 is a no-op returning 0;
/// out-of-range NEVER writes and never grows the destination; overlap is
/// memmove-style (`copy_within` when dst and src are the same heap object).
/// Returns the count written.
///
/// An out-of-range span, or a non-array source, is a program error that the
/// interpreter raises (`write_span out of range: ...`, exit 1). This lane used
/// to return a tagged -1 that no call site checks, so the same program ran
/// SILENTLY to completion under the JIT. It now fails with the interpreter's
/// exact diagnostic and exit status. An invalid DESTINATION handle (not an
/// array) keeps the -1 answer: the compiler only emits this call for an array
/// receiver, so that case is an ABI misuse rather than a program error.
///
/// The count is a RAW `i64`, the contract the C twin (`runtime_native.c`), the
/// pure-Simple MIR lowering (`lower_unresolved_array_write_span`, `-> i64`) and
/// `RuntimeFuncSpec` all declare. This twin used to return a TAGGED count, so a
/// seed-compiled native binary linked against the C twin read `count / 8`
/// (doc/08_tracking/bug/native_write_span_return_count_decoded_as_tagged_2026-10-05.md);
/// the seed HIR now types `write_span` as `i64` so the raw count is boxed like
/// every other raw-`i64` builtin (`len`, `index_of`).
#[no_mangle]
pub extern "C" fn rt_array_write_span(
    dst: RuntimeValue,
    src: RuntimeValue,
    dst_off: i64,
    src_off: i64,
    count: i64,
) -> i64 {
    if count <= 0 {
        return 0;
    }
    let err = -1;
    let dst_arr = as_typed_ptr_packed!(mut dst, HeapObjectType::Array, RuntimeArray, err);
    let Some(src_arr) = crate::value::heap::get_typed_ptr_packed::<RuntimeArray>(src, HeapObjectType::Array) else {
        write_span_fail("write_span expects array source argument");
    };
    unsafe {
        let dst_len = (*dst_arr).len as i64;
        let src_len = (*src_arr).len as i64;
        if let Err(message) = write_span_range_check(dst_off, src_off, count, dst_len, src_len) {
            write_span_fail(&message);
        }
        let dst_f64 = (*dst_arr).is_f64_packed();
        if dst_f64 != (*src_arr).is_f64_packed() {
            // Exactly one side holds raw doubles: this word kernel cannot copy
            // between the layouts (two packed `[f64]` arrays take the raw word
            // copy below). Same rule as the C lane.
            typed_f64_store_type_trap();
        }
        let dst_bytes = (*dst_arr).is_byte_packed();
        let src_bytes = (*src_arr).is_byte_packed();
        let dst_words = (*dst_arr).is_u64_packed();
        let src_words = (*src_arr).is_u64_packed();
        if dst_bytes == src_bytes && dst_words == src_words {
            // ptr::copy is memmove: preserve overlap and the actual element width.
            if dst_bytes {
                std::ptr::copy(
                    (*src_arr).data.cast::<u8>().add(src_off as usize),
                    (*dst_arr).data.cast::<u8>().add(dst_off as usize),
                    count as usize,
                );
            } else {
                std::ptr::copy(
                    (*src_arr).data.add(src_off as usize),
                    (*dst_arr).data.add(dst_off as usize),
                    count as usize,
                );
            }
        } else {
            // Different layouts imply different arrays. Match the C twin's
            // raw-u64 conversion, retaining high bits through the boxed owner.
            for i in 0..count as usize {
                let source = src_off as usize + i;
                let target = dst_off as usize + i;
                let raw = if src_bytes {
                    *(*src_arr).data.cast::<u8>().add(source) as u64
                } else if src_words {
                    *(*src_arr).data.cast::<u64>().add(source)
                } else {
                    let value = *(*src_arr).data.add(source);
                    value.as_heap_u64().unwrap_or_else(|| value.as_int() as u64)
                };
                if dst_bytes {
                    *(*dst_arr).data.cast::<u8>().add(target) = raw as u8;
                } else if dst_words {
                    *(*dst_arr).data.cast::<u64>().add(target) = raw;
                } else {
                    *(*dst_arr).data.add(target) = if (*src_arr).is_lazy_words() {
                        // signed words packed from an `[i64]`: a negative word is
                        // not a huge u64
                        RuntimeValue::from_int_unscoped(raw as i64)
                    } else if raw <= (i64::MAX as u64 >> 3) {
                        RuntimeValue::from_int(raw as i64)
                    } else {
                        RuntimeValue::from_u64(raw)
                    };
                }
            }
        }
    }
    count
}

/// Bounds rule shared with the interpreter kernel
/// (`interpreter_method/collections.rs::array_write_span`), with its exact
/// message text. `count > 0` is the caller's precondition.
fn write_span_range_check(dst_off: i64, src_off: i64, count: i64, dst_len: i64, src_len: i64) -> Result<(), String> {
    // `checked_add`: a pathological offset must be reported, never wrap into range.
    let dst_end = dst_off.checked_add(count);
    let src_end = src_off.checked_add(count);
    let in_range = dst_off >= 0
        && src_off >= 0
        && dst_end.is_some_and(|end| end <= dst_len)
        && src_end.is_some_and(|end| end <= src_len);
    if in_range {
        Ok(())
    } else {
        Err(format!(
            "write_span out of range: dst_off={dst_off} src_off={src_off} count={count} dst_len={dst_len} src_len={src_len}"
        ))
    }
}

/// Fail a `write_span` call the way the interpreter does for the same program:
/// `error: semantic: <message>` on stderr, exit status 1.
fn write_span_fail(message: &str) -> ! {
    eprintln!("error: semantic: {message}");
    crate::sandbox_exit::before_fatal();
    std::process::exit(1);
}

/// Bulk in-place VOLATILE fill: dst[dst_off..dst_off+count] = value.
///
/// JIT/native counterpart of the interpreter's `arr.fill_span(dst_off, count,
/// value)` mutating method (interpreter_method/collections.rs
/// `byte_array_fill_span` / `array_fill_span`), the compiler-owned byte
/// write the secure-memory owner uses instead of handing raw data pointers
/// to Simple code (doc/08_tracking/bug/secure_memory_interpreter_raw_pointer_aliasing_2026-08-24.md).
/// Every store is `write_volatile` and the fill ends with a SeqCst fence, so a
/// secret wipe through it is never elided or reordered past the call.
///
/// Contract shape is `rt_array_write_span`'s: count <= 0 is a no-op returning
/// 0; an out-of-range span NEVER writes and fails with the interpreter's exact
/// diagnostic (`fill_span out of range: ...`, exit 1); an invalid destination
/// handle answers -1 (ABI misuse, the compiler only emits this for an array
/// receiver). Returns the RAW `i64` count written. A packed `[u8]` receives the
/// low byte; a boxed slot array receives `value` as an ordinary int word.
#[no_mangle]
pub extern "C" fn rt_array_fill_span(dst: RuntimeValue, dst_off: i64, count: i64, value: i64) -> i64 {
    if count <= 0 {
        return 0;
    }
    let err = -1;
    let dst_arr = as_typed_ptr_packed!(mut dst, HeapObjectType::Array, RuntimeArray, err);
    unsafe {
        let dst_len = (*dst_arr).len as i64;
        let dst_end = dst_off.checked_add(count);
        if dst_off < 0 || !dst_end.is_some_and(|end| end <= dst_len) {
            write_span_fail(&format!(
                "fill_span out of range: dst_off={dst_off} count={count} dst_len={dst_len}"
            ));
        }
        if (*dst_arr).is_f64_packed() {
            // `value` is an integer word: a non-float store.
            typed_f64_store_type_trap();
        }
        let (off, n) = (dst_off as usize, count as usize);
        if (*dst_arr).is_byte_packed() {
            let base = (*dst_arr).data.cast::<u8>().add(off);
            for i in 0..n {
                base.add(i).write_volatile(value as u8);
            }
        } else if (*dst_arr).is_u64_packed() {
            let base = (*dst_arr).data.cast::<u64>().add(off);
            for i in 0..n {
                base.add(i).write_volatile(value as u64);
            }
        } else {
            let word = RuntimeValue::from_int(value);
            let base = (*dst_arr).data.add(off);
            for i in 0..n {
                base.add(i).write_volatile(word);
            }
        }
    }
    std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
    count
}

#[cfg(test)]
mod write_span_range_tests {
    use super::write_span_range_check;

    // Oversized real allocations make the old eight-byte copy observable
    // through sentinels without allowing an out-of-allocation write.
    #[test]
    fn packed_write_span_byte_sentinels_and_overlap() {
        use super::*;
        unsafe {
            let source = rt_byte_array_new(64);
            let target = rt_byte_array_new(64);
            let s = crate::value::heap::get_typed_ptr_mut::<RuntimeArray>(source, HeapObjectType::Array).unwrap();
            let d = crate::value::heap::get_typed_ptr_mut::<RuntimeArray>(target, HeapObjectType::Array).unwrap();
            std::ptr::write_bytes((*s).data.cast::<u8>(), 0x5a, 64);
            std::ptr::write_bytes((*d).data.cast::<u8>(), 0xa5, 64);
            (*s).len = 4;
            (*d).len = 4;
            assert_eq!(rt_array_write_span(target, source, 0, 0, 4), 4);
            assert_eq!(std::slice::from_raw_parts((*d).data.cast::<u8>(), 4), &[0x5a; 4]);
            assert_eq!(std::slice::from_raw_parts((*d).data.cast::<u8>().add(4), 60), &[0xa5; 60]);
            (*d).len = 8;
            for i in 0..8 { *(*d).data.cast::<u8>().add(i) = i as u8; }
            assert_eq!(rt_array_write_span(target, target, 2, 0, 6), 6);
            assert_eq!(std::slice::from_raw_parts((*d).data.cast::<u8>(), 8), &[0, 1, 0, 1, 2, 3, 4, 5]);
            assert_eq!(rt_array_write_span(target, target, 0, 2, 6), 6);
            assert_eq!(std::slice::from_raw_parts((*d).data.cast::<u8>(), 8), &[0, 1, 2, 3, 4, 5, 4, 5]);
            rt_array_free(source);
            rt_array_free(target);
        }
    }

    #[test]
    fn packed_write_span_layout_matrix_preserves_words() {
        use super::*;
        unsafe {
            for src_layout in 0..3 {
                for dst_layout in 0..3 {
                    let make = |layout| match layout {
                        0 => rt_byte_array_new(64),
                        1 => rt_array_new_uninit_u64(8),
                        _ => rt_array_new(8),
                    };
                    let source = make(src_layout);
                    let target = make(dst_layout);
                    let s = crate::value::heap::get_typed_ptr_mut::<RuntimeArray>(source, HeapObjectType::Array).unwrap();
                    let d = crate::value::heap::get_typed_ptr_mut::<RuntimeArray>(target, HeapObjectType::Array).unwrap();
                    (*s).len = 4;
                    (*d).len = 4;
                    let words = if src_layout == 0 { [0, 255, 128, 7] } else { [0, u64::MAX, 1 << 63, 7] };
                    for i in 0..4 {
                        match src_layout {
                            0 => *(*s).data.cast::<u8>().add(i) = words[i] as u8,
                            1 => *(*s).data.cast::<u64>().add(i) = words[i],
                            _ => *(*s).data.add(i) = RuntimeValue::from_u64(words[i]),
                        }
                        match dst_layout {
                            0 => *(*d).data.cast::<u8>().add(i) = 42,
                            1 => *(*d).data.cast::<u64>().add(i) = 42,
                            _ => *(*d).data.add(i) = RuntimeValue::from_int(42),
                        }
                    }
                    assert_eq!(rt_array_write_span(target, source, 1, 1, 2), 2);
                    for i in 0..4 {
                        let actual = match dst_layout {
                            0 => *(*d).data.cast::<u8>().add(i) as u64,
                            1 => *(*d).data.cast::<u64>().add(i),
                            _ => { let v = *(*d).data.add(i); v.as_heap_u64().unwrap_or_else(|| v.as_int() as u64) },
                        };
                        let expected = if i == 1 || i == 2 { words[i] } else { 42 };
                        assert_eq!(actual, if dst_layout == 0 { expected & 255 } else { expected });
                    }
                    assert_eq!(rt_array_write_span(target, source, i64::MAX, i64::MAX, 0), 0);
                    assert_eq!(rt_array_write_span(target, source, -1, -1, -3), 0);
                    rt_array_free(source);
                    rt_array_free(target);
                }
            }
        }
    }

    #[test]
    fn packed_write_span_tagged_objects_and_signed_words() {
        use super::*;
        let text = unsafe { rt_string_new(b"preserved".as_ptr(), 9) };
        let source = rt_array_new(3);
        let target = rt_array_new(3);
        let values = [text, RuntimeValue::from_float(1.5), RuntimeValue::from_int(i64::MIN)];
        for value in values { assert!(rt_array_push(source, value)); assert!(rt_array_push(target, RuntimeValue::NIL)); }
        assert_eq!(rt_array_write_span(target, source, 0, 0, 3), 3);
        for (i, value) in values.into_iter().enumerate() { assert_eq!(rt_array_get(target, i as i64).to_raw(), value.to_raw()); }
        let words = rt_array_new_uninit_u64(3);
        unsafe {
            let w = crate::value::heap::get_typed_ptr_mut::<RuntimeArray>(words, HeapObjectType::Array).unwrap();
            (*w).len = 3;
            assert_eq!(rt_array_write_span(words, source, 0, 2, 1), 1);
            assert_eq!(*(*w).data.cast::<u64>(), i64::MIN as u64);
            *(*w).data.cast::<u64>().add(1) = u64::MAX;
            *(*w).data.cast::<u64>().add(2) = 7;
            assert_eq!(rt_array_write_span(words, words, 1, 0, 2), 2);
            assert_eq!(std::slice::from_raw_parts((*w).data.cast::<u64>(), 3), &[1 << 63, 1 << 63, u64::MAX]);
        }
        rt_array_free(source);
        rt_array_free(target);
        rt_array_free(words);
    }

    #[test]
    fn in_range_spans_pass() {
        assert!(write_span_range_check(0, 0, 3, 3, 3).is_ok());
        assert!(write_span_range_check(2, 1, 1, 3, 2).is_ok());
    }

    #[test]
    fn out_of_range_matches_the_interpreter_message() {
        assert_eq!(
            write_span_range_check(2, 0, 5, 3, 5).unwrap_err(),
            "write_span out of range: dst_off=2 src_off=0 count=5 dst_len=3 src_len=5"
        );
        assert!(write_span_range_check(-1, 0, 1, 3, 3).is_err());
        assert!(write_span_range_check(0, -1, 1, 3, 3).is_err());
        assert!(write_span_range_check(0, 3, 1, 3, 3).is_err());
    }

    #[test]
    fn overflowing_offsets_are_reported_not_wrapped() {
        assert!(write_span_range_check(i64::MAX, 0, 2, 3, 3).is_err());
        assert!(write_span_range_check(0, i64::MAX, 2, 3, 3).is_err());
    }
}

/// Create a new array filled with a value
#[no_mangle]
pub extern "C" fn rt_array_repeat(value: RuntimeValue, count: i64) -> RuntimeValue {
    if count <= 0 {
        return rt_array_new(0);
    }

    // Uninitialized, NOT alloc_zeroed: every slot is overwritten by the fill
    // below, so zeroing first is a second full pass over the buffer. That is
    // free for small arrays and very much not for large ones — a
    // `[0u32; 7680*4320]` framebuffer is 265 MB of RuntimeValue slots
    // (537 MB at 8192x8192), and the redundant pass was measured at ~150 ms
    // and ~282 ms respectively.
    let result = rt_array_new_uninit(count as u64);
    if result.is_nil() {
        return result;
    }

    let arr = as_typed_ptr!(mut result, HeapObjectType::Array, RuntimeArray, result);
    unsafe {
        // Fill BEFORE publishing `len`. With an uninitialized buffer a GC scan
        // that observed len = count would walk arbitrary words as tagged
        // values; with the old alloc_zeroed they were harmlessly nil. Ordering
        // is what keeps this safe, so do not hoist the length store.
        let data = (*arr).data;
        std::slice::from_raw_parts_mut(data, count as usize).fill(value);
        (*arr).len = count as u64;
    }
    result
}

/// Create an array with a range of integers [start, end)
#[no_mangle]
pub extern "C" fn rt_array_range(start: i64, end: i64, step: i64) -> RuntimeValue {
    if step == 0 {
        return RuntimeValue::NIL;
    }

    let count = if step > 0 {
        if end <= start {
            0
        } else {
            ((end - start + step - 1) / step) as u64
        }
    } else if start <= end {
        0
    } else {
        ((start - end - step - 1) / (-step)) as u64
    };

    let result = rt_array_new(count);
    if result.is_nil() {
        return result;
    }

    let mut i = start;
    while (step > 0 && i < end) || (step < 0 && i > end) {
        rt_array_push(result, RuntimeValue::from_int(i));
        i += step;
    }
    result
}

// ============================================================================
// Membership Testing
// ============================================================================

/// Check if a value is contained in a collection (array, dict, string)
/// Returns true (1) if found, false (0) if not
#[no_mangle]
pub extern "C" fn rt_contains(collection: RuntimeValue, value: RuntimeValue) -> u8 {
    use super::sffi::rt_value_eq;

    match collection.heap_type() {
        Some(HeapObjectType::Array) => {
            let Some(arr) = get_typed_ptr_packed::<RuntimeArray>(collection, HeapObjectType::Array) else {
                return 0;
            };
            unsafe {
                if let Some(doubles) = (*arr).packed_f64s() {
                    let Some(want) = f64_store_value(value) else { return 0 };
                    return doubles.iter().any(|&d| d == want) as u8;
                }
                if let Some(words) = (*arr).packed_words() {
                    let Some(want) = words.needle(value) else { return 0 };
                    return words.position(want, false).is_some() as u8;
                }
                let view = (*arr).tagged_view();
                let slice = &view[..];
                for item in slice {
                    if rt_value_eq(*item, value) != 0 {
                        return 1;
                    }
                }
            }
            0
        }
        Some(HeapObjectType::Dict) => {
            // For dicts, 'in' checks if the key exists using hash lookup
            let result = super::dict::rt_dict_get(collection, value);
            if result.is_nil() {
                0
            } else {
                1
            }
        }
        Some(HeapObjectType::String) => {
            let Some(str_ptr) = get_typed_ptr::<RuntimeString>(collection, HeapObjectType::String) else {
                return 0;
            };
            unsafe {
                let haystack = (*str_ptr).as_bytes();

                if let Some(needle_ptr) = get_typed_ptr::<RuntimeString>(value, HeapObjectType::String) {
                    let needle = (*needle_ptr).as_bytes();
                    if needle.is_empty() {
                        return 1;
                    }
                    if needle.len() > haystack.len() {
                        return 0;
                    }
                    // Same answer as a `windows(..).any(==)` scan, through the
                    // SIMD byte finder `rt_string_find` uses: the window scan
                    // paid a memcmp call per haystack byte, which made every
                    // `text.contains(text)` in the cold SCV inventory a
                    // dominant cost (2026-10-04).
                    return (collection_providers().byte_find)(haystack, needle, 0).is_some() as u8;
                }

                if value.is_int() {
                    let char_code = value.as_int();
                    for &byte in haystack {
                        if byte as i64 == char_code {
                            return 1;
                        }
                    }
                }
                0
            }
        }
        _ => 0,
    }
}

#[no_mangle]
pub extern "C" fn __simple_intrinsic_bounds_check(index: i64, len: i64) -> i64 {
    if index < 0 || index >= len {
        eprintln!("error: semantic: array index out of bounds: index is {index} but length is {len}");
        crate::sandbox_exit::before_fatal();
        std::process::exit(1);
    }
    0
}

// Optional-wide requests use the embedded provider and preserve scalar results.
#[cfg(test)]
mod avx512_provider_dispatch_tests {
    use super::{
        avx512_byte_split_ranges, byte_split_ranges_for_tier, providers_for_tier, scalar_byte_find, scalar_byte_rfind,
        scalar_byte_split_ranges,
    };
    use simple_simd::SimdTier;

    #[test]
    fn avx512_request_reports_embedded_execution_tier() {
        let providers = providers_for_tier(SimdTier::X86_64Avx512);
        assert_eq!(
            providers.simd_tier,
            crate::value::byte_kernels::default_runtime_simd_tier(SimdTier::X86_64Avx512)
        );
    }

    #[test]
    fn avx512_provider_find_and_rfind_match_scalar_across_lane_boundaries() {
        let providers = providers_for_tier(SimdTier::X86_64Avx512);

        for filler in [0usize, 1, 63, 64, 65, 127, 128, 200] {
            let mut haystack = vec![b'a'; filler];
            haystack.extend_from_slice(b"needle");
            haystack.extend_from_slice(&vec![b'b'; 17]);
            haystack.extend_from_slice(b"needle");
            haystack.extend_from_slice(&vec![b'c'; 5]);
            let needle = b"needle";

            for start in [0usize, 1, filler] {
                assert_eq!(
                    (providers.byte_find)(&haystack, needle, start),
                    scalar_byte_find(&haystack, needle, start),
                    "find mismatch: filler={filler} start={start}"
                );
            }
            assert_eq!(
                (providers.byte_rfind)(&haystack, needle),
                scalar_byte_rfind(&haystack, needle),
                "rfind mismatch: filler={filler}"
            );
        }

        // Degenerate inputs: empty haystack, needle absent, needle longer
        // than haystack, empty needle.
        let empty: Vec<u8> = Vec::new();
        assert_eq!(
            (providers.byte_find)(&empty, b"x", 0),
            scalar_byte_find(&empty, b"x", 0)
        );
        let haystack = vec![b'z'; 300];
        assert_eq!(
            (providers.byte_find)(&haystack, b"absent", 0),
            scalar_byte_find(&haystack, b"absent", 0)
        );
        assert_eq!(
            (providers.byte_find)(b"ab", b"abcdef", 0),
            scalar_byte_find(b"ab", b"abcdef", 0)
        );
        assert_eq!(
            (providers.byte_find)(&haystack, b"", 5),
            scalar_byte_find(&haystack, b"", 5)
        );
    }

    #[test]
    fn avx512_provider_split_matches_scalar_across_lane_boundaries() {
        let providers = providers_for_tier(SimdTier::X86_64Avx512);

        for filler in [0usize, 1, 63, 64, 65, 127, 128, 200] {
            let mut haystack = "a".repeat(filler);
            haystack.push_str("--seg--");
            haystack.push_str(&"b".repeat(23));
            haystack.push_str("--");

            let expected = scalar_byte_split_ranges(&haystack, "--");
            assert_eq!((providers.byte_split)(&haystack, "--"), expected, "filler={filler}");
            assert_eq!(
                avx512_byte_split_ranges(&haystack, "--"),
                expected,
                "helper mismatch filler={filler}"
            );
            assert_eq!(
                byte_split_ranges_for_tier(SimdTier::X86_64Avx512, &haystack, "--"),
                expected,
                "tier-fn mismatch filler={filler}"
            );
        }

        // Degenerate: no delimiter present, and an empty haystack.
        let expected = scalar_byte_split_ranges("no-delimiter-here", "::");
        assert_eq!((providers.byte_split)("no-delimiter-here", "::"), expected);
        let expected = scalar_byte_split_ranges("", "--");
        assert_eq!((providers.byte_split)("", "--"), expected);
    }
}

#[cfg(test)]
#[path = "collection_tests.rs"]
mod tests;

/// Rust-side twin of `src/runtime/test/rt_string_free_selfcheck.c`.
///
/// The C runtime and this one must agree bit for bit on rt_string_free's
/// contract, or the same .spl leaks on one backend and frees on the other.
/// The C side had 16 assertions and this side had none, so a divergence here
/// would have been invisible. These mirror the C cases.
///
/// The heap registry is process-global and `cargo test` runs tests in parallel,
/// so every case here serializes on GUARD and asserts on RETURN VALUES and
/// readability rather than absolute registry counts. Count deltas are taken
/// under the lock; an unlocked absolute count would flake against other tests.
#[cfg(test)]
mod string_free_contract_tests {
    use super::{
        byte_array_write, get_typed_ptr_mut, rt_array_bytes_copy_checked, rt_array_bytes_validate,
        rt_array_free, rt_array_len, rt_array_new, rt_array_push, rt_byte_array_new_len, rt_string_concat,
        rt_string_data, rt_string_free, rt_string_len, rt_string_new, rt_string_new_literal,
        rt_transient_array_scope_begin, rt_transient_array_scope_end, rt_transient_array_scope_pause,
        rt_transient_heap_promote, rt_tuple_new, rt_tuple_set, HeapObjectType, RuntimeArray,
    };
    use crate::value::dict::{rt_dict_get, rt_dict_len, rt_dict_new, rt_dict_set};
    use crate::value::objects::{
        rt_closure_get_capture, rt_closure_new, rt_closure_set_capture, rt_enum_new, rt_enum_payload,
    };
    use crate::value::heap::rt_heap_registry_count;
    use std::sync::Mutex;

    static GUARD: Mutex<()> = Mutex::new(());

    fn mkstr(s: &str) -> crate::value::RuntimeValue {
        rt_string_new(s.as_ptr(), s.len() as u64)
    }

    #[test]
    fn ordinary_string_is_reclaimed_and_registry_shrinks() {
        let _g = GUARD.lock().unwrap();
        let before = rt_heap_registry_count();
        let s = mkstr("a reasonably long unique string for the rust twin");
        assert_eq!(rt_heap_registry_count(), before + 1, "new string registers");
        assert_eq!(rt_string_free(s), 1, "ordinary string is freed");
        assert_eq!(rt_heap_registry_count(), before, "registry returns to baseline");
    }

    #[test]
    fn owned_process_byte_array_provider_validates_both_representations() {
        let _g = GUARD.lock().unwrap();
        let boxed = rt_array_new(3);
        assert!(rt_array_push(boxed, crate::value::RuntimeValue::from_int(0)));
        assert!(rt_array_push(boxed, crate::value::RuntimeValue::from_int(127)));
        assert!(rt_array_push(boxed, crate::value::RuntimeValue::from_int(255)));
        let mut boxed_out = [0u8; 3];
        assert_eq!(rt_array_bytes_validate(boxed.0 as i64), 3);
        assert_eq!(
            unsafe { rt_array_bytes_copy_checked(boxed.0 as i64, boxed_out.as_mut_ptr(), boxed_out.len() as i64) },
            3
        );
        assert_eq!(boxed_out, [0, 127, 255]);

        let packed = rt_byte_array_new_len(3);
        assert!(byte_array_write(packed, &[1, 2, 3]));
        let mut packed_out = [0u8; 3];
        assert_eq!(rt_array_bytes_validate(packed.0 as i64), 3);
        assert_eq!(
            unsafe { rt_array_bytes_copy_checked(packed.0 as i64, packed_out.as_mut_ptr(), packed_out.len() as i64) },
            3
        );
        assert_eq!(packed_out, [1, 2, 3]);

        let invalid = rt_array_new(1);
        assert!(rt_array_push(invalid, crate::value::RuntimeValue::from_int(256)));
        assert_eq!(rt_array_bytes_validate(invalid.0 as i64), -22);
        assert_eq!(
            unsafe { rt_array_bytes_copy_checked(boxed.0 as i64, std::ptr::null_mut(), 3) },
            -22
        );
        assert_eq!(
            unsafe { rt_array_bytes_copy_checked(boxed.0 as i64, boxed_out.as_mut_ptr(), 2) },
            -22
        );

        rt_array_free(boxed);
        rt_array_free(packed);
        rt_array_free(invalid);
    }

    #[test]
    fn double_free_is_refused_without_decrementing() {
        let _g = GUARD.lock().unwrap();
        let s = mkstr("string freed exactly once, rust twin");
        assert_eq!(rt_string_free(s), 1);
        let after_first = rt_heap_registry_count();
        assert_eq!(rt_string_free(s), 0, "double free refused");
        assert_eq!(rt_heap_registry_count(), after_first, "refusal does not decrement");
    }

    #[test]
    fn short_cached_string_is_refused_and_stays_usable() {
        let _g = GUARD.lock().unwrap();
        // len <= 1 comes from the process-wide SHORT_STRING_CACHE and is shared
        // by every caller; freeing one would corrupt all the others.
        let sh = mkstr("x");
        assert_eq!(rt_string_free(sh), 0, "short/cached string refused");
        assert_eq!(rt_string_len(mkstr("x")), 1, "still usable after refused free");
    }

    #[test]
    fn interned_literal_is_refused_and_stays_interned() {
        let _g = GUARD.lock().unwrap();
        const LIT: &[u8] = b"an interned literal value for the rust twin";
        let a = rt_string_new_literal(LIT.as_ptr(), LIT.len() as u64);
        assert_eq!(rt_string_free(a), 0, "interned literal refused");
        let b = rt_string_new_literal(LIT.as_ptr(), LIT.len() as u64);
        assert_eq!(a.to_raw(), b.to_raw(), "interning still returns the same object");
        assert_eq!(rt_string_len(b), LIT.len() as i64, "interned literal intact");
    }

    /// The case a tombstone-less registry erase would fail: free every other
    /// entry out of a batch, then confirm each survivor is still readable AND
    /// still freeable, i.e. no live entry was stranded by a deletion.
    #[test]
    fn interleaved_frees_do_not_strand_survivors() {
        let _g = GUARD.lock().unwrap();
        const N: usize = 512;
        let mut v = Vec::with_capacity(N);
        for i in 0..N {
            v.push(mkstr(&format!("probe-chain-integrity-rust-{i}")));
        }
        let freed = (0..N).step_by(2).filter(|&i| rt_string_free(v[i]) == 1).count();
        assert_eq!(freed, N / 2, "every even-indexed string freed");

        for i in (1..N).step_by(2) {
            let expect = format!("probe-chain-integrity-rust-{i}").len() as i64;
            assert_eq!(rt_string_len(v[i]), expect, "survivor {i} still readable");
        }
        let refreed = (1..N).step_by(2).filter(|&i| rt_string_free(v[i]) == 1).count();
        assert_eq!(refreed, N / 2, "every survivor still found and freed");
    }

    #[test]
    fn transient_ordinary_string_is_reclaimed_and_aliases_free_once() {
        let _g = GUARD.lock().unwrap();
        let before = rt_heap_registry_count();
        assert!(rt_transient_array_scope_begin());
        let string = mkstr("transient ordinary rust string");
        let left = rt_array_new(1);
        let right = rt_array_new(1);
        assert!(rt_array_push(left, string));
        assert!(rt_array_push(right, string));
        assert_eq!(rt_heap_registry_count(), before + 3);
        assert!(rt_transient_array_scope_end());
        assert_eq!(
            rt_heap_registry_count(),
            before,
            "string and aliases reclaim exactly once"
        );
        assert_eq!(rt_string_len(string), -1, "reclaimed string is no longer readable");
    }

    #[test]
    fn transient_concat_chain_reclaims_each_result() {
        let _g = GUARD.lock().unwrap();
        let left = mkstr("transient concat left");
        let right = mkstr(" and right");
        let before = rt_heap_registry_count();

        assert!(rt_transient_array_scope_begin());
        let intermediate = rt_string_concat(left, right);
        let result = rt_string_concat(intermediate, right);
        assert_eq!(rt_heap_registry_count(), before + 2);
        assert_eq!(
            rt_string_len(result),
            b"transient concat left and right and right".len() as i64
        );
        assert!(rt_transient_array_scope_end());

        assert_eq!(
            rt_heap_registry_count(),
            before,
            "both concat results must leave the scope"
        );
        assert_eq!(rt_string_len(intermediate), -1);
        assert_eq!(rt_string_len(result), -1);
        assert_eq!(rt_string_free(left), 1);
        assert_eq!(rt_string_free(right), 1);
    }

    #[test]
    fn concat_outside_scope_and_promoted_result_keep_exact_bytes() {
        let _g = GUARD.lock().unwrap();
        let left = mkstr("persistent left");
        let right = mkstr(" + right");
        let before = rt_heap_registry_count();

        let outside = rt_string_concat(left, right);
        assert_eq!(rt_heap_registry_count(), before + 1, "ordinary concat stays live");
        assert!(rt_transient_array_scope_begin());
        let promoted = rt_string_concat(outside, right);
        assert!(rt_transient_array_scope_pause());
        assert!(rt_transient_heap_promote(promoted));
        assert!(rt_transient_array_scope_end());

        let expected = b"persistent left + right + right";
        assert_eq!(rt_string_len(promoted), expected.len() as i64);
        let actual = unsafe { std::slice::from_raw_parts(rt_string_data(promoted), expected.len()) };
        assert_eq!(actual, expected);
        assert_eq!(
            rt_heap_registry_count(),
            before + 2,
            "outside and promoted results stay live"
        );
        assert_eq!(rt_string_free(promoted), 1);
        assert_eq!(rt_string_free(outside), 1);
        assert_eq!(rt_string_free(left), 1);
        assert_eq!(rt_string_free(right), 1);
    }

    #[test]
    fn promoted_string_and_reachable_alias_graph_survive() {
        extern "C" fn retained_closure_target() {}

        let _g = GUARD.lock().unwrap();
        let before = rt_heap_registry_count();
        assert!(rt_transient_array_scope_begin());
        let text = mkstr("promoted graph string");
        let unreachable = mkstr("unreachable sibling string");
        let root = rt_array_new(3);
        let dict = rt_dict_new(0);
        let en = rt_enum_new(700_003, 1, text);
        let closure = rt_closure_new(retained_closure_target as *const () as *const u8, 1);
        assert!(rt_closure_set_capture(closure, 0, text));
        assert!(rt_array_push(root, text));
        assert!(rt_array_push(root, dict));
        assert!(rt_array_push(root, closure));
        assert!(rt_dict_set(dict, text, en));
        assert!(rt_dict_set(dict, en, root));
        assert!(rt_transient_array_scope_pause());
        assert!(rt_transient_heap_promote(root));
        assert!(rt_transient_array_scope_end());
        assert_eq!(rt_string_len(text), 21);
        assert_eq!(rt_dict_get(dict, text), en);
        assert_eq!(rt_enum_payload(en), text);
        assert_eq!(rt_closure_get_capture(closure, 0), text);
        assert_eq!(rt_string_len(unreachable), -1, "unreachable sibling is reclaimed");
        assert_eq!(
            rt_heap_registry_count(),
            before + 5,
            "only five promoted graph nodes survive"
        );
    }

    /// Twin of src/runtime/test/rt_transient_promote_share_selfcheck.c: a
    /// share window must promote exactly the set unshared promotion does.
    #[test]
    fn promote_share_window_retains_the_same_overlapping_root_set() {
        fn run(shared: bool) -> Vec<bool> {
            let persistent_carrier = rt_array_new(1); // pre-scope: never transient
            assert!(rt_transient_array_scope_begin());
            let shared_text = mkstr("share window shared text");
            let only_a = mkstr("share window only-a text");
            let only_b = mkstr("share window only-b text");
            let carried = mkstr("share window persistent carrier child");
            let late = mkstr("share window late carrier child");
            let discarded = mkstr("share window discarded text");
            let common = rt_array_new(1);
            assert!(rt_array_push(common, shared_text));
            let root_a = rt_array_new(2);
            assert!(rt_array_push(root_a, common));
            assert!(rt_array_push(root_a, only_a));
            let root_b = rt_array_new(3);
            assert!(rt_array_push(root_b, common));
            assert!(rt_array_push(root_b, only_b));
            assert!(rt_array_push(root_b, root_a));
            // No write barrier: a persistent carrier can hold a transient child.
            assert!(rt_array_push(persistent_carrier, carried));
            assert!(rt_transient_array_scope_pause());
            if shared {
                assert!(super::rt_transient_heap_promote_share_begin());
            }
            for root in [root_a, root_b, common, persistent_carrier, persistent_carrier, late] {
                let carrier = rt_array_new(1);
                assert!(rt_array_push(carrier, root));
                assert!(rt_transient_heap_promote(carrier));
                super::rt_array_free(carrier);
            }
            if shared {
                assert!(super::rt_transient_heap_promote_share_end());
            }
            assert!(rt_transient_array_scope_end());
            [shared_text, only_a, only_b, carried, late, discarded]
                .iter()
                .map(|text| rt_string_len(*text) >= 0)
                .collect()
        }

        let _g = GUARD.lock().unwrap();
        assert!(!super::rt_transient_heap_promote_share_begin(), "no window without a paused scope");
        assert!(!super::rt_transient_heap_promote_share_end(), "no window was open");
        let plain = run(false);
        let shared = run(true);
        assert_eq!(plain, shared, "share window changes no object's lifetime");
        assert_eq!(shared, vec![true, true, true, true, true, false]);
    }

    #[test]
    fn dict_promote_rewalk_never_rewrites_len_and_children_survive() {
        let _g = GUARD.lock().unwrap();
        assert!(rt_transient_array_scope_begin());
        let dict = rt_dict_new(8);
        assert!(!dict.is_nil());
        let mut pairs: Vec<(crate::value::RuntimeValue, crate::value::RuntimeValue)> = Vec::new();
        for i in 0..200u32 {
            let key = mkstr(&format!("promote rewalk key {i}"));
            let value = mkstr(&format!("promote rewalk value {i}"));
            assert!(rt_dict_set(dict, key, value));
            pairs.push((key, value));
        }
        let len_before = rt_dict_len(dict);
        assert_eq!(len_before, 200);
        assert!(rt_transient_array_scope_pause());
        assert!(rt_transient_heap_promote(dict));
        assert_eq!(
            rt_dict_len(dict),
            len_before,
            "promote must not rewrite dict len"
        );
        // The second pass is the per-module rewalk shape that livelocked
        // stage3 (registry dicts promoted once per module): it must stay
        // bounded and leave len accounting untouched.
        assert!(rt_transient_heap_promote(dict));
        assert_eq!(
            rt_dict_len(dict),
            len_before,
            "rewalk must not rewrite dict len"
        );
        assert!(rt_transient_array_scope_end());
        for (key, value) in pairs {
            assert_eq!(rt_dict_get(dict, key), value, "promoted child survives");
        }
    }

    #[test]
    fn promote_walker_never_drops_valid_container_children() {
        let _g = GUARD.lock().unwrap();
        assert!(rt_transient_array_scope_begin());

        // Boxed array grown past several reallocs while holding boxed
        // children -- the shape of the compiler's flat registries.
        let grown = rt_array_new(4);
        let mut kept = Vec::new();
        for i in 0..300u32 {
            let s = mkstr(&format!("grown child {i}"));
            assert!(rt_array_push(grown, s));
            kept.push(s);
        }

        // Packed arrays: leaves by representation. Their len words count
        // bytes / u64 words against a slot-typed capacity, but always within
        // the allocated buffer, so the validated-bound guard must not fire.
        let bytes = rt_byte_array_new_len(64);
        let words = super::rt_array_new_uninit_u64(16);

        // Tuple: inline elements, no capacity/data fields at all.
        let tuple = rt_tuple_new(1);
        let tuple_child = mkstr("tuple child");
        assert!(rt_tuple_set(tuple, 0, tuple_child));

        let root = rt_array_new(4);
        assert!(rt_array_push(root, grown));
        assert!(rt_array_push(root, bytes));
        assert!(rt_array_push(root, words));
        assert!(rt_array_push(root, tuple));

        assert!(rt_transient_array_scope_pause());
        assert!(rt_transient_heap_promote(root));
        assert!(rt_transient_heap_promote(root));
        assert!(rt_transient_array_scope_end());

        assert_eq!(rt_array_len(grown), 300, "grown array itself survives");
        for (i, s) in kept.iter().enumerate() {
            assert_eq!(
                rt_string_len(*s),
                format!("grown child {i}").len() as i64,
                "every boxed child of the grown array survives"
            );
        }
        assert_eq!(rt_array_len(bytes), 64, "byte array untouched");
        assert_eq!(rt_array_len(words), 0, "u64 array untouched");
        assert_eq!(rt_string_len(tuple_child), 11, "tuple child survives");
    }

    #[test]
    fn promote_walker_rejects_corrupt_child_container_without_hanging() {
        let _g = GUARD.lock().unwrap();
        assert!(rt_transient_array_scope_begin());
        let victim_child = mkstr("victim of corrupt parent");
        let corrupt = rt_array_new(2);
        assert!(rt_array_push(corrupt, victim_child));

        // Direct guard semantics, deterministic under parallel tests: a valid
        // container yields its children; the corrupted header (a wild write,
        // not any valid mutator state) is refused, not walked.
        let valid = rt_array_new(2);
        assert!(rt_array_push(valid, victim_child));
        let valid_children = super::transient_heap_children(valid).unwrap();
        assert!(valid_children.contains(&victim_child));
        let raw = get_typed_ptr_mut::<RuntimeArray>(corrupt, HeapObjectType::Array).unwrap();
        unsafe {
            (*raw).len = (*raw).capacity + 1;
        }
        assert!(
            super::transient_heap_children(corrupt).is_none(),
            "corrupt header must be refused, not walked"
        );

        let root = rt_array_new(1);
        assert!(rt_array_push(root, corrupt));
        assert!(rt_transient_array_scope_pause());
        assert!(
            rt_transient_heap_promote(root),
            "a corrupt child must not fail or hang the whole promote"
        );
        assert!(rt_transient_array_scope_end());
    }

    #[test]
    fn direct_promoted_shared_interned_and_post_pause_strings_obey_boundaries() {
        const LIT: &[u8] = b"scope-created shared literal rust";
        let _g = GUARD.lock().unwrap();

        assert!(rt_transient_array_scope_begin());
        let direct = mkstr("direct promoted rust string");
        let short = mkstr("q");
        let literal = rt_string_new_literal(LIT.as_ptr(), LIT.len() as u64);
        assert!(rt_transient_array_scope_pause());
        assert!(rt_transient_heap_promote(direct));
        let post_pause = mkstr("post pause persistent rust string");
        assert!(rt_transient_array_scope_end());

        assert_eq!(rt_string_len(direct), 27);
        assert_eq!(rt_string_len(post_pause), 33);
        assert_eq!(mkstr("q"), short, "short cache stays pointer-identical");
        assert_eq!(
            rt_string_new_literal(b"q".as_ptr(), 1),
            short,
            "one-byte literal reuses the ordinary short cache"
        );
        assert_eq!(rt_string_new_literal(LIT.as_ptr(), LIT.len() as u64), literal);
        assert_eq!(rt_string_free(short), 0, "shared short string remains protected");
        assert_eq!(
            rt_string_free(rt_string_new_literal(b"q".as_ptr(), 1)),
            0,
            "one-byte literal remains shared and refuses free"
        );
        assert_eq!(rt_string_free(literal), 0, "interned literal remains protected");
        assert_eq!(rt_string_free(direct), 1);
        assert_eq!(rt_string_free(post_pause), 1);
    }

    #[test]
    fn persistent_container_root_rewalks_new_transient_children() {
        let _g = GUARD.lock().unwrap();
        let owner = rt_array_new(2);
        for round in 0..2 {
            assert!(rt_transient_array_scope_begin());
            let bytes = format!("new child appended to persistent owner, round {round}");
            let child = mkstr(&bytes);
            assert!(rt_array_push(owner, child));
            assert!(rt_transient_array_scope_pause());
            assert!(rt_transient_heap_promote(owner));
            assert!(rt_transient_array_scope_end());
            assert_eq!(rt_string_len(child), bytes.len() as i64);
        }
        for index in 0..2 {
            assert_eq!(rt_string_free(super::rt_array_get(owner, index)), 1);
        }
        rt_array_free(owner);
    }

    #[test]
    fn persistent_dict_cycle_retains_new_children_across_scopes() {
        let _g = GUARD.lock().unwrap();
        let owner = rt_array_new(1);
        let dict = rt_dict_new(8);
        let back_key = mkstr("persistent cycle back edge");
        assert!(rt_array_push(owner, dict));
        assert!(rt_dict_set(dict, back_key, owner));
        let mut retained = Vec::new();
        for round in 0..2 {
            assert!(rt_transient_array_scope_begin());
            let key = mkstr(&format!("persistent cycle key {round}"));
            let value_bytes = format!("persistent cycle value {round}");
            let value = mkstr(&value_bytes);
            let discarded = mkstr("unreachable scope sibling");
            assert!(rt_dict_set(dict, key, value));
            assert!(rt_transient_array_scope_pause());
            assert!(rt_transient_heap_promote(owner));
            assert!(rt_transient_array_scope_end());
            assert_eq!(rt_string_len(value), value_bytes.len() as i64);
            assert_eq!(rt_dict_get(dict, key), value);
            assert_eq!(rt_dict_get(dict, back_key), owner);
            assert_eq!(rt_dict_len(dict), round + 2);
            assert_eq!(rt_string_len(discarded), -1);
            retained.push((key, value));
        }
        for (key, value) in retained {
            assert_eq!(rt_dict_get(dict, key), value);
            assert_eq!(rt_string_free(key), 1);
            assert_eq!(rt_string_free(value), 1);
        }
        rt_array_free(owner);
        crate::value::dict::rt_dict_free(dict);
        assert_eq!(rt_string_free(back_key), 1);
    }

    #[test]
    fn persistent_root_does_not_retain_children_when_scope_aborts_without_promotion() {
        let _g = GUARD.lock().unwrap();
        let owner = rt_array_new(1);
        assert!(rt_transient_array_scope_begin());
        let child = mkstr("unpromoted child of a persistent root");
        assert!(rt_array_push(owner, child));
        assert!(!rt_transient_heap_promote(owner), "promotion requires a paused scope");
        assert!(rt_transient_array_scope_end());
        assert_eq!(rt_string_len(child), -1, "abort reclaims the unpromoted child");
        assert_eq!(rt_array_len(owner), 1, "the pre-scope owner itself remains live");
        // Do not dereference the stale element. Array free is shallow.
        rt_array_free(owner);
        assert!(!rt_transient_array_scope_end(), "the aborted scope is closed");
    }

    #[test]
    fn persistent_root_growth_reports_bounded_promotion_work() {
        let _g = GUARD.lock().unwrap();
        // A measurement, not a timing threshold or a linear-growth claim.
        // With no write barrier, the retained graph must be rewalked each round.
        for rounds in [8usize, 16, 32] {
            let owner = rt_array_new(32);
            let mut children = Vec::new();
            let mut promotion_time = std::time::Duration::ZERO;
            for round in 0..rounds {
                assert!(rt_transient_array_scope_begin());
                for item in 0..32 {
                    let bytes = format!("growth rounds={rounds} round={round} item={item}");
                    let child = mkstr(&bytes);
                    assert!(rt_array_push(owner, child));
                    children.push((child, bytes.len() as i64));
                }
                assert!(rt_transient_array_scope_pause());
                let started = std::time::Instant::now();
                assert!(rt_transient_heap_promote(owner));
                promotion_time += started.elapsed();
                assert!(rt_transient_array_scope_end());
                assert_eq!(rt_array_len(owner), ((round + 1) * 32) as i64);
            }
            for (child, expected_len) in children {
                assert_eq!(rt_string_len(child), expected_len);
                assert_eq!(rt_string_free(child), 1);
            }
            rt_array_free(owner);
            eprintln!(
                "persistent_root_growth rounds={rounds} batch=32 final_children={} expected_rewalk_slots={} promotion_ns={}",
                rounds * 32, 32 * rounds * (rounds + 1) / 2, promotion_time.as_nanos()
            );
        }
    }

    #[test]
    fn paused_container_root_retains_mir_error_message_span_and_severity() {
        unsafe extern "C" {
            fn rt_alloc(size: i64) -> *mut u8;
            fn rt_free(ptr: *mut u8);
        }

        let _g = GUARD.lock().unwrap();
        // Reproduce MirLowering.errors: persistent array, transient raw
        // MirError(message, optional span, fatal), post-pause wrapper array.
        for fatal in [0u64, 1] {
            let errors = rt_array_new(1);
            assert!(rt_transient_array_scope_begin());
            let message_bytes = if fatal == 0 {
                "non-exhaustive enum match on 'Result': Arms cover: Ok, Err."
            } else {
                "enum match: missing declaration owner"
            };
            let message = mkstr(message_bytes);
            let file_bytes = "src/app/_cg/f07/main.spl";
            let file = mkstr(file_bytes);
            let span = unsafe { rt_alloc(24) } as *mut u64;
            let error = unsafe { rt_alloc(24) } as *mut u64;
            assert!(!span.is_null() && !error.is_null());
            let span_value = crate::value::RuntimeValue((span as u64) | crate::value::tags::TAG_HEAP);
            let error_value = crate::value::RuntimeValue((error as u64) | crate::value::tags::TAG_HEAP);
            unsafe {
                span.write(file.0);
                span.add(1).write(8);
                span.add(2).write(5);
                error.write(message.0);
                error.add(1).write(span_value.0);
                error.add(2).write(fatal);
            }
            assert!(rt_array_push(errors, error_value));
            assert!(rt_transient_array_scope_pause());
            let roots = rt_array_new(1);
            assert!(rt_array_push(roots, errors));
            assert!(super::rt_transient_heap_promote_share_begin());
            assert!(rt_transient_heap_promote(roots));
            rt_array_free(roots);
            assert!(super::rt_transient_heap_promote_share_end());
            assert!(rt_transient_array_scope_end());
            // Check managed children before dereferencing raw records: the
            // pre-fix failure is a safe assertion, never a use-after-free.
            assert_eq!(rt_string_len(message), message_bytes.len() as i64);
            assert_eq!(rt_string_len(file), file_bytes.len() as i64);
            assert_eq!(super::rt_array_get(errors, 0), error_value);
            unsafe {
                assert_eq!(error.read(), message.0);
                assert_eq!(error.add(1).read(), span_value.0);
                assert_eq!(error.add(2).read(), fatal);
                assert_eq!(span.read(), file.0);
                assert_eq!(span.add(1).read(), 8);
                assert_eq!(span.add(2).read(), 5);
                rt_free(error as *mut u8);
                rt_free(span as *mut u8);
            }
            assert_eq!(rt_string_free(message), 1);
            assert_eq!(rt_string_free(file), 1);
            rt_array_free(errors);
        }
    }

    // ---- per-block pointer maps (src/runtime/rt_ptrmap.h) -----------------
    // Shape under test, as the pure-Simple LLVM lane builds it: a struct is a
    // bare rt_alloc block (tag 0); word 0 is a declared i64 whose bits equal
    // the start of a live scope-owned block ("victim"), word 1 is a real
    // reference to another scope-owned block ("child").

    unsafe extern "C" {
        fn rt_alloc_ptrmap(size: i64, ptrmap: i64) -> *mut u8;
        fn spl_transient_ptrmap_mode_v1(mode: i32) -> i32;
        fn rt_transient_raw_words(value: i64, words: *mut *const usize, canonical_ptr: *mut usize) -> i64;
        fn spl_transient_raw_words_ptrmap_v1(
            value: i64,
            words: *mut *const usize,
            canonical_ptr: *mut usize,
            ptrmap: *mut u64,
        ) -> i64;
        fn spl_transient_ptrmap_census_v1(blocks: *mut u64, hits: *mut u64, reset: i32);
    }
    const PTRMAP_OFF: i32 = 0;
    const PTRMAP_ENFORCE: i32 = 1;
    const PTRMAP_CENSUS: i32 = 2;

    struct PtrmapMode(i32);
    impl PtrmapMode {
        fn set(mode: i32) -> Self {
            PtrmapMode(unsafe { spl_transient_ptrmap_mode_v1(mode) })
        }
    }
    impl Drop for PtrmapMode {
        fn drop(&mut self) {
            unsafe { spl_transient_ptrmap_mode_v1(self.0) };
        }
    }

    fn raw_block_live(ptr: *mut u64) -> bool {
        unsafe { rt_transient_raw_words(ptr as i64, std::ptr::null_mut(), std::ptr::null_mut()) >= 0 }
    }

    /// Promotes a two-word root {i64 == victim address, child reference} and
    /// ends the scope. Returns (victim still registered, child still registered).
    fn ptrmap_promote_aliasing_root(mapped: bool) -> (bool, bool) {
        unsafe extern "C" {
            fn rt_alloc(size: i64) -> *mut u8;
            fn rt_free(ptr: *mut u8);
        }
        assert!(rt_transient_array_scope_begin());
        let victim = unsafe { rt_alloc(16) } as *mut u64;
        let child = unsafe { rt_alloc(16) } as *mut u64;
        // Bit 1 only: word 1 is the one reference slot.
        let root = if mapped { unsafe { rt_alloc_ptrmap(16, 0b10) } } else { unsafe { rt_alloc(16) } } as *mut u64;
        assert!(!victim.is_null() && !child.is_null() && !root.is_null());
        unsafe {
            root.write(victim as u64); // an integer that equals a live block start
            root.add(1).write(child as u64);
        }
        assert!(rt_transient_array_scope_pause());
        assert!(rt_transient_heap_promote(crate::value::RuntimeValue(root as u64)));
        assert!(rt_transient_array_scope_end());
        let result = (raw_block_live(victim), raw_block_live(child));
        assert!(raw_block_live(root), "the promoted root itself must stay registered");
        unsafe {
            if result.0 {
                rt_free(victim as *mut u8);
            }
            if result.1 {
                rt_free(child as *mut u8);
            }
            rt_free(root as *mut u8);
        }
        result
    }

    #[test]
    fn ptrmap_scalar_word_equal_to_live_block_is_not_followed() {
        let _g = GUARD.lock().unwrap();
        let _mode = PtrmapMode::set(PTRMAP_ENFORCE);
        let (victim_live, child_live) = ptrmap_promote_aliasing_root(true);
        assert!(!victim_live, "an i64 equal to a block start was followed and promoted");
        assert!(child_live, "a real reference in a pointer slot was dropped");
    }

    #[test]
    fn ptrmap_unmapped_block_with_same_bits_is_still_followed() {
        let _g = GUARD.lock().unwrap();
        let _mode = PtrmapMode::set(PTRMAP_ENFORCE);
        let (victim_live, child_live) = ptrmap_promote_aliasing_root(false);
        assert!(victim_live, "an unmapped block must keep the conservative walk");
        assert!(child_live);
    }

    #[test]
    fn ptrmap_is_recorded_but_not_honoured_unless_enforced() {
        let _g = GUARD.lock().unwrap();
        for mode in [PTRMAP_OFF, PTRMAP_CENSUS] {
            let _mode = PtrmapMode::set(mode);
            unsafe { spl_transient_ptrmap_census_v1(std::ptr::null_mut(), std::ptr::null_mut(), 1) };
            let (victim_live, child_live) = ptrmap_promote_aliasing_root(true);
            assert!(victim_live && child_live, "mode {mode} must walk conservatively");
            let (mut blocks, mut hits) = (0u64, 0u64);
            unsafe { spl_transient_ptrmap_census_v1(&mut blocks, &mut hits, 1) };
            if mode == PTRMAP_CENSUS {
                assert!(blocks >= 1 && hits >= 1, "census must report the aliasing scalar word");
            } else {
                assert_eq!((blocks, hits), (0, 0));
            }
        }
    }

    #[test]
    fn ptrmap_census_reports_heap_object_kept_in_scalar_word() {
        unsafe extern "C" {
            fn rt_free(ptr: *mut u8);
        }
        let _g = GUARD.lock().unwrap();
        let _mode = PtrmapMode::set(PTRMAP_CENSUS);
        unsafe { spl_transient_ptrmap_census_v1(std::ptr::null_mut(), std::ptr::null_mut(), 1) };
        assert!(rt_transient_array_scope_begin());
        // An array handle kept in a field declared i64: a real reference
        // that enforcement would stop following.
        let handle = rt_array_new(1);
        let root = unsafe { rt_alloc_ptrmap(16, 0b10) } as *mut u64;
        unsafe { root.write(handle.0) };
        assert!(rt_transient_array_scope_pause());
        assert!(rt_transient_heap_promote(crate::value::RuntimeValue(root as u64)));
        assert!(rt_transient_array_scope_end());
        let (mut blocks, mut hits) = (0u64, 0u64);
        unsafe { spl_transient_ptrmap_census_v1(&mut blocks, &mut hits, 1) };
        assert!(hits >= 1, "census missed a heap object held in a declared-scalar word");
        // Census walks conservatively: the array was promoted and is alive.
        assert!(rt_array_push(handle, crate::value::RuntimeValue(0)));
        rt_array_free(handle);
        unsafe { rt_free(root as *mut u8) };
    }

    #[test]
    fn ptrmap_survives_promotion_and_is_dropped_by_realloc_and_free() {
        unsafe extern "C" {
            fn rt_alloc(size: i64) -> *mut u8;
            fn rt_free(ptr: *mut u8);
            fn rt_realloc(ptr: *mut u8, size: i64) -> *mut u8;
        }
        let map_of = |ptr: *mut u64| -> (i64, u64) {
            let mut map = 0u64;
            let words = unsafe {
                spl_transient_raw_words_ptrmap_v1(ptr as i64, std::ptr::null_mut(), std::ptr::null_mut(), &mut map)
            };
            (words, map)
        };
        let _g = GUARD.lock().unwrap();
        let _mode = PtrmapMode::set(PTRMAP_ENFORCE);

        // Scope 1: the mapped root is promoted into the persistent registry.
        assert!(rt_transient_array_scope_begin());
        let root = unsafe { rt_alloc_ptrmap(24, 0b100) } as *mut u64;
        assert_eq!(map_of(root), (3, 0b100));
        assert!(rt_transient_array_scope_pause());
        assert!(rt_transient_heap_promote(crate::value::RuntimeValue(root as u64)));
        assert!(rt_transient_array_scope_end());
        assert_eq!(map_of(root), (3, 0b100), "promotion dropped the pointer map");

        // Scope 2: the persistent root is reached again; its scalar words now
        // alias a block of this scope, its pointer slot holds a real child.
        assert!(rt_transient_array_scope_begin());
        let victim = unsafe { rt_alloc(8) } as *mut u64;
        let child = unsafe { rt_alloc(8) } as *mut u64;
        unsafe {
            root.write(victim as u64);
            root.add(1).write((victim as u64) | 1);
            root.add(2).write(child as u64);
        }
        assert!(rt_transient_array_scope_pause());
        assert!(rt_transient_heap_promote(crate::value::RuntimeValue(root as u64)));
        assert!(rt_transient_array_scope_end());
        assert!(!raw_block_live(victim), "scalar words of a persistent mapped block were followed");
        assert!(raw_block_live(child), "pointer slot of a persistent mapped block was dropped");

        // Growing a mapped block while its scope still owns it copies its
        // words (not the packed size word) and leaves the result unmapped.
        assert!(rt_transient_array_scope_begin());
        let scoped = unsafe { rt_alloc_ptrmap(16, 0b10) } as *mut u64;
        unsafe {
            scoped.write(0x1111);
            scoped.add(1).write(0x2222);
        }
        let scoped_grown = unsafe { rt_realloc(scoped as *mut u8, 64) } as *mut u64;
        assert!(!scoped_grown.is_null());
        assert_eq!(map_of(scoped_grown), (8, u64::MAX), "in-scope rt_realloc must drop the pointer map");
        unsafe {
            assert_eq!((scoped_grown.read(), scoped_grown.add(1).read()), (0x1111, 0x2222));
            assert_eq!(scoped_grown.add(2).read(), 0, "growth bytes must be zero");
        }
        assert!(rt_transient_array_scope_end());
        assert_eq!(map_of(scoped_grown).0, -1, "an unpromoted scope-owned block is reclaimed");

        // A resized block has no map: its words are walked conservatively.
        let grown = unsafe { rt_realloc(root as *mut u8, 32) } as *mut u64;
        assert!(!grown.is_null());
        assert_eq!(map_of(grown), (4, u64::MAX), "rt_realloc must drop the pointer map");
        // rt_free removes the entry; a plain allocation is never mapped, also
        // when the allocator hands the same address out again.
        unsafe { rt_free(grown as *mut u8) };
        assert_eq!(map_of(grown).0, -1);
        let mapped = unsafe { rt_alloc_ptrmap(32, 0) } as *mut u64;
        assert_eq!(map_of(mapped), (4, 0));
        unsafe { rt_free(mapped as *mut u8) };
        let reused = unsafe { rt_alloc(32) } as *mut u64;
        assert_eq!(map_of(reused), (4, u64::MAX), "a stale map leaked onto a new block");
        unsafe {
            rt_free(reused as *mut u8);
            rt_free(child as *mut u8);
        }
    }

    #[test]
    fn ptrmap_ineligible_blocks_are_unmapped() {
        unsafe extern "C" {
            fn rt_free(ptr: *mut u8);
        }
        let _g = GUARD.lock().unwrap();
        let _mode = PtrmapMode::set(PTRMAP_ENFORCE);
        // (size, requested map, expected words, expected map)
        let cases: [(i64, i64, i64, u64); 5] = [
            (240, 0, 30, 0),             // 30 words: the largest mapped block
            (248, 0, 31, u64::MAX),      // 31 words: too large, conservative
            (12, 0, 1, u64::MAX),        // not a whole number of words
            (16, 0b11, 2, u64::MAX),     // every word a reference: same as unmapped
            (16, -1, 2, u64::MAX),       // bits past the block are ignored
        ];
        for (size, requested, words, expected) in cases {
            let block = unsafe { rt_alloc_ptrmap(size, requested) };
            assert!(!block.is_null());
            let mut map = 0u64;
            let got = unsafe {
                spl_transient_raw_words_ptrmap_v1(block as i64, std::ptr::null_mut(), std::ptr::null_mut(), &mut map)
            };
            assert_eq!((got, map), (words, expected), "size={size} requested={requested:#x}");
            unsafe { rt_free(block) };
        }
        assert!(unsafe { rt_alloc_ptrmap(0, 0) }.is_null());
    }

    /// Before/after numbers: `roots` mapped structs, each with an i64 equal
    /// to the head of a `chain`-long list of scope-owned blocks.
    #[test]
    fn ptrmap_aliasing_integer_walk_cost() {
        unsafe extern "C" {
            fn rt_alloc(size: i64) -> *mut u8;
            fn rt_free(ptr: *mut u8);
        }
        let _g = GUARD.lock().unwrap();
        let (roots, chain) = (256usize, 2048usize);
        let mut retained_by_mode = Vec::new();
        for mode in [PTRMAP_OFF, PTRMAP_ENFORCE] {
            let _mode = PtrmapMode::set(mode);
            let owner = rt_array_new(roots as u64);
            assert!(rt_transient_array_scope_begin());
            let mut nodes: Vec<*mut u64> = Vec::with_capacity(chain);
            for index in 0..chain {
                let node = unsafe { rt_alloc(16) } as *mut u64;
                if let Some(previous) = nodes.last() {
                    unsafe { previous.write(node as u64) };
                }
                unsafe { node.add(1).write(index as u64) };
                nodes.push(node);
            }
            let mut blocks: Vec<*mut u64> = Vec::with_capacity(roots);
            for _ in 0..roots {
                let block = unsafe { rt_alloc_ptrmap(16, 0b10) } as *mut u64;
                unsafe { block.write(nodes[0] as u64) }; // the aliasing integer
                assert!(rt_array_push(owner, crate::value::RuntimeValue(block as u64)));
                blocks.push(block);
            }
            assert!(rt_transient_array_scope_pause());
            let started = std::time::Instant::now();
            assert!(rt_transient_heap_promote(owner));
            let promote_ns = started.elapsed().as_nanos();
            assert!(rt_transient_array_scope_end());
            let retained = nodes.iter().filter(|node| raw_block_live(**node)).count();
            eprintln!("ptrmap_aliasing mode={mode} roots={roots} chain={chain} retained_chain_blocks={retained} promote_ns={promote_ns}");
            retained_by_mode.push(retained);
            for node in nodes.iter().filter(|node| raw_block_live(**node)) {
                unsafe { rt_free(*node as *mut u8) };
            }
            for block in blocks {
                assert!(raw_block_live(block));
                unsafe { rt_free(block as *mut u8) };
            }
            rt_array_free(owner);
        }
        assert_eq!(retained_by_mode, vec![chain, 0]);
    }

    /// ns per allocation, plain against mapped; run with --ignored --nocapture.
    #[test]
    #[ignore = "allocation-cost measurement; run explicitly"]
    fn ptrmap_allocation_cost_benchmark() {
        unsafe extern "C" {
            fn rt_alloc(size: i64) -> *mut u8;
            fn rt_free(ptr: *mut u8);
        }
        let _g = GUARD.lock().unwrap();
        let count = 2_000_000usize;
        for round in 0..3 {
            for mapped in [false, true] {
                let mut blocks = Vec::with_capacity(count);
                let started = std::time::Instant::now();
                for _ in 0..count {
                    blocks.push(if mapped { unsafe { rt_alloc_ptrmap(48, 0b101010) } } else { unsafe { rt_alloc(48) } });
                }
                let alloc_ns = started.elapsed().as_nanos() / count as u128;
                let started = std::time::Instant::now();
                for block in blocks {
                    unsafe { rt_free(block) };
                }
                let free_ns = started.elapsed().as_nanos() / count as u128;
                eprintln!("ptrmap_alloc_cost round={round} mapped={mapped} alloc_ns={alloc_ns} free_ns={free_ns}");
            }
        }
    }

    #[test]
    #[ignore = "bounded accumulated-graph time/RSS measurement; run explicitly"]
    fn persistent_root_accumulated_graph_benchmark() {
        let _g = GUARD.lock().unwrap();
        for rounds in [64usize, 128, 256] {
            let owner = rt_array_new(64);
            let mut children = Vec::new();
            let mut promotion_time = std::time::Duration::ZERO;
            for round in 0..rounds {
                assert!(rt_transient_array_scope_begin());
                for item in 0..64 {
                    let bytes = format!("accumulated rounds={rounds} round={round} item={item}");
                    let child = mkstr(&bytes);
                    assert!(rt_array_push(owner, child));
                    children.push((child, bytes.len() as i64));
                }
                assert!(rt_transient_array_scope_pause());
                let started = std::time::Instant::now();
                assert!(rt_transient_heap_promote(owner));
                promotion_time += started.elapsed();
                assert!(rt_transient_array_scope_end());
            }
            assert_eq!(rt_array_len(owner), (rounds * 64) as i64);
            for (child, expected_len) in children {
                assert_eq!(rt_string_len(child), expected_len);
                assert_eq!(rt_string_free(child), 1);
            }
            rt_array_free(owner);
            eprintln!(
                "persistent_root_accumulated rounds={rounds} batch=64 final_children={} expected_rewalk_slots={} promotion_ns={}",
                rounds * 64, 64 * rounds * (rounds + 1) / 2, promotion_time.as_nanos()
            );
        }
    }

    #[test]
    fn persistent_native_struct_root_promotes_transient_children() {
        unsafe extern "C" {
            fn rt_struct_alloc(size: i64) -> *mut u8;
            fn rt_free(ptr: *mut u8);
        }

        let _g = GUARD.lock().unwrap();
        let root_ptr = unsafe { rt_struct_alloc(16) };
        assert!(!root_ptr.is_null(), "persistent native owner allocated");
        let root = crate::value::RuntimeValue((root_ptr as u64) | crate::value::tags::TAG_HEAP);

        assert!(rt_transient_array_scope_begin());
        let child = mkstr("transient child reached through persistent native owner");
        unsafe {
            (root_ptr as *mut u64).write(child.0);
            (root_ptr as *mut u64).add(1).write(0);
        }
        assert!(rt_transient_array_scope_pause());
        assert!(rt_transient_heap_promote(root));
        assert!(rt_transient_array_scope_end());
        assert_eq!(rt_string_len(child), 55, "reachable transient child survives");

        assert_eq!(rt_string_free(child), 1);
        unsafe { rt_free(root_ptr) };
    }

    #[test]
    fn repeated_transient_string_scopes_return_to_fixed_registry_bound() {
        let _g = GUARD.lock().unwrap();
        let before = rt_heap_registry_count();
        for round in 0..128 {
            assert!(rt_transient_array_scope_begin());
            for item in 0..256 {
                let value = format!("rust-scope-{round}-transient-{item}");
                let string = rt_string_new(value.as_ptr(), value.len() as u64);
                assert!(rt_string_len(string) > 1);
            }
            assert!(rt_transient_array_scope_end());
            assert_eq!(rt_heap_registry_count(), before, "registry drift after round {round}");
        }
    }
}

/// Lane-L3 aux-byte accounting: array backing-buffer capacity bytes must rise
/// on create/grow and fall on free. The counters are process-global and other
/// tests allocate concurrently, so assertions use a delta large enough (1 MiB)
/// to dominate unrelated churn instead of exact equality.
#[cfg(test)]
mod aux_byte_accounting_tests {
    use super::{rt_array_free, rt_array_new, rt_array_push_grow};
    use crate::value::core::RuntimeValue;
    use crate::value::heap::{
        rt_heap_array_capacity_bytes, rt_heap_aux_live_bytes, rt_heap_aux_live_bytes_by_kind, HeapObjectType,
    };

    #[test]
    fn aux_counters_rise_on_array_growth_and_fall_on_free() {
        const SLOTS: i64 = 1 << 17; // 128K RuntimeValue slots = 1 MiB capacity
        const BYTES: i64 = SLOTS * 8;

        let before = rt_heap_array_capacity_bytes();
        let arr = rt_array_new(4);
        assert!(!arr.is_nil(), "array allocation succeeded");
        for i in 0..SLOTS {
            assert!(rt_array_push_grow(arr, RuntimeValue::from_int(i)));
        }
        let grown = rt_heap_array_capacity_bytes();
        assert!(
            grown >= before + BYTES,
            "growth must raise array capacity bytes: before={before} grown={grown}"
        );
        assert!(
            rt_heap_aux_live_bytes_by_kind(HeapObjectType::Array as i64) >= before + BYTES,
            "by-kind view must see the same growth"
        );
        assert!(
            rt_heap_aux_live_bytes() >= before + BYTES,
            "all-kind aux total must include array backing bytes"
        );

        rt_array_free(arr);
        let freed = rt_heap_array_capacity_bytes();
        assert!(
            freed <= grown - BYTES,
            "free must return capacity bytes: grown={grown} freed={freed}"
        );
    }
}

/// Contract tests for `rt_array_free_deep`, the Rust twin of the C primitive at
/// src/runtime/runtime_native.c:5335.
///
/// The two runtimes must agree bit for bit or the same `.spl` leaks on one
/// backend and frees on the other — the exact divergence class the
/// `rt_string_free` twin tests above exist to catch. These assert the
/// all-or-nothing policy: a refused call must leave the registry EXACTLY where
/// it was, because a partial free is the irreversible failure the contract is
/// built to prevent.
///
/// The heap registry is process-global and `cargo test` runs in parallel, so
/// every case serializes on GUARD and asserts on registry DELTAS.
#[cfg(test)]
mod array_free_deep_contract_tests {
    use super::{
        rt_array_free_deep, rt_array_get, rt_array_new, rt_array_push, rt_byte_array_new, rt_string_len, rt_string_new,
        rt_string_new_literal,
    };
    use crate::value::dict::rt_dict_new;
    use crate::value::heap::rt_heap_registry_count;
    use crate::value::RuntimeValue;
    use std::sync::Mutex;

    static GUARD: Mutex<()> = Mutex::new(());

    fn mkstr(s: &str) -> RuntimeValue {
        rt_string_new(s.as_ptr(), s.len() as u64)
    }

    #[test]
    fn array_of_strings_is_freed_whole_and_registry_returns_to_baseline() {
        let _g = GUARD.lock().unwrap();
        let before = rt_heap_registry_count();
        let a = rt_array_new(4);
        assert!(rt_array_push(
            a,
            mkstr("deep free element one, long enough to avoid the cache")
        ));
        assert!(rt_array_push(
            a,
            mkstr("deep free element two, long enough to avoid the cache")
        ));
        assert!(rt_array_push(
            a,
            mkstr("deep free element three, long enough to avoid the cache")
        ));
        assert_eq!(rt_heap_registry_count(), before + 4, "array + three strings register");
        assert_eq!(rt_array_free_deep(a), 1, "tree of non-shared strings is reclaimed");
        assert_eq!(
            rt_heap_registry_count(),
            before,
            "every node returned to the registry baseline"
        );
    }

    #[test]
    fn nested_arrays_are_freed_recursively() {
        let _g = GUARD.lock().unwrap();
        let before = rt_heap_registry_count();
        let inner = rt_array_new(4);
        assert!(rt_array_push(
            inner,
            mkstr("nested deep free leaf string, unique and long")
        ));
        let outer = rt_array_new(4);
        assert!(rt_array_push(outer, inner));
        assert!(rt_array_push(outer, RuntimeValue::from_int(41)));
        assert_eq!(rt_heap_registry_count(), before + 3, "outer + inner + leaf string");
        assert_eq!(rt_array_free_deep(outer), 1, "nested tree is reclaimed");
        assert_eq!(rt_heap_registry_count(), before, "recursion reached every level");
    }

    #[test]
    fn immediate_only_array_is_freed_and_needs_no_element_scan() {
        let _g = GUARD.lock().unwrap();
        let before = rt_heap_registry_count();
        let a = rt_array_new(4);
        for n in 0..4i64 {
            assert!(rt_array_push(a, RuntimeValue::from_int(n)));
        }
        assert_eq!(rt_array_free_deep(a), 1, "immediates are leaves, nothing to strand");
        assert_eq!(rt_heap_registry_count(), before);
    }

    #[test]
    fn byte_packed_array_is_freed_without_reading_payload_as_values() {
        let _g = GUARD.lock().unwrap();
        let before = rt_heap_registry_count();
        let a = rt_byte_array_new(64);
        assert_eq!(
            rt_array_free_deep(a),
            1,
            "packed payload holds no heap refs by construction"
        );
        assert_eq!(rt_heap_registry_count(), before);
    }

    /// The load-bearing case: a dict element cannot be freed here (no free path
    /// that would not strand its entries buffer), so the WHOLE call must refuse
    /// and the sibling string must remain both registered and readable.
    #[test]
    fn dict_element_refuses_whole_call_and_frees_nothing() {
        let _g = GUARD.lock().unwrap();
        let survivor = mkstr("sibling that must survive a refused deep free, unique");
        let a = rt_array_new(4);
        assert!(rt_array_push(a, survivor));
        assert!(rt_array_push(a, rt_dict_new(8)));
        let before = rt_heap_registry_count();
        assert_eq!(rt_array_free_deep(a), 0, "unfreeable element refuses the call");
        assert_eq!(rt_heap_registry_count(), before, "ALL-OR-NOTHING: nothing was freed");
        assert!(rt_string_len(rt_array_get(a, 0)) > 0, "survivor still readable");
    }

    /// A shared (interned literal) string is handed to unrelated holders, so it
    /// refuses exactly as `rt_string_free` refuses it — and takes the whole
    /// call with it.
    #[test]
    fn shared_string_element_refuses_whole_call() {
        let _g = GUARD.lock().unwrap();
        let lit = "an interned literal that other holders share, rust twin";
        let interned = rt_string_new_literal(lit.as_ptr(), lit.len() as u64);
        let a = rt_array_new(4);
        assert!(rt_array_push(a, mkstr("ordinary sibling of a shared string, unique")));
        assert!(rt_array_push(a, interned));
        let before = rt_heap_registry_count();
        assert_eq!(rt_array_free_deep(a), 0, "SHARED element refuses");
        assert_eq!(rt_heap_registry_count(), before, "nothing freed");
        assert!(rt_string_len(interned) > 0, "interned literal still readable");
    }

    /// Phase 1's `seen` set proves the reachable structure is a TREE. A self
    /// reference is the smallest cycle; freeing it bottom-up would double-free.
    #[test]
    fn self_referencing_array_refuses() {
        let _g = GUARD.lock().unwrap();
        let a = rt_array_new(4);
        assert!(rt_array_push(a, a));
        let before = rt_heap_registry_count();
        assert_eq!(rt_array_free_deep(a), 0, "cycle refuses");
        assert_eq!(rt_heap_registry_count(), before, "nothing freed");
    }

    #[test]
    fn duplicated_element_alias_refuses() {
        let _g = GUARD.lock().unwrap();
        let shared_child = mkstr("one string reachable through two slots, unique and long");
        let a = rt_array_new(4);
        assert!(rt_array_push(a, shared_child));
        assert!(rt_array_push(a, shared_child));
        let before = rt_heap_registry_count();
        assert_eq!(rt_array_free_deep(a), 0, "internal alias refuses");
        assert_eq!(rt_heap_registry_count(), before, "nothing freed");
        assert!(rt_string_len(shared_child) > 0, "aliased string still readable");
    }

    #[test]
    fn non_array_root_and_double_free_are_refused() {
        let _g = GUARD.lock().unwrap();
        assert_eq!(
            rt_array_free_deep(mkstr("a string root belongs to rt_string_free, unique")),
            0,
            "string root refused"
        );
        assert_eq!(
            rt_array_free_deep(RuntimeValue::from_int(7)),
            0,
            "immediate root refused"
        );
        assert_eq!(rt_array_free_deep(RuntimeValue::NIL), 0, "nil root refused");
        let a = rt_array_new(4);
        assert!(rt_array_push(a, mkstr("freed exactly once by the deep path, unique")));
        assert_eq!(rt_array_free_deep(a), 1);
        let after_first = rt_heap_registry_count();
        assert_eq!(rt_array_free_deep(a), 0, "double deep-free refused");
        assert_eq!(rt_heap_registry_count(), after_first, "refusal does not decrement");
    }

    #[test]
    fn boxed_numeric_leaves_refused_by_deep_free_and_reclaimed_by_deep_numbers() {
        let _g = GUARD.lock().unwrap();
        let before = rt_heap_registry_count();
        let a = rt_array_new(4);
        let bf = RuntimeValue::from_float(3.141592653589793);
        let bw = RuntimeValue::from_int(4_000_000_000_000_000_123i64);
        let bu = RuntimeValue::from_u64(0x9000_0000_0000_0042u64);
        assert!(rt_array_push(a, bf));
        assert!(rt_array_push(a, bw));
        assert!(rt_array_push(a, bu));
        assert_eq!(rt_heap_registry_count(), before + 4);
        // Existing rt_array_free_deep MUST continue refusing boxed numeric leaves
        // so M6 shallow-copied container callers never UAF.
        assert_eq!(rt_array_free_deep(a), 0, "rt_array_free_deep refuses boxed numeric leaves");
        assert_eq!(rt_heap_registry_count(), before + 4, "refusal freed nothing");
        // Dedicated opt-in rt_array_free_deep_numbers reclaims them cleanly.
        assert_eq!(
            super::rt_array_free_deep_numbers(a),
            1,
            "rt_array_free_deep_numbers reclaims boxed float/wide-int/uint leaves"
        );
        assert_eq!(rt_heap_registry_count(), before);

        // Non-numeric heap element (string) must refuse rt_array_free_deep_numbers.
        let with_str = rt_array_new(4);
        let owned_s = mkstr("non-numeric sibling must refuse deep_numbers, unique");
        assert!(rt_array_push(with_str, owned_s));
        assert!(rt_array_push(with_str, RuntimeValue::from_float(1.5)));
        let peak_str = rt_heap_registry_count();
        assert_eq!(
            super::rt_array_free_deep_numbers(with_str),
            0,
            "deep_numbers refuses arrays holding strings"
        );
        assert_eq!(rt_heap_registry_count(), peak_str, "refusal freed nothing");
        assert!(rt_string_len(owned_s) > 0);

        // Internal alias of a boxed float must refuse all-or-nothing.
        let dup = rt_array_new(4);
        let f = RuntimeValue::from_float(2.718281828459045);
        assert!(rt_array_push(dup, f));
        assert!(rt_array_push(dup, f));
        let peak = rt_heap_registry_count();
        assert_eq!(super::rt_array_free_deep_numbers(dup), 0, "duplicated boxed float refuses");
        assert_eq!(rt_heap_registry_count(), peak, "nothing freed on refusal");
        assert_eq!(f.as_float(), 2.718281828459045);
        super::rt_array_set(dup, 1, RuntimeValue::NIL);
        assert_eq!(super::rt_array_free_deep_numbers(dup), 1);
        assert_eq!(rt_heap_registry_count(), peak - 2);

        // Wave 5C num-RC rc==1 sole-owner array: reclaimed completely.
        let base_nrc1 = rt_heap_registry_count();
        let nrc1_holder = rt_array_new(4);
        let nrc1_f = RuntimeValue::from_float(8.5);
        let nrc1_w = RuntimeValue::from_int(5_000_000_000_000_000_888i64);
        let nrc1_u = RuntimeValue::from_u64(0xa000_0000_0000_00aau64);
        assert_eq!(crate::value::rc_graph::rt_num_box_rc_share_fresh(nrc1_f), 1);
        assert_eq!(crate::value::rc_graph::rt_num_box_rc_share_fresh(nrc1_w), 1);
        assert_eq!(crate::value::rc_graph::rt_num_box_rc_share_fresh(nrc1_u), 1);
        assert!(rt_array_push(nrc1_holder, nrc1_f));
        assert!(rt_array_push(nrc1_holder, nrc1_w));
        assert!(rt_array_push(nrc1_holder, nrc1_u));
        assert_eq!(
            super::rt_array_free_deep_numbers(nrc1_holder),
            1,
            "num-rc rc==1 sole-owner array reclaimed by deep_numbers"
        );
        assert_eq!(rt_heap_registry_count(), base_nrc1, "all rc==1 boxes reclaimed");
        assert!(!crate::value::rc_graph::num_rc_is_rooted(nrc1_f));
        assert!(!crate::value::rc_graph::num_rc_is_rooted(nrc1_w));
        assert!(!crate::value::rc_graph::num_rc_is_rooted(nrc1_u));

        // Wave 5C num-RC rc==2 shared with live caller: decrements rc to 1, stays alive.
        let base_nrc2 = rt_heap_registry_count();
        let nrc2_holder = rt_array_new(4);
        let nrc2_f = RuntimeValue::from_float(12.25);
        assert_eq!(crate::value::rc_graph::rt_num_box_rc_share_fresh(nrc2_f), 1);
        assert_eq!(crate::value::rc_graph::rt_num_box_rc_retain(nrc2_f), 1);
        assert!(rt_array_push(nrc2_holder, RuntimeValue::from_float(2.25)));
        assert!(rt_array_push(nrc2_holder, nrc2_f));
        assert_eq!(
            super::rt_array_free_deep_numbers(nrc2_holder),
            1,
            "num-rc rc==2 array frees array+fresh sibling and decrements shared box"
        );
        assert_eq!(rt_heap_registry_count(), base_nrc2 + 1, "shared rc==2 box still live");
        assert!(crate::value::rc_graph::num_rc_is_rooted(nrc2_f));
        assert_eq!(nrc2_f.as_float(), 12.25);
        assert_eq!(crate::value::rc_graph::rt_num_box_rc_release(nrc2_f), 1);
        assert_eq!(rt_heap_registry_count(), base_nrc2, "caller final release reclaims box");
        assert!(!crate::value::rc_graph::num_rc_is_rooted(nrc2_f));
    }
}

#[cfg(test)]
mod lazy_string_hash_tests {
    use super::{rt_string_concat, rt_string_len, rt_string_new, RuntimeString, FNV1A_HASH_CALLS, STRING_HASH_UNCOMPUTED};
    use crate::value::{HeapObjectType, RuntimeValue};
    use std::sync::atomic::Ordering;

    fn s(text: &str) -> RuntimeValue {
        rt_string_new(text.as_ptr(), text.len() as u64)
    }

    fn hash_of(v: RuntimeValue) -> u64 {
        crate::value::sffi::equality::value_hash(v)
    }

    fn raw_hash_field(v: RuntimeValue) -> u64 {
        let p = crate::value::heap::get_typed_ptr::<RuntimeString>(v, HeapObjectType::String).expect("string");
        unsafe { (*p).hash }
    }

    /// The mechanism: 20k accumulating appends must walk bytes for a hash ZERO
    /// times. Before the lazy change every concat re-hashed the whole result.
    #[test]
    fn appending_20k_times_computes_no_hashes() {
        let piece = s("abcdefghij");
        let mut acc = s("");
        let before = FNV1A_HASH_CALLS.load(Ordering::Relaxed);
        for _ in 0..20_000 {
            acc = rt_string_concat(acc, piece);
        }
        let after = FNV1A_HASH_CALLS.load(Ordering::Relaxed);
        assert_eq!(
            after - before,
            0,
            "concat must not hash; {} hash walks over 20k appends",
            after - before
        );
        assert_eq!(rt_string_len(acc), 200_000);
        assert_eq!(raw_hash_field(acc), STRING_HASH_UNCOMPUTED);
    }

    /// ... and the deferred hash is still produced, exactly once, on first use.
    #[test]
    fn hash_is_computed_once_on_first_use() {
        let v = rt_string_concat(s("hello, "), s("world"));
        let before = FNV1A_HASH_CALLS.load(Ordering::Relaxed);
        let h1 = hash_of(v);
        let mid = FNV1A_HASH_CALLS.load(Ordering::Relaxed);
        let h2 = hash_of(v);
        let after = FNV1A_HASH_CALLS.load(Ordering::Relaxed);
        assert_eq!(mid - before, 1, "first use must hash exactly once");
        assert_eq!(after - mid, 0, "second use must be memoised");
        assert_eq!(h1, h2);
        assert_ne!(h1, STRING_HASH_UNCOMPUTED);
    }

    /// Equal strings hash equally regardless of how they were built -- the
    /// property a dict key depends on.
    #[test]
    fn equal_strings_hash_equally_across_construction_paths() {
        let literal = s("hello, world");
        let built = rt_string_concat(s("hello, "), s("world"));
        let three = rt_string_concat(rt_string_concat(s("hello"), s(", ")), s("world"));
        assert_eq!(hash_of(literal), hash_of(built));
        assert_eq!(hash_of(literal), hash_of(three));
    }

    /// The empty string keeps hash 0 and needs no byte walk.
    #[test]
    fn empty_string_needs_no_hash_walk() {
        let e = s("");
        let before = FNV1A_HASH_CALLS.load(Ordering::Relaxed);
        assert_eq!(hash_of(e), 0);
        assert_eq!(FNV1A_HASH_CALLS.load(Ordering::Relaxed) - before, 0);
    }
}

// ---------------------------------------------------------------------------
// Object-graph refcount hooks (BSM P4, see rc_graph.rs). New entry points
// over the private transient-scope machinery above; they change none of it.
// ---------------------------------------------------------------------------

/// Children of one heap node, exactly as transient promotion walks them.
pub(crate) fn rc_graph_children(value: RuntimeValue) -> Option<Vec<RuntimeValue>> {
    transient_heap_children(value)
}

/// Free one heap node through the same per-kind path as scope end.
pub(crate) fn rc_graph_free(value: RuntimeValue) {
    free_transient_heap(value)
}

/// True when this thread's live transient scope still owns `value`.
pub(crate) fn rc_graph_scope_owns(value: RuntimeValue) -> bool {
    if !value.is_heap() {
        return false;
    }
    TRANSIENT_HEAP_SCOPE.with(|slot| {
        slot.try_borrow_mut()
            .ok()
            .is_some_and(|mut slot| slot.as_mut().is_some_and(|scope| scope.owns_heap_ptr(value.as_heap_ptr())))
    })
}

/// Move `reachable` out of this thread's transient scope AND out of the live
/// build session (no-op without either). An rc root is owned by its count, not
/// by a scope: `None` here because the nodes must not be adopted into the
/// session, and the session eviction is what keeps `rt_session_heap_end` from
/// freeing a graph that `rt_rc_share` took over (BSM P1 x P4; the C twin is
/// safe by construction because its reclaim keys on the tag share zeroes).
pub(crate) fn rc_graph_scope_release(reachable: &super::heap::HeapPtrSet<u64>) {
    TRANSIENT_HEAP_SCOPE.with(|slot| {
        if let Some(scope) = slot.borrow_mut().as_mut() {
            scope.release_reachable(reachable, None);
        }
    });
    SESSION_HEAP.with(|slot| {
        if let Some(session) = slot.borrow_mut().as_mut() {
            session.release_reachable(reachable);
        }
    });
}

/// `s[i]` element lookup with the interpreter's index policy (ADR-005):
/// per code point, negative indices count from the end, and anything outside
/// `-len..len` is `None` (the caller raises). Positive indices never count the
/// whole text: `chars().nth` stops at `i`.
pub(crate) fn string_index_checked(string: RuntimeValue, index: i64) -> Option<RuntimeValue> {
    let len = rt_string_len(string);
    if len <= 0 {
        return None;
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return None;
    }
    let bytes = unsafe { std::slice::from_raw_parts(data, len as usize) };
    // ASCII fast path (memoized per string): byte == code point, so `s[i]`
    // is one byte copy instead of a chars() walk (and two for a negative i).
    if text_is_ascii_memo(string, bytes) {
        let want = if index < 0 { len + index } else { index };
        if want < 0 || want >= len {
            return None;
        }
        return Some(rt_string_new(unsafe { data.add(want as usize) }, 1));
    }
    let s = String::from_utf8_lossy(bytes);
    let c = if index >= 0 {
        s.chars().nth(index as usize)?
    } else {
        let adjusted = s.chars().count() as i64 + index;
        if adjusted < 0 {
            return None;
        }
        s.chars().nth(adjusted as usize)?
    };
    let mut buf = [0u8; 4];
    let cs = c.encode_utf8(&mut buf);
    Some(rt_string_new(cs.as_ptr(), cs.len() as u64))
}

/// `s[i]` code-point lookup returning a `char` without heap allocation (ADR-005).
pub(crate) fn string_index_char_checked(string: RuntimeValue, index: i64) -> Option<char> {
    let len = rt_string_len(string);
    if len <= 0 {
        return None;
    }
    let data = rt_string_data(string);
    if data.is_null() {
        return None;
    }
    let bytes = unsafe { std::slice::from_raw_parts(data, len as usize) };
    if text_is_ascii_memo(string, bytes) {
        let want = if index < 0 { len + index } else { index };
        if want < 0 || want >= len {
            return None;
        }
        return Some(bytes[want as usize] as char);
    }
    let s = String::from_utf8_lossy(bytes);
    if index >= 0 {
        s.chars().nth(index as usize)
    } else {
        let adjusted = s.chars().count() as i64 + index;
        if adjusted < 0 {
            return None;
        }
        s.chars().nth(adjusted as usize)
    }
}

/// ADR-005 / Decision 2026-12-23: dedicated per-code-point text indexing entry
/// returning a `TAG_SPECIAL` char box (`RuntimeValue::from_char`). Negative
/// indices count from the end in code points; out-of-range indices raise the
/// same runtime index-out-of-bounds panic as `rt_index_get`.
#[no_mangle]
pub extern "C" fn rt_string_index_char(string: RuntimeValue, index: i64) -> RuntimeValue {
    match string_index_char_checked(string, index) {
        Some(ch) => RuntimeValue::from_char(ch),
        None => {
            let msg = format!("error: string index {index} out of bounds");
            unsafe { super::sffi::contracts::rt_panic(msg.as_ptr(), msg.len() as u64) };
            crate::sandbox_exit::before_fatal();
            std::process::abort();
        }
    }
}

/// ADR-005 item 5 on the native/JIT lane: user-facing text length, slicing and
/// `index_of`/`rfind` count CODE POINTS; `rt_string_len` stays the BYTE primitive
/// (`byte_len()`, the `(data, len)` text extern ABI, every internal caller).
/// Twin: `src/runtime/test/rt_text_len_slice_codepoint_selfcheck.c`.
/// Bug: text_len_bytes_vs_codepoint_index_bound_disagree_2026_11_03.
#[cfg(test)]
mod text_len_slice_codepoint_tests {
    use super::*;

    fn t(s: &str) -> RuntimeValue {
        rt_string_new(s.as_ptr(), s.len() as u64)
    }

    fn text_of(v: RuntimeValue) -> String {
        string_as_str(v).expect("text").to_string()
    }

    fn some_int(v: RuntimeValue) -> Option<i64> {
        use super::super::objects::{hash_variant_discriminant, rt_enum_discriminant, rt_enum_payload};
        if rt_enum_discriminant(v) == hash_variant_discriminant("Some") as i64 {
            Some(rt_enum_payload(v).as_int())
        } else {
            None
        }
    }

    #[test]
    fn len_counts_code_points_and_byte_len_stays_bytes() {
        let s = t("h\u{e9}llo"); // 5 code points, 6 bytes
        assert_eq!(rt_string_char_count(s), 5);
        assert_eq!(rt_len(s), 5);
        assert_eq!(rt_string_len(s), 6);
        let e = t("a\u{1F600}b"); // 3 code points, 6 bytes
        assert_eq!(rt_string_char_count(e), 3);
        assert_eq!(rt_len(e), 3);
        assert_eq!(rt_string_len(e), 6);
        assert_eq!(rt_string_char_count(t("")), 0);
        assert_eq!(rt_string_char_count(RuntimeValue::NIL), -1);
    }

    #[test]
    fn non_ascii_len_caches_cp_count_after_first_call() {
        for (unit, count) in [("\u{e9}", 1024usize), ("\u{1F600}", 70_000usize)] {
            let owned = unit.repeat(count);
            let rv = t(&owned);
            let ptr = get_typed_ptr::<RuntimeString>(rv, HeapObjectType::String).unwrap();
            unsafe {
                assert_eq!(
                    (*ptr).cp_len.load(std::sync::atomic::Ordering::Relaxed),
                    STRING_CP_LEN_UNCOMPUTED
                );
            }
            assert_eq!(rt_string_char_count(rv), count as i64);
            unsafe {
                assert_eq!(
                    (*ptr).cp_len.load(std::sync::atomic::Ordering::Relaxed),
                    count as i64
                );
            }
            assert_eq!(rt_string_char_count(rv), count as i64);
            assert_eq!(rt_len(rv), count as i64);
        }
    }

    #[test]
    fn ascii_len_fast_path_is_unchanged() {
        let s = t("hello world");
        assert_eq!(rt_string_char_count(s), 11);
        assert_eq!(rt_len(s), 11);
        assert_eq!(rt_string_len(s), 11);
        // 8-byte-word scan boundary: 7, 8, 9, 16 and 17 bytes.
        for n in [7usize, 8, 9, 16, 17, 31, 32, 33] {
            let a = "x".repeat(n);
            assert_eq!(rt_string_char_count(t(&a)), n as i64, "ascii len {n}");
            let m = format!("{}\u{e9}", "x".repeat(n - 1));
            assert_eq!(rt_string_char_count(t(&m)), n as i64, "trailing multibyte at {n}");
        }
    }

    #[test]
    fn slice_is_code_point_indexed() {
        let s = t("h\u{e9}llo");
        assert_eq!(text_of(rt_slice(s, 1, 3, 1)), "\u{e9}l");
        assert_eq!(text_of(rt_slice(s, 2, 5, 1)), "llo");
        assert_eq!(text_of(rt_slice(s, 0, 2, 1)), "h\u{e9}");
        assert_eq!(text_of(rt_slice(s, -2, 5, 1)), "lo");
        assert_eq!(text_of(rt_slice(s, 3, 99, 1)), "lo");
        assert_eq!(text_of(rt_slice(s, 9, 12, 1)), "");
        assert_eq!(text_of(rt_slice(t("a\u{1F600}bc"), 1, 3, 1)), "\u{1F600}b");
        // ASCII unchanged.
        assert_eq!(text_of(rt_slice(t("hello"), 1, 3, 1)), "el");
        assert_eq!(text_of(rt_slice(t("hello"), 3, 5, 1)), "lo");
    }

    #[test]
    fn string_count_matches_split_len_minus_one() {
        for (hay, needle, want) in [
            ("abcabc", "bc", 2),
            ("aaaa", "aa", 2),
            ("abc", "z", 0),
            ("", "a", 0),
            ("", "", 0),
            ("abc", "", 3),
            ("h\u{e9}llo", "\u{e9}", 1),
            ("h\u{e9}llo", "", 5),
        ] {
            let s = t(hay);
            let d = t(needle);
            assert_eq!(rt_string_count(s, d), want, "{hay:?}.count({needle:?})");
            assert_eq!(rt_string_count(s, d), rt_array_len(rt_string_split(s, d)) - 1);
        }
    }

    #[test]
    fn index_of_and_rfind_return_byte_offsets() {
        // Owner decision 2026-11-07 (ADR-005 "Staging"): the find family is
        // byte-offset, like `byte_at` / `substring`, bounded by `byte_len()`.
        let s = t("h\u{e9}llo"); // h | C3 A9 | l l o : 6 bytes, 5 code points
        assert_eq!(some_int(rt_string_index_of(s, t("l"))), Some(3));
        assert_eq!(some_int(rt_string_index_of(s, t("o"))), Some(5));
        assert_eq!(some_int(rt_string_index_of(s, t("\u{e9}"))), Some(1));
        assert_eq!(some_int(rt_string_index_of(s, t("z"))), None);
        assert_eq!(some_int(rt_string_index_of(s, t(""))), Some(0));
        assert_eq!(rt_string_find(s, t("l")), 3);
        assert_eq!(rt_text_find(s, t("l"), 4), 4);
        assert_eq!(rt_text_find(s, t(""), 99), 6);
        assert_eq!(rt_string_rfind(s, t("l")), 4);
        assert_eq!(rt_string_rfind(s, t("")), 6);
        assert_eq!(rt_string_rfind(s, t("z")), -1);
        // index_of result composes with the byte slice entry.
        let i = some_int(rt_string_index_of(s, t("l"))).unwrap();
        assert_eq!(text_of(rt_slice_text_bytes(s, i, i64::MAX, 1)), "llo");
        // ASCII unchanged.
        assert_eq!(some_int(rt_string_index_of(t("hello"), t("lo"))), Some(3));
        assert_eq!(rt_string_rfind(t("hello"), t("l")), 3);
    }

    #[test]
    fn slice_text_bytes_is_byte_indexed_and_keeps_raw_bytes() {
        let s = t("\u{65e5}\u{672c}ab"); // 3 + 3 + 1 + 1 bytes
        assert_eq!(text_of(rt_slice_text_bytes(s, 0, 3, 1)), "\u{65e5}");
        assert_eq!(text_of(rt_slice_text_bytes(s, 3, 6, 1)), "\u{672c}");
        assert_eq!(text_of(rt_slice_text_bytes(s, 6, 8, 1)), "ab");
        assert_eq!(text_of(rt_slice_text_bytes(s, 6, i64::MAX, 1)), "ab");
        // Clamped to 0..=byte_len(); negative offsets clamp to 0.
        assert_eq!(text_of(rt_slice_text_bytes(s, -5, 3, 1)), "\u{65e5}");
        assert_eq!(rt_string_len(rt_slice_text_bytes(s, 7, 99, 1)), 1);
        assert_eq!(rt_string_len(rt_slice_text_bytes(s, 5, 2, 1)), 0);
        // A cut inside a code point is copied RAW: the byte length is the
        // requested width and adjacent cuts reassemble the original bytes.
        let head = rt_slice_text_bytes(s, 0, 2, 1);
        let tail = rt_slice_text_bytes(s, 2, 8, 1);
        assert_eq!(rt_string_len(head), 2);
        assert_eq!(rt_string_len(tail), 6);
        assert_eq!(string_as_str(head), None);
        // `len()` of such a fragment counts lead bytes, like the C runtime's
        // `rt_string_char_count`; it is never the -1 "not text" answer.
        assert_eq!(rt_string_char_count(head), 1);
        // The bracket operator entry is untouched: code points.
        assert_eq!(text_of(rt_slice(s, 0, 2, 1)), "\u{65e5}\u{672c}");
        // A non-text receiver is `rt_slice`.
        let arr = rt_array_new(3);
        for v in [10, 20, 30] {
            rt_array_push(arr, RuntimeValue::from_int(v));
        }
        assert_eq!(rt_array_len(rt_slice_text_bytes(arr, 1, i64::MAX, 1)), 2);
    }
}

/// Two threads hammering `len()` / slice / find on ONE shared ASCII and ONE
/// shared non-ASCII string: the memoized ASCII flag is set with an atomic RMW,
/// so no thread ever observes a wrong length or a lost bit. (Concurrency is P0
/// — Opus review of PR #7892.)
#[cfg(test)]
mod text_len_memo_concurrency_tests {
    use super::*;

    #[test]
    fn two_threads_share_ascii_and_utf8_strings_without_losing_the_memo_bit() {
        let ascii_src = "x".repeat(257);
        let utf_src = "h\u{e9}llo w\u{f6}rld ".repeat(40); // 12 cps x 40 = 480 cps, 560 bytes
        let ascii = rt_string_new(ascii_src.as_ptr(), ascii_src.len() as u64).to_raw();
        let utf = rt_string_new(utf_src.as_ptr(), utf_src.len() as u64).to_raw();
        let needle_src = "w\u{f6}";
        let needle = rt_string_new(needle_src.as_ptr(), needle_src.len() as u64).to_raw();

        let workers: Vec<_> = (0..2)
            .map(|_| {
                std::thread::spawn(move || {
                    let a = RuntimeValue::from_raw(ascii);
                    let u = RuntimeValue::from_raw(utf);
                    let n = RuntimeValue::from_raw(needle);
                    for i in 0..20_000i64 {
                        assert_eq!(rt_string_char_count(a), 257);
                        assert_eq!(rt_len(a), 257);
                        assert_eq!(rt_string_char_count(u), 480);
                        assert_eq!(rt_len(u), 480);
                        assert_eq!(rt_string_len(u), 560);
                        let k = i % 400;
                        let expect_len = (k + 3).min(257) - k.min(257);
                        assert_eq!(rt_string_len(rt_slice(a, k, k + 3, 1)), expect_len);
                        assert_eq!(string_as_str(rt_slice(u, 12 * (i % 40), 12 * (i % 40) + 2, 1)), Some("h\u{e9}"));
                        assert_eq!(rt_string_find(u, n), 7);
                    }
                })
            })
            .collect();
        for w in workers {
            w.join().expect("worker panicked: concurrent len/slice/find disagreed");
        }
        // The memo bit is set exactly on the ASCII string and never on the UTF-8 one.
        unsafe {
            assert!(header_flag_is_set(RuntimeValue::from_raw(ascii).as_heap_ptr(), RT_STRING_FLAG_ASCII));
            assert!(!header_flag_is_set(RuntimeValue::from_raw(utf).as_heap_ptr(), RT_STRING_FLAG_ASCII));
        }
    }
}


#[cfg(test)]
mod string_to_int_single_char_fallback_tests {
    use super::*;

    fn s(src: &str) -> RuntimeValue {
        rt_string_new(src.as_ptr(), src.len() as u64)
    }

    // Bug row: jit_to_i32_returns_zero_and_leaks_mistagged_value_2026-08-26.
    // The interpreter arm (interpreter_method/string.rs, fixed 2026-08-26 in
    // 8d100a8aa81) returns the character CODEPOINT for a single non-numeric
    // character; `rt_string_to_int` is the JIT/native dispatch target for the
    // same `to_int`/`to_i64`/`to_i32`/`to_i16`/`to_i8` family and must
    // answer identically or per-character checksum loops degenerate under the
    // default JIT execution mode.
    #[test]
    fn single_non_numeric_char_yields_codepoint_not_zero() {
        assert_eq!(rt_string_to_int(s("h")), 104);
        assert_eq!(rt_string_to_int(s("e")), 101);
        assert_eq!(rt_string_to_int(s("z")), 122);
        assert_eq!(rt_string_to_int(s("한")), '한' as i64);
    }

    #[test]
    fn numeric_strings_still_parse_and_multi_char_non_numeric_is_zero() {
        assert_eq!(rt_string_to_int(s("42")), 42);
        assert_eq!(rt_string_to_int(s("  -7  ")), -7);
        assert_eq!(rt_string_to_int(s("ab")), 0);
        assert_eq!(rt_string_to_int(s("")), 0);
        assert_eq!(rt_string_to_int(s("5a")), 0);
    }
}

// Bug: native_build_hir_sigsegv_under_20g_cgroup_cuda_port_closure_2026-11-22.
// An object freed mid-scope through a path other than `rt_array_free` left a
// stale entry in the scope's object list. When the allocator handed that
// address to an object born while the scope was PAUSED (untracked, meant to be
// persistent), scope end freed the live object by registry membership.
#[cfg(test)]
mod transient_scope_stale_entry_tests {
    use super::*;

    /// Allocate with `alloc` while paused until an object lands on `addr`.
    /// Fails rather than skips when the allocator never reuses the address.
    fn alloc_at(addr: usize, alloc: impl Fn() -> RuntimeValue) -> RuntimeValue {
        let mut keep = Vec::new();
        for _ in 0..64 {
            let value = alloc();
            if value.as_heap_ptr() as usize == addr {
                return value;
            }
            keep.push(value);
        }
        panic!("allocator never reused the freed address {addr:#x}; test cannot observe the stale entry");
    }

    #[test]
    fn freed_string_address_reused_while_paused_survives_scope_end() {
        let text = "stale-entry-probe";
        assert!(rt_transient_array_scope_begin());
        let doomed = rt_string_new(text.as_ptr(), text.len() as u64);
        let addr = doomed.as_heap_ptr() as usize;
        assert_eq!(rt_string_free(doomed), 1);
        assert!(rt_transient_array_scope_pause());
        let survivor = alloc_at(addr, || rt_string_new(text.as_ptr(), text.len() as u64));
        assert!(rt_transient_array_scope_end());
        assert_eq!(survivor.heap_type(), Some(HeapObjectType::String), "persistent string freed by scope end");
        assert_eq!(rt_string_free(survivor), 1);
    }

    /// Todo 1125: a string a scope owned answers 0 at its creation, so the
    /// compiler's release after the scope end frees nothing, not even a
    /// kept string that took its address.
    #[test]
    fn string_made_in_a_scope_is_not_released_after_its_end() {
        let text = "scope-owned-text-probe";
        let free = rt_string_new(text.as_ptr(), text.len() as u64);
        assert_eq!(rt_string_unscoped(free), 1);
        assert!(rt_transient_array_scope_begin());
        let scoped = rt_string_new(text.as_ptr(), text.len() as u64);
        let owned = rt_string_unscoped(scoped);
        assert_eq!(owned, 0, "the scope owns it and frees it at its end");
        assert!(rt_transient_array_scope_end());
        // Whatever now sits at the address (the allocator may reuse it), the
        // creation-time answer refuses the release.
        let kept = rt_string_new(text.as_ptr(), text.len() as u64);
        assert_eq!(rt_string_release_fresh(kept, owned), 0);
        assert_eq!(kept.heap_type(), Some(HeapObjectType::String), "kept string freed");
        assert_eq!(rt_string_unscoped(RuntimeValue::from_int(3)), 0);
        assert_eq!(rt_string_release_fresh(free, 1), 1);
        assert_eq!(rt_string_free(kept), 1);
    }

    #[test]
    fn cross_thread_free_address_reused_while_paused_survives_scope_end() {
        let text = "cross-thread-stale-probe";
        assert!(rt_transient_array_scope_begin());
        let doomed = rt_string_new(text.as_ptr(), text.len() as u64);
        let addr = doomed.as_heap_ptr() as usize;
        let raw_bits = doomed.0;
        let handle = std::thread::spawn(move || {
            assert_eq!(rt_string_free(RuntimeValue(raw_bits)), 1);
        });
        handle.join().expect("worker thread freed string");
        assert!(rt_transient_array_scope_pause());
        // Cross-thread free must have queued `addr` and pause must have drained it:
        // zero stale entries remain in `scope.objects`, and `by_ptr` stays unambiguous.
        TRANSIENT_HEAP_SCOPE.with(|slot| {
            let mut slot = slot.borrow_mut();
            let scope = slot.as_mut().expect("active scope");
            assert!(!scope.owns_heap_ptr(addr as *mut HeapHeader));
            assert!(!scope.index_ambiguous);
            assert!(!scope.objects.iter().any(|o| o.is_heap() && o.as_heap_ptr() as usize == addr));
        });
        assert!(rt_transient_array_scope_end());
    }

    #[test]
    fn cross_thread_free_address_reused_survives_session_end() {
        let text = "cross-thread-session-probe";
        let session = rt_session_heap_begin();
        assert_ne!(session, 0);
        let doomed = rt_string_new(text.as_ptr(), text.len() as u64);
        let raw_bits = doomed.0;
        let handle = std::thread::spawn(move || {
            assert_eq!(rt_string_free(RuntimeValue(raw_bits)), 1);
        });
        handle.join().expect("worker thread freed session string");
        assert!(!session_heap_owns(doomed), "session must untrack cross-thread free");
        assert!(rt_session_heap_end(session));
    }

    #[test]
    fn borrowed_scope_slot_free_address_reused_while_paused_survives_scope_end() {
        let text = "borrowed-slot-stale-probe";
        assert!(rt_transient_array_scope_begin());
        let doomed = rt_string_new(text.as_ptr(), text.len() as u64);
        let addr = doomed.as_heap_ptr() as usize;
        TRANSIENT_HEAP_SCOPE.with(|slot| {
            let _borrow = slot.borrow();
            assert_eq!(rt_string_free(doomed), 1);
        });
        assert!(rt_transient_array_scope_pause());
        TRANSIENT_HEAP_SCOPE.with(|slot| {
            let mut slot = slot.borrow_mut();
            let scope = slot.as_mut().expect("active scope");
            assert!(!scope.owns_heap_ptr(addr as *mut HeapHeader));
            assert!(!scope.index_ambiguous);
            assert!(!scope.objects.iter().any(|o| o.is_heap() && o.as_heap_ptr() as usize == addr));
        });
        assert!(rt_transient_array_scope_end());
    }

    #[test]
    fn borrowed_session_slot_free_no_longer_owns_freed_object() {
        let text = "borrowed-session-stale-probe";
        let session = rt_session_heap_begin();
        assert_ne!(session, 0);
        let doomed = rt_string_new(text.as_ptr(), text.len() as u64);
        SESSION_HEAP.with(|slot| {
            let _borrow = slot.borrow();
            assert_eq!(rt_string_free(doomed), 1);
        });
        assert!(!session_heap_owns(doomed));
        assert!(rt_session_heap_end(session));
    }

    #[test]
    fn object_free_unregisters_and_untracks_from_scope() {
        use super::super::objects::{rt_object_free, rt_object_new};
        assert!(rt_transient_array_scope_begin());
        let doomed = rt_object_new(1, 2);
        let addr = doomed.as_heap_ptr() as usize;
        assert!(super::super::heap::is_registered_heap_ptr(addr as *mut HeapHeader));
        rt_object_free(doomed);
        assert!(!super::super::heap::is_registered_heap_ptr(addr as *mut HeapHeader));
        assert!(rt_transient_array_scope_pause());
        TRANSIENT_HEAP_SCOPE.with(|slot| {
            let mut slot = slot.borrow_mut();
            let scope = slot.as_mut().expect("active scope");
            assert!(!scope.owns_heap_ptr(addr as *mut HeapHeader));
            assert!(!scope.objects.iter().any(|o| o.is_heap() && o.as_heap_ptr() as usize == addr));
        });
        assert!(rt_transient_array_scope_end());
    }

    #[test]
    fn closure_free_unregisters_and_untracks_from_scope() {
        use super::super::objects::{rt_closure_free, rt_closure_new};
        assert!(rt_transient_array_scope_begin());
        let doomed = rt_closure_new(std::ptr::null(), 1);
        let addr = doomed.as_heap_ptr() as usize;
        assert!(super::super::heap::is_registered_heap_ptr(addr as *mut HeapHeader));
        rt_closure_free(doomed);
        assert!(!super::super::heap::is_registered_heap_ptr(addr as *mut HeapHeader));
        assert!(rt_transient_array_scope_pause());
        TRANSIENT_HEAP_SCOPE.with(|slot| {
            let mut slot = slot.borrow_mut();
            let scope = slot.as_mut().expect("active scope");
            assert!(!scope.owns_heap_ptr(addr as *mut HeapHeader));
            assert!(!scope.objects.iter().any(|o| o.is_heap() && o.as_heap_ptr() as usize == addr));
        });
        assert!(rt_transient_array_scope_end());
    }

    /// `take_owned_objects` returns exactly the live session objects in
    /// ascending address order, not the per-process-seeded hash-set order;
    /// session end frees them in that order. Freed-object bookkeeping is
    /// pinned by tests/session_heap_freed_object_bytes.rs (net bytes).
    #[test]
    fn take_owned_objects_returns_ascending_addresses() {
        let session = rt_session_heap_begin();
        assert_ne!(session, 0);
        let live: Vec<RuntimeValue> = (0..512).map(|_| rt_array_new(4)).collect();
        let taken = SESSION_HEAP.with(|slot| slot.borrow_mut().as_mut().unwrap().take_owned_objects());
        assert!(
            taken.windows(2).all(|pair| pair[0].to_raw() < pair[1].to_raw()),
            "session-end objects must come back in ascending address order"
        );
        let mut expected: Vec<u64> = live.iter().map(|value| value.to_raw()).collect();
        expected.sort_unstable();
        let got: Vec<u64> = taken.iter().map(|value| value.to_raw()).collect();
        assert_eq!(got, expected);
        free_transient_objects(&taken);
        assert!(rt_session_heap_end(session));
        assert!(!super::super::heap::is_registered_heap_ptr(live[0].as_heap_ptr()));
    }
}

#[cfg(test)]
mod rt_string_chars_tests {
    use super::*;

    fn raw_str(bytes: &[u8]) -> RuntimeValue {
        rt_string_new(bytes.as_ptr(), bytes.len() as u64)
    }

    fn chars_vec(value: RuntimeValue) -> Vec<String> {
        let arr = rt_string_chars(value);
        let len = rt_array_len(arr);
        (0..len)
            .map(|i| {
                let item = rt_array_get(arr, i);
                let item_len = rt_string_len(item) as usize;
                let item_data = rt_string_data(item);
                let slice = unsafe { std::slice::from_raw_parts(item_data, item_len) };
                std::str::from_utf8(slice).expect("rt_string_chars must emit valid UTF-8 chars").to_string()
            })
            .collect()
    }

    fn text_string(value: RuntimeValue) -> String {
        let len = rt_string_len(value) as usize;
        let data = rt_string_data(value);
        let slice = unsafe { std::slice::from_raw_parts(data, len) };
        std::str::from_utf8(slice).expect("expected valid UTF-8 text").to_string()
    }

    #[test]
    fn rt_string_chars_handles_empty_ascii_and_multibyte_utf8() {
        assert!(chars_vec(raw_str(b"")).is_empty());
        assert_eq!(chars_vec(raw_str(b"abc")), ["a", "b", "c"]);
        assert_eq!(chars_vec(raw_str("h\u{e9}llo".as_bytes())), ["h", "\u{e9}", "l", "l", "o"]);
        assert_eq!(chars_vec(raw_str("a\u{1F600}b".as_bytes())), ["a", "\u{1F600}", "b"]);
        assert_eq!(rt_array_len(rt_string_chars(RuntimeValue::NIL)), 0);
    }

    #[test]
    fn rt_string_chars_handles_mid_char_continuation_byte_from_slice() {
        // Exact TODO 705 reproducer: "héllo".slice(2, 3) yields raw byte [0xA9].
        let sliced = rt_slice_text_bytes(raw_str("h\u{e9}llo".as_bytes()), 2, 3, 1);
        assert_eq!(rt_string_len(sliced), 1);
        assert_eq!(chars_vec(sliced), ["\u{FFFD}"]);
        assert_eq!(chars_vec(raw_str(b"\xa9")), ["\u{FFFD}"]);
        assert_eq!(chars_vec(raw_str(b"\xa9\xa9")), ["\u{FFFD}", "\u{FFFD}"]);
    }

    #[test]
    fn rt_string_chars_handles_truncated_and_mixed_invalid_utf8() {
        assert_eq!(chars_vec(raw_str(b"\xc3")), ["\u{FFFD}"]);
        assert_eq!(chars_vec(raw_str(b"\xe2\x82")), ["\u{FFFD}"]);
        assert_eq!(chars_vec(raw_str(b"a\xc3\x28b")), ["a", "\u{FFFD}", "(", "b"]);
        assert_eq!(chars_vec(raw_str(b"\xf0\x9f\x98")), ["\u{FFFD}"]);
    }

    #[test]
    fn sibling_string_helpers_handle_invalid_utf8_slices_without_ub() {
        let mid_slice = rt_slice_text_bytes(raw_str("h\u{e9}llo".as_bytes()), 2, 3, 1);
        let mixed = raw_str(b"a\xc3\x28b");
        let empty = raw_str(b"");

        assert_eq!(text_string(rt_string_char_at(mid_slice, 0)), "\u{FFFD}");
        assert_eq!(text_string(rt_string_char_at(mid_slice, -1)), "\u{FFFD}");
        assert_eq!(rt_string_char_code_at(mid_slice, 0), '\u{FFFD}' as i64);
        assert_eq!(text_string(string_index_checked(mid_slice, 0).expect("index 0")), "\u{FFFD}");
        assert!(string_index_checked(mid_slice, 1).is_none());

        assert_eq!(rt_array_len(rt_string_split(mid_slice, empty)), 2);
        assert_eq!(rt_array_len(rt_string_split_limit(mixed, empty, 3)), 3);
        assert_eq!(rt_array_len(rt_string_lines(mid_slice)), 1);

        assert_eq!(text_string(rt_string_replace(mid_slice, empty, raw_str(b"x"))), "x\u{FFFD}x");
        assert_eq!(text_string(rt_string_replace(mixed, raw_str(b"\xc3"), raw_str(b"?"))), "a?(b");
        assert_eq!(text_string(rt_string_trim(raw_str(b" \xa9 "))), "\u{FFFD}");
        assert_eq!(text_string(rt_string_trim_start(raw_str(b" \xa9"))), "\u{FFFD}");
        assert_eq!(text_string(rt_string_trim_end(raw_str(b"\xa9 "))), "\u{FFFD}");
        assert_eq!(text_string(rt_string_to_upper(mixed)), "A\u{FFFD}(B");
        assert_eq!(text_string(rt_string_to_lower(raw_str(b"A\xa9B"))), "a\u{FFFD}b");

        assert_eq!(rt_string_to_int(mid_slice), '\u{FFFD}' as i64);
        assert_eq!(rt_string_to_int_lenient(raw_str(b" 42\xa9")), 42);
        assert!(rt_string_to_float(mid_slice).is_nil());
        assert!(rt_string_parse_int(mid_slice).is_nil());
        assert_eq!(rt_string_is_alpha(mid_slice), 0);

        let parts = rt_array_new(2);
        rt_array_push(parts, rt_slice_text_bytes(raw_str("h\u{e9}llo".as_bytes()), 0, 2, 1));
        rt_array_push(parts, rt_slice_text_bytes(raw_str("h\u{e9}llo".as_bytes()), 2, 6, 1));
        assert_eq!(text_string(rt_string_join(parts, empty)), "h\u{e9}llo");

        let idx_opt = rt_string_index_of(raw_str(b"a\xa9b"), mid_slice);
        assert_eq!(super::super::objects::rt_enum_payload(idx_opt).as_int(), 1);
    }

    #[test]
    fn rt_string_char_code_at_cursor_handles_sequential_interleaved_and_backward_utf8() {
        // ASCII prefix + 2-byte ('é' = 0xE9), 3-byte ('한' = 0xD55C), 4-byte ('😀' = 0x1F600)
        let mut s_a = String::from("ab");
        for _ in 0..400 {
            s_a.push('é');
            s_a.push('한');
            s_a.push('😀');
        }
        let s_b = "pre-\u{00e9}-\u{d55c}-\u{1f600}-tail";
        let rv_a = raw_str(s_a.as_bytes());
        let rv_b = raw_str(s_b.as_bytes());

        // Forward sequential scan interleaved with s_b tests 4-slot cursor hits and UTF-8 widths
        let expected_a: Vec<i64> = s_a.chars().map(|c| c as i64).collect();
        let expected_b: Vec<i64> = s_b.chars().map(|c| c as i64).collect();
        for i in 0..expected_a.len() {
            assert_eq!(rt_string_char_code_at(rv_a, i as i64), expected_a[i], "a[{i}]");
            if i < expected_b.len() {
                assert_eq!(rt_string_char_code_at(rv_b, i as i64), expected_b[i], "b[{i}]");
            }
        }
        // Backward jump resets safely instead of returning forward-cached codepoint
        assert_eq!(rt_string_char_code_at(rv_a, 2), 'é' as i64);
        assert_eq!(rt_string_char_code_at(rv_a, 3), '한' as i64);
        assert_eq!(rt_string_char_code_at(rv_a, 4), '😀' as i64);
        assert_eq!(rt_string_char_code_at(rv_a, 0), 'a' as i64);
        // Out-of-bounds indices return 0
        assert_eq!(rt_string_char_code_at(rv_a, expected_a.len() as i64), 0);
        assert_eq!(rt_string_char_code_at(rv_a, -1), 0);
    }
}

#[cfg(test)]
mod utf8_validation_tests {
    use super::*;

    #[test]
    fn byte_sliced_runtime_text_is_validated_not_unchecked() {
        // "héllo" byte-sliced inside the 2-byte é: [h, 0xC3]
        let full = "h\u{e9}llo";
        let v = unsafe { rt_string_new(full.as_ptr(), 2) };
        let p = v.as_heap_ptr() as *const RuntimeString;
        let s = unsafe { (*p).as_str() };
        assert_eq!(s, "h");
        assert_eq!(utf8_valid_prefix(&[0xA9]), "");
        assert_eq!(utf8_valid_prefix(full.as_bytes()), full);
        let owned = <String as crate::value::sffi_macros::FromRuntimeValue>::from_runtime_value(v);
        assert_eq!(owned.as_deref(), Some("h\u{fffd}"));
    }
}
