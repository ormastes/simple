//! Object types: Object, Closure, Enum and their SFFI functions.

use super::core::RuntimeValue;
use super::heap::{get_typed_ptr, get_typed_ptr_mut, HeapHeader, HeapObjectType};

// ============================================================================
// Heap-allocated object structures
// ============================================================================

/// A heap-allocated closure
#[repr(C)]
pub struct RuntimeClosure {
    pub header: HeapHeader,
    /// Pointer to the compiled function
    pub func_ptr: *const u8,
    /// Number of captured variables
    pub capture_count: u32,
    /// Reserved for alignment
    pub reserved: u32,
    // Followed by captured RuntimeValue elements
}

impl RuntimeClosure {
    /// Get the captured values as a slice
    ///
    /// # Safety
    /// The caller must ensure the RuntimeClosure was properly allocated.
    pub unsafe fn captures(&self) -> &[RuntimeValue] {
        let data_ptr = (self as *const Self).add(1) as *const RuntimeValue;
        std::slice::from_raw_parts(data_ptr, self.capture_count as usize)
    }

    /// Get the captured values as a mutable slice
    ///
    /// # Safety
    /// The caller must ensure the RuntimeClosure was properly allocated.
    pub unsafe fn captures_mut(&mut self) -> &mut [RuntimeValue] {
        let data_ptr = (self as *mut Self).add(1) as *mut RuntimeValue;
        std::slice::from_raw_parts_mut(data_ptr, self.capture_count as usize)
    }
}

/// A heap-allocated object (class/struct instance)
#[repr(C)]
pub struct RuntimeObject {
    pub header: HeapHeader,
    /// Class ID (index into class metadata table)
    pub class_id: u32,
    /// Number of fields
    pub field_count: u32,
    // Followed by field RuntimeValue elements (indexed by field order)
}

impl RuntimeObject {
    /// Get the fields as a slice
    ///
    /// # Safety
    /// The caller must ensure the RuntimeObject was properly allocated.
    pub unsafe fn fields(&self) -> &[RuntimeValue] {
        let data_ptr = (self as *const Self).add(1) as *const RuntimeValue;
        std::slice::from_raw_parts(data_ptr, self.field_count as usize)
    }

    /// Get the fields as a mutable slice
    ///
    /// # Safety
    /// The caller must ensure the RuntimeObject was properly allocated.
    pub unsafe fn fields_mut(&mut self) -> &mut [RuntimeValue] {
        let data_ptr = (self as *mut Self).add(1) as *mut RuntimeValue;
        std::slice::from_raw_parts_mut(data_ptr, self.field_count as usize)
    }
}

/// A heap-allocated enum variant
#[repr(C)]
pub struct RuntimeEnum {
    pub header: HeapHeader,
    /// Enum type ID
    pub enum_id: u32,
    /// Variant discriminant
    pub discriminant: u32,
    /// Payload (NIL if no payload)
    pub payload: RuntimeValue,
}

// ============================================================================
// Object SFFI functions
// ============================================================================

/// Allocate a new object with the given number of fields
#[no_mangle]
pub extern "C" fn rt_object_new(class_id: u32, field_count: u32) -> RuntimeValue {
    let size = std::mem::size_of::<RuntimeObject>() + field_count as usize * std::mem::size_of::<RuntimeValue>();
    let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc_zeroed("object", layout) as *mut RuntimeObject;

        (*ptr).header = HeapHeader::new(HeapObjectType::Object, size as u32);
        (*ptr).class_id = class_id;
        (*ptr).field_count = field_count;

        // Initialize all fields to NIL
        let fields = (*ptr).fields_mut();
        for field in fields {
            *field = RuntimeValue::NIL;
        }

        super::collections::track_transient_heap(RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader))
    }
}

/// Get a field from an object by index
#[no_mangle]
pub extern "C" fn rt_object_field_get(object: RuntimeValue, field_index: u32) -> RuntimeValue {
    let Some(obj) = get_typed_ptr::<RuntimeObject>(object, HeapObjectType::Object) else {
        return RuntimeValue::NIL;
    };
    unsafe {
        if field_index >= (*obj).field_count {
            return RuntimeValue::NIL;
        }
        (*obj).fields()[field_index as usize]
    }
}

/// Set a field on an object by index
#[no_mangle]
pub extern "C" fn rt_object_field_set(object: RuntimeValue, field_index: u32, value: RuntimeValue) -> bool {
    let Some(obj) = get_typed_ptr_mut::<RuntimeObject>(object, HeapObjectType::Object) else {
        return false;
    };
    unsafe {
        if field_index >= (*obj).field_count {
            return false;
        }
        (*obj).fields_mut()[field_index as usize] = value;
        true
    }
}

/// Get the class ID of an object
#[no_mangle]
pub extern "C" fn rt_object_class_id(object: RuntimeValue) -> i64 {
    get_typed_ptr::<RuntimeObject>(object, HeapObjectType::Object).map_or(-1, |p| unsafe { (*p).class_id as i64 })
}

/// Get the field count of an object
#[no_mangle]
pub extern "C" fn rt_object_field_count(object: RuntimeValue) -> i64 {
    get_typed_ptr::<RuntimeObject>(object, HeapObjectType::Object).map_or(-1, |p| unsafe { (*p).field_count as i64 })
}

/// Free a heap-allocated object.
#[no_mangle]
pub extern "C" fn rt_object_free(object: RuntimeValue) {
    let Some(ptr) = get_typed_ptr_mut::<RuntimeObject>(object, HeapObjectType::Object) else {
        return;
    };
    if !super::heap::unregister_heap_ptr_checked(ptr as *mut HeapHeader) {
        return;
    }
    unsafe {
        let size =
            std::mem::size_of::<RuntimeObject>() + (*ptr).field_count as usize * std::mem::size_of::<RuntimeValue>();
        let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
}

// ============================================================================
// Closure SFFI functions
// ============================================================================

/// Allocate a new closure with the given function pointer and captures
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_closure_new(func_ptr: *const u8, capture_count: u32) -> RuntimeValue {
    let size = std::mem::size_of::<RuntimeClosure>() + capture_count as usize * std::mem::size_of::<RuntimeValue>();
    let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc_zeroed("closure", layout) as *mut RuntimeClosure;

        (*ptr).header = HeapHeader::new(HeapObjectType::Closure, size as u32);
        (*ptr).func_ptr = func_ptr;
        (*ptr).capture_count = capture_count;
        (*ptr).reserved = 0;

        super::collections::track_transient_heap(RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader))
    }
}

/// Called by the hosted JIT for an immediately initialized, unpublished array
/// literal. The real length check also rejects a failed literal construction.
///
/// # Safety
/// The caller must own exclusive access to the incoming literal for this call.
pub unsafe extern "C" fn jit_literal_index_reader(array: RuntimeValue, len: i64) -> RuntimeValue {
    use super::collections::{rt_transient_array_scope_state_v1, RuntimeArray};
    if !(0..=32).contains(&len) || rt_transient_array_scope_state_v1() == 2 {
        return RuntimeValue::NIL;
    }
    let Some(array) = super::heap::get_typed_ptr_packed::<RuntimeArray>(array, HeapObjectType::Array) else {
        return RuntimeValue::NIL;
    };
    // The JIT proved this literal is private until this call. No references
    // into its backing store leave here; later writes cannot affect the reader.
    let array = unsafe { &*array };
    if array.len != len as u64 || array.is_byte_packed() || array.is_u64_packed() {
        return RuntimeValue::NIL;
    }
    let slots = unsafe { array.as_slice() };
    if slots.iter().any(|slot| !slot.is_int()) { return RuntimeValue::NIL; }
    let closure = rt_closure_new(literal_index_entry as *const u8, (len + 1) as u32);
    if !closure.is_nil() {
        rt_closure_set_capture(closure, 0, RuntimeValue::from_int(len));
        for (i, value) in slots.iter().enumerate() {
            rt_closure_set_capture(closure, i as u32 + 1, *value);
        }
    }
    closure
}

extern "C" fn literal_index_entry(closure: RuntimeValue, boxed_index: RuntimeValue) -> RuntimeValue {
    let len = rt_closure_get_capture(closure, 0).as_int();
    let index = super::rt_value_unbox_int(boxed_index);
    let normalized = if index < 0 { index + len } else { index };
    if normalized < 0 || normalized >= len {
        super::collections::report_index_oob(index, len);
    }
    rt_closure_get_capture(closure, normalized as u32 + 1)
}

/// Construct a closure whose compiled entry proves the text argument is only read.
#[no_mangle]
pub extern "C" fn rt_closure_new_text_borrow(func_ptr: *const u8, capture_count: u32, word: i64) -> RuntimeValue {
    let value = rt_closure_new(func_ptr, capture_count);
    if let Some(closure) = get_typed_ptr_mut::<RuntimeClosure>(value, HeapObjectType::Closure) {
        unsafe { (*closure).reserved = (word as u32) << 16 };
    }
    value
}

/// Query before the call, while its closure is live. The requested word includes
/// the complete arity and one position, so extra and missing arguments refuse.
#[no_mangle]
pub extern "C" fn rt_closure_borrows_text(closure: RuntimeValue, requested: i64) -> i64 {
    let Some(ptr) = get_typed_ptr::<RuntimeClosure>(closure, HeapObjectType::Closure) else { return 0; };
    let word = unsafe { ((*ptr).reserved >> 16) as i64 };
    let mask = (1 << CLOSURE_FACTS_ARITY_SHIFT) - 1;
    i64::from(word & !mask == requested & !mask && word & requested & mask != 0)
}

/// Set a captured variable in a closure
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_closure_set_capture(closure: RuntimeValue, index: u32, value: RuntimeValue) -> bool {
    let Some(clos) = get_typed_ptr_mut::<RuntimeClosure>(closure, HeapObjectType::Closure) else {
        return false;
    };
    unsafe {
        if index >= (*clos).capture_count {
            return false;
        }
        (*clos).captures_mut()[index as usize] = value;
        true
    }
}

/// Get a captured variable from a closure
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_closure_get_capture(closure: RuntimeValue, index: u32) -> RuntimeValue {
    let Some(clos) = get_typed_ptr::<RuntimeClosure>(closure, HeapObjectType::Closure) else {
        return RuntimeValue::NIL;
    };
    unsafe {
        if index >= (*clos).capture_count {
            return RuntimeValue::NIL;
        }
        (*clos).captures()[index as usize]
    }
}

/// Get the function pointer from a closure
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_closure_func_ptr(closure: RuntimeValue) -> *const u8 {
    get_typed_ptr::<RuntimeClosure>(closure, HeapObjectType::Closure)
        .map_or(std::ptr::null(), |p| unsafe { (*p).func_ptr })
}

/// Todo 1124: record what the closure's entry does with the `f64` boxes that
/// cross it (the compiler's `LambdaBoundaryFacts`, encoded in 16 bits), so a
/// call site in ANY function -- not only the one that created the closure --
/// can free a box the entry provably consumed or answered fresh. Written once
/// by the creating code, right after `rt_closure_new`; 0 (the default) means
/// "nothing known" and frees nothing. Answers 1 when stored.
#[no_mangle]
pub extern "C" fn rt_closure_set_boundary_facts(closure: RuntimeValue, facts: i64) -> i64 {
    let Some(clos) = get_typed_ptr_mut::<RuntimeClosure>(closure, HeapObjectType::Closure) else {
        return 0;
    };
    unsafe {
        (*clos).reserved = ((*clos).reserved & 0xFFFF_0000) | (facts as u32 & 0xFFFF);
    }
    1
}

/// The facts word `rt_closure_set_boundary_facts` stored; 0 for a closure
/// without facts or a value that is not a closure.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_closure_boundary_facts(closure: RuntimeValue) -> i64 {
    get_typed_ptr::<RuntimeClosure>(closure, HeapObjectType::Closure).map_or(0, |p| unsafe { ((*p).reserved & 0xFFFF) as i64 })
}

/// Layout of the boundary-facts word (the compiler's
/// `mir::LambdaBoundaryFacts::encode` builds it from these): bit `i` =
/// parameter `i` consumed, bits 11..=14 = arity + 1, bit 15 = fresh result.
pub const CLOSURE_FACTS_ARITY_SHIFT: u32 = 11;
pub const CLOSURE_FACTS_ARITY_MASK: i64 = 0xF << CLOSURE_FACTS_ARITY_SHIFT;
pub const CLOSURE_FACTS_FRESH_RESULT_BIT: i64 = 1 << 15;

/// Todo 1124: the facts of `closure` for a call with `arity` arguments, as a
/// RUNTIME caller (`rt_array_map`, `rt_array_reduce`, ...) reads them: what
/// it may free around the call. A closure without facts, or with facts for
/// another arity, answers "nothing".
#[derive(Clone, Copy)]
pub(crate) struct ClosureCallFacts(i64);

impl ClosureCallFacts {
    pub(crate) fn of(closure: RuntimeValue, arity: usize) -> Self {
        let word = rt_closure_boundary_facts(closure);
        let valid = word & CLOSURE_FACTS_ARITY_MASK == (arity as i64 + 1) << CLOSURE_FACTS_ARITY_SHIFT;
        Self(if valid { word } else { 0 })
    }

    /// The box passed as parameter `param` never outlives the call.
    pub(crate) fn consumes(self, param: usize) -> bool {
        self.0 & (1 << param) != 0
    }

    /// Every result the closure answers is a box nothing else holds.
    pub(crate) fn fresh_result(self) -> bool {
        self.0 & CLOSURE_FACTS_FRESH_RESULT_BIT != 0
    }
}

/// Todo 1124: 1 when `closure` -- called right after `rt_closure_new` -- is
/// owned by no transient scope or session, so nothing but the compiler's
/// block-end `rt_closure_release_fresh` can free it. The compiler releases
/// only a closure whose creation answered 1: a scope-owned closure may be
/// freed by its scope's end mid-block and its address reused by another
/// object, which a release-time check cannot tell apart.
#[no_mangle]
pub extern "C" fn rt_closure_unscoped(closure: RuntimeValue) -> i64 {
    let is_closure = get_typed_ptr::<RuntimeClosure>(closure, HeapObjectType::Closure).is_some();
    i64::from(is_closure && !super::collections::transient_or_session_heap_live())
}

/// Todo 1124: free a closure object the compiler proved dead (built by a
/// `ClosureCreate` whose value is only ever called, never stored, passed or
/// returned) and whose creation `rt_closure_unscoped` answered 1. Refuses (0)
/// anything but a registered closure, a closure while a transient scope or
/// session owns allocations, and a pinned closure (its consumer frees it).
/// Captured values are not freed.
#[no_mangle]
pub extern "C" fn rt_closure_release_fresh(closure: RuntimeValue) -> i64 {
    let Some(ptr) = get_typed_ptr_mut::<RuntimeClosure>(closure, HeapObjectType::Closure) else {
        return 0;
    };
    if super::collections::transient_or_session_heap_live() {
        return 0;
    }
    if PINNED_OBJECTS.load(std::sync::atomic::Ordering::Acquire) != 0
        && heap_pins().entries.contains_key(&(ptr as usize))
    {
        return 0;
    }
    if !super::heap::unregister_heap_ptr_checked_typed(ptr as *mut HeapHeader, HeapObjectType::Closure) {
        return 0;
    }
    unsafe {
        let size =
            std::mem::size_of::<RuntimeClosure>() + (*ptr).capture_count as usize * std::mem::size_of::<RuntimeValue>();
        let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
    1
}

/// Free a heap-allocated closure.
#[no_mangle]
pub extern "C" fn rt_closure_free(closure: RuntimeValue) {
    let Some(ptr) = get_typed_ptr_mut::<RuntimeClosure>(closure, HeapObjectType::Closure) else {
        return;
    };
    if !super::heap::unregister_heap_ptr_checked(ptr as *mut HeapHeader) {
        return;
    }
    unsafe {
        let size =
            std::mem::size_of::<RuntimeClosure>() + (*ptr).capture_count as usize * std::mem::size_of::<RuntimeValue>();
        let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
}

// ============================================================================
// Heap pins (closure pins: twin of runtime_native.c RtCoreClosurePin)
// ============================================================================

/// A consumer that uses an object LATER pins it and drops the pin exactly once:
/// the PoolState v1 task queue (runtime_pool.c) pins closures through
/// `rt_closure_retain` / `rt_closure_release`, an isolated thread (executor.rs)
/// pins its closure and the copies of its arguments. A scope end marks a pinned
/// object orphaned instead of freeing it (`heap_pin_defer_free`), and the
/// release that drops the last pin of an orphan frees it. Objects a pinned
/// closure captured are not pinned.
struct HeapPin {
    pins: i64,
    orphaned: bool,
}

struct HeapPins {
    entries: std::collections::BTreeMap<usize, HeapPin>,
    retains: i64,
    releases: i64,
}

static HEAP_PINS: std::sync::Mutex<HeapPins> = std::sync::Mutex::new(HeapPins {
    entries: std::collections::BTreeMap::new(),
    retains: 0,
    releases: 0,
});

/// Entries in `HEAP_PINS` and how many are orphaned (both written under its
/// lock), so frees with nothing pinned or orphaned take no lock.
static PINNED_OBJECTS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static ORPHANED_OBJECTS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

fn heap_pins() -> std::sync::MutexGuard<'static, HeapPins> {
    HEAP_PINS.lock().unwrap_or_else(|e| e.into_inner())
}

/// Scope end: true when `addr` is pinned; it is then orphaned and must NOT be
/// freed by the caller.
pub(crate) fn heap_pin_defer_free(addr: usize) -> bool {
    let mut table = heap_pins();
    let Some(entry) = table.entries.get_mut(&addr) else {
        return false;
    };
    if !std::mem::replace(&mut entry.orphaned, true) {
        ORPHANED_OBJECTS.fetch_add(1, std::sync::atomic::Ordering::AcqRel);
    }
    true
}

/// A scope ended while an object of it was pinned: the last unpin frees it.
pub(crate) fn heap_orphans_live() -> bool {
    ORPHANED_OBJECTS.load(std::sync::atomic::Ordering::Acquire) != 0
}

/// The addresses pinned now; None when nothing is.
pub(crate) fn heap_pinned_addrs() -> Option<std::collections::BTreeSet<usize>> {
    if PINNED_OBJECTS.load(std::sync::atomic::Ordering::Acquire) == 0 {
        return None;
    }
    Some(heap_pins().entries.keys().copied().collect())
}

/// Clear the orphan mark of `addr`: its last pin no longer frees it. True when
/// it was orphaned. Also called for every object freed explicitly, whose
/// address may be reused before the pin is released.
pub(crate) fn heap_pin_unorphan(addr: usize) -> bool {
    if ORPHANED_OBJECTS.load(std::sync::atomic::Ordering::Acquire) == 0 {
        return false;
    }
    let mut table = heap_pins();
    let Some(entry) = table.entries.get_mut(&addr) else {
        return false;
    };
    let orphaned = std::mem::replace(&mut entry.orphaned, false);
    if orphaned {
        ORPHANED_OBJECTS.fetch_sub(1, std::sync::atomic::Ordering::AcqRel);
    }
    orphaned
}

/// Pin a heap object the caller knows to be live.
pub(crate) fn heap_pin(value: RuntimeValue) {
    let mut table = heap_pins();
    let entry = table.entries.entry(value.as_heap_ptr() as usize);
    entry
        .or_insert(HeapPin {
            pins: 0,
            orphaned: false,
        })
        .pins += 1;
    PINNED_OBJECTS.store(table.entries.len(), std::sync::atomic::Ordering::Release);
}

/// Drop one pin; the last pin of an orphan frees it. False = no pin held
/// (never a double free).
pub(crate) fn heap_unpin(value: RuntimeValue) -> bool {
    let addr = value.as_heap_ptr() as usize;
    let orphaned = {
        let mut table = heap_pins();
        let Some(entry) = table.entries.get_mut(&addr) else {
            return false;
        };
        entry.pins -= 1;
        if entry.pins != 0 {
            return true;
        }
        let orphaned = entry.orphaned;
        table.entries.remove(&addr);
        PINNED_OBJECTS.store(table.entries.len(), std::sync::atomic::Ordering::Release);
        if orphaned {
            ORPHANED_OBJECTS.fetch_sub(1, std::sync::atomic::Ordering::AcqRel);
        }
        orphaned
    };
    if orphaned {
        super::collections::free_transient_heap(value);
    }
    true
}

/// Pin a closure for a deferred consumer. 1 = pinned; 0 = not a closure.
#[no_mangle]
pub extern "C" fn rt_closure_retain(closure: RuntimeValue) -> i64 {
    if get_typed_ptr::<RuntimeClosure>(closure, HeapObjectType::Closure).is_none() {
        return 0;
    }
    heap_pin(closure);
    heap_pins().retains += 1;
    1
}

/// Drop one pin taken by `rt_closure_retain`; the last pin of a closure whose
/// scope already ended frees it. 1 = a pin was dropped; 0 = no pin held
/// (never a double free).
#[no_mangle]
pub extern "C" fn rt_closure_release(closure: RuntimeValue) -> i64 {
    if !closure.is_heap() || !heap_unpin(closure) {
        return 0;
    }
    heap_pins().releases += 1;
    1
}

/// Test hook (not runtime ABI): (closure retains, closure releases, live pinned
/// objects of any kind).
pub fn closure_pin_stats() -> (i64, i64, i64) {
    let table = heap_pins();
    (table.retains, table.releases, table.entries.len() as i64)
}

// ============================================================================
// Enum SFFI functions
// ============================================================================

/// The single seed definition of an enum variant's runtime discriminant.
///
/// Builtin `Result`/`Option` variants use the POSITIONAL convention shared with
/// the pure-Simple compiler and the C runtime (`Ok=0, Err=1`, `Some=0, None=1`),
/// so values cross the two toolchains without re-encoding. Other variant names
/// keep a name-derived tag (the seed lowers by name and has no positional index
/// at every site); it is kept out of the positional slots 0/1 so it can never
/// alias `Err`/`None`. See
/// doc/08_tracking/bug/enum_discriminant_convention_split_hashed_seed_vs_positional_pure_simple_2026-08-08.md.
/// Per-variant-name positional discriminant registry (lockless DashMap).
///
/// Pure-Simple and the C runtime use the declaration index as the enum
/// discriminant. Seed sites that only know a variant name resolve it here:
/// every registered enum declaring `name` at the same index makes that index
/// the discriminant. The first answer for a name is pinned so that a later,
/// conflicting registration can never make construction and match disagree
/// inside one process; a name declared at different indexes before its first
/// use is ambiguous and keeps the legacy name-derived tag.
mod positional_registry {
    use dashmap::DashMap;
    use std::sync::OnceLock;

    #[derive(Clone, Copy)]
    enum Slot {
        Index(u32),
        Ambiguous,
    }

    fn slots() -> &'static DashMap<String, Slot> {
        static SLOTS: OnceLock<DashMap<String, Slot>> = OnceLock::new();
        SLOTS.get_or_init(DashMap::new)
    }

    fn pinned() -> &'static DashMap<String, Slot> {
        static PINNED: OnceLock<DashMap<String, Slot>> = OnceLock::new();
        PINNED.get_or_init(DashMap::new)
    }

    pub fn register<'a>(variants: impl IntoIterator<Item = &'a str>) {
        for (index, name) in variants.into_iter().enumerate() {
            let index = index as u32;
            slots()
                .entry(name.to_string())
                .and_modify(|slot| {
                    if let Slot::Index(existing) = *slot {
                        if existing != index {
                            *slot = Slot::Ambiguous;
                            // A conflict arriving after the name was already
                            // answered positionally cannot be undone: fail loud
                            // instead of letting seed and pure-Simple disagree.
                            if let Some(p) = pinned().get(name) {
                                if let Slot::Index(pinned_index) = *p {
                                    eprintln!(
                                        "simple: enum variant `{name}` declared at index {index} after it was \
                                         already resolved positionally to {pinned_index}; discriminant is \
                                         registration-order dependent (see #6953)"
                                    );
                                }
                            }
                        }
                    }
                })
                .or_insert(Slot::Index(index));
        }
    }

    pub fn lookup(name: &str) -> Option<u32> {
        if let Some(slot) = pinned().get(name) {
            return match *slot {
                Slot::Index(index) => Some(index),
                Slot::Ambiguous => None,
            };
        }
        // Unregistered names are not pinned: the declaration may still arrive.
        let slot = *slots().get(name)?;
        let slot = *pinned().entry(name.to_string()).or_insert(slot);
        match slot {
            Slot::Index(index) => Some(index),
            Slot::Ambiguous => None,
        }
    }
}

/// Owner-correct discriminant (#6953): `variant`'s index in ITS OWN enum's
/// declared variant list, or `None` when that enum does not declare it.
///
/// This is a pure function of one declaration, so every compile site, worker
/// process and cached object agrees on it regardless of which other enums
/// declare the same variant name or in what order they were registered. Every
/// compiler site that can resolve the owning enum must use this rather than
/// the name-only `hash_variant_discriminant`. Builtins agree with the fixed
/// ABI: `Option` declares `[Some, None]` and `Result` `[Ok, Err]`.
pub fn declared_variant_discriminant<'a>(
    declared_variants: impl IntoIterator<Item = &'a str>,
    variant: &str,
) -> Option<u32> {
    declared_variants
        .into_iter()
        .position(|name| name == variant)
        .map(|index| index as u32)
}

/// Register an enum declaration's variants in declaration order so that
/// `hash_variant_discriminant` yields the positional (pure-Simple) index.
pub fn register_enum_variants<'a>(variants: impl IntoIterator<Item = &'a str>) {
    positional_registry::register(variants);
}

pub fn hash_variant_discriminant(variant_name: &str) -> u32 {
    match variant_name {
        "Ok" | "Some" => return 0,
        "Err" | "None" => return 1,
        _ => {}
    }
    if let Some(index) = positional_registry::lookup(variant_name) {
        return index;
    }
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};
    let mut hasher = DefaultHasher::new();
    variant_name.hash(&mut hasher);
    let tag = (hasher.finish() & 0xFFFFFFFF) as u32;
    if tag < 2 {
        tag + 2
    } else {
        tag
    }
}

pub(crate) const RESULT_ENUM_ID: u32 = 0;
pub(crate) const OPTION_ENUM_ID: u32 = 1;

/// Result's runtime enum id: 0 from compiled code, 2 from the C runtime's
/// `rt_result_ok`/`rt_result_err`. A user enum's declared index is 0/1 for its
/// first two variants (#6953), so Ok/Err may only be read under these ids.
pub(crate) fn is_result_enum_id(enum_id: u32) -> bool {
    enum_id == RESULT_ENUM_ID || enum_id == 2
}

pub(crate) fn rt_option_none() -> RuntimeValue {
    rt_enum_new(OPTION_ENUM_ID, hash_variant_discriminant("None"), RuntimeValue::NIL)
}

pub(crate) fn rt_option_some(payload: RuntimeValue) -> RuntimeValue {
    rt_enum_new(OPTION_ENUM_ID, hash_variant_discriminant("Some"), payload)
}

/// Record `Enum::Variant` display text for compiled (JIT/native) enum values.
/// Codegen emits this next to each user-enum construction; `name` points at
/// static module data. First registration wins, so the hot path is one lookup.
#[no_mangle]
pub extern "C" fn rt_enum_register_name(enum_id: u32, discriminant: u32, name_ptr: *const u8, name_len: i64, arity: i64) {
    if name_ptr.is_null() || name_len <= 0 || enum_display_names().contains_key(&(enum_id, discriminant)) {
        return;
    }
    // SAFETY: codegen passes a pointer/length pair into immutable module data.
    let bytes = unsafe { std::slice::from_raw_parts(name_ptr, name_len as usize) };
    if let Ok(name) = std::str::from_utf8(bytes) {
        enum_display_names()
            .entry((enum_id, discriminant))
            .or_insert_with(|| (std::sync::Arc::from(name), arity.max(0) as u32));
    }
}

/// Compiler-generated user-enum render function (`__enum_to_text_*`): enum
/// handle in, text out (`Shape::Circle(2.0)`).
pub type EnumRenderFn = extern "C" fn(i64) -> i64;

const ENUM_RENDER_SLOTS: usize = 1024;

/// Lockless write-once table of enum render functions, keyed by enum id
/// (twin of `rt_enum_render_slots` in src/runtime/runtime_native.c): a slot's
/// key (`enum_id + 1`, 0 = empty) is claimed by CAS, its function published by
/// a release CAS; first registration wins.
struct EnumRenderSlot {
    key: std::sync::atomic::AtomicU64,
    render: std::sync::atomic::AtomicUsize,
}

static ENUM_RENDER_TABLE: [EnumRenderSlot; ENUM_RENDER_SLOTS] = {
    #[allow(clippy::declare_interior_mutable_const)]
    const EMPTY: EnumRenderSlot =
        EnumRenderSlot { key: std::sync::atomic::AtomicU64::new(0), render: std::sync::atomic::AtomicUsize::new(0) };
    [EMPTY; ENUM_RENDER_SLOTS]
};

fn enum_render_slot(enum_id: u32, claim: bool) -> Option<&'static EnumRenderSlot> {
    render_slot(&ENUM_RENDER_TABLE, enum_id as u64 + 1, claim)
}

fn render_slot(table: &'static [EnumRenderSlot], key: u64, claim: bool) -> Option<&'static EnumRenderSlot> {
    use std::sync::atomic::Ordering;
    let h = key.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    for i in 0..table.len() as u64 {
        let slot = &table[(h.wrapping_add(i) as usize) & (table.len() - 1)];
        let cur = slot.key.load(Ordering::Acquire);
        if cur == key {
            return Some(slot);
        }
        if cur == 0 {
            if !claim {
                return None;
            }
            match slot.key.compare_exchange(0, key, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => return Some(slot),
                Err(found) if found == key => return Some(slot),
                Err(_) => {}
            }
        }
    }
    None
}

/// Register enum `enum_id`'s render function. Codegen emits this at the cold
/// render sites (an aggregate about to be rendered by `rt_to_string`), never
/// next to `rt_enum_new`. The id is shared by every instantiation of a
/// generic enum, so codegen registers only the instantiation-free function.
/// Same signature as the C runtime's `rt_enum_register_renderer`.
#[no_mangle]
pub extern "C" fn rt_enum_register_renderer(enum_id: u32, render: i64) {
    use std::sync::atomic::Ordering;
    if render == 0 {
        return;
    }
    if let Some(slot) = enum_render_slot(enum_id, false) {
        if slot.render.load(Ordering::Acquire) != 0 {
            return;
        }
    }
    if let Some(slot) = enum_render_slot(enum_id, true) {
        let _ = slot.render.compare_exchange(0, render as usize, Ordering::Release, Ordering::Relaxed);
    }
}

/// The registered render function of `enum_id`, if any.
pub fn enum_renderer(enum_id: u32) -> Option<EnumRenderFn> {
    let raw = enum_render_slot(enum_id, false)?.render.load(std::sync::atomic::Ordering::Acquire);
    if raw == 0 {
        return None;
    }
    // SAFETY: only `rt_enum_register_renderer` stores non-zero values, each the
    // address of a compiler-generated `extern "C" fn(i64) -> i64`.
    Some(unsafe { std::mem::transmute::<usize, EnumRenderFn>(raw) })
}

/// A record render function: `(record word, render depth) -> tagged text`.
pub type StructRenderFn = extern "C" fn(i64, i64) -> i64;

const STRUCT_RENDER_SLOTS: usize = 4096;

/// Lockless write-once table of record render functions, keyed by render id + 1,
/// or by type number + 1 for blocks not registered themselves (twin of `rt_struct_render_slots` in src/runtime/runtime_native.c).
static STRUCT_RENDER_TABLE: [EnumRenderSlot; STRUCT_RENDER_SLOTS] = {
    #[allow(clippy::declare_interior_mutable_const)]
    const EMPTY: EnumRenderSlot =
        EnumRenderSlot { key: std::sync::atomic::AtomicU64::new(0), render: std::sync::atomic::AtomicUsize::new(0) };
    [EMPTY; STRUCT_RENDER_SLOTS]
};
static STRUCT_RENDERER_EVER_USED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

unsafe extern "C" {
    fn spl_struct_type_note_render_v1(value: i64, render_id: i64) -> i64;
    fn spl_struct_type_render_id_v1(value: i64) -> i64;
    fn rt_struct_type_id(value: i64) -> i64;
}

thread_local! {
    static STRUCT_RENDER_DEPTH: std::cell::Cell<i64> = const { std::cell::Cell::new(0) };
}

/// Stored for a type number that several functions claim: not a text, so the
/// value prints as if it had no function.
extern "C" fn struct_render_shared(_word: i64, _depth: i64) -> i64 {
    RuntimeValue::NIL.to_raw() as i64
}

fn publish_struct_renderer(id: u64, render: usize, by_type_number: bool) {
    use std::sync::atomic::Ordering;
    let shared = struct_render_shared as *const () as usize;
    let Some(slot) = render_slot(&STRUCT_RENDER_TABLE, id + 1, true) else {
        return;
    };
    if let Err(current) = slot.render.compare_exchange(0, render, Ordering::Release, Ordering::Acquire) {
        if by_type_number && current != render && current != shared {
            slot.render.store(shared, Ordering::Release);
        }
    }
}

/// Register the record `value` points to and the render function of its type
/// before the record crosses into dynamic `any`. The first function of a type
/// wins. Same signature as the C runtime's `rt_struct_register_any_renderer`.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_struct_register_any_renderer(value: i64, type_id: i64, render: i64) {
    use std::sync::atomic::Ordering;
    let render_id = type_id as u64 & 0x00FF_FFFF_FFFF_FFFF;
    if render == 0 || render_id == 0 {
        return;
    }
    // SAFETY: the helper only compares the word with its pointer table.
    let type_number = unsafe { spl_struct_type_note_render_v1(value, render_id as i64) };
    if type_number < 0 {
        return;
    }
    publish_struct_renderer(render_id, render as usize, false);
    if type_number != 0 && type_number as u64 != render_id {
        publish_struct_renderer(type_number as u64, render as usize, true);
    }
    STRUCT_RENDERER_EVER_USED.store(true, Ordering::Release);
}

/// Text of a record registered by `rt_struct_register_any_renderer`, or `None`
/// for every other word. Accepts the untagged pointer native code stores in an
/// `any` slot as well as the heap-tagged one, like the C runtime.
pub(crate) fn render_registered_struct(v: RuntimeValue) -> Option<String> {
    use std::sync::atomic::Ordering;
    if !STRUCT_RENDERER_EVER_USED.load(Ordering::Acquire) {
        return None;
    }
    let raw = v.to_raw();
    let ptr = raw & !7;
    if raw & 7 > 1 || ptr < 4096 {
        return None;
    }
    // SAFETY: the lookup only compares the word with its pointer table.
    let mut id = unsafe { spl_struct_type_render_id_v1(ptr as i64) };
    if id == 0 {
        // SAFETY: as above.
        id = unsafe { rt_struct_type_id((ptr | 1) as i64) };
    }
    if id == 0 {
        return None;
    }
    let render = render_slot(&STRUCT_RENDER_TABLE, id as u64 + 1, false)?.render.load(Ordering::Acquire);
    if render == 0 {
        return None;
    }
    let depth = STRUCT_RENDER_DEPTH.get();
    if depth >= 8 {
        return Some("<record>".to_string());
    }
    // SAFETY: only `rt_struct_register_any_renderer` stores non-zero values,
    // each the address of a compiler-generated `extern "C" fn(i64, i64) -> i64`.
    let render = unsafe { std::mem::transmute::<usize, StructRenderFn>(render) };
    STRUCT_RENDER_DEPTH.set(depth + 1);
    let text = RuntimeValue::from_raw(render(ptr as i64, depth) as u64);
    STRUCT_RENDER_DEPTH.set(depth);
    if text.heap_type() != Some(HeapObjectType::String) {
        return None;
    }
    Some(crate::value::sffi::io_print::value_to_display_string(text))
}

/// Allocate a new enum value
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_enum_new(enum_id: u32, discriminant: u32, payload: RuntimeValue) -> RuntimeValue {
    enum_new_with_flags(enum_id, discriminant, payload, 0)
}

/// Enum header flag (`HeapHeader.reserved`, per object type like the string
/// flags): the value is a variant NAMED `None` of an enum other than the
/// builtin Option. Written before the value is published, never after. The
/// bit is disjoint from the string flags (`RT_STRING_FLAG_*`, bits 0-1), whose
/// writers take any heap header.
pub const RT_ENUM_FLAG_NONE_VARIANT: u16 = 1 << 15;

/// Enum header flag (`HeapHeader.reserved`): the enum variant carries raw
/// IEEE-754 `f64` bits directly in `payload` rather than a tagged
/// `RuntimeValue` (used for `Option::Some`, `Result::Ok`/`Err`, and single-field
/// user/generic enum float payloads).
pub const RT_ENUM_FLAG_RAW_F64_PAYLOAD: u16 = 1 << 14;

/// Enum header flag (`HeapHeader.reserved`): an `Option` box that
/// `rt_box_flat_f64_option_for_any` / `rt_box_tagged_option_for_any` allocated
/// for one crossing into an `ANY` slot. This runtime allocates such a box on
/// every call, also for `None`, `Some(0)` and `Some(false)`, where the C
/// runtime hands out a shared singleton. The mark lets `rt_enum_release_fresh`
/// free the box whatever its payload.
/// seed_jit_option_wrapper_per_call_not_released_2026-12-22
pub const RT_ENUM_FLAG_PER_CALL_OPTION: u16 = 1 << 13;

fn per_call_option_none() -> RuntimeValue {
    enum_new_with_flags(OPTION_ENUM_ID, hash_variant_discriminant("None"), RuntimeValue::NIL, RT_ENUM_FLAG_PER_CALL_OPTION)
}

fn per_call_option_some(payload: RuntimeValue) -> RuntimeValue {
    enum_new_with_flags(OPTION_ENUM_ID, hash_variant_discriminant("Some"), payload, RT_ENUM_FLAG_PER_CALL_OPTION)
}

/// `rt_enum_new` for a variant named `None` of a user enum. A bare `None` /
/// `nil` arm over an untyped subject matches such a value by name (the
/// interpreter rule); stamping the object lets `rt_is_none_variant` answer
/// without knowing the enum.
/// seed_jit_any_match_bare_none_arm_misses_user_enum_none_2026-11-27
#[no_mangle]
pub extern "C" fn rt_enum_new_none(enum_id: u32, discriminant: u32, payload: RuntimeValue) -> RuntimeValue {
    enum_new_with_flags(enum_id, discriminant, payload, RT_ENUM_FLAG_NONE_VARIANT)
}

/// `rt_enum_new` for a single-field enum variant (`Result::Ok`/`Err`, generic
/// enum, concrete `f64`/`f32` or type-aliased float field) whose `payload`
/// holds raw IEEE-754 `f64` bits rather than a tagged `RuntimeValue`.
/// Stamping `RT_ENUM_FLAG_RAW_F64_PAYLOAD` on the object header lets the
/// interpreter bridge, equality, hashing, and display decode the payload
/// without needing a monomorphic declaration table.
/// seed_smf_unmarked_float_payload_crossing_2026-12-23
#[no_mangle]
pub extern "C" fn rt_enum_new_raw_f64(enum_id: u32, discriminant: u32, payload: RuntimeValue) -> RuntimeValue {
    enum_new_with_flags(enum_id, discriminant, payload, RT_ENUM_FLAG_RAW_F64_PAYLOAD)
}

/// Free the box of an enum value the compiler proved the caller drops (a
/// `Result`/`Option` a call returned). Twin of `rt_enum_release_fresh` in
/// src/runtime/runtime_native.c, with the same fail-closed contract: returns
/// 0 and frees nothing for an unregistered value (also a double release), a
/// unit payload (the C runtime shares those as singletons), or while a
/// transient scope or session heap that may own the box is live. Otherwise
/// unregisters and frees the box, never its payload, and returns 1. A box
/// marked `RT_ENUM_FLAG_PER_CALL_OPTION` is never shared, so its unit payload
/// does not keep it.
/// Bug: doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md
#[no_mangle]
pub extern "C" fn rt_enum_release_fresh(value: RuntimeValue) -> i64 {
    let Some(ptr) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) else {
        return 0;
    };
    if super::rc_graph::rc_is_rooted(value) {
        return 0;
    }
    let (payload, flags) = unsafe { ((*ptr).payload, (*ptr).header.reserved) };
    if (flags & (RT_ENUM_FLAG_PER_CALL_OPTION | RT_ENUM_FLAG_RAW_F64_PAYLOAD)) == 0
        && (payload.is_nil() || payload.to_raw() == 0 || payload.is_bool())
    {
        return 0;
    }
    if super::collections::transient_or_session_heap_live() {
        return 0;
    }
    if !super::heap::unregister_heap_ptr_checked(ptr as *mut HeapHeader) {
        return 0;
    }
    unsafe {
        let layout = std::alloc::Layout::from_size_align(std::mem::size_of::<RuntimeEnum>(), 8).unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
    1
}

/// Free the box of an enum value the CALLER allocated and still owns
/// exclusively, never its payload. Unlike `rt_enum_release_fresh` this is
/// allowed while a transient scope or session heap is live: the caller states
/// ownership, and the free leaves both owners' tracking (unregister ->
/// `transient_untrack_freed_addr`) and any open promote-share window
/// (`transient_promote_share_forget`). Returns 1 when the box was freed, 0
/// (nothing freed) for a non-enum or unregistered value (also a double free)
/// or a unit payload, which the C twin shares as a per-variant singleton.
/// The erase re-checks the header type under the same registry shard lock
/// (`unregister_heap_ptr_checked_typed`), so a value whose address stopped
/// being an enum after the lookup above is refused, not deallocated.
/// Twin of `rt_enum_box_free` in src/runtime/runtime_native.c.
/// First user: the module-surface promote carriers built after the registry
/// freeze scope is paused (doc/08_tracking/bug/parse_phase_rss_growth_2026-12-07.md,
/// "Registry freeze: what pins the freed memory").
#[no_mangle]
pub extern "C" fn rt_enum_box_free(value: RuntimeValue) -> i64 {
    let Some(ptr) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) else {
        return 0;
    };
    let (payload, flags) = unsafe { ((*ptr).payload, (*ptr).header.reserved) };
    if (flags & RT_ENUM_FLAG_RAW_F64_PAYLOAD) == 0
        && (payload.is_nil() || payload.to_raw() == 0 || payload.is_bool())
    {
        return 0;
    }
    release_owned_enum_box(ptr)
}

/// Reclaim the box of a direct Some constructor proved private by the
/// compiler. Rust's Some constructor allocates even for zero and booleans,
/// and wide i64/u64 values allocate a fresh HeapInt/HeapUInt payload box
/// exclusively for that constructor; release that owned payload too when
/// present.
#[no_mangle]
pub extern "C" fn rt_option_release_local(value: RuntimeValue) -> i64 {
    let Some(ptr) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) else {
        return 0;
    };
    let (enum_id, discriminant, payload, reserved) = unsafe {
        ((*ptr).enum_id, (*ptr).discriminant, (*ptr).payload, (*ptr).header.reserved)
    };
    if enum_id != OPTION_ENUM_ID || discriminant != hash_variant_discriminant("Some") {
        return 0;
    }
    let freed = release_owned_enum_box(ptr);
    if freed == 1 && (reserved & RT_ENUM_FLAG_RAW_F64_PAYLOAD) == 0 {
        release_owned_wide_int_payload(payload);
    }
    freed
}

fn release_owned_wide_int_payload(payload: RuntimeValue) {
    if !payload.is_heap()
        || super::rc_graph::rc_is_rooted(payload)
        || super::rc_graph::num_rc_is_rooted(payload)
    {
        return;
    }
    let ptr = payload.as_heap_ptr();
    match payload.heap_type() {
        Some(HeapObjectType::Int) => {
            if super::heap::unregister_heap_ptr_checked_typed(ptr, HeapObjectType::Int) {
                unsafe {
                    let layout =
                        std::alloc::Layout::from_size_align(std::mem::size_of::<super::heap::HeapInt>(), 8).unwrap();
                    std::alloc::dealloc(ptr as *mut u8, layout);
                }
            }
        }
        Some(HeapObjectType::UInt) => {
            if super::heap::unregister_heap_ptr_checked_typed(ptr, HeapObjectType::UInt) {
                unsafe {
                    let layout =
                        std::alloc::Layout::from_size_align(std::mem::size_of::<super::heap::HeapUInt>(), 8).unwrap();
                    std::alloc::dealloc(ptr as *mut u8, layout);
                }
            }
        }
        _ => {}
    }
}

fn release_owned_enum_box(ptr: *const RuntimeEnum) -> i64 {
    let ptr = ptr.cast_mut();
    // An rc root (native RC stage 3) is owned by its count: rt_rc_release_value frees it.
    // SAFETY: `ptr` is a registered enum box (checked by every caller).
    if super::rc_graph::rc_is_rooted(unsafe { RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader) }) {
        return 0;
    }
    if !super::heap::unregister_heap_ptr_checked_typed(ptr as *mut HeapHeader, HeapObjectType::Enum) {
        return 0;
    }
    unsafe {
        let layout = std::alloc::Layout::from_size_align(std::mem::size_of::<RuntimeEnum>(), 8).unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
    1
}

/// Reclaim the cached `$word` or fresh call-returned box of an inline
/// `f64?`/`f32?` value. Fail-closed: returns 0 without freeing for non-heap
/// values, `Option::None`, transient-scope or session-heap lifetimes, or
/// unregistered/already-freed objects. When an `Option::Some` wraps a fresh
/// `HeapFloat` (tag 3), releases the enum box and then releases that payload
/// through `rt_float_release_fresh`.
/// Twin of `rt_float_option_release_word` in `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_float_option_release_word(value: RuntimeValue) -> i64 {
    if !value.is_heap() {
        return 0;
    }
    if super::collections::transient_or_session_heap_live() {
        return 0;
    }
    if value.as_heap_float_ptr().is_some() {
        return rt_float_release_fresh(value);
    }
    let Some(ptr) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) else {
        return 0;
    };
    let (enum_id, payload) = unsafe { ((*ptr).enum_id, (*ptr).payload) };
    if enum_id != OPTION_ENUM_ID || rt_is_none(value) {
        return 0;
    }
    let freed = release_owned_enum_box(ptr);
    if freed == 1 && payload.as_heap_float_ptr().is_some() {
        rt_float_release_fresh(payload);
    }
    freed
}

/// Coerce a raw `i64?` (`NIL` or unboxed `i64`) crossing into an `ANY` slot
/// into `Option::None` / `Option::Some(boxed_i64)`.
#[no_mangle]
pub extern "C" fn rt_box_flat_i64_option_for_any(raw: i64) -> RuntimeValue {
    if raw == RuntimeValue::NIL.0 as i64 {
        rt_option_none()
    } else {
        rt_option_some(RuntimeValue::from_int(raw))
    }
}

/// Coerce a raw `bool?` (`NIL` or `0`/`1`) crossing into an `ANY` slot into
/// `Option::None` / `Option::Some(bool)`.
#[no_mangle]
pub extern "C" fn rt_box_flat_bool_option_for_any(raw: i64) -> RuntimeValue {
    if raw == RuntimeValue::NIL.0 as i64 {
        rt_option_none()
    } else {
        rt_option_some(RuntimeValue::from_bool(raw != 0))
    }
}

/// Coerce an `f64?` / `f32?` carrier crossing into an `ANY` slot into a
/// canonical `Option::None` or `Option::Some(HeapFloat)` so `value_to_display_string`
/// and erased pattern matching both see `Option::Some(<float>)`.
#[no_mangle]
pub extern "C" fn rt_box_flat_f64_option_for_any(raw: i64) -> RuntimeValue {
    if raw == RuntimeValue::NIL.0 as i64 {
        return per_call_option_none();
    }
    let v = RuntimeValue::from_raw(raw as u64);
    if let Some(p) = get_typed_ptr::<RuntimeEnum>(v, HeapObjectType::Enum) {
        let (enum_id, payload) = unsafe { ((*p).enum_id, (*p).payload) };
        if enum_id == OPTION_ENUM_ID {
            if rt_is_none(v) {
                return per_call_option_none();
            }
            if payload.as_heap_float_ptr().is_some() {
                return v;
            }
            return rt_option_some(RuntimeValue::from_float(f64::from_bits(payload.to_raw())));
        }
    }
    if v.as_heap_float_ptr().is_some() {
        return rt_option_some(v);
    }
    rt_option_some(RuntimeValue::from_float(f64::from_bits(raw as u64)))
}

/// Coerce a tagged optional `RuntimeValue` (`parse_int`, `i64?`, `bool?`,
/// `text?`, `Option<T>`) crossing into an `ANY` slot into `Option::None` /
/// `Option::Some(payload)`.
#[no_mangle]
pub extern "C" fn rt_box_tagged_option_for_any(v: RuntimeValue) -> RuntimeValue {
    if rt_is_none(v) {
        return per_call_option_none();
    }
    if let Some(p) = get_typed_ptr::<RuntimeEnum>(v, HeapObjectType::Enum) {
        let (enum_id, discriminant, payload, reserved) =
            unsafe { ((*p).enum_id, (*p).discriminant, (*p).payload, (*p).header.reserved) };
        if enum_id == OPTION_ENUM_ID {
            if ((reserved & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 || enum_payload_is_raw_f64(enum_id, discriminant))
                && payload.as_heap_float_ptr().is_none()
            {
                return rt_option_some(RuntimeValue::from_float(f64::from_bits(payload.to_raw())));
            }
            return v;
        }
    }
    per_call_option_some(v)
}

/// An ownership token captured at a float's producer. Only a box born outside
/// scope/session ownership is eligible. Promotion does not grant a fresh token.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_float_unscoped_token(value: RuntimeValue) -> RuntimeValue {
    if value.is_heap() && super::heap::is_fresh_releasable_float(value.as_heap_ptr()) {
        value
    } else {
        RuntimeValue::from_raw(0)
    }
}

/// Free a freshly heap-boxed float (`HeapFloat`) that the compiler proved the
/// caller drops after a non-escaping call. Fail-closed: returns 0 for non-heap
/// values (such as `None` or inline floats), non-`Float` heap objects,
/// unregistered pointers (double release), or while a transient scope / session
/// heap is live. Otherwise unregisters, deallocates, and returns 1.
/// Bug: seed_jit_erased_float_arg_heap_box_per_call_never_released_2026-11-27
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_float_release_fresh(value: RuntimeValue) -> i64 {
    if !value.is_heap() {
        return 0;
    }
    if super::rc_graph::num_rc_is_rooted(value) || super::rc_graph::rc_is_rooted(value) {
        return 0;
    }
    if super::collections::transient_or_session_heap_live() {
        return 0;
    }
    let ptr = value.as_heap_ptr();
    if !super::heap::unregister_fresh_float(ptr) {
        return 0;
    }
    unsafe {
        let layout = std::alloc::Layout::from_size_align(std::mem::size_of::<super::heap::HeapFloat>(), 8).unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
    1
}

/// A fold on an empty array returns its initializer. Compare tagged identities
/// before releasing, so that the returned box keeps its original owner.
#[no_mangle]
pub extern "C" fn rt_float_release_fresh_unless_returned(token: RuntimeValue, result: RuntimeValue) -> i64 {
    if token.to_raw() == result.to_raw() { 0 } else { rt_float_release_fresh(token) }
}

/// `rt_enum_new` with the header flags of the enum being copied.
#[inline]
pub(crate) fn enum_new_with_flags(enum_id: u32, discriminant: u32, payload: RuntimeValue, flags: u16) -> RuntimeValue {
    let size = std::mem::size_of::<RuntimeEnum>();
    let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc("enum", layout) as *mut RuntimeEnum;

        (*ptr).header = HeapHeader::new(HeapObjectType::Enum, size as u32);
        // A clone copies the flags, but not who owns the original.
        (*ptr).header.reserved = flags & !super::heap::HEAP_FLAG_SCOPE_OWNED;
        (*ptr).enum_id = enum_id;
        (*ptr).discriminant = discriminant;
        (*ptr).payload = payload;

        super::collections::track_transient_heap(RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader))
    }
}

/// Get the discriminant of an enum value
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_enum_discriminant(value: RuntimeValue) -> i64 {
    get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum).map_or(-1, |p| unsafe { (*p).discriminant as i64 })
}

/// Get the stable runtime type identifier of an enum value.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_enum_id(value: RuntimeValue) -> i64 {
    get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum).map_or(-1, |p| unsafe { (*p).enum_id as i64 })
}

/// Check if an enum value has the expected discriminant
#[no_mangle]
pub extern "C" fn rt_enum_check_discriminant(value: RuntimeValue, expected: i64) -> bool {
    get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum).is_some_and(|p| unsafe {
        let disc = (*p).discriminant;
        disc as i64 == expected || (expected < 0 && disc as i32 as i64 == expected)
    })
}

/// Check an enum's runtime identity and discriminant.
///
/// Runtime ID zero is the legacy untyped lane, so either a legacy value or a
/// legacy expected ID retains the historical discriminant-only behavior.
#[no_mangle]
pub extern "C" fn rt_enum_check_variant(value: RuntimeValue, expected_enum_id: i64, expected_discriminant: i64) -> bool {
    get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum).is_some_and(|p| unsafe {
        let actual_enum_id = (*p).enum_id as i64;
        let disc = (*p).discriminant;
        (disc as i64 == expected_discriminant || (expected_discriminant < 0 && disc as i32 as i64 == expected_discriminant))
            && (expected_enum_id == 0 || actual_enum_id == 0 || actual_enum_id == expected_enum_id)
    })
}

/// Unwrap an optional value: if it's a Some enum, return its payload; otherwise return as-is.
/// Used by the `??` operator's then-branch to unwrap Option values.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_unwrap_or_self(value: RuntimeValue) -> RuntimeValue {
    if let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) {
        // Only the canonical Option enum uses this compatibility helper.
        // User enums may also be boxed RuntimeEnum values; unwrapping those
        // would turn `K? ?? fallback` into K's payload and corrupt a later
        // match in a natively compiled compiler.
        if unsafe { (*p).enum_id } == OPTION_ENUM_ID {
            unsafe { (*p).payload }
        } else {
            value
        }
    } else {
        // Not an enum — return the value itself (could be a raw string, int, etc.)
        // (see below for the sibling `rt_unwrap_or_trap` used by `.unwrap()`)
        value
    }
}

/// Exact IEEE-754 bits of the payload of a PRESENT typed float optional
/// (`f64?` / `f32?` / `Option<f64>`), in one enum lookup.
///
/// The canonical Option enum holds either the RAW bits of the float (an
/// explicit `Some(x)` of a typed float) or a tagged heap-boxed float (generic
/// / untyped producers such as `[f64].at`, `fn pick<T>`); any other word is
/// the flat tagged float form. A payload is read as a boxed float only when it
/// is a registered `HeapFloat` (membership is checked before any dereference),
/// so raw bits that alias a live boxed-float address are the one residual
/// misread. Twin of `rt_option_float_bits` in src/runtime/runtime_native.c.
/// seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_option_float_bits(value: RuntimeValue) -> i64 {
    if let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) {
        if unsafe { (*p).enum_id } == OPTION_ENUM_ID {
            let payload = unsafe { (*p).payload };
            if (unsafe { (*p).header.reserved } & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 {
                return payload.to_raw() as i64;
            }
            if let Some(f) = payload.as_heap_float_ptr() {
                return unsafe { (*f).value }.to_bits() as i64;
            }
            return payload.to_raw() as i64;
        }
    }
    value.as_float().to_bits() as i64
}

/// Normalize a PRESENT float optional (`f64?` / `f32?` / `Option<f64>`) or an
/// erased numeric operand to a tagged float `RuntimeValue` for equality.
///
/// `rt_unwrap_or_self` hands back the raw IEEE-754 bits of an explicit typed
/// `Some(x)`, while a flat optional (`[f64].get`, `return x` into `f64?`) is
/// already a tagged float. Comparing those words directly made
/// `[f64].get(i) == Some(x)` false, `Some(-0.0) == Some(0.0)` false and
/// `Some(NaN) == Some(NaN)` true. Re-tagging through `rt_option_float_bits`
/// lets `rt_native_eq` apply IEEE `==`. Callers must have checked presence
/// (`!rt_is_none`). Twin of `rt_option_float_tagged` in
/// src/runtime/runtime_native.c.
/// jit_f64_list_get_some_compare_false_2026-12-09
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_option_float_tagged(value: RuntimeValue) -> RuntimeValue {
    if value.is_nil() {
        return RuntimeValue::NIL;
    }
    if value.is_float() {
        return value;
    }
    if let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) {
        if unsafe { (*p).enum_id } == OPTION_ENUM_ID {
            if rt_is_none(value) {
                return RuntimeValue::NIL;
            }
            let payload = unsafe { (*p).payload };
            if (unsafe { (*p).header.reserved } & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 {
                return RuntimeValue::from_float(f64::from_bits(payload.to_raw()));
            }
            // Only a registered HeapFloat is a boxed payload: raw IEEE bits
            // (e.g. 0.1) can carry TAG_FLOAT in their low 3 bits and must be
            // re-boxed losslessly, never read through the inline float mask.
            if payload.as_heap_float_ptr().is_some() {
                return payload;
            }
            if let Some(i) = payload.as_heap_i64() {
                return RuntimeValue::from_float(i as f64);
            }
            if let Some(u) = payload.as_heap_u64() {
                return RuntimeValue::from_float(u as f64);
            }
            return RuntimeValue::from_float(f64::from_bits(payload.to_raw()));
        }
        return value;
    }
    if let Some(i) = value.as_heap_i64() {
        return RuntimeValue::from_float(i as f64);
    }
    if let Some(u) = value.as_heap_u64() {
        return RuntimeValue::from_float(u as f64);
    }
    if value.is_int() {
        return RuntimeValue::from_float(value.as_int() as f64);
    }
    value
}

/// Tag of the inline (tag, bits) layout of a typed `f64?` for the one-word
/// form `value`: `0` nil, `4` the `Option::None` enum, `1` `Some` holding the
/// raw IEEE bits, `3` `Some` holding a boxed float, `2` any other word (the
/// flat tagged float). Presence is `(tag & 3) != 0`; the sub-kind lets
/// `rt_option_float_pack` rebuild the same one-word form. Never allocates.
/// Twin of `rt_option_float_tag` in src/runtime/runtime_native.c.
/// seed_typed_f64_option_some_heap_allocates_per_some_never_released_2026-11-27
#[no_mangle]
pub extern "C" fn rt_option_float_tag(value: RuntimeValue) -> i64 {
    if value.is_nil() {
        return 0;
    }
    if let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) {
        if unsafe { (*p).enum_id } == OPTION_ENUM_ID {
            if rt_is_none(value) {
                return 4;
            }
            if (unsafe { (*p).header.reserved } & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 {
                return 1;
            }
            return if unsafe { (*p).payload }.as_heap_float_ptr().is_some() {
                3
            } else {
                1
            };
        }
    }
    2
}

/// One-word form of an inline typed `f64?` (`tag` as `rt_option_float_tag`,
/// `value` the exact payload): the box built where the pair escapes to a
/// consumer that only knows the one-word form. `cached` is the word already
/// built for this value (0 = none) and is returned as is, so a value is boxed
/// once per assignment, not once per escaping read. Twin of `rt_option_float_pack`
/// in src/runtime/runtime_native.c.
/// seed_typed_f64_option_some_heap_allocates_per_some_never_released_2026-11-27
#[no_mangle]
pub extern "C" fn rt_option_float_pack(cached: RuntimeValue, tag: i64, value: f64) -> RuntimeValue {
    if cached.to_raw() != 0 {
        return cached;
    }
    if tag & 8 != 0 {
        // Erased payload form: what an `any` consumer of the payload decodes.
        return if tag & 3 != 0 {
            RuntimeValue::from_float(value)
        } else {
            RuntimeValue::NIL
        };
    }
    let some = hash_variant_discriminant("Some");
    match tag {
        1 => enum_new_with_flags(
            OPTION_ENUM_ID,
            some,
            RuntimeValue::from_raw(value.to_bits()),
            RT_ENUM_FLAG_RAW_F64_PAYLOAD,
        ),
        2 => RuntimeValue::from_float(value),
        3 => rt_enum_new(OPTION_ENUM_ID, some, RuntimeValue::from_float(value)),
        4 => rt_enum_new(OPTION_ENUM_ID, hash_variant_discriminant("None"), RuntimeValue::NIL),
        _ => RuntimeValue::NIL,
    }
}

/// Unwrap the payload of a present `Result.Ok`/`Option.Some` value; abort
/// (matching the native-lane error-raise idiom used elsewhere in this crate,
/// e.g. `rt_slice`'s negative-step check) if the receiver is a genuine
/// `Result.Err`/`Option.None`. This is the real `.unwrap()` METHOD-CALL
/// semantics and is intentionally a separate function from
/// `rt_unwrap_or_self`: that helper backs the `??` nil-coalesce OPERATOR,
/// which must never trap and must leave non-Option enums (including
/// `Result` and arbitrary user enums) untouched to avoid corrupting a later
/// `match`. Routing `.unwrap()` through `rt_unwrap_or_self` (as the codegen
/// used to) silently returned the boxed `Result` enum itself for
/// `Result.Ok(v).unwrap()` instead of `v`, because `rt_unwrap_or_self` only
/// special-cases the reserved `OPTION_ENUM_ID` and returns every other enum
/// receiver unchanged — see
/// doc/08_tracking/bug/native_unwrap_returns_enum_wrapper_instead_of_payload_2026-08-11.md.
///
/// `Result` has no single reserved enum_id across the native runtimes, so
/// `Ok`/`Err` are identified by the canonical discriminant helper rather than
/// by enum_id. Builtins use positional tags; older custom variants retain
/// their registered or name-derived tags. A receiver that is neither Option
/// nor Result (an arbitrary user enum) falls back to the old
/// "return self" behavior, unchanged from `rt_unwrap_or_self` — widening
/// unwrap-trap semantics to arbitrary user enums is out of scope here.
/// Formation probe for heap-typed enum/Option payloads at fail-closed
/// handoffs (2026-08-22 stage-3 streaming-owner incident: a Some-tagged
/// Option read back with payload word 0 passed every discriminant/nil guard
/// and SIGSEGV'd on the first field load).
/// Answers FORMATION ONLY -- a heap-tagged pointer outside the zero page --
/// with no registry probe, so it can never false-reject a live object. Call
/// sites own the payload-type contract: scalar payloads are not heap-tagged
/// and report 0 by design. Mirrors `rt_heap_ref_wellformed` in
/// src/runtime/runtime_native.c and src/runtime/simple_core/core_enum.spl.
#[no_mangle]
pub extern "C" fn rt_heap_ref_wellformed(value: RuntimeValue) -> i8 {
    // Masked address only: native-codegen class references are raw untagged
    // pointers, and this formation probe must accept those live objects.
    let addr = (value.0 & !super::tags::TAG_MASK) as usize;
    if addr < 4096 {
        0
    } else {
        1
    }
}

/// Encoder node guard, tag-aware (v21, 2026-10-18). The generated encoders
/// receive nodes in TWO shapes:
///   * Runtime-allocated nodes (arrays/strings/dicts/objects) -- registered
///     in the heap allocation registry at birth.
///   * RAW struct blocks -- the AOT lowering allocates Simple structs and
///     tuples as plain rt_alloc(field_count*8) blocks, tags the value
///     TAG_HEAP, and never registers them (expr_dispatch.spl: the "no rt_array
///     header / no runtime tuple type tag under AOT" representation). A pure
///     registry probe therefore false-rejected EVERYTHING (v20: stores=0
///     refused=2694) and an unregistered garbage word is INDISTINGUISHABLE
///     from a live raw block -- no registry can separate them (v21).
/// So: nil rejects; a registered heap object accepts; an unregistered tagged
/// value ACCEPTS on the formation check (the erased-read campaign's corrupt
/// FIELD inside a live block remains guarded writer-side and by the draw
/// fixes landed upstream). A follow-up should register raw struct blocks at
/// the allocator so this probe can reject the v19 class again.
#[no_mangle]
pub extern "C" fn rt_heap_ref_registered(value: RuntimeValue) -> i8 {
    let addr = (value.0 & !super::tags::TAG_MASK) as usize;
    // Untagged by-value copies, registered objects and raw AOT blocks all
    // accept (see doc), so a registry probe here cannot change the answer and
    // only costs a lookup per encoded node. Restore it when raw blocks are
    // registered at the allocator.
    if addr < 4096 {
        0
    } else {
        1
    }
}

#[no_mangle]
pub extern "C" fn rt_unwrap_or_trap(value: RuntimeValue) -> RuntimeValue {
    // Absent flat-nullable optional (`i64? = nil`, failed `parse_int`): nil IS
    // None, so it must trap exactly like a boxed None — not propagate as a
    // present value (doc/08_tracking/bug/unwrap_family_treats_flat_nil_as_present_2026-09-13.md).
    // Matches the tree-walk interpreter, which already raises
    // "called unwrap on None" for a runtime flat-nil receiver.
    if value.is_nil() {
        eprintln!("error: called unwrap on None");
        crate::sandbox_exit::before_fatal();
        std::process::abort();
    }
    let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) else {
        // Not a boxed enum — bare/flat-nullable payload convention: return
        // the raw value unchanged (matches `rt_unwrap_or_self`).
        return value;
    };
    let (enum_id, discriminant, payload) = unsafe { ((*p).enum_id, (*p).discriminant, (*p).payload) };

    if enum_id == OPTION_ENUM_ID {
        if discriminant == hash_variant_discriminant("Some") {
            return payload;
        }
        if discriminant == hash_variant_discriminant("None") {
            eprintln!("error: called unwrap on None");
            crate::sandbox_exit::before_fatal();
            std::process::abort();
        }
        return value;
    }

    if is_result_enum_id(enum_id) {
        if discriminant == hash_variant_discriminant("Ok") {
            return payload;
        }
        if discriminant == hash_variant_discriminant("Err") {
            eprintln!("error: called unwrap on Err");
            crate::sandbox_exit::before_fatal();
            std::process::abort();
        }
    }

    // Arbitrary user enum: preserve the pre-existing "return self" fallback.
    value
}

#[inline]
fn enum_payload_tagged_value(payload: RuntimeValue, reserved: u16) -> RuntimeValue {
    if (reserved & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 {
        RuntimeValue::from_float(f64::from_bits(payload.to_raw()))
    } else {
        payload
    }
}

/// Checked `.unwrap()` for erased (`any` / unmonomorphized generic) slots:
/// identical to `rt_unwrap_or_trap`, except a `Result::Ok` / `Option::Some`
/// stamped with `RT_ENUM_FLAG_RAW_F64_PAYLOAD` is boxed into a lossless
/// `HeapFloat` so raw IEEE-754 bits never escape into a tagged `RuntimeValue`.
#[no_mangle]
pub extern "C" fn rt_unwrap_or_trap_tagged(value: RuntimeValue) -> RuntimeValue {
    if value.is_nil() {
        eprintln!("error: called unwrap on None");
        crate::sandbox_exit::before_fatal();
        std::process::abort();
    }
    let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) else {
        return value;
    };
    let (enum_id, discriminant, payload, reserved) = unsafe {
        ((*p).enum_id, (*p).discriminant, (*p).payload, (*p).header.reserved)
    };

    if enum_id == OPTION_ENUM_ID {
        if discriminant == 0 || discriminant == hash_variant_discriminant("Some") {
            return enum_payload_tagged_value(payload, reserved);
        }
        if discriminant == 1 || discriminant == hash_variant_discriminant("None") {
            eprintln!("error: called unwrap on None");
            crate::sandbox_exit::before_fatal();
            std::process::abort();
        }
        return value;
    }

    if is_result_enum_id(enum_id) {
        if discriminant == 0 || discriminant == 2405352012 || discriminant == hash_variant_discriminant("Ok") {
            return enum_payload_tagged_value(payload, reserved);
        }
        if discriminant == 1 || discriminant == 4200179024 || discriminant == hash_variant_discriminant("Err") {
            eprintln!("error: called unwrap on Err");
            crate::sandbox_exit::before_fatal();
            std::process::abort();
        }
    }

    value
}

/// Unwrap the payload of a present `Result.Ok`/`Option.Some` value; return
/// `default` (never trap) if the receiver is a genuine `Result.Err`/
/// `Option.None`. This is `.unwrap_or(default)` METHOD-CALL semantics —
/// distinct from BOTH sibling helpers: `rt_unwrap_or_self` backs the `??`
/// nil-coalesce OPERATOR (single-arg, no default, only special-cases the
/// reserved `OPTION_ENUM_ID`), and `rt_unwrap_or_trap` backs `.unwrap()`/
/// `.expect()` (aborts on Err/None instead of returning a fallback).
/// `.unwrap_or(default)` was routed through `rt_unwrap_or_self` (ignoring
/// `default` entirely), which only correctly special-cases Option: a
/// `Result` receiver hit the "return self" branch and returned the boxed
/// `Result` enum unchanged for BOTH
/// `Ok` and `Err` receivers instead of the payload / the default — see
/// doc/08_tracking/bug/native_unwrap_returns_enum_wrapper_instead_of_payload_2026-08-11.md.
/// Result and Option have reserved runtime IDs (0 and 1 respectively). Both
/// the ID and discriminant must match: a user enum is allowed to name variants
/// `Ok` or `Err`, and remains an opaque present value just like the interpreter.
#[no_mangle]
pub extern "C" fn rt_unwrap_or_value(value: RuntimeValue, default: RuntimeValue) -> RuntimeValue {
    // Absent flat-nullable optional (`i64? = nil`, failed `parse_int`): nil IS None.
    if value.is_nil() {
        return default;
    }
    let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) else {
        // Not a boxed enum — bare/flat-nullable payload convention: return
        // the raw value unchanged (matches `rt_unwrap_or_self`/`rt_unwrap_or_trap`).
        return value;
    };
    let (enum_id, discriminant, payload, reserved) = unsafe {
        ((*p).enum_id, (*p).discriminant, (*p).payload, (*p).header.reserved)
    };

    if enum_id == OPTION_ENUM_ID {
        if discriminant == 0 || discriminant == hash_variant_discriminant("Some") {
            return enum_payload_tagged_value(payload, reserved);
        }
        if discriminant == 1 || discriminant == hash_variant_discriminant("None") {
            return default;
        }
        return value;
    }

    if is_result_enum_id(enum_id) {
        if discriminant == hash_variant_discriminant("Ok") {
            return enum_payload_tagged_value(payload, reserved);
        }
        if discriminant == hash_variant_discriminant("Err") {
            return default;
        }
    }

    // Arbitrary user enum: preserve the pre-existing "return self" fallback.
    value
}

/// Unwrap the payload of a present `Result.Ok`/`Option.Some`/flat-nullable value
/// without invoking `closure`. On absent `Option.None`/nil, invoke `closure()`
/// (0-arg boxed entry: `fn(closure) -> RuntimeValue`). On `Result.Err(e)`,
/// invoke `closure(e)` (1-arg boxed entry: `fn(closure, err) -> RuntimeValue`).
/// Mirrors the interpreter's `unwrap_or_else` semantics in
/// `interpreter_method/special/types.rs` and `interpreter_helpers/method_dispatch.rs`.
/// Bug: seed_jit_unwrap_or_else_not_found_2026-12-24.
#[no_mangle]
#[inline(never)]
pub extern "C" fn rt_unwrap_or_else(value: RuntimeValue, closure: RuntimeValue) -> RuntimeValue {
    let call_zero = |c: RuntimeValue| -> RuntimeValue {
        let func_ptr = rt_closure_func_ptr(c);
        if func_ptr.is_null() {
            return RuntimeValue::NIL;
        }
        let func: extern "C" fn(RuntimeValue) -> RuntimeValue = unsafe { std::mem::transmute(func_ptr) };
        func(c)
    };
    let call_one = |c: RuntimeValue, arg: RuntimeValue| -> RuntimeValue {
        let func_ptr = rt_closure_func_ptr(c);
        if func_ptr.is_null() {
            return RuntimeValue::NIL;
        }
        let func: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue = unsafe { std::mem::transmute(func_ptr) };
        func(c, arg)
    };

    if value.is_nil() {
        return call_zero(closure);
    }
    let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) else {
        // Bare/flat-nullable present payload (including 0, false, ""): return without calling closure.
        return value;
    };
    let (enum_id, discriminant, payload, reserved) = unsafe {
        ((*p).enum_id, (*p).discriminant, (*p).payload, (*p).header.reserved)
    };

    if enum_id == OPTION_ENUM_ID {
        if discriminant == 0 || discriminant == hash_variant_discriminant("Some") {
            return enum_payload_tagged_value(payload, reserved);
        }
        if discriminant == 1 || discriminant == hash_variant_discriminant("None") {
            return call_zero(closure);
        }
        return value;
    }

    if is_result_enum_id(enum_id) {
        if discriminant == 0 || discriminant == 2405352012 || discriminant == hash_variant_discriminant("Ok") {
            return enum_payload_tagged_value(payload, reserved);
        }
        if discriminant == 1 || discriminant == 4200179024 || discriminant == hash_variant_discriminant("Err") {
            let was_raw_f64 = (reserved & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0;
            let boxed_err = enum_payload_tagged_value(payload, reserved);
            let facts = ClosureCallFacts::of(closure, 1);
            let err_token = if was_raw_f64 && facts.consumes(0) {
                let tok = rt_float_unscoped_token(boxed_err);
                (tok.to_raw() != 0).then_some(tok)
            } else {
                None
            };
            let res = call_one(closure, boxed_err);
            if let Some(tok) = err_token {
                rt_float_release_fresh_unless_returned(tok, res);
            }
            return res;
        }
    }

    // Arbitrary user enum: preserve the pre-existing "return self" fallback.
    value
}

/// Same Ok/Some-payload-or-trap semantics as `rt_unwrap_or_trap`, but for
/// `.expect(msg)`: on the absent variant, the trap prints the CALLER'S
/// message (`msg`, a tagged runtime text value) instead of the fixed
/// "called unwrap on Err/None" text. This is `.expect()`'s real
/// method-call semantics (matches the interpreter's
/// `interpreter_method/special/types.rs` `"expect"` arms) — see
/// doc/08_tracking/bug/native_unwrap_returns_enum_wrapper_instead_of_payload_2026-08-11.md.
#[no_mangle]
pub extern "C" fn rt_expect_or_trap(value: RuntimeValue, msg: RuntimeValue) -> RuntimeValue {
    let trap = || -> ! {
        let text = super::collections::rt_string_data(msg);
        let len = super::collections::rt_string_len(msg);
        let message = if text.is_null() || len < 0 {
            "expect() called on Err/None".to_string()
        } else {
            let bytes = unsafe { std::slice::from_raw_parts(text, len as usize) };
            String::from_utf8_lossy(bytes).into_owned()
        };
        eprintln!("{message}");
        crate::sandbox_exit::before_fatal();
        std::process::abort();
    };

    // Absent flat-nullable optional: nil IS None — trap with the caller's
    // message, exactly like a boxed None (see `rt_unwrap_or_trap` and
    // doc/08_tracking/bug/unwrap_family_treats_flat_nil_as_present_2026-09-13.md).
    if value.is_nil() {
        trap();
    }
    let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) else {
        // Not a boxed enum — bare/flat-nullable payload convention: return
        // the raw value unchanged (matches `rt_unwrap_or_trap`).
        return value;
    };
    let (enum_id, discriminant, payload, reserved) = unsafe {
        ((*p).enum_id, (*p).discriminant, (*p).payload, (*p).header.reserved)
    };

    if enum_id == OPTION_ENUM_ID {
        if discriminant == hash_variant_discriminant("Some") {
            return enum_payload_tagged_value(payload, reserved);
        }
        if discriminant == hash_variant_discriminant("None") {
            trap();
        }
        return value;
    }

    if is_result_enum_id(enum_id) {
        if discriminant == hash_variant_discriminant("Ok") {
            return enum_payload_tagged_value(payload, reserved);
        }
        if discriminant == hash_variant_discriminant("Err") {
            trap();
        }
    }

    // Arbitrary user enum: preserve the pre-existing "return self" fallback.
    value
}

/// `?` absence test in one enum lookup: exactly
/// `rt_is_none(value) || rt_enum_check_variant(value, expected_enum_id, err_discriminant)`.
/// Twin of `rt_try_is_absent` in `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_try_is_absent(value: RuntimeValue, expected_enum_id: i64, err_discriminant: i64) -> bool {
    if value.is_nil() {
        return true;
    }
    static NONE_DISC: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum).is_some_and(|p| unsafe {
        let enum_id = (*p).enum_id;
        let discriminant = (*p).discriminant;
        if enum_id == OPTION_ENUM_ID
            && (discriminant == 1 || discriminant == *NONE_DISC.get_or_init(|| hash_variant_discriminant("None")))
        {
            return true;
        }
        // An erased `?` (expected id 0) is a builtin Result's Err only: a user
        // enum's declared index 1 (#6953) must not return early.
        discriminant as i64 == err_discriminant
            && if expected_enum_id == 0 {
                is_result_enum_id(enum_id)
            } else {
                enum_id == 0 || enum_id as i64 == expected_enum_id
            }
    })
}

/// Get the payload of an enum value
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_enum_payload(value: RuntimeValue) -> RuntimeValue {
    get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum).map_or(RuntimeValue::NIL, |p| unsafe { (*p).payload })
}

/// Extract an enum payload as a tagged `RuntimeValue` for erased (`any` /
/// unmonomorphized generic) consumers: if the enum header carries
/// `RT_ENUM_FLAG_RAW_F64_PAYLOAD`, box the raw IEEE-754 `f64` bits into a
/// lossless `HeapFloat`; otherwise return the payload word unchanged.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_enum_payload_tagged(value: RuntimeValue) -> RuntimeValue {
    let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) else {
        return RuntimeValue::NIL;
    };
    let (payload, reserved) = unsafe { ((*p).payload, (*p).header.reserved) };
    enum_payload_tagged_value(payload, reserved)
}

/// Check if a value is None/nil.
/// Returns true if:
/// - value is the canonical nil sentinel (TAG_SPECIAL with SPECIAL_NIL, i.e. `3`)
/// - value is an Option enum (reserved ID 1) with discriminant hash("None")
///
/// It must NOT test `value.0 == 0`. Integers box as `(v << 3) | TAG_INT`, and
/// TAG_INT is `0b000`, so the integer **0 boxes to the bit pattern `0x0`** —
/// bit-identical to the "raw nil" this used to accept. That made a present
/// payload of zero indistinguishable from absence, in both directions:
///   - `Some(0)` / a flat `i64?` holding 0 reported absent, so `if o.?:` took
///     the else branch and `match o:` chose `case None`
///     (doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md)
///   - a failed `"zz".parse_int()` returning raw 0 was indistinguishable from a
///     successful parse of `"0"`, so `?? default` never fired
///     (doc/08_tracking/bug/parse_family_strips_option_jit_native_2026-08-02.md)
/// Both are silent wrong answers under the JIT/native lane; the tree-walk
/// interpreter never routed through here and stayed correct, which is why this
/// only ever showed up as a cross-engine disagreement.
///
/// `is_nil()` is `self.0 == NIL.0` and NIL is `from_special(SPECIAL_NIL)` == `3`,
/// which is precisely the old `value.0 == TAG_SPECIAL` clause, so dropping both
/// raw comparisons loses no real nil encoding.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_is_none(value: RuntimeValue) -> bool {
    if value.is_nil() {
        return true;
    }
    // `?` calls this on every nullable subject: hash "None" once, not per call
    // (DefaultHasher::new() is fixed-key, so the value is a constant).
    static NONE_DISC: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum).is_some_and(|p| unsafe {
        (*p).enum_id == OPTION_ENUM_ID
            && ((*p).discriminant == 1
                || (*p).discriminant == *NONE_DISC.get_or_init(|| hash_variant_discriminant("None")))
    })
}

/// `rt_is_none`, or a user enum variant named `None` (`rt_enum_new_none`): the
/// test of a bare `None` / `nil` arm over an untyped subject. `rt_is_none`
/// itself must keep ignoring the flag: a typed `Q?` holding `Q.None` is present.
#[no_mangle]
pub extern "C" fn rt_is_none_variant(value: RuntimeValue) -> bool {
    if value.is_nil() {
        return true;
    }
    static NONE_DISC: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum).is_some_and(|p| unsafe {
        (*p).header.reserved & RT_ENUM_FLAG_NONE_VARIANT != 0
            || ((*p).enum_id == OPTION_ENUM_ID
                && ((*p).discriminant == 1
                    || (*p).discriminant == *NONE_DISC.get_or_init(|| hash_variant_discriminant("None"))))
    })
}

/// Check if a value is Some (not None/nil).
#[no_mangle]
pub extern "C" fn rt_is_some(value: RuntimeValue) -> bool {
    !rt_is_none(value)
}

/// Presence predicate for the postfix `.?` operator.
///
/// This is `.?`'s ONE semantic definition on the native/JIT lane, and it
/// mirrors the tree-walk interpreter's `Expr::ExistsCheck` arm
/// (`compiler/src/interpreter/expr.rs`) exactly: unwrap any Option/Result
/// layer first, then a value is PRESENT unless it is nil/None or an **empty**
/// array, dict, or string.
///
/// `rt_is_some` is NOT that predicate — it is pure nil/None presence, so an
/// empty-but-allocated array is `Some` and `while arr.?:` never terminated
/// under native codegen while the same source was correct interpreted
/// (doc/08_tracking/bug/native_codegen_dotq_true_on_empty_array_2026-09-13.md).
/// `rt_is_some` is kept for the raw optional/pointer-slot probes that really do
/// mean "not the nil sentinel"; only `.?` routes here.
///
/// Note what is deliberately NOT empty-tested, because the interpreter does not
/// test it either: `Int(0)`, `Bool(false)`, `0.0`, tuples, closures, structs and
/// every other object are present. Re-deciding presence by generic truthiness is
/// the "0 is falsy" landmine
/// (doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md).
#[no_mangle]
pub extern "C" fn rt_is_present(value: RuntimeValue) -> bool {
    if rt_is_none(value) {
        return false;
    }
    // `Err(e).?` is absent, and `Ok(v).?` checks `v` (so `Ok("").?` and
    // `Ok([]).?` are absent), while an explicit `Option::Some("")` stays
    // present — matching the tree-walk interpreter's `Expr::ExistsCheck` arm
    // (`some_empty_text_presence_differs_interp_vs_jit_2026-11-06`).
    let mut is_explicit_some = false;
    let mut result_ok_payload = None;
    if let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) {
        let (enum_id, discriminant, flags, payload) =
            unsafe { ((*p).enum_id, (*p).discriminant, (*p).header.reserved, (*p).payload) };
        let is_raw_f64 = (flags & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0;
        if enum_id == OPTION_ENUM_ID {
            if is_raw_f64 {
                return true;
            }
            is_explicit_some = true;
        } else if is_result_enum_id(enum_id) {
            if discriminant == 1
                || discriminant == 4200179024
                || discriminant == hash_variant_discriminant("Err")
            {
                return false;
            }
            if discriminant == 0
                || discriminant == 2405352012
                || discriminant == hash_variant_discriminant("Ok")
            {
                if is_raw_f64 {
                    return true;
                }
                result_ok_payload = Some(payload);
            }
        }
    }
    let payload = result_ok_payload.unwrap_or_else(|| rt_unwrap_or_self(value));
    if payload.is_nil() {
        return false;
    }
    match payload.heap_type() {
        Some(HeapObjectType::Array) => super::collections::rt_array_len(payload) > 0,
        Some(HeapObjectType::String) => is_explicit_some || super::collections::rt_string_len(payload) > 0,
        Some(HeapObjectType::Dict) => super::dict::rt_dict_len(payload) > 0,
        _ => true,
    }
}

/// Map over an Option or Result value, preserving the absent variant.
/// The closure is a RuntimeValue containing a function pointer (RuntimeClosure).
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_option_map(value: RuntimeValue, closure: RuntimeValue) -> RuntimeValue {
    // If None/nil, return as-is
    if rt_is_none(value) {
        return value;
    }

    let mut result_ok = None;
    let mut was_raw_f64 = false;
    if let Some(p) = get_typed_ptr::<RuntimeEnum>(value, HeapObjectType::Enum) {
        let (enum_id, discriminant, reserved) = unsafe { ((*p).enum_id, (*p).discriminant, (*p).header.reserved) };
        was_raw_f64 = (reserved & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0;
        if is_result_enum_id(enum_id) {
            if discriminant == 1
                || discriminant == 4200179024
                || discriminant == hash_variant_discriminant("Err")
            {
                return value;
            }
            if discriminant == 0
                || discriminant == 2405352012
                || discriminant == hash_variant_discriminant("Ok")
            {
                result_ok = Some((enum_id, discriminant));
            }
        }
    }

    // Get function pointer from closure before allocating any temporary HeapFloat
    let func_ptr = rt_closure_func_ptr(closure);
    if func_ptr.is_null() {
        return RuntimeValue::NIL;
    }

    // Extract the payload from Some(x) or Ok(x), boxing raw f64 payloads into
    // HeapFloat so the closure receives a valid tagged RuntimeValue.
    let payload = rt_enum_payload_tagged(value);
    let facts = ClosureCallFacts::of(closure, 1);
    let payload_token = if was_raw_f64 && facts.consumes(0) {
        let tok = rt_float_unscoped_token(payload);
        (tok.to_raw() != 0).then_some(tok)
    } else {
        None
    };

    // Call the closure: fn(closure, payload) -> RuntimeValue
    // Closures are called with the closure itself as first arg (for captures) and the value as second
    let func: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue = unsafe { std::mem::transmute(func_ptr) };
    let result = func(closure, payload);

    if let Some((enum_id, discriminant)) = result_ok {
        // On Result::Ok, store float outputs (both HeapFloat and inline TAG_FLOAT)
        // as raw f64 bits stamped with RT_ENUM_FLAG_RAW_F64_PAYLOAD so typed
        // Result<f64, _> consumers read raw bits directly while erased/tagged
        // consumers re-box. Keep Option::Some outputs tagged so erased Option
        // consumers reading via rt_unwrap_or_self never see raw float bits.
        if result.is_float() {
            let raw_bits = RuntimeValue::from_raw(result.as_float().to_bits());
            let out = rt_enum_new_raw_f64(enum_id, discriminant, raw_bits);
            if let Some(tok) = payload_token {
                rt_float_release_fresh(tok);
            }
            if facts.fresh_result() && payload_token.map_or(true, |tok| tok.to_raw() != result.to_raw()) {
                rt_float_release_fresh(result);
            }
            return out;
        }
        let out = rt_enum_new(enum_id, discriminant, result);
        if let Some(tok) = payload_token {
            rt_float_release_fresh_unless_returned(tok, result);
        }
        return out;
    }

    let out = rt_option_some(result);
    if let Some(tok) = payload_token {
        rt_float_release_fresh_unless_returned(tok, result);
    }
    out
}

// ============================================================================
// Unique Pointer - Heap structure and SFFI functions
// ============================================================================
//
// Unique pointers provide single-owner semantics with RAII cleanup.
// They collaborate with GC by registering as roots when containing GC-managed values.

use crate::memory::gc::{register_unique_root, unregister_unique_root};

/// A heap-allocated unique pointer with GC root registration capability.
///
/// When the contained value references GC-managed objects, this unique pointer
/// registers as a GC root to prevent those objects from being collected.
#[repr(C)]
pub struct RuntimeUnique {
    pub header: HeapHeader,
    /// The wrapped RuntimeValue
    pub value: RuntimeValue,
    /// Flag indicating if GC tracing is needed (1 = yes, 0 = no)
    pub needs_trace: u8,
    /// Reserved for alignment
    pub reserved: [u8; 7],
}

/// Allocate a new unique pointer wrapping the given value.
/// If the value contains heap references, the unique pointer is registered as a GC root.
#[no_mangle]
pub extern "C" fn rt_unique_new(value: RuntimeValue) -> RuntimeValue {
    let size = std::mem::size_of::<RuntimeUnique>();
    let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc_zeroed("unique", layout) as *mut RuntimeUnique;

        (*ptr).header = HeapHeader::new(HeapObjectType::Unique, size as u32);
        (*ptr).value = value;
        (*ptr).needs_trace = if value.is_heap() { 1 } else { 0 };
        (*ptr).reserved = [0; 7];

        // Register as GC root if value contains heap references
        if (*ptr).needs_trace != 0 {
            register_unique_root(ptr as *mut u8);
        }

        RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader)
    }
}

/// Get the value inside a unique pointer (read-only).
#[no_mangle]
pub extern "C" fn rt_unique_get(unique: RuntimeValue) -> RuntimeValue {
    let Some(ptr) = get_typed_ptr::<RuntimeUnique>(unique, HeapObjectType::Unique) else {
        return RuntimeValue::NIL;
    };
    unsafe { (*ptr).value }
}

/// Set the value inside a unique pointer (mutable access / update).
/// Updates GC root registration if the new value's heap status differs.
#[no_mangle]
pub extern "C" fn rt_unique_set(unique: RuntimeValue, new_value: RuntimeValue) -> RuntimeValue {
    let Some(ptr) = get_typed_ptr_mut::<RuntimeUnique>(unique, HeapObjectType::Unique) else {
        return RuntimeValue::from_bool(false);
    };
    unsafe {
        let old_needs_trace = (*ptr).needs_trace;
        let new_needs_trace = if new_value.is_heap() { 1 } else { 0 };

        (*ptr).value = new_value;
        (*ptr).needs_trace = new_needs_trace;

        // Update GC root registration if needed
        if old_needs_trace == 0 && new_needs_trace != 0 {
            // Newly needs tracing, register as root
            register_unique_root(ptr as *mut u8);
        } else if old_needs_trace != 0 && new_needs_trace == 0 {
            // No longer needs tracing, unregister from roots
            unregister_unique_root(ptr as *mut u8);
        }

        RuntimeValue::from_bool(true)
    }
}

/// Free a unique pointer and unregister from GC roots.
#[no_mangle]
pub extern "C" fn rt_unique_free(unique: RuntimeValue) {
    let Some(ptr) = get_typed_ptr_mut::<RuntimeUnique>(unique, HeapObjectType::Unique) else {
        return;
    };
    if !super::heap::unregister_heap_ptr_checked(ptr as *mut HeapHeader) {
        return;
    }
    unsafe {
        // Unregister from GC roots if it was registered
        if (*ptr).needs_trace != 0 {
            unregister_unique_root(ptr as *mut u8);
        }

        let size = std::mem::size_of::<RuntimeUnique>();
        let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
}

/// Check if unique pointer needs GC tracing.
#[no_mangle]
pub extern "C" fn rt_unique_needs_trace(unique: RuntimeValue) -> RuntimeValue {
    let Some(ptr) = get_typed_ptr::<RuntimeUnique>(unique, HeapObjectType::Unique) else {
        return RuntimeValue::from_bool(false);
    };
    unsafe { RuntimeValue::from_bool((*ptr).needs_trace != 0) }
}

// ============================================================================
// Shared Pointer - Heap structure and SFFI functions
// ============================================================================
//
// Shared pointers (*T) provide reference-counted ownership semantics.
// Multiple owners can share the same value. The value is freed when
// the last owner releases it (ref count drops to 0).

use crate::memory::gc::{register_shared_root, unregister_shared_root};
use std::sync::atomic::{AtomicU64, Ordering};

/// A heap-allocated shared (reference-counted) pointer with GC root registration.
///
/// When the contained value references GC-managed objects, this shared pointer
/// registers as a GC root to prevent those objects from being collected.
#[repr(C)]
pub struct RuntimeShared {
    pub header: HeapHeader,
    /// The wrapped RuntimeValue
    pub value: RuntimeValue,
    /// Reference count (atomic for thread safety)
    pub ref_count: AtomicU64,
    /// Flag indicating if GC tracing is needed (1 = yes, 0 = no)
    pub needs_trace: u8,
    /// Reserved for alignment
    pub reserved: [u8; 7],
}

/// Allocate a new shared pointer wrapping the given value.
/// Initial reference count is 1.
#[no_mangle]
pub extern "C" fn rt_shared_new(value: RuntimeValue) -> RuntimeValue {
    let size = std::mem::size_of::<RuntimeShared>();
    let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc_zeroed("shared", layout) as *mut RuntimeShared;

        (*ptr).header = HeapHeader::new(HeapObjectType::Shared, size as u32);
        (*ptr).value = value;
        (*ptr).ref_count = AtomicU64::new(1);
        (*ptr).needs_trace = if value.is_heap() { 1 } else { 0 };
        (*ptr).reserved = [0; 7];

        // Register as GC root if value contains heap references
        if (*ptr).needs_trace != 0 {
            register_shared_root(ptr as *mut u8);
        }

        RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader)
    }
}

/// Get the value inside a shared pointer (read-only).
#[no_mangle]
pub extern "C" fn rt_shared_get(shared: RuntimeValue) -> RuntimeValue {
    let Some(ptr) = get_typed_ptr::<RuntimeShared>(shared, HeapObjectType::Shared) else {
        return RuntimeValue::NIL;
    };
    unsafe { (*ptr).value }
}

/// Increment the reference count (clone the shared pointer).
/// Returns the same shared pointer value.
#[no_mangle]
pub extern "C" fn rt_shared_clone(shared: RuntimeValue) -> RuntimeValue {
    let Some(ptr) = get_typed_ptr::<RuntimeShared>(shared, HeapObjectType::Shared) else {
        return RuntimeValue::NIL;
    };
    unsafe {
        (*ptr).ref_count.fetch_add(1, Ordering::SeqCst);
    }
    shared
}

/// Get the current reference count.
#[no_mangle]
pub extern "C" fn rt_shared_ref_count(shared: RuntimeValue) -> RuntimeValue {
    let Some(ptr) = get_typed_ptr::<RuntimeShared>(shared, HeapObjectType::Shared) else {
        return RuntimeValue::from_int(-1);
    };
    unsafe { RuntimeValue::from_int((*ptr).ref_count.load(Ordering::SeqCst) as i64) }
}

/// Decrement the reference count and free if it reaches zero.
/// Returns true if the shared pointer was freed, false otherwise.
#[no_mangle]
pub extern "C" fn rt_shared_release(shared: RuntimeValue) -> RuntimeValue {
    let Some(ptr) = get_typed_ptr_mut::<RuntimeShared>(shared, HeapObjectType::Shared) else {
        return RuntimeValue::from_bool(false);
    };
    unsafe {
        let old_count = (*ptr).ref_count.fetch_sub(1, Ordering::SeqCst);
        if old_count == 1 {
            if !super::heap::unregister_heap_ptr_checked(ptr as *mut HeapHeader) {
                return RuntimeValue::from_bool(false);
            }
            // Last reference, free the memory
            if (*ptr).needs_trace != 0 {
                unregister_shared_root(ptr as *mut u8);
            }
            let size = std::mem::size_of::<RuntimeShared>();
            let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
            std::alloc::dealloc(ptr as *mut u8, layout);
            RuntimeValue::from_bool(true)
        } else {
            RuntimeValue::from_bool(false)
        }
    }
}

/// Check if shared pointer needs GC tracing.
#[no_mangle]
pub extern "C" fn rt_shared_needs_trace(shared: RuntimeValue) -> RuntimeValue {
    let Some(ptr) = get_typed_ptr::<RuntimeShared>(shared, HeapObjectType::Shared) else {
        return RuntimeValue::from_bool(false);
    };
    unsafe { RuntimeValue::from_bool((*ptr).needs_trace != 0) }
}

/// Create a weak pointer from a shared pointer.
/// The weak pointer does not increment the reference count.
#[no_mangle]
pub extern "C" fn rt_shared_downgrade(shared: RuntimeValue) -> RuntimeValue {
    let Some(ptr) = get_typed_ptr::<RuntimeShared>(shared, HeapObjectType::Shared) else {
        return RuntimeValue::NIL;
    };
    // Create a weak pointer that references this shared pointer
    rt_weak_new(shared, ptr as *const u8 as u64)
}

// ============================================================================
// Weak Pointer - Heap structure and SFFI functions
// ============================================================================
//
// Weak pointers (-T) are non-owning references to shared pointers.
// They do not affect the reference count and can become dangling
// if all strong (shared) references are released.

/// A heap-allocated weak pointer referencing a shared pointer.
///
/// Weak pointers store the address of a RuntimeShared and check validity
/// before dereferencing.
#[repr(C)]
pub struct RuntimeWeak {
    pub header: HeapHeader,
    /// Address of the RuntimeShared this weak pointer references
    pub shared_addr: u64,
    /// The original shared RuntimeValue (for type checking)
    pub shared_value: RuntimeValue,
}

/// Allocate a new weak pointer referencing a shared pointer.
/// Internal function - use rt_shared_downgrade instead.
#[no_mangle]
pub extern "C" fn rt_weak_new(shared_value: RuntimeValue, shared_addr: u64) -> RuntimeValue {
    let size = std::mem::size_of::<RuntimeWeak>();
    let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc_zeroed("weak", layout) as *mut RuntimeWeak;

        (*ptr).header = HeapHeader::new(HeapObjectType::Borrow, size as u32);
        (*ptr).shared_addr = shared_addr;
        (*ptr).shared_value = shared_value;

        RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader)
    }
}

/// Attempt to upgrade a weak pointer to a shared pointer.
/// Returns NIL if the shared pointer has been freed.
/// If successful, increments the reference count and returns the shared pointer.
#[no_mangle]
pub extern "C" fn rt_weak_upgrade(weak: RuntimeValue) -> RuntimeValue {
    let Some(weak_ptr) = get_typed_ptr::<RuntimeWeak>(weak, HeapObjectType::Borrow) else {
        return RuntimeValue::NIL;
    };
    unsafe {
        let shared_addr = (*weak_ptr).shared_addr;
        if shared_addr == 0 {
            return RuntimeValue::NIL;
        }

        // Validate the shared pointer is still valid
        let shared_ptr = shared_addr as *const RuntimeShared;

        // Check if the header still indicates a shared pointer
        if (*shared_ptr).header.object_type != HeapObjectType::Shared {
            return RuntimeValue::NIL;
        }

        // Check if reference count is > 0 (not freed)
        let ref_count = (*shared_ptr).ref_count.load(Ordering::SeqCst);
        if ref_count == 0 {
            return RuntimeValue::NIL;
        }

        // Increment reference count and return the shared pointer
        (*shared_ptr).ref_count.fetch_add(1, Ordering::SeqCst);
        (*weak_ptr).shared_value
    }
}

/// Check if the weak pointer is still valid (shared pointer exists).
#[no_mangle]
pub extern "C" fn rt_weak_is_valid(weak: RuntimeValue) -> RuntimeValue {
    let Some(weak_ptr) = get_typed_ptr::<RuntimeWeak>(weak, HeapObjectType::Borrow) else {
        return RuntimeValue::from_bool(false);
    };
    unsafe {
        let shared_addr = (*weak_ptr).shared_addr;
        if shared_addr == 0 {
            return RuntimeValue::from_bool(false);
        }

        let shared_ptr = shared_addr as *const RuntimeShared;

        // Check header type and reference count
        if (*shared_ptr).header.object_type != HeapObjectType::Shared {
            return RuntimeValue::from_bool(false);
        }

        let ref_count = (*shared_ptr).ref_count.load(Ordering::SeqCst);
        RuntimeValue::from_bool(ref_count > 0)
    }
}

/// Free a weak pointer.
/// This does not affect the shared pointer's reference count.
#[no_mangle]
pub extern "C" fn rt_weak_free(weak: RuntimeValue) {
    let Some(ptr) = get_typed_ptr_mut::<RuntimeWeak>(weak, HeapObjectType::Borrow) else {
        return;
    };
    if !super::heap::unregister_heap_ptr_checked(ptr as *mut HeapHeader) {
        return;
    }
    unsafe {
        let size = std::mem::size_of::<RuntimeWeak>();
        let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
}

// ============================================================================
// Handle Pointer - Heap structure and SFFI functions
// ============================================================================
//
// Handle pointers are pool-allocated index-based references. They provide
// fast allocation from a pre-allocated pool and enable efficient memory
// management patterns. Unlike unique/shared pointers, handles don't use
// reference counting but rely on explicit pool management.
//
// A Handle contains:
// - header: Standard heap header
// - pool_index: Index into the pool
// - value: The stored RuntimeValue
// - valid: Whether the handle is still valid (not freed)

/// Runtime representation of a handle pointer.
#[repr(C)]
pub struct RuntimeHandle {
    pub header: HeapHeader,
    pub pool_index: u32,
    pub valid: u32, // 1 = valid, 0 = freed
    pub value: RuntimeValue,
}

/// Create a new handle pointer wrapping a value.
/// Allocates from the heap (a real pool implementation would use a pool allocator).
#[no_mangle]
pub extern "C" fn rt_handle_new(value: RuntimeValue) -> RuntimeValue {
    let size = std::mem::size_of::<RuntimeHandle>();
    let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc_zeroed("handle", layout) as *mut RuntimeHandle;

        // Use a simple counter for pool index (in a real impl, this would be from a pool)
        static NEXT_POOL_INDEX: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(1);
        let pool_index = NEXT_POOL_INDEX.fetch_add(1, Ordering::SeqCst);

        (*ptr).header = HeapHeader::new(HeapObjectType::Unique, size as u32); // Using Unique type for handles
        (*ptr).pool_index = pool_index;
        (*ptr).valid = 1;
        (*ptr).value = value;

        RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader)
    }
}

/// Get the value inside a handle pointer.
/// Returns NIL if the handle is invalid or freed.
#[no_mangle]
pub extern "C" fn rt_handle_get(handle: RuntimeValue) -> RuntimeValue {
    let ptr = handle.as_heap_ptr();
    if ptr.is_null() {
        return RuntimeValue::NIL;
    }

    unsafe {
        let handle_ptr = ptr as *const RuntimeHandle;
        if (*handle_ptr).valid == 0 {
            return RuntimeValue::NIL;
        }
        (*handle_ptr).value
    }
}

/// Set the value inside a handle pointer.
/// Returns success as a boolean RuntimeValue.
#[no_mangle]
pub extern "C" fn rt_handle_set(handle: RuntimeValue, new_value: RuntimeValue) -> RuntimeValue {
    let ptr = handle.as_heap_ptr();
    if ptr.is_null() {
        return RuntimeValue::from_bool(false);
    }

    unsafe {
        let handle_ptr = ptr as *mut RuntimeHandle;
        if (*handle_ptr).valid == 0 {
            return RuntimeValue::from_bool(false);
        }
        (*handle_ptr).value = new_value;
        RuntimeValue::from_bool(true)
    }
}

/// Free a handle pointer.
/// Marks the handle as invalid and deallocates the memory.
#[no_mangle]
pub extern "C" fn rt_handle_free(handle: RuntimeValue) {
    let ptr = handle.as_heap_ptr();
    if ptr.is_null() {
        return;
    }
    if !super::heap::unregister_heap_ptr_checked(ptr) {
        return;
    }

    unsafe {
        let handle_ptr = ptr as *mut RuntimeHandle;
        // Mark as invalid first
        (*handle_ptr).valid = 0;

        // Deallocate
        let size = std::mem::size_of::<RuntimeHandle>();
        let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }
}

/// Check if a handle pointer is still valid.
#[no_mangle]
pub extern "C" fn rt_handle_is_valid(handle: RuntimeValue) -> RuntimeValue {
    let ptr = handle.as_heap_ptr();
    if ptr.is_null() {
        return RuntimeValue::from_bool(false);
    }

    unsafe {
        let handle_ptr = ptr as *const RuntimeHandle;
        RuntimeValue::from_bool((*handle_ptr).valid != 0)
    }
}

#[cfg(test)]
#[path = "object_tests.rs"]
mod tests;

// ============================================================================
// Enum display-name registry (bug dupcheck_enum_interpolation_erased_value)
// ============================================================================

/// `(enum_id, discriminant)` -> `Enum::Variant` text plus payload arity, used
/// only to render a `RuntimeEnum` in string interpolation. Lockless
/// (`DashMap`, entry-or-insert: the first registration wins).
fn enum_display_names() -> &'static dashmap::DashMap<(u32, u32), (std::sync::Arc<str>, u32)> {
    static NAMES: std::sync::OnceLock<dashmap::DashMap<(u32, u32), (std::sync::Arc<str>, u32)>> =
        std::sync::OnceLock::new();
    NAMES.get_or_init(dashmap::DashMap::new)
}

/// Record the display name of one enum variant. `arity` is the payload element
/// count: 0 = unit, 1 = single value, n > 1 = payload boxed as an array.
pub fn register_enum_display_name(enum_id: u32, discriminant: u32, enum_name: &str, variant: &str, arity: u32) {
    let unflattened = enum_name
        .rsplit_once("__")
        .filter(|(prefix, _)| prefix.starts_with("__spl_flat_"))
        .map_or(enum_name, |(_, tail)| tail);
    let simple = unflattened.rsplit(['.', ':']).next().unwrap_or(unflattened);
    enum_display_names()
        .entry((enum_id, discriminant))
        .or_insert_with(|| (std::sync::Arc::from(format!("{simple}::{variant}")), arity));
}

/// Look up a registered variant: `(Enum::Variant, payload arity)`.
pub fn enum_display_name(enum_id: u32, discriminant: u32) -> Option<(std::sync::Arc<str>, u32)> {
    enum_display_names().get(&(enum_id, discriminant)).map(|e| e.value().clone())
}

/// Non-generic single-`f64` variants store verbatim IEEE-754 bits in the
/// enum payload word (see `lowering_expr_builtin.rs` `rt_enum_payload`).
/// Generic enums share one `enum_id` across instantiations, so they are never
/// marked here (`Box<f64>` and `Box<i64>` would collide).
fn raw_f64_enum_payloads() -> &'static dashmap::DashSet<(u32, u32)> {
    static RAW: std::sync::OnceLock<dashmap::DashSet<(u32, u32)>> = std::sync::OnceLock::new();
    RAW.get_or_init(dashmap::DashSet::new)
}

#[no_mangle]
pub extern "C" fn rt_enum_register_raw_f64_payload(enum_id: u32, discriminant: u32) {
    raw_f64_enum_payloads().insert((enum_id, discriminant));
}

pub fn enum_payload_is_raw_f64(enum_id: u32, discriminant: u32) -> bool {
    raw_f64_enum_payloads().contains(&(enum_id, discriminant))
}
