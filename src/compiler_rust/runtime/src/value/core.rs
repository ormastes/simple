//! Core RuntimeValue type and operations.

use crate::hir_core::ValueKind;

use super::heap::{HeapHeader, HeapObjectType};
use super::tags;

/// A 64-bit tagged runtime value.
///
/// This is the primary value type used in compiled code. It can represent
/// all Simple Language values in a single 64-bit word, with heap-allocated
/// objects stored as tagged pointers.
///
/// # Architecture Support
///
/// RuntimeValue always uses 64 bits regardless of the target architecture.
/// This design choice ensures:
/// - Consistent semantics across 32-bit and 64-bit platforms
/// - Full 61-bit integer range on all architectures
/// - Simpler codegen (no architecture-specific value representations)
///
/// On 32-bit platforms, this means:
/// - Values are 8 bytes (two 32-bit words)
/// - Heap pointers only use the lower 32 bits (upper 32 bits are zero)
/// - Slightly higher memory usage, but consistent behavior
///
/// # Value Layout
///
/// ```text
/// 64-bit word:
/// ┌─────────────────────────────────────────────────────────────┬─────┐
/// │                       Payload (61 bits)                     │ Tag │
/// │                                                             │(3b) │
/// └─────────────────────────────────────────────────────────────┴─────┘
///
/// Tags:
/// - 0b000 (TAG_INT):     Integer (payload is signed 61-bit value)
/// - 0b001 (TAG_HEAP):    Heap pointer (payload is 61-bit aligned pointer)
/// - 0b010 (TAG_FLOAT):   Float (payload is upper 61 bits of f64)
/// - 0b011 (TAG_SPECIAL): Special values (nil, bool, symbols)
/// ```
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct RuntimeValue(pub(crate) u64);

impl std::fmt::Debug for RuntimeValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // Heap-boxed floats carry TAG_HEAP; surface them as floats, not pointers.
        if self.is_float() {
            return write!(f, "RuntimeValue::Float({})", self.as_float());
        }
        if let Some(value) = self.as_heap_u64() {
            return write!(f, "RuntimeValue::UInt({value})");
        }
        match self.tag() {
            tags::TAG_INT => write!(f, "RuntimeValue::Int({})", self.as_int()),
            tags::TAG_FLOAT => write!(f, "RuntimeValue::Float({})", self.as_float()),
            tags::TAG_SPECIAL => {
                let payload = self.payload();
                match payload {
                    tags::SPECIAL_NIL => write!(f, "RuntimeValue::Nil"),
                    tags::SPECIAL_TRUE => write!(f, "RuntimeValue::Bool(true)"),
                    _ if self.is_char() => write!(f, "RuntimeValue::Char({:?})", self.as_char().unwrap_or(char::REPLACEMENT_CHARACTER)),
                    tags::SPECIAL_FALSE => write!(f, "RuntimeValue::Bool(false)"),
                    _ => write!(f, "RuntimeValue::Symbol({})", payload),
                }
            }
            tags::TAG_HEAP => write!(f, "RuntimeValue::Heap({:p})", self.as_heap_ptr()),
            _ => write!(f, "RuntimeValue(0x{:016x})", self.0),
        }
    }
}

impl PartialEq for RuntimeValue {
    fn eq(&self, other: &Self) -> bool {
        // Floats (inline TAG_FLOAT or heap-boxed) compare by VALUE, not by raw
        // bits: two heap-boxed floats holding the same double are distinct
        // pointers, so a raw-bits compare would wrongly report them unequal.
        // (IEEE semantics: NaN != NaN, -0.0 == 0.0.)
        if self.is_float() || other.is_float() {
            return self.is_float() && other.is_float() && self.as_float() == other.as_float();
        }
        if let Some(left) = self.as_heap_u64() {
            return other.as_heap_u64().map_or_else(
                || other.is_int() && other.as_int() >= 0 && left == other.as_int() as u64,
                |right| left == right,
            );
        }
        if let Some(right) = other.as_heap_u64() {
            return self.is_int() && self.as_int() >= 0 && self.as_int() as u64 == right;
        }
        self.0 == other.0
    }
}

impl Eq for RuntimeValue {}

impl std::hash::Hash for RuntimeValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        // Floats must hash by VALUE to stay consistent with the value-based Eq
        // above: two heap-boxed floats of the same double are distinct pointers,
        // so hashing raw bits would break the `a == b => hash(a) == hash(b)`
        // invariant (dict/HashMap float-key misses). Normalize -0.0 to 0.0 so
        // the two IEEE-equal zeros hash identically.
        if self.is_float() {
            let mut d = self.as_float();
            if d == 0.0 {
                d = 0.0;
            }
            d.to_bits().hash(state);
        } else if let Some(value) = self.as_heap_u64() {
            if value <= ((1u64 << 60) - 1) {
                RuntimeValue::from_int(value as i64).to_raw().hash(state);
            } else {
                0x5549_4e54_5f55_3634u64.hash(state);
                value.hash(state);
            }
        } else {
            self.0.hash(state);
        }
    }
}

impl PartialOrd for RuntimeValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RuntimeValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Floats (inline or heap-boxed) order by VALUE using IEEE total order,
        // regardless of pointer identity or tag form. Non-float values keep the
        // tag-then-payload ordering below.
        if self.is_float() && other.is_float() {
            return self.as_float().total_cmp(&other.as_float());
        }
        match (self.as_heap_u64(), other.as_heap_u64()) {
            (Some(left), Some(right)) => return left.cmp(&right),
            (Some(_), None) if other.is_int() && other.as_int() < 0 => return std::cmp::Ordering::Greater,
            (Some(left), None) if other.is_int() => return left.cmp(&(other.as_int() as u64)),
            (None, Some(_)) if self.is_int() && self.as_int() < 0 => return std::cmp::Ordering::Less,
            (None, Some(right)) if self.is_int() => return (self.as_int() as u64).cmp(&right),
            _ => {}
        }
        // Order by tag first, then by payload
        // This provides a total ordering for BTreeMap/BTreeSet
        match self.tag().cmp(&other.tag()) {
            std::cmp::Ordering::Equal => {
                // Same tag, compare payloads
                match self.tag() {
                    tags::TAG_FLOAT => {
                        // For floats, use total ordering (NaN sorts last)
                        let self_f = self.as_float();
                        let other_f = other.as_float();
                        self_f.total_cmp(&other_f)
                    }
                    _ => {
                        // For everything else, compare raw bits
                        self.0.cmp(&other.0)
                    }
                }
            }
            other_ord => other_ord,
        }
    }
}

impl Default for RuntimeValue {
    fn default() -> Self {
        Self::NIL
    }
}

impl RuntimeValue {
    /// The NIL value constant
    pub const NIL: RuntimeValue = RuntimeValue::from_special(tags::SPECIAL_NIL);
    /// The TRUE value constant
    pub const TRUE: RuntimeValue = RuntimeValue::from_special(tags::SPECIAL_TRUE);
    /// The FALSE value constant
    pub const FALSE: RuntimeValue = RuntimeValue::from_special(tags::SPECIAL_FALSE);

    /// Create a RuntimeValue from raw bits
    #[inline]
    pub const fn from_raw(bits: u64) -> Self {
        Self(bits)
    }

    /// Get the raw bits of this value
    #[inline]
    pub const fn to_raw(self) -> u64 {
        self.0
    }

    /// Whether this value is self-contained in its 64-bit representation.
    ///
    /// Safe cross-domain transports may copy these bits. Heap-tagged values
    /// are addresses into this process and require a typed graph codec,
    /// immutable object handle, or ownership envelope instead.
    #[inline]
    pub const fn is_inline_transfer_value(self) -> bool {
        matches!(self.tag(), tags::TAG_INT | tags::TAG_FLOAT | tags::TAG_SPECIAL)
    }

    /// Get the tag bits (lowest 3 bits)
    #[inline]
    pub const fn tag(self) -> u64 {
        self.0 & tags::TAG_MASK
    }

    /// Get the payload (upper 61 bits)
    #[inline]
    pub const fn payload(self) -> u64 {
        self.0 >> 3
    }

    /// Create a value from tag and payload
    #[inline]
    pub(crate) const fn from_tag_payload(tag: u64, payload: u64) -> Self {
        Self((payload << 3) | tag)
    }

    /// Create a special value (nil, bool, symbol)
    #[inline]
    pub(crate) const fn from_special(payload: u64) -> Self {
        Self::from_tag_payload(tags::TAG_SPECIAL, payload)
    }

    // =========================================================================
    // Integer operations
    // =========================================================================

    /// Create an integer value
    ///
    /// Note: Only 61-bit signed integers can be stored directly.
    /// Larger integers would need heap allocation.
    #[inline]
    pub fn from_int(i: i64) -> Self {
        Self::from_int_scoped(i, true)
    }

    /// `from_int`, but a heap box for a wide value is NOT registered with the
    /// open transient heap scope. For values stored into a long-lived container
    /// (the array unpack path), where freeing the box at the end of whatever
    /// scope happens to be open would leave the container dangling.
    #[inline]
    pub(crate) fn from_int_unscoped(i: i64) -> Self {
        Self::from_int_scoped(i, false)
    }

    #[inline]
    fn from_int_scoped(i: i64, track_in_scope: bool) -> Self {
        // The inline channel is a 61-bit SIGNED field (`i << 3`, tag 0). An
        // unconditional shift silently destroyed everything wider: 2^60 came
        // back with its sign flipped, 2^62 came back 0, i64::MAX came back -1 —
        // no error, no crash, just a different number. Values that fit keep the
        // BIT-IDENTICAL `i << 3` immediate, so in-range behaviour, and every
        // consumer that pattern-matches on TAG_INT, is unchanged. Only what
        // cannot fit is heap-boxed, mirroring `from_float`/`from_u64` exactly.
        // doc/08_tracking/bug/int61_bit_truncation_jit_scalars_and_native_container_boxing_2026-08-09.md
        // doc/08_tracking/bug/runtime_from_int_still_truncates_61bit_2026-08-17.md
        if Self::fits_inline_int(i) {
            return Self((i as u64) << 3);
        }
        let size = std::mem::size_of::<super::heap::HeapInt>();
        let Ok(layout) = std::alloc::Layout::from_size_align(size, 8) else {
            // Cannot describe the allocation: fall back to the lossy inline
            // form rather than crash, exactly as `from_float` does.
            return Self((i as u64) << 3);
        };
        unsafe {
            let ptr = crate::oom::alloc("boxed integer", layout) as *mut super::heap::HeapInt;
            (*ptr).header = HeapHeader::new(HeapObjectType::Int, size as u32);
            if !track_in_scope || super::collections::rt_allocation_owner_identity_v1() == 0 {
                (*ptr).header.reserved |= super::heap::HeapFloat::FRESH_RELEASE_ALLOWED;
            }
            (*ptr).value = i;
            let boxed = Self::from_heap_ptr(ptr as *mut HeapHeader);
            if track_in_scope {
                super::collections::track_transient_heap(boxed)
            } else {
                boxed
            }
        }
    }

    /// Number of bits available to the inline signed-integer payload.
    ///
    /// `from_int` stores `(i as u64) << 3` and `as_int` recovers
    /// `(bits as i64) >> 3`, so the payload is a 64 - 3 = 61-bit two's
    /// complement field.
    pub const INLINE_INT_BITS: u32 = 61;

    /// Whether `i` survives the inline 61-bit payload without loss — i.e.
    /// whether `from_int(i).as_int() == i` would hold for the inline encoding.
    ///
    /// The representable range is asymmetric, exactly as two's complement
    /// requires: `-2^60 ..= 2^60 - 1`. In particular `-(1 << 60)` fits and
    /// `1 << 60` does not.
    ///
    /// This predicate is the *specification* of the inline channel's capacity,
    /// and `from_int` consults it: anything that fits keeps the bit-identical
    /// inline `i << 3` encoding, anything that does not is heap-boxed into a
    /// `HeapInt` (`HeapObjectType::Int`) and decoded again by `as_int` /
    /// `as_heap_i64`. Pinned by `runtime/tests/boxed_int_wide_roundtrip.rs`.
    /// `doc/08_tracking/bug/seed_jit_boxed_int_61bit_drops_high_bits_2026-07-22.md`,
    /// `doc/08_tracking/bug/runtime_from_int_still_truncates_61bit_2026-08-17.md`.
    #[inline]
    pub const fn fits_inline_int(i: i64) -> bool {
        const MIN: i64 = -(1i64 << (RuntimeValue::INLINE_INT_BITS - 1));
        const MAX: i64 = (1i64 << (RuntimeValue::INLINE_INT_BITS - 1)) - 1;
        i >= MIN && i <= MAX
    }

    /// Check if this is an integer
    #[inline]
    pub const fn is_int(self) -> bool {
        self.tag() == tags::TAG_INT
    }

    /// Get the integer value (undefined behavior if not an int)
    #[inline]
    pub fn as_int(self) -> i64 {
        // Wide signed/unsigned values live in `HeapInt`/`HeapUInt` leaves and
        // carry TAG_HEAP, so the inline sign-extension below would return a
        // raw POINTER. `heap_type()` is an O(1) registry lookup performed
        // BEFORE any dereference, so a stray i64 that happens to alias
        // TAG_HEAP is never dereferenced.
        if self.tag() == tags::TAG_HEAP {
            match self.heap_type() {
                Some(HeapObjectType::Int) => {
                    return unsafe { (*(self.as_heap_ptr() as *const super::heap::HeapInt)).value };
                }
                Some(HeapObjectType::UInt) => {
                    return unsafe { (*(self.as_heap_ptr() as *const super::heap::HeapUInt)).value as i64 };
                }
                _ => {}
            }
        }
        // Sign-extend from 61 bits
        (self.0 as i64) >> 3
    }

    // =========================================================================
    // Float operations
    // =========================================================================

    /// Create a float value.
    ///
    /// Floats are HEAP-BOXED (lossless): the old inline `TAG_FLOAT` form stored
    /// only `bits >> 3`, silently zeroing the low 3 mantissa bits, so a
    /// container/Any float lost precision ([0.1][0] != 0.1). We now allocate a
    /// `HeapFloat` leaf object that stores the full double and return a tagged
    /// heap pointer. Scalar f64 held in native registers is unaffected — only
    /// values that enter the tagged RuntimeValue representation box here.
    #[inline]
    pub fn from_float(f: f64) -> Self {
        let size = std::mem::size_of::<super::heap::HeapFloat>();
        let layout = match std::alloc::Layout::from_size_align(size, 8) {
            Ok(l) => l,
            Err(_) => {
                let bits = f.to_bits();
                return Self::from_tag_payload(tags::TAG_FLOAT, bits >> 3);
            }
        };
        unsafe {
            let ptr = crate::oom::alloc("boxed float", layout) as *mut super::heap::HeapFloat;
            (*ptr).header = super::heap::HeapHeader::new(HeapObjectType::Float, size as u32);
            if super::collections::rt_allocation_owner_identity_v1() == 0 {
                (*ptr).header.reserved |= super::heap::HeapFloat::FRESH_RELEASE_ALLOWED;
            }
            (*ptr).value = f;
            super::collections::track_transient_heap(Self::from_heap_ptr(ptr as *mut HeapHeader))
        }
    }

    /// Pointer to the boxed `HeapFloat` if this value is a heap-boxed float,
    /// else `None`. The registry membership check (inside `heap_type`) is a pure
    /// O(1) HashSet lookup performed BEFORE any dereference, so a stray i64 that
    /// aliases TAG_HEAP is never dereferenced.
    #[inline]
    pub fn as_heap_float_ptr(self) -> Option<*const super::heap::HeapFloat> {
        if matches!(self.heap_type(), Some(HeapObjectType::Float)) {
            Some(self.as_heap_ptr() as *const super::heap::HeapFloat)
        } else {
            None
        }
    }

    /// Check if this is a float (heap-boxed, or a legacy inline `TAG_FLOAT`).
    #[inline]
    pub fn is_float(self) -> bool {
        self.tag() == tags::TAG_FLOAT || self.as_heap_float_ptr().is_some()
    }

    /// Get the float value (undefined behavior if not a float).
    #[inline]
    pub fn as_float(self) -> f64 {
        if self.tag() == tags::TAG_FLOAT {
            // Legacy inline form (low 3 mantissa bits already lost at box time).
            return f64::from_bits(self.payload() << 3);
        }
        if let Some(ptr) = self.as_heap_float_ptr() {
            return unsafe { (*ptr).value };
        }
        let mut cur = self;
        for _ in 0..32 {
            let Some((uid, inner)) = cur.as_heap_unit() else {
                break;
            };
            if (uid & super::heap::UNIT_TYPE_ID_NONSCALAR_BIT) != 0 {
                break;
            }
            cur = inner;
            if cur.tag() == tags::TAG_FLOAT {
                return f64::from_bits(cur.payload() << 3);
            }
            if let Some(ptr) = cur.as_heap_float_ptr() {
                return unsafe { (*ptr).value };
            }
        }
        // Defensive: not a float. Preserve the old inline interpretation.
        f64::from_bits(self.payload() << 3)
    }

    /// Box a u64 losslessly for an erased RuntimeValue slot. All u64 values,
    /// including 0..=7, use the heap form so payload bits cannot alias tags.
    #[inline]
    pub fn from_u64(value: u64) -> Self {
        let size = std::mem::size_of::<super::heap::HeapUInt>();
        let Ok(layout) = std::alloc::Layout::from_size_align(size, 8) else {
            return Self::NIL;
        };
        unsafe {
            let ptr = crate::oom::alloc("boxed integer", layout) as *mut super::heap::HeapUInt;
            (*ptr).header = HeapHeader::new(HeapObjectType::UInt, size as u32);
            if super::collections::rt_allocation_owner_identity_v1() == 0 {
                (*ptr).header.reserved |= super::heap::HeapFloat::FRESH_RELEASE_ALLOWED;
            }
            (*ptr).value = value;
            super::collections::track_transient_heap(Self::from_heap_ptr(ptr as *mut HeapHeader))
        }
    }

    #[inline]
    pub fn as_heap_u64(self) -> Option<u64> {
        if matches!(self.heap_type(), Some(HeapObjectType::UInt)) {
            Some(unsafe { (*(self.as_heap_ptr() as *const super::heap::HeapUInt)).value })
        } else {
            None
        }
    }

    pub fn from_unit(unit_type_id: u64, inner_tagged_val: Self) -> Self {
        let size = std::mem::size_of::<super::heap::HeapUnit>();
        let Ok(layout) = std::alloc::Layout::from_size_align(size, 8) else {
            return Self::NIL;
        };
        unsafe {
            let ptr = crate::oom::alloc("boxed unit", layout) as *mut super::heap::HeapUnit;
            (*ptr).header = HeapHeader::new(HeapObjectType::Unit, size as u32);
            (*ptr).unit_type_id = unit_type_id;
            (*ptr).inner_tagged_val = inner_tagged_val;
            super::collections::track_transient_heap(Self::from_heap_ptr(ptr as *mut HeapHeader))
        }
    }

    #[inline]
    pub fn as_heap_unit(self) -> Option<(u64, Self)> {
        if matches!(self.heap_type(), Some(HeapObjectType::Unit)) {
            let ptr = self.as_heap_ptr() as *const super::heap::HeapUnit;
            Some(unsafe { ((*ptr).unit_type_id, (*ptr).inner_tagged_val) })
        } else {
            None
        }
    }

    /// Decode this value as a collection INDEX.
    ///
    /// An index may legitimately arrive in any of the three integer
    /// representations the tagged value uses: the inline 61-bit signed form
    /// (`TAG_INT`), a heap-boxed wide signed int (`HeapObjectType::Int`), and a
    /// heap-boxed unsigned int (`HeapObjectType::UInt`, produced by `from_u64`
    /// for every `u64`/`usize`-typed value). `is_int()` only recognises the
    /// first, so `rt_index_get`/`rt_index_set` used to answer NIL/false for a
    /// `u64` index — indexing a `text`, array or tuple with a `u64` variable
    /// silently produced nil rather than the element. This accessor is the
    /// single decode point those entry points share.
    #[inline]
    pub fn as_index_i64(self) -> Option<i64> {
        if self.is_int() {
            return Some(self.as_int());
        }
        if let Some(value) = self.as_heap_i64() {
            return Some(value);
        }
        if let Some(value) = self.as_heap_u64() {
            return i64::try_from(value).ok();
        }
        None
    }

    /// The payload of a heap-boxed wide SIGNED integer, if this is one.
    #[inline]
    pub fn as_heap_i64(self) -> Option<i64> {
        if matches!(self.heap_type(), Some(HeapObjectType::Int)) {
            Some(unsafe { (*(self.as_heap_ptr() as *const super::heap::HeapInt)).value })
        } else {
            None
        }
    }

    // =========================================================================
    // Boolean operations
    // =========================================================================

    /// Create a boolean value
    #[inline]
    pub const fn from_bool(b: bool) -> Self {
        if b {
            Self::TRUE
        } else {
            Self::FALSE
        }
    }

    /// Check if this is a boolean
    #[inline]
    pub const fn is_bool(self) -> bool {
        self.tag() == tags::TAG_SPECIAL
            && (self.payload() == tags::SPECIAL_TRUE || self.payload() == tags::SPECIAL_FALSE)
    }

    /// Get the boolean value (returns false if not a bool)
    #[inline]
    pub const fn as_bool(self) -> bool {
        self.tag() == tags::TAG_SPECIAL && self.payload() == tags::SPECIAL_TRUE
    }

    // =========================================================================
    // Nil operations
    // =========================================================================

    /// Check if this is nil
    #[inline]
    pub const fn is_nil(self) -> bool {
        self.0 == Self::NIL.0
    }

    // =========================================================================
    // Char operations (ADR-005)
    // =========================================================================

    /// Create a char value from a Unicode scalar value. Returns None for a
    /// surrogate or a value above U+10FFFF.
    #[inline]
    pub fn from_char_code(code: u32) -> Option<Self> {
        char::from_u32(code).map(|c| Self::from_char(c))
    }

    /// Create a char value.
    #[inline]
    pub const fn from_char(c: char) -> Self {
        Self::from_special(tags::SPECIAL_CHAR_BASE | (c as u64))
    }

    /// Check if this is a char value.
    #[inline]
    pub const fn is_char(self) -> bool {
        self.tag() == tags::TAG_SPECIAL
            && (self.payload() & !tags::SPECIAL_CHAR_MASK) == tags::SPECIAL_CHAR_BASE
    }

    /// The char, if this is a char value.
    #[inline]
    pub fn as_char(self) -> Option<char> {
        if self.is_char() {
            char::from_u32((self.payload() & tags::SPECIAL_CHAR_MASK) as u32)
        } else {
            None
        }
    }

    // =========================================================================
    // Heap pointer operations
    // =========================================================================

    /// Convert a pointer to u64 (works on both 32-bit and 64-bit platforms).
    #[inline]
    fn ptr_to_u64<T>(ptr: *const T) -> u64 {
        // On 32-bit: usize is 4 bytes, so this zero-extends to 64 bits
        // On 64-bit: usize is 8 bytes, direct conversion
        ptr as usize as u64
    }

    /// Convert u64 to pointer (works on both 32-bit and 64-bit platforms).
    #[inline]
    fn u64_to_ptr<T>(value: u64) -> *mut T {
        // On 32-bit: truncates to lower 32 bits (which is correct since
        //            upper 32 bits should be zero for valid 32-bit pointers)
        // On 64-bit: direct conversion
        value as usize as *mut T
    }

    /// Create a heap pointer value
    ///
    /// # Safety
    /// The pointer must be valid and properly aligned (8-byte alignment).
    /// On 32-bit systems, only the lower 32 bits of the pointer are used.
    #[inline]
    pub unsafe fn from_heap_ptr(ptr: *mut HeapHeader) -> Self {
        debug_assert!(!ptr.is_null());
        super::heap::register_heap_ptr(ptr);
        let ptr_bits = Self::ptr_to_u64(ptr);
        debug_assert!(ptr_bits & tags::TAG_MASK == 0, "pointer not aligned");
        Self(ptr_bits | tags::TAG_HEAP)
    }

    /// Check if this is a heap pointer
    #[inline]
    pub const fn is_heap(self) -> bool {
        self.tag() == tags::TAG_HEAP
    }

    /// Get the heap pointer (null if not a heap value)
    #[inline]
    pub fn as_heap_ptr(self) -> *mut HeapHeader {
        if self.is_heap() {
            Self::u64_to_ptr(self.0 & !tags::TAG_MASK)
        } else {
            std::ptr::null_mut()
        }
    }

    /// Get the heap object type (returns None if not a heap value)
    #[inline]
    pub fn heap_type(self) -> Option<HeapObjectType> {
        if self.is_heap() {
            let ptr = self.as_heap_ptr();
            let addr = ptr as usize;
            if !ptr.is_null() && addr >= 4096 && addr & 0x7 == 0 && super::heap::is_registered_heap_ptr(ptr) {
                Some(unsafe { (*ptr).object_type })
            } else {
                None
            }
        } else {
            None
        }
    }

    // =========================================================================
    // Truthiness
    // =========================================================================

    /// Check if this value is "truthy" (non-zero, non-nil, non-empty)
    #[inline]
    pub fn truthy(self) -> bool {
        // ADR-005: a char has no truthiness (type error). Fail closed rather than
        // silently returning false.
        if self.is_char() {
            panic!("truthiness of a char is a type error; compare explicitly");
        }
        // Heap-boxed floats carry TAG_HEAP; a boxed 0.0 must be falsy, not
        // "truthy because the pointer exists".
        if self.is_float() {
            return self.as_float() != 0.0;
        }
        if let Some(value) = self.as_heap_u64() {
            return value != 0;
        }
        if let Some(value) = self.as_heap_i64() {
            return value != 0;
        }
        match self.tag() {
            tags::TAG_INT => self.as_int() != 0,
            tags::TAG_FLOAT => self.as_float() != 0.0,
            tags::TAG_SPECIAL => self.payload() == tags::SPECIAL_TRUE,
            tags::TAG_HEAP => {
                if self.heap_type() == Some(HeapObjectType::String) {
                    return super::collections::rt_string_len(self) > 0;
                }
                if let Some((uid, inner)) = self.as_heap_unit() {
                    if (uid & super::heap::UNIT_TYPE_ID_NONSCALAR_BIT) != 0 {
                        return true;
                    }
                    return inner.truthy();
                }
                // Heap objects are truthy if they exist
                !self.as_heap_ptr().is_null()
            }
            _ => false,
        }
    }

    // =========================================================================
    // Type checking
    // =========================================================================

    /// Create a deep copy of this value.
    ///
    /// For primitive values (int, float, bool, nil), returns self.
    /// For heap objects, creates a deep copy of the underlying data.
    ///
    /// This is used for isolated threads to ensure no shared mutable state.
    pub fn deep_copy(self) -> Self {
        self.clone_for_isolated_thread().unwrap_or(Self::NIL)
    }

    /// Prepare one input for an isolated OS thread.
    ///
    /// Inline values are copied. Explicit synchronized channel handles may be
    /// shared. Immutable heap leaves (strings, boxed numeric scalars) and
    /// acyclic object/enum graphs are deep-copied so the child owns an
    /// independent copy — the parent may free or mutate its original without
    /// affecting the child. Mutable containers (arrays, dicts, ...) and other
    /// heap graphs still fail closed until a real typed graph clone, frozen
    /// handle, or owned-region move is available. `Option` preserves the
    /// distinction between a valid NIL input and rejection.
    pub fn clone_for_isolated_thread(self) -> Option<Self> {
        self.clone_for_isolated_thread_into(&mut Vec::new())
    }

    /// [`Self::clone_for_isolated_thread`], appending every heap object it
    /// allocated to `created`. A refused copy frees its own partial graph.
    pub(crate) fn clone_for_isolated_thread_into(self, created: &mut Vec<Self>) -> Option<Self> {
        let first = created.len();
        let copy = self.clone_for_isolated_thread_depth(0, created);
        if copy.is_none() {
            created.drain(first..).for_each(super::collections::free_transient_heap);
        }
        copy
    }

    /// Depth-bounded worker for [`Self::clone_for_isolated_thread`]: object
    /// graphs may contain reference cycles, and an unbounded recursive copy
    /// would overflow the stack. The bound is generous for real configs and
    /// far below any stack danger; exceeding it fails the spawn closed.
    fn clone_for_isolated_thread_depth(self, depth: u32, created: &mut Vec<Self>) -> Option<Self> {
        const MAX_ISOLATED_CLONE_DEPTH: u32 = 64;
        if depth > MAX_ISOLATED_CLONE_DEPTH {
            return None;
        }
        let copy = match self.tag() {
            tags::TAG_INT | tags::TAG_FLOAT | tags::TAG_SPECIAL => return Some(self),
            tags::TAG_HEAP => match super::heap::registered_heap_type(self) {
                Some(HeapObjectType::Channel) => return Some(self),
                // Immutable leaves: copy the bytes/value into a fresh heap
                // object so the child's copy outlives the parent's original.
                // Allocate only AFTER with_typed_ptr returns: it holds the
                // registry shard lock, and registering a copy that hashes to
                // the same shard would deadlock on it.
                Some(HeapObjectType::String) => {
                    super::heap::with_typed_ptr::<super::collections::RuntimeString, _>(
                        self,
                        HeapObjectType::String,
                        |ptr| unsafe { (*ptr).as_bytes().to_vec() },
                    )
                    .map(|bytes| super::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64))
                }
                Some(HeapObjectType::Float) => super::heap::with_typed_ptr::<super::heap::HeapFloat, _>(
                    self,
                    HeapObjectType::Float,
                    |ptr| unsafe { (*ptr).value },
                )
                .map(RuntimeValue::from_float),
                Some(HeapObjectType::UInt) => super::heap::with_typed_ptr::<super::heap::HeapUInt, _>(
                    self,
                    HeapObjectType::UInt,
                    |ptr| unsafe { (*ptr).value },
                )
                .map(RuntimeValue::from_u64),
                Some(HeapObjectType::Int) => super::heap::with_typed_ptr::<super::heap::HeapInt, _>(
                    self,
                    HeapObjectType::Int,
                    |ptr| unsafe { (*ptr).value },
                )
                .map(RuntimeValue::from_int),
                Some(HeapObjectType::Unit) => {
                    let (uid, inner) = self.as_heap_unit()?;
                    let cloned_inner = inner.clone_for_isolated_thread_depth(depth + 1, created)?;
                    Some(RuntimeValue::from_unit(uid, cloned_inner))
                }
                // Class/struct instances: a fresh object with the same class
                // identity and every field independently cloned. A field that
                // cannot be cloned (mutable container, cycle past the depth
                // bound) rejects the whole spawn, exactly like before.
                Some(HeapObjectType::Object) => {
                    let (class_id, field_count, fields) =
                        super::heap::with_typed_ptr::<super::objects::RuntimeObject, _>(
                            self,
                            HeapObjectType::Object,
                            |ptr| unsafe {
                                (
                                    (*ptr).class_id,
                                    (*ptr).field_count,
                                    (*ptr).fields().to_vec(),
                                )
                            },
                        )?;
                    let copy = super::objects::rt_object_new(class_id, field_count);
                    if !copy.is_heap() {
                        return None;
                    }
                    // Listed before its fields: one of them may be refused.
                    created.push(copy);
                    for (index, field) in fields.into_iter().enumerate() {
                        let Some(cloned_field) = field.clone_for_isolated_thread_depth(depth + 1, created)
                        else {
                            return None;
                        };
                        if !super::objects::rt_object_field_set(copy, index as u32, cloned_field) {
                            return None;
                        }
                    }
                    return Some(copy);
                }
                // Enum values: same enum identity, payload cloned recursively.
                Some(HeapObjectType::Enum) => {
                    let (enum_id, discriminant, payload, flags) =
                        super::heap::with_typed_ptr::<super::objects::RuntimeEnum, _>(
                            self,
                            HeapObjectType::Enum,
                            |ptr| unsafe {
                                ((*ptr).enum_id, (*ptr).discriminant, (*ptr).payload, (*ptr).header.reserved)
                            },
                        )?;
                    let cloned_payload = if (flags & super::objects::RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 {
                        payload
                    } else {
                        payload.clone_for_isolated_thread_depth(depth + 1, created)?
                    };
                    Some(super::objects::enum_new_with_flags(
                        enum_id,
                        discriminant,
                        cloned_payload,
                        flags,
                    ))
                }
                _ => None,
            },
            _ => None,
        }?;
        if copy.is_heap() {
            created.push(copy);
        }
        Some(copy)
    }

    /// Get a string representation of this value's type
    pub fn type_name(self) -> &'static str {
        // Heap-boxed floats carry TAG_HEAP; report them as floats.
        if self.is_float() {
            return "float";
        }
        match self.tag() {
            tags::TAG_INT => "int",
            tags::TAG_FLOAT => "float",
            tags::TAG_SPECIAL => {
                let payload = self.payload();
                match payload {
                    tags::SPECIAL_NIL => "nil",
                    tags::SPECIAL_TRUE | tags::SPECIAL_FALSE => "bool",
                    _ if self.is_char() => "char",
                    _ => "symbol",
                }
            }
            tags::TAG_HEAP => match self.heap_type() {
                Some(HeapObjectType::String) => "string",
                Some(HeapObjectType::Array) => "array",
                Some(HeapObjectType::Dict) => "dict",
                Some(HeapObjectType::Tuple) => "tuple",
                Some(HeapObjectType::Object) => "object",
                Some(HeapObjectType::Closure) => "closure",
                Some(HeapObjectType::Enum) => "enum",
                Some(HeapObjectType::Future) => "future",
                Some(HeapObjectType::Generator) => "generator",
                Some(HeapObjectType::Actor) => "actor",
                Some(HeapObjectType::Unique) => "unique",
                Some(HeapObjectType::Shared) => "shared",
                Some(HeapObjectType::Borrow) => "borrow",
                Some(HeapObjectType::Channel) => "channel",
                Some(HeapObjectType::Weak) => "weak",
                Some(HeapObjectType::ContractViolation) => "contract_violation",
                Some(HeapObjectType::Mutex) => "mutex",
                Some(HeapObjectType::RwLock) => "rwlock",
                Some(HeapObjectType::Semaphore) => "semaphore",
                Some(HeapObjectType::Barrier) => "barrier",
                Some(HeapObjectType::Atomic) => "atomic",
                Some(HeapObjectType::MonoioFuture) => "monoio_future",
                Some(HeapObjectType::HashMap) => "hashmap",
                Some(HeapObjectType::BTreeMap) => "btreemap",
                Some(HeapObjectType::HashSet) => "hashset",
                Some(HeapObjectType::BTreeSet) => "btreeset",
                Some(HeapObjectType::FfiObject) => "sffi_object",
                // Unreachable in practice: the early `is_float()` guard above
                // handles heap-boxed floats before this match.
                Some(HeapObjectType::Float) => "float",
                Some(HeapObjectType::UInt) => "int",
                Some(HeapObjectType::Int) => "int",
                Some(HeapObjectType::Unit) => "unit",
                None => "null",
            },
            _ => "unknown",
        }
    }

    /// Get the abstract value kind from hir-core.
    ///
    /// This provides a unified type abstraction shared with the interpreter.
    pub fn value_kind(self) -> ValueKind {
        // Heap-boxed floats carry TAG_HEAP; report them as floats.
        if self.is_float() {
            return ValueKind::Float;
        }
        match self.tag() {
            tags::TAG_INT => ValueKind::Int,
            tags::TAG_FLOAT => ValueKind::Float,
            tags::TAG_SPECIAL => {
                let payload = self.payload();
                match payload {
                    tags::SPECIAL_NIL => ValueKind::Nil,
                    tags::SPECIAL_TRUE | tags::SPECIAL_FALSE => ValueKind::Bool,
                    _ if self.is_char() => ValueKind::Char,
                    _ => ValueKind::Symbol,
                }
            }
            tags::TAG_HEAP => match self.heap_type() {
                Some(HeapObjectType::String) => ValueKind::String,
                Some(HeapObjectType::Array) => ValueKind::Array,
                Some(HeapObjectType::Dict) => ValueKind::Dict,
                Some(HeapObjectType::Tuple) => ValueKind::Tuple,
                Some(HeapObjectType::Object) => ValueKind::Object,
                Some(HeapObjectType::Closure) => ValueKind::Closure,
                Some(HeapObjectType::Enum) => ValueKind::Enum,
                Some(HeapObjectType::Future) => ValueKind::Future,
                Some(HeapObjectType::Generator) => ValueKind::Generator,
                Some(HeapObjectType::Actor) => ValueKind::Actor,
                Some(HeapObjectType::Unique) => ValueKind::Unique,
                Some(HeapObjectType::Shared) => ValueKind::Shared,
                Some(HeapObjectType::Borrow) => ValueKind::Borrow,
                Some(HeapObjectType::Channel) => ValueKind::Channel,
                Some(HeapObjectType::Weak) => ValueKind::Weak,
                Some(HeapObjectType::ContractViolation) => ValueKind::ContractViolation,
                Some(HeapObjectType::Mutex) => ValueKind::Mutex,
                Some(HeapObjectType::RwLock) => ValueKind::RwLock,
                Some(HeapObjectType::Semaphore) => ValueKind::Semaphore,
                Some(HeapObjectType::Barrier) => ValueKind::Barrier,
                Some(HeapObjectType::Atomic) => ValueKind::Atomic,
                Some(HeapObjectType::MonoioFuture) => ValueKind::MonoioFuture,
                Some(HeapObjectType::HashMap) => ValueKind::HashMap,
                Some(HeapObjectType::BTreeMap) => ValueKind::BTreeMap,
                Some(HeapObjectType::HashSet) => ValueKind::HashSet,
                Some(HeapObjectType::BTreeSet) => ValueKind::BTreeSet,
                Some(HeapObjectType::FfiObject) => ValueKind::FfiObject,
                // Unreachable in practice: the early `is_float()` guard above
                // handles heap-boxed floats before this match.
                Some(HeapObjectType::Float) => ValueKind::Float,
                Some(HeapObjectType::UInt) => ValueKind::Int,
                Some(HeapObjectType::Int) => ValueKind::Int,
                Some(HeapObjectType::Unit) => ValueKind::Object,
                None => ValueKind::Nil,
            },
            _ => ValueKind::Nil,
        }
    }
}
