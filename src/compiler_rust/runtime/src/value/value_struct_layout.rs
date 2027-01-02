//! Runtime layout registry for Cranelift value structs (TODO #1226).
//!
//! Cranelift lowers struct construction (`compile_struct_init`) and aggregate
//! copies (`compile_aggregate_copy`) through `rt_struct_alloc_typed(size, type_id)`,
//! returning a `TAG_HEAP`-tagged raw block whose type ID is recorded in the C
//! `struct_type_registry` (`rt_struct_type_id`). Classes use the same allocator
//! but have reference identity semantics (`type_value_kinds[name] == false`),
//! whereas value structs (`type_value_kinds[name] == true`) compare by fields
//! even after explicit erasure to `any` and render as `Name(f1: v1, ...)` in
//! diagnostics and string interpolation.

use std::collections::HashMap;
use std::sync::{Arc, OnceLock, RwLock};

use super::core::RuntimeValue;
use super::tags;

unsafe extern "C" {
    fn rt_struct_type_id(value: i64) -> i64;
    fn rt_struct_alloc_typed(size: i64, type_id: i64) -> *mut u8;
}

/// Return the runtime type ID registered for `v` via `rt_struct_alloc_typed`,
/// or `0` when `v` is not a typed compiled struct/class allocation.
#[inline]
pub fn rt_struct_type_id_of(v: RuntimeValue) -> i64 {
    if v.tag() != tags::TAG_HEAP {
        return 0;
    }
    unsafe { rt_struct_type_id(v.to_raw() as i64) }
}

pub const RT_STRUCT_VALUE_BYTES_QUERY_TAG: u64 = 0x5;
pub const RT_STRUCT_VALUE_LAYOUT_QUERY_TAG: u64 = 0x7;
pub const RT_STRUCT_SIZE_HAS_LAYOUT_BIT: u64 = 1u64 << 62;
pub const RT_STRUCT_SIZE_BYTES_MASK: u64 = 0x0000_0000_000F_FFFF;
pub const RT_STRUCT_SIZE_LAYOUT_SHIFT: u32 = 20;
pub const RT_STRUCT_LAYOUT_MASK: u64 = 0x0000_03FF_FFFF_FFFF;
pub const RT_STRUCT_LAYOUT_PRESENT_BIT: u64 = 0x1;
pub const RT_STRUCT_LAYOUT_HAS_VTABLE_BIT: u64 = 0x2;
pub const RT_STRUCT_LAYOUT_MAX_FIELDS: usize = 13;

pub const RT_BASIC_TYPE_ID_MASK: u64 = 0x00FF_FFFF_FFFF_FFFF;
pub const RT_BASIC_STRUCT_HEADER: u64 = 0x9100_0000_0000_0000;

pub const RT_SFIELD_AUTO: u32 = 0;
pub const RT_SFIELD_RAW64: u32 = 1;
pub const RT_SFIELD_BOOL: u32 = 2;
pub const RT_SFIELD_F64: u32 = 3;
pub const RT_SFIELD_F32: u32 = 4;
pub const RT_SFIELD_TAGGED: u32 = 5;

#[inline]
pub fn pack_struct_size_layout(bytes: usize, layout_desc: u64) -> i64 {
    let clamped = bytes.max(8);
    if layout_desc == 0 || clamped > RT_STRUCT_SIZE_BYTES_MASK as usize {
        return clamped as i64;
    }
    let clean_layout = (layout_desc | RT_STRUCT_LAYOUT_PRESENT_BIT) & RT_STRUCT_LAYOUT_MASK;
    ((clamped as u64) | (clean_layout << RT_STRUCT_SIZE_LAYOUT_SHIFT) | RT_STRUCT_SIZE_HAS_LAYOUT_BIT) as i64
}

/// Allocate a fresh Cranelift value-struct block with `RT_BASIC_STRUCT_HEADER`,
/// preserving its nominal `type_id`, byte size, and packed `layout_desc`.
#[inline]
pub unsafe fn alloc_value_struct_raw(bytes: usize, layout_desc: u64, nominal_type_id: i64) -> *mut u8 {
    let actual_bytes = bytes.max(8);
    let packed_size = pack_struct_size_layout(actual_bytes, layout_desc);
    let flags = (RT_BASIC_STRUCT_HEADER | ((nominal_type_id as u64) & RT_BASIC_TYPE_ID_MASK)) as i64;
    let ptr = rt_struct_alloc_typed(packed_size, flags);
    if !ptr.is_null() {
        std::ptr::write_bytes(ptr, 0, actual_bytes);
    }
    ptr
}

#[inline]
pub fn unpack_struct_layout_field_kind(layout_desc: u64, field_index: usize) -> u32 {
    if (layout_desc & RT_STRUCT_LAYOUT_PRESENT_BIT) == 0 || field_index >= RT_STRUCT_LAYOUT_MAX_FIELDS {
        return RT_SFIELD_AUTO;
    }
    ((layout_desc >> (3 + 3 * field_index)) & 0x7) as u32
}

/// Look up `(untagged_base_ptr, byte_size, layout_desc)` if `v` is a `TAG_HEAP`
/// allocation registered with `RT_BASIC_KIND_STRUCT` in the out-of-band
/// `struct_type_registry` (used in AOT builds where `VALUE_STRUCT_LAYOUTS` is
/// empty, or for unnamed struct copy blocks). Returns `None` for classes.
#[inline]
pub fn lookup_raw_value_struct_info(v: RuntimeValue) -> Option<(usize, usize, u64)> {
    if v.tag() != tags::TAG_HEAP {
        return None;
    }
    let base = (v.to_raw() as usize) & !7usize;
    if base < 4096 {
        return None;
    }
    let bytes = unsafe { rt_struct_type_id(((base as u64) | RT_STRUCT_VALUE_BYTES_QUERY_TAG) as i64) };
    if bytes <= 0 {
        return None;
    }
    let layout = unsafe { rt_struct_type_id(((base as u64) | RT_STRUCT_VALUE_LAYOUT_QUERY_TAG) as i64) };
    Some((base, bytes as usize, if layout > 0 { layout as u64 } else { 0 }))
}

/// Allocate a typed compiled struct/class block through `rt_struct_alloc_typed`
/// and zero-initialize it.
#[inline]
pub unsafe fn alloc_typed_struct_raw(size: i64, type_id: i64) -> *mut u8 {
    let alloc_size = size.max(8);
    let ptr = rt_struct_alloc_typed(alloc_size, type_id);
    if !ptr.is_null() {
        std::ptr::write_bytes(ptr, 0, alloc_size as usize);
    }
    ptr
}

/// Storage encoding of one 8-byte (or 4-byte `F32`) value-struct/class field
/// slot, matching `widen_struct_field_value` in `codegen/instr/closures_structs.rs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueStructFieldKind {
    I64,
    U64,
    F64,
    F32,
    Bool,
    Char,
    Tagged,
    OptionalTagged,
}

impl ValueStructFieldKind {
    pub fn access_width(self) -> i64 {
        match self {
            ValueStructFieldKind::F32 => 4,
            _ => 8,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ValueStructFieldLayout {
    pub name: String,
    pub byte_offset: u32,
    pub kind: ValueStructFieldKind,
}

#[derive(Clone, Debug)]
pub struct ValueStructLayout {
    pub display_name: String,
    pub fields: Vec<ValueStructFieldLayout>,
}

/// Entry stored in `VALUE_STRUCT_LAYOUTS`: `(is_value_struct, layout)`.
/// Both value `struct`s and reference `class`es register their field layout for
/// runtime display (`lookup_struct_display_layout`), while `lookup_value_struct`
/// returns `Some` only when `is_value_struct` is `true` so classes keep
/// pointer-identity equality and hashing (Decision 38).
static VALUE_STRUCT_LAYOUTS: OnceLock<RwLock<HashMap<i64, (bool, Arc<ValueStructLayout>)>>> = OnceLock::new();

fn layout_map() -> &'static RwLock<HashMap<i64, (bool, Arc<ValueStructLayout>)>> {
    VALUE_STRUCT_LAYOUTS.get_or_init(|| RwLock::new(HashMap::new()))
}

/// Register (or refresh) the field layout for a Cranelift value struct `type_id`.
pub fn register_value_struct_layout(type_id: i64, layout: ValueStructLayout) {
    if type_id == 0 {
        return;
    }
    if let Ok(mut guard) = layout_map().write() {
        guard.insert(type_id, (true, Arc::new(layout)));
    }
}

/// Register (or refresh) the display-only field layout for a Cranelift reference
/// `class` `type_id`. Overwrites any prior value-struct entry under `type_id` so
/// class instances keep pointer-identity equality while still rendering their
/// fields instead of `<invalid-heap:...>`.
pub fn register_class_display_layout(type_id: i64, layout: ValueStructLayout) {
    if type_id == 0 {
        return;
    }
    if let Ok(mut guard) = layout_map().write() {
        guard.insert(type_id, (false, Arc::new(layout)));
    }
}

/// Remove any value-struct or class layout registered under `type_id`.
pub fn unregister_value_struct_layout(type_id: i64) {
    if type_id == 0 {
        return;
    }
    if let Ok(mut guard) = layout_map().write() {
        guard.remove(&type_id);
    }
}

/// Look up `(untagged_base_ptr, type_id, layout)` if `v` is a live `TAG_HEAP`
/// allocation registered with `rt_struct_alloc_typed` whose `type_id` is a
/// registered value struct. Returns `None` for classes and non-struct values.
pub fn lookup_value_struct(v: RuntimeValue) -> Option<(usize, i64, Arc<ValueStructLayout>)> {
    if v.tag() != tags::TAG_HEAP {
        return None;
    }
    let raw = v.to_raw() as i64;
    let type_id = unsafe { rt_struct_type_id(raw) };
    if type_id == 0 {
        return None;
    }
    let (is_value_struct, layout) = layout_map().read().ok()?.get(&type_id).cloned()?;
    if !is_value_struct {
        return None;
    }
    let base = (v.to_raw() as usize) & !7usize;
    if base == 0 {
        return None;
    }
    Some((base, type_id, layout))
}

/// Look up `(untagged_base_ptr, type_id, layout)` for runtime display of either
/// a registered value `struct` or a registered reference `class`.
pub fn lookup_struct_display_layout(v: RuntimeValue) -> Option<(usize, i64, Arc<ValueStructLayout>)> {
    if v.tag() != tags::TAG_HEAP {
        return None;
    }
    let raw = v.to_raw() as i64;
    let type_id = unsafe { rt_struct_type_id(raw) };
    if type_id == 0 {
        return None;
    }
    let (_, layout) = layout_map().read().ok()?.get(&type_id).cloned()?;
    let base = (v.to_raw() as usize) & !7usize;
    if base == 0 {
        return None;
    }
    Some((base, type_id, layout))
}

#[inline]
pub fn struct_field_valid(v: RuntimeValue, field: &ValueStructFieldLayout) -> bool {
    let base = (v.to_raw() as usize) & !7usize;
    let width = field.kind.access_width();
    if base < 4096 || width <= 0 {
        return false;
    }
    base.checked_add(field.byte_offset as usize)
        .and_then(|addr| addr.checked_add(width as usize))
        .is_some()
}

#[inline]
pub unsafe fn read_struct_u64(base: usize, byte_offset: u32) -> u64 {
    std::ptr::read_unaligned((base + byte_offset as usize) as *const u64)
}

#[inline]
pub unsafe fn read_struct_i64(base: usize, byte_offset: u32) -> i64 {
    std::ptr::read_unaligned((base + byte_offset as usize) as *const i64)
}

/// Decode a `ValueStructFieldKind::Char` slot word back into its Unicode scalar.
/// Mirrors `rt_char_to_string`: default seed JIT stores `char` values as
/// 1-character `HeapObjectType::String` handles, while `SIMPLE_CHAR_LITERAL_LEXER=1`
/// and the SMF bridge may store `TAG_SPECIAL` char boxes or raw `u32` code points.
pub fn decode_struct_char_slot(raw: u64) -> Option<char> {
    let rv = RuntimeValue::from_raw(raw);
    if rv.is_nil() {
        return None;
    }
    if rv.heap_type() == Some(super::heap::HeapObjectType::String) {
        let ptr = rv.as_heap_ptr() as *const super::collections::RuntimeString;
        if !ptr.is_null() {
            let bytes = unsafe { (*ptr).as_bytes() };
            return std::str::from_utf8(bytes).ok().and_then(|s| s.chars().next());
        }
    }
    if let Some(ch) = rv.as_char() {
        return Some(ch);
    }
    if raw <= 0x10FFFF {
        return char::from_u32(raw as u32);
    }
    None
}

#[inline]
pub unsafe fn read_struct_u32(base: usize, byte_offset: u32) -> u32 {
    std::ptr::read_unaligned((base + byte_offset as usize) as *const u32)
}

#[inline]
pub unsafe fn write_struct_u64(base: usize, byte_offset: u32, value: u64) {
    std::ptr::write_unaligned((base + byte_offset as usize) as *mut u64, value)
}

#[inline]
pub unsafe fn write_struct_i64(base: usize, byte_offset: u32, value: i64) {
    std::ptr::write_unaligned((base + byte_offset as usize) as *mut i64, value)
}

#[inline]
pub unsafe fn write_struct_u32(base: usize, byte_offset: u32, value: u32) {
    std::ptr::write_unaligned((base + byte_offset as usize) as *mut u32, value)
}
