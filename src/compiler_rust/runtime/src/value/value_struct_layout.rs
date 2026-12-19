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
}

/// Storage encoding of one 8-byte (or 4-byte `F32`) value-struct field slot,
/// matching `widen_struct_field_value` in `codegen/instr/closures_structs.rs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueStructFieldKind {
    I64,
    U64,
    F64,
    F32,
    Bool,
    Tagged,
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

static VALUE_STRUCT_LAYOUTS: OnceLock<RwLock<HashMap<i64, Arc<ValueStructLayout>>>> = OnceLock::new();

fn layout_map() -> &'static RwLock<HashMap<i64, Arc<ValueStructLayout>>> {
    VALUE_STRUCT_LAYOUTS.get_or_init(|| RwLock::new(HashMap::new()))
}

/// Register (or refresh) the field layout for a Cranelift value struct `type_id`.
pub fn register_value_struct_layout(type_id: i64, layout: ValueStructLayout) {
    if type_id == 0 {
        return;
    }
    if let Ok(mut guard) = layout_map().write() {
        guard.insert(type_id, Arc::new(layout));
    }
}

/// Remove any value-struct layout registered under `type_id` (used when a
/// module declares a reference `class` whose name hashes to `type_id`, ensuring
/// class instances keep pointer-identity equality).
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
    let layout = layout_map().read().ok()?.get(&type_id).cloned()?;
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

#[inline]
pub unsafe fn read_struct_u32(base: usize, byte_offset: u32) -> u32 {
    std::ptr::read_unaligned((base + byte_offset as usize) as *const u32)
}
