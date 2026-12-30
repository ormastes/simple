//! Value equality comparison implemented directly in Rust.

use crate::value::core::RuntimeValue;
use crate::value::collections::{RuntimeArray, RuntimeTuple};
use crate::value::heap::{get_typed_ptr, registered_heap_type, HeapInt, HeapObjectType, HeapUInt};
use crate::value::objects::{RuntimeEnum, RuntimeObject, OPTION_ENUM_ID};
use crate::value::value_struct_layout::{
    decode_struct_char_slot, lookup_raw_value_struct_info, lookup_value_struct, read_struct_i64, read_struct_u32,
    read_struct_u64,
    struct_field_valid, unpack_struct_layout_field_kind, ValueStructFieldKind, RT_SFIELD_BOOL, RT_SFIELD_F32,
    RT_SFIELD_F64, RT_SFIELD_RAW64, RT_STRUCT_LAYOUT_HAS_VTABLE_BIT,
};
use crate::value::{tags, RuntimeString};

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_value_eq(a: RuntimeValue, b: RuntimeValue) -> u8 {
    if value_eq(a, b) {
        1
    } else {
        0
    }
}

const MAX_ARRAY_EQ_PAIRS: usize = 256;
#[no_mangle]
pub extern "C" fn rt_value_compare(a: RuntimeValue, b: RuntimeValue) -> i64 {
    value_compare(a, b)
}
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_native_eq(a: i64, b: i64) -> i64 {
    let au = a as u64;
    let bu = b as u64;
    if a == b {
        // Identical words are equal unless they are one heap-boxed NaN
        // float, which `value_eq` rejects. Non-heap words (raw scalars
        // reach this compare too) keep the identity answer.
        if au & tags::TAG_MASK != tags::TAG_HEAP {
            return 1;
        }
        return rt_value_eq(RuntimeValue::from_raw(au), RuntimeValue::from_raw(bu)) as i64;
    }

    // Both heap-tagged, or one heap-tagged against an inline int/float:
    // defer to value_eq so a boxed u8/u64 lane (array-sourced) equals the
    // same inline integer (generic-T splat lane), and a boxed float equals
    // the same inline float. value_eq rejects forged/unregistered heap
    // words and tag mismatches. A heap word against TAG_SPECIAL (nil, bool,
    // symbol) is always unequal in value_eq, so answer 0 here without the
    // registry probe -- `handle == nil` is a hot path.
    let ta = au & tags::TAG_MASK;
    let tb = bu & tags::TAG_MASK;
    let numeric = |t: u64| t == tags::TAG_INT || t == tags::TAG_FLOAT;
    let route = (ta == tags::TAG_HEAP && (tb == tags::TAG_HEAP || numeric(tb)))
        || (tb == tags::TAG_HEAP && numeric(ta));
    if route {
        return rt_value_eq(RuntimeValue::from_raw(au), RuntimeValue::from_raw(bu)) as i64;
    }
    0
}
#[no_mangle]
pub extern "C" fn rt_native_neq(a: i64, b: i64) -> i64 {
    if rt_native_eq(a, b) == 1 {
        0
    } else {
        1
    }
}

/// P0 follow-up (2026-08-01): ordering counterpart of `rt_native_eq`, backing
/// the codegen `<`/`<=`/`>`/`>=` arm when NEITHER operand is statically typed.
///
/// `Eq`/`NotEq` have had this tag-aware dynamic fallback for a long time; the
/// ordering operators never did, so codegen fell through to a raw `icmp` on
/// the two operands as opaque integers. For a tagged heap string that compares
/// its HANDLE ADDRESS rather than its content -- the exact defect
/// `rt_text_cmp_any` was introduced to fix for the *statically typed* case,
/// left live for the untyped case. Observed under the JIT: a `.substring()`
/// result compared against `"0"`/`"9"` literals produced address ordering, so
/// an ASCII digit-range check (`ch >= "0" and ch <= "9"`) returned false for
/// most digits, which surfaced as MODINIT001 lint false positives.
///
/// Dispatch mirrors the original `rt_native_eq` (`==` now also routes a
/// heap word against an inline int/float): both sides tagged-heap -> semantic value
/// compare (content, via `value_compare`, which handles strings); otherwise a
/// raw signed integer compare, which is what the inline `icmp` arm would have
/// emitted.
///
/// Returns a strcmp-style signed result (<0, 0, >0); the caller applies the
/// requested predicate against 0. See
/// doc/08_tracking/bug/jit_text_ordering_pointer_compare_2026-08-01.md.
#[no_mangle]
pub extern "C" fn rt_native_cmp(a: i64, b: i64) -> i64 {
    let au = a as u64;
    let bu = b as u64;
    let av = RuntimeValue::from_raw(au);
    let bv = RuntimeValue::from_raw(bu);
    let ta = if (au & tags::TAG_MASK) == tags::TAG_HEAP {
        registered_heap_type(av)
    } else {
        None
    };
    let tb = if (bu & tags::TAG_MASK) == tags::TAG_HEAP {
        registered_heap_type(bv)
    } else {
        None
    };
    if ta == Some(HeapObjectType::String) || tb == Some(HeapObjectType::String) {
        if ta == Some(HeapObjectType::String) && tb == Some(HeapObjectType::String) {
            return rt_value_compare(av, bv);
        }
    }
    if ta == Some(HeapObjectType::Float) || tb == Some(HeapObjectType::Float) {
        let lf = if ta == Some(HeapObjectType::Float) {
            av.as_float()
        } else if ta == Some(HeapObjectType::UInt) {
            unsafe { (*typed::<HeapUInt>(av)).value as f64 }
        } else if ta == Some(HeapObjectType::Int) {
            unsafe { (*typed::<HeapInt>(av)).value as f64 }
        } else {
            a as f64
        };
        let rf = if tb == Some(HeapObjectType::Float) {
            bv.as_float()
        } else if tb == Some(HeapObjectType::UInt) {
            unsafe { (*typed::<HeapUInt>(bv)).value as f64 }
        } else if tb == Some(HeapObjectType::Int) {
            unsafe { (*typed::<HeapInt>(bv)).value as f64 }
        } else {
            b as f64
        };
        return compare_f64(lf, rf);
    }
    if ta == Some(HeapObjectType::UInt) || tb == Some(HeapObjectType::UInt) {
        let ls = if ta == Some(HeapObjectType::UInt) {
            0
        } else if ta == Some(HeapObjectType::Int) {
            unsafe { (*typed::<HeapInt>(av)).value }
        } else {
            a
        };
        let rs = if tb == Some(HeapObjectType::UInt) {
            0
        } else if tb == Some(HeapObjectType::Int) {
            unsafe { (*typed::<HeapInt>(bv)).value }
        } else {
            b
        };
        if ta != Some(HeapObjectType::UInt) && ls < 0 {
            return -1;
        }
        if tb != Some(HeapObjectType::UInt) && rs < 0 {
            return 1;
        }
        let lu = if ta == Some(HeapObjectType::UInt) {
            unsafe { (*typed::<HeapUInt>(av)).value }
        } else {
            ls as u64
        };
        let ru = if tb == Some(HeapObjectType::UInt) {
            unsafe { (*typed::<HeapUInt>(bv)).value }
        } else {
            rs as u64
        };
        return compare_u64(lu, ru);
    }
    if ta == Some(HeapObjectType::Int) || tb == Some(HeapObjectType::Int) {
        let li = if ta == Some(HeapObjectType::Int) {
            unsafe { (*typed::<HeapInt>(av)).value }
        } else {
            a
        };
        let ri = if tb == Some(HeapObjectType::Int) {
            unsafe { (*typed::<HeapInt>(bv)).value }
        } else {
            b
        };
        return compare_i64(li, ri);
    }
    if (au & tags::TAG_MASK) == tags::TAG_HEAP && (bu & tags::TAG_MASK) == tags::TAG_HEAP {
        return rt_value_compare(av, bv);
    }
    if a < b {
        -1
    } else if a > b {
        1
    } else {
        0
    }
}

fn value_eq(a: RuntimeValue, b: RuntimeValue) -> bool {
    value_eq_inner(a, b, &mut Vec::new())
}

/// FNV-1a mix of a value's raw bits, matching the byte-wise FNV-1a used by
/// `dict.rs`'s original `hash_value` for the scalar/fallback case.
fn fnv1a_bits(bits: u64) -> u64 {
    let mut hash = 0xcbf29ce484222325u64;
    for i in 0..8 {
        hash ^= (bits >> (i * 8)) & 0xff;
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

const MAX_HASH_DEPTH: u32 = 64;

/// Structural hash for a `RuntimeValue`, consistent with [`value_eq`]: two
/// values that compare equal MUST hash equal, or dict lookups (linear
/// probing starts at `hash % capacity`) will probe the wrong bucket and miss
/// an already-inserted structurally-equal key. Strings/Enums/Objects/Tuples
/// hash their CONTENTS (recursively); heap types without structural equality
/// (Closure, Dict, ...) fall back to a raw-bits hash.
pub(crate) fn value_hash(v: RuntimeValue) -> u64 {
    value_hash_inner(v, 0)
}

fn value_hash_inner(v: RuntimeValue, depth: u32) -> u64 {
    if depth >= MAX_HASH_DEPTH {
        // Depth/cycle guard: stop recursing into self-referential or
        // pathologically deep composite keys rather than overflowing the
        // stack. Two values that differ only past this depth will collide
        // (both hash the same) but a colliding hash only costs an extra
        // `keys_equal` probe -- it never causes a false negative.
        return 0x9e3779b97f4a7c15;
    }
    // Floats (inline or heap-boxed) hash by VALUE, consistent with the
    // value-based float equality in `value_eq_inner`. Without this, a heap-boxed
    // float key would hash its pointer and a dict lookup with an equal-but-
    // distinct float box would miss. Normalize -0.0 to 0.0 (they are ==).
    let heap_type = registered_heap_type(v);
    if v.tag() == tags::TAG_FLOAT || heap_type == Some(HeapObjectType::Float) {
        let mut d = v.as_float();
        if d == 0.0 {
            d = 0.0;
        }
        return fnv1a_bits(d.to_bits());
    }
    if heap_type == Some(HeapObjectType::UInt) {
        let value = unsafe { (*typed::<HeapUInt>(v)).value };
        return if value <= ((1u64 << 60) - 1) {
            fnv1a_bits(RuntimeValue::from_int(value as i64).to_raw())
        } else {
            fnv1a_bits(value ^ 0x5549_4e54_5f55_3634)
        };
    }
    if heap_type == Some(HeapObjectType::Int) {
        // Wide ints (outside the inline range) hash by VALUE like the UInt arm
        // above, so two boxes of one value -- or a u64 box of it -- share a
        // bucket. They used to hash their address, so an equal key missed.
        let value = unsafe { (*typed::<HeapInt>(v)).value };
        return fnv1a_bits((value as u64) ^ 0x5549_4e54_5f55_3634);
    }
    if v.tag() != tags::TAG_HEAP {
        return fnv1a_bits(v.to_raw());
    }
    match heap_type {
        Some(HeapObjectType::String) => unsafe {
            super::super::collections::runtime_string_hash(typed::<RuntimeString>(v) as *mut RuntimeString)
        },
        Some(HeapObjectType::Enum) => {
            let ep = typed::<RuntimeEnum>(v);
            unsafe {
                let mut hash = fnv1a_bits((*ep).enum_id as u64);
                hash = hash.wrapping_mul(0x100000001b3) ^ fnv1a_bits((*ep).discriminant as u64);
                let payload_hash =
                    if ((*ep).header.reserved & crate::value::objects::RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 {
                        let mut d = f64::from_bits((*ep).payload.to_raw());
                        if d == 0.0 {
                            d = 0.0;
                        }
                        fnv1a_bits(d.to_bits())
                    } else {
                        value_hash_inner((*ep).payload, depth + 1)
                    };
                hash.wrapping_mul(0x100000001b3) ^ payload_hash
            }
        }
        Some(HeapObjectType::Unit) => {
            let up = typed::<crate::value::heap::HeapUnit>(v);
            unsafe {
                let hash = fnv1a_bits((*up).unit_type_id);
                hash.wrapping_mul(0x100000001b3) ^ value_hash_inner((*up).inner_tagged_val, depth + 1)
            }
        }
        Some(HeapObjectType::Array) => {
            let ap = typed::<RuntimeArray>(v);
            unsafe {
                if (*ap).len > 0 && (*ap).data.is_null() {
                    return fnv1a_bits(v.to_raw());
                }
                let mut hash = fnv1a_bits((*ap).len);
                for index in 0..(*ap).len as usize {
                    let element_hash = if (*ap).is_byte_packed() {
                        value_hash_inner(
                            RuntimeValue::from_int(*((*ap).data as *const u8).add(index) as i64),
                            depth + 1,
                        )
                    } else if (*ap).is_f64_packed() {
                        // Same hash as the boxed float element (by value,
                        // -0.0 folded into 0.0); no box is allocated.
                        let mut d = (*ap).f64_at(index);
                        if d == 0.0 {
                            d = 0.0;
                        }
                        fnv1a_bits(d.to_bits())
                    } else if (*ap).is_u64_packed() {
                        let word = *((*ap).data as *const u64).add(index);
                        let signed = word as i64;
                        // Same hash as the tagged element would have, so a packed
                        // array and an equal tagged one share a bucket: inline
                        // ints hash their tagged word, wide ones (HeapInt /
                        // HeapUInt) hash `value ^ tag`. No box is allocated.
                        let inline = if (*ap).is_lazy_words() {
                            RuntimeValue::fits_inline_int(signed)
                        } else {
                            word <= ((1u64 << 60) - 1)
                        };
                        if inline {
                            value_hash_inner(RuntimeValue::from_int(signed), depth + 1)
                        } else {
                            fnv1a_bits(word ^ 0x5549_4e54_5f55_3634)
                        }
                    } else {
                        value_hash_inner(*(*ap).data.add(index), depth + 1)
                    };
                    hash = hash.wrapping_mul(0x100000001b3) ^ element_hash;
                }
                hash
            }
        }
        Some(HeapObjectType::Object) => {
            let op = typed::<RuntimeObject>(v);
            unsafe {
                let mut hash = fnv1a_bits((*op).class_id as u64);
                for field in (*op).fields() {
                    hash = hash.wrapping_mul(0x100000001b3) ^ value_hash_inner(*field, depth + 1);
                }
                hash
            }
        }
        Some(HeapObjectType::Tuple) => {
            let tp = typed::<RuntimeTuple>(v);
            unsafe {
                let mut hash = 0xcbf29ce484222325u64;
                for elem in (*tp).as_slice() {
                    hash = hash.wrapping_mul(0x100000001b3) ^ value_hash_inner(*elem, depth + 1);
                }
                hash
            }
        }
        None => {
            if let Some((base, type_id, layout)) = lookup_value_struct(v) {
                let mut hash = fnv1a_bits(type_id as u64);
                for field in &layout.fields {
                    if !struct_field_valid(v, field) {
                        return fnv1a_bits(v.to_raw());
                    }
                    let fh = unsafe {
                        match field.kind {
                            ValueStructFieldKind::I64 => {
                                let s = read_struct_i64(base, field.byte_offset);
                                if RuntimeValue::fits_inline_int(s) {
                                    value_hash_inner(RuntimeValue::from_int(s), depth + 1)
                                } else {
                                    fnv1a_bits((s as u64) ^ 0x494e_545f_4936_3400)
                                }
                            }
                            ValueStructFieldKind::U64 => {
                                let u = read_struct_u64(base, field.byte_offset);
                                let s = u as i64;
                                if u <= i64::MAX as u64 && RuntimeValue::fits_inline_int(s) {
                                    value_hash_inner(RuntimeValue::from_int(s), depth + 1)
                                } else {
                                    fnv1a_bits(u ^ 0x5549_4e54_5f55_3634)
                                }
                            }
                            ValueStructFieldKind::Bool => {
                                let b = read_struct_i64(base, field.byte_offset) != 0;
                                value_hash_inner(RuntimeValue::from_bool(b), depth + 1)
                            }
                            ValueStructFieldKind::Char => {
                                let raw = read_struct_u64(base, field.byte_offset);
                                match decode_struct_char_slot(raw) {
                                    Some(ch) => value_hash_inner(RuntimeValue::from_char(ch), depth + 1),
                                    None => fnv1a_bits(raw),
                                }
                            }
                            ValueStructFieldKind::F64 => {
                                let mut d = f64::from_bits(read_struct_u64(base, field.byte_offset));
                                if d == 0.0 {
                                    d = 0.0;
                                }
                                fnv1a_bits(d.to_bits())
                            }
                            ValueStructFieldKind::F32 => {
                                let mut d = f64::from(f32::from_bits(read_struct_u32(base, field.byte_offset)));
                                if d == 0.0 {
                                    d = 0.0;
                                }
                                fnv1a_bits(d.to_bits())
                            }
                            ValueStructFieldKind::Tagged | ValueStructFieldKind::OptionalTagged => {
                                let rv = RuntimeValue::from_raw(read_struct_u64(base, field.byte_offset));
                                value_hash_inner(rv, depth + 1)
                            }
                        }
                    };
                    hash = hash.wrapping_mul(0x100000001b3) ^ fh;
                }
                return hash;
            }
            if let Some((base, bytes, layout_desc)) = lookup_raw_value_struct_info(v) {
                let words = bytes / 8;
                let start_word = if (layout_desc & RT_STRUCT_LAYOUT_HAS_VTABLE_BIT) != 0 && words > 0 {
                    1
                } else {
                    0
                };
                let user_bytes = (bytes - start_word * 8) as u64;
                let mut hash = fnv1a_bits(user_bytes ^ 0x5354_5255_4354_5631);
                for w_idx in start_word..words {
                    let off = (w_idx * 8) as u32;
                    let w = unsafe { read_struct_u64(base, off) };
                    let fh = match unpack_struct_layout_field_kind(layout_desc, w_idx - start_word) {
                        RT_SFIELD_RAW64 => fnv1a_bits(w),
                        RT_SFIELD_BOOL => fnv1a_bits(u64::from(w != 0)),
                        RT_SFIELD_F64 => {
                            let mut d = f64::from_bits(w);
                            if d == 0.0 {
                                d = 0.0;
                            }
                            fnv1a_bits(d.to_bits())
                        }
                        RT_SFIELD_F32 => {
                            let mut d = f64::from(f32::from_bits(w as u32));
                            if d == 0.0 {
                                d = 0.0;
                            }
                            fnv1a_bits(d.to_bits())
                        }
                        _ => {
                            let rv = RuntimeValue::from_raw(w);
                            if rv.tag() == tags::TAG_HEAP
                                && (registered_heap_type(rv).is_some()
                                    || lookup_value_struct(rv).is_some()
                                    || lookup_raw_value_struct_info(rv).is_some())
                            {
                                value_hash_inner(rv, depth + 1)
                            } else {
                                fnv1a_bits(w)
                            }
                        }
                    };
                    hash = hash.wrapping_mul(0x100000001b3) ^ fh;
                }
                let tail = bytes & 7;
                if tail != 0 {
                    let mut tail_word = 0u64;
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            (base + words * 8) as *const u8,
                            (&mut tail_word as *mut u64) as *mut u8,
                            tail,
                        );
                    }
                    hash = hash.wrapping_mul(0x100000001b3) ^ fnv1a_bits(tail_word);
                }
                return hash;
            }
            fnv1a_bits(v.to_raw())
        }
        _ => fnv1a_bits(v.to_raw()),
    }
}

fn value_eq_inner(a: RuntimeValue, b: RuntimeValue, visited: &mut Vec<(usize, usize)>) -> bool {
    if a.to_raw() == b.to_raw() {
        // One handle to a NaN float is still unequal to itself, as `==` on
        // f64 is: an `any` holding NaN must not find itself in `contains`.
        return !a.as_heap_float_ptr().is_some_and(|p| unsafe { (*p).value }.is_nan());
    }

    // One registry probe per operand. `is_float`/`as_heap_u64`/`heap_type`/
    // `get_typed_ptr` each take the global registry mutex, and a text `==`
    // used to probe it 8 times; that probe was ~half of the Windows stage2
    // full-CLI parse profile (2026-10-18).
    let ta = registered_heap_type(a);
    let tb = registered_heap_type(b);

    // Floats (inline TAG_FLOAT or heap-boxed with TAG_HEAP) compare by VALUE.
    // Two heap-boxed floats of the same double are distinct pointers, so the
    // raw-eq fast path above misses them; handle them here before the tag match.
    let a_float = a.tag() == tags::TAG_FLOAT || ta == Some(HeapObjectType::Float);
    let b_float = b.tag() == tags::TAG_FLOAT || tb == Some(HeapObjectType::Float);
    if a_float || b_float {
        return a_float && b_float && a.as_float() == b.as_float();
    }
    // A u64 box equals a signed integer -- inline OR a heap-boxed wide int --
    // that is non-negative with the same value (the C twin rt_native_eq agrees).
    let a_signed = a.is_int() || ta == Some(HeapObjectType::Int);
    let b_signed = b.is_int() || tb == Some(HeapObjectType::Int);
    if ta == Some(HeapObjectType::UInt) {
        let left = unsafe { (*typed::<HeapUInt>(a)).value };
        return if tb == Some(HeapObjectType::UInt) {
            left == unsafe { (*typed::<HeapUInt>(b)).value }
        } else {
            b_signed && b.as_int() >= 0 && left == b.as_int() as u64
        };
    }
    if tb == Some(HeapObjectType::UInt) {
        return a_signed && a.as_int() >= 0 && a.as_int() as u64 == unsafe { (*typed::<HeapUInt>(b)).value };
    }

    match (a.tag(), b.tag()) {
        (tags::TAG_INT, tags::TAG_INT) => a.as_int() == b.as_int(),
        (tags::TAG_SPECIAL, tags::TAG_SPECIAL) => false,
        (tags::TAG_HEAP, tags::TAG_HEAP) => unsafe { heap_value_eq(a, b, ta, tb, visited) },
        _ => false,
    }
}

fn payload_is_float(v: RuntimeValue) -> bool {
    v.tag() == tags::TAG_FLOAT || v.as_heap_float_ptr().is_some()
}

/// Typed view of a heap value whose type was read under the registry lock.
fn typed<T>(v: RuntimeValue) -> *const T {
    v.as_heap_ptr() as *const T
}

/// `ta`/`tb` must come from `registered_heap_type` of `a`/`b`.
unsafe fn heap_value_eq(
    a: RuntimeValue,
    b: RuntimeValue,
    ta: Option<HeapObjectType>,
    tb: Option<HeapObjectType>,
    visited: &mut Vec<(usize, usize)>,
) -> bool {
    match (ta, tb) {
        (Some(HeapObjectType::String), Some(HeapObjectType::String)) => {
            let (left, right) = ((*typed::<RuntimeString>(a)).as_bytes(), (*typed::<RuntimeString>(b)).as_bytes());
            // An element loop of text comparisons is the costliest thing one
            // runtime call can do: the sandbox deadline is read every
            // `POLL_WORK` bytes compared.
            if left.len() == right.len() {
                crate::sandbox_exit::charge(left.len());
            }
            left == right
        }
        (Some(HeapObjectType::Int), Some(HeapObjectType::Int)) => {
            (*typed::<HeapInt>(a)).value == (*typed::<HeapInt>(b)).value
        }
        (Some(HeapObjectType::Unit), Some(HeapObjectType::Unit)) => {
            let ua = typed::<crate::value::heap::HeapUnit>(a);
            let ub = typed::<crate::value::heap::HeapUnit>(b);
            if (*ua).unit_type_id != (*ub).unit_type_id {
                return false;
            }
            value_eq_inner((*ua).inner_tagged_val, (*ub).inner_tagged_val, visited)
        }
        (Some(HeapObjectType::Enum), Some(HeapObjectType::Enum)) => {
            let ea = typed::<RuntimeEnum>(a);
            let eb = typed::<RuntimeEnum>(b);
            if (*ea).enum_id != (*eb).enum_id || (*ea).discriminant != (*eb).discriminant {
                return false;
            }
            let raw_a = ((*ea).header.reserved & crate::value::objects::RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0;
            let raw_b = ((*eb).header.reserved & crate::value::objects::RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0;
            if raw_a || raw_b {
                let fa = if raw_a {
                    Some(f64::from_bits((*ea).payload.to_raw()))
                } else if (*ea).payload.is_float() {
                    Some((*ea).payload.as_float())
                } else {
                    None
                };
                let fb = if raw_b {
                    Some(f64::from_bits((*eb).payload.to_raw()))
                } else if (*eb).payload.is_float() {
                    Some((*eb).payload.as_float())
                } else {
                    None
                };
                return matches!((fa, fb), (Some(x), Some(y)) if x == y);
            }
            // A canonical `Option::Some` holding a tagged float (generic or
            // untyped producer) may meet one holding raw IEEE bits (explicit
            // typed `Some(x)`): compare both payloads as floats so `-0.0 ==
            // 0.0` is true and `NaN == NaN` is false, as on the interpreter.
            if (*ea).enum_id == OPTION_ENUM_ID
                && (*ea).discriminant == 0
                && (payload_is_float((*ea).payload) || payload_is_float((*eb).payload))
            {
                let payload_f64 = |v: RuntimeValue| {
                    v.as_heap_float_ptr()
                        .map_or_else(|| f64::from_bits(v.to_raw()), |f| unsafe { (*f).value })
                };
                return payload_f64((*ea).payload) == payload_f64((*eb).payload);
            }
            value_eq_inner((*ea).payload, (*eb).payload, visited)
        }
        (Some(HeapObjectType::Array), Some(HeapObjectType::Array)) => {
            crate::sandbox_exit::charge((*typed::<RuntimeArray>(a)).len as usize);
            array_eq(typed::<RuntimeArray>(a), typed::<RuntimeArray>(b), visited)
        }
        (Some(HeapObjectType::Object), Some(HeapObjectType::Object)) => {
            object_eq(typed::<RuntimeObject>(a), typed::<RuntimeObject>(b), visited)
        }
        (Some(HeapObjectType::Tuple), Some(HeapObjectType::Tuple)) => {
            tuple_eq(typed::<RuntimeTuple>(a), typed::<RuntimeTuple>(b), visited)
        }
        (None, None) => typed_value_struct_eq(a, b, visited),
        _ => false,
    }
}

unsafe fn raw_value_struct_eq(
    a: RuntimeValue,
    b: RuntimeValue,
    visited: &mut Vec<(usize, usize)>,
) -> bool {
    let Some((base_a, bytes_a, layout_a)) = lookup_raw_value_struct_info(a) else {
        return false;
    };
    let Some((base_b, bytes_b, layout_b)) = lookup_raw_value_struct_info(b) else {
        return false;
    };
    if bytes_a == 0 || bytes_a != bytes_b {
        return false;
    }
    if base_a == base_b {
        return true;
    }
    let pair = (base_a, base_b);
    if visited.contains(&pair) {
        return true;
    }
    if visited.len() >= MAX_ARRAY_EQ_PAIRS {
        return false;
    }
    visited.push(pair);
    let layout = if layout_a != 0 { layout_a } else { layout_b };
    let words = bytes_a / 8;
    let start_word = if (layout & RT_STRUCT_LAYOUT_HAS_VTABLE_BIT) != 0 && words > 0 {
        1
    } else {
        0
    };
    let mut equal = true;
    for w_idx in start_word..words {
        let off = (w_idx * 8) as u32;
        let wa = read_struct_u64(base_a, off);
        let wb = read_struct_u64(base_b, off);
        let field_eq = match unpack_struct_layout_field_kind(layout, w_idx - start_word) {
            RT_SFIELD_RAW64 => wa == wb,
            RT_SFIELD_BOOL => (wa != 0) == (wb != 0),
            RT_SFIELD_F64 => f64::from_bits(wa) == f64::from_bits(wb),
            RT_SFIELD_F32 => f32::from_bits(wa as u32) == f32::from_bits(wb as u32),
            _ => {
                if wa == wb {
                    let rv = RuntimeValue::from_raw(wa);
                    !rv.as_heap_float_ptr().is_some_and(|p| (*p).value.is_nan())
                } else {
                    let fa = RuntimeValue::from_raw(wa);
                    let fb = RuntimeValue::from_raw(wb);
                    if fa.tag() == tags::TAG_HEAP && fb.tag() == tags::TAG_HEAP {
                        value_eq_inner(fa, fb, visited)
                    } else {
                        false
                    }
                }
            }
        };
        if !field_eq {
            equal = false;
            break;
        }
    }
    if equal && (bytes_a & 7) != 0 {
        let tail = bytes_a & 7;
        let mut ta = 0u64;
        let mut tb = 0u64;
        std::ptr::copy_nonoverlapping((base_a + words * 8) as *const u8, (&mut ta as *mut u64) as *mut u8, tail);
        std::ptr::copy_nonoverlapping((base_b + words * 8) as *const u8, (&mut tb as *mut u64) as *mut u8, tail);
        equal = ta == tb;
    }
    visited.pop();
    equal
}

unsafe fn typed_value_struct_eq(
    a: RuntimeValue,
    b: RuntimeValue,
    visited: &mut Vec<(usize, usize)>,
) -> bool {
    let (Some((base_a, type_a, layout)), Some((base_b, type_b, _))) =
        (lookup_value_struct(a), lookup_value_struct(b))
    else {
        return raw_value_struct_eq(a, b, visited);
    };
    if type_a != type_b {
        return false;
    }
    if base_a == base_b {
        return true;
    }
    let pair = (base_a, base_b);
    if visited.contains(&pair) {
        return true;
    }
    if visited.len() >= MAX_ARRAY_EQ_PAIRS {
        return false;
    }
    visited.push(pair);
    let equal = layout.fields.iter().all(|field| {
        if !struct_field_valid(a, field) || !struct_field_valid(b, field) {
            return false;
        }
        match field.kind {
            ValueStructFieldKind::I64 => read_struct_i64(base_a, field.byte_offset) == read_struct_i64(base_b, field.byte_offset),
            ValueStructFieldKind::U64 => read_struct_u64(base_a, field.byte_offset) == read_struct_u64(base_b, field.byte_offset),
            ValueStructFieldKind::Bool => {
                (read_struct_i64(base_a, field.byte_offset) != 0) == (read_struct_i64(base_b, field.byte_offset) != 0)
            }
            ValueStructFieldKind::Char => {
                let ra = read_struct_u64(base_a, field.byte_offset);
                let rb = read_struct_u64(base_b, field.byte_offset);
                match (decode_struct_char_slot(ra), decode_struct_char_slot(rb)) {
                    (Some(ca), Some(cb)) => ca == cb,
                    (None, None) => ra == rb,
                    _ => false,
                }
            }
            ValueStructFieldKind::F64 => {
                f64::from_bits(read_struct_u64(base_a, field.byte_offset))
                    == f64::from_bits(read_struct_u64(base_b, field.byte_offset))
            }
            ValueStructFieldKind::F32 => {
                f32::from_bits(read_struct_u32(base_a, field.byte_offset))
                    == f32::from_bits(read_struct_u32(base_b, field.byte_offset))
            }
            ValueStructFieldKind::Tagged | ValueStructFieldKind::OptionalTagged => {
                let fa = RuntimeValue::from_raw(read_struct_u64(base_a, field.byte_offset));
                let fb = RuntimeValue::from_raw(read_struct_u64(base_b, field.byte_offset));
                value_eq_inner(fa, fb, visited)
            }
        }
    });
    visited.pop();
    equal
}

/// Structural equality for two `Value::Object` (struct/class instance) heap
/// values. Two separately-allocated instances of the SAME struct type
/// (`class_id` equal) with field-wise equal values compare equal — this is
/// the root fix for the JIT/compiled dict-key-via-variable bug: previously
/// only the `a == b` raw-pointer fast path applied to Object, so two
/// structurally-equal-but-separately-constructed struct keys never matched.
/// Field order is positional (declared order), NOT a hash map like the
/// interpreter's `Value::Object`, so no name-sort canonicalization is needed
/// here for determinism.
unsafe fn object_eq(a: *const RuntimeObject, b: *const RuntimeObject, visited: &mut Vec<(usize, usize)>) -> bool {
    if a == b {
        return true;
    }
    if (*a).class_id != (*b).class_id || (*a).field_count != (*b).field_count {
        return false;
    }
    let pair = (a as usize, b as usize);
    if visited.contains(&pair) {
        return true;
    }
    if visited.len() >= MAX_ARRAY_EQ_PAIRS {
        return false;
    }
    visited.push(pair);
    let equal = (*a)
        .fields()
        .iter()
        .zip((*b).fields().iter())
        .all(|(x, y)| value_eq_inner(*x, *y, visited));
    visited.pop();
    equal
}

/// Structural equality for two `Value::Tuple` heap values (elementwise,
/// same reasoning as `object_eq`).
unsafe fn tuple_eq(a: *const RuntimeTuple, b: *const RuntimeTuple, visited: &mut Vec<(usize, usize)>) -> bool {
    if a == b {
        return true;
    }
    if (*a).len != (*b).len {
        return false;
    }
    let pair = (a as usize, b as usize);
    if visited.contains(&pair) {
        return true;
    }
    if visited.len() >= MAX_ARRAY_EQ_PAIRS {
        return false;
    }
    visited.push(pair);
    let equal = (*a)
        .as_slice()
        .iter()
        .zip((*b).as_slice().iter())
        .all(|(x, y)| value_eq_inner(*x, *y, visited));
    visited.pop();
    equal
}

unsafe fn array_eq(left: *const RuntimeArray, right: *const RuntimeArray, visited: &mut Vec<(usize, usize)>) -> bool {
    if left == right {
        return true;
    }
    if (*left).len != (*right).len {
        return false;
    }
    let pair = (left as usize, right as usize);
    if visited.contains(&pair) {
        return true;
    }
    if visited.len() >= MAX_ARRAY_EQ_PAIRS {
        return false;
    }
    visited.push(pair);

    let equal = array_eq_contents(left, right, visited);
    visited.pop();
    equal
}

/// Element `index` as a double when it is a float: the raw double of a packed
/// `[f64]` array, or a float slot of a tagged array. None for an integer
/// (BYTES / word-packed) array or a non-float slot.
unsafe fn array_f64_element(array: *const RuntimeArray, index: usize) -> Option<f64> {
    if (*array).is_f64_packed() {
        return Some((*array).f64_at(index));
    }
    if (*array).is_byte_packed() || (*array).is_u64_packed() {
        return None;
    }
    crate::value::collections::f64_store_value(*(*array).data.add(index))
}

unsafe fn array_eq_contents(
    left: *const RuntimeArray,
    right: *const RuntimeArray,
    visited: &mut Vec<(usize, usize)>,
) -> bool {
    let len = (*left).len as usize;
    if len > 0 && ((*left).data.is_null() || (*right).data.is_null()) {
        return false;
    }
    if (*left).is_f64_packed() || (*right).is_f64_packed() {
        // A packed `[f64]` element equals only a float of the same value (the
        // rule two boxed floats follow), so an integer array is never equal.
        for index in 0..len {
            match (array_f64_element(left, index), array_f64_element(right, index)) {
                (Some(a), Some(b)) if a == b => {}
                _ => return false,
            }
        }
        return true;
    }
    let left_bytes = (*left).is_byte_packed();
    let right_bytes = (*right).is_byte_packed();
    let left_u64 = (*left).is_u64_packed();
    let right_u64 = (*right).is_u64_packed();
    if left_bytes && right_bytes {
        return std::slice::from_raw_parts((*left).data as *const u8, len)
            == std::slice::from_raw_parts((*right).data as *const u8, len);
    }
    if left_u64 && right_u64 {
        return std::slice::from_raw_parts((*left).data as *const u64, len)
            == std::slice::from_raw_parts((*right).data as *const u64, len);
    }

    for index in 0..len {
        if left_bytes {
            let value = *((*left).data as *const u8).add(index) as i64;
            if right_u64 {
                if value as u64 != *((*right).data as *const u64).add(index) {
                    return false;
                }
            } else if !generic_int_eq(*(*right).data.add(index), value) {
                return false;
            }
        } else if right_bytes {
            let value = *((*right).data as *const u8).add(index) as i64;
            if left_u64 {
                if *((*left).data as *const u64).add(index) != value as u64 {
                    return false;
                }
            } else if !generic_int_eq(*(*left).data.add(index), value) {
                return false;
            }
        } else if left_u64 {
            if !generic_int_eq(
                *(*right).data.add(index),
                *((*left).data as *const u64).add(index) as i64,
            ) {
                return false;
            }
        } else if right_u64 {
            if !generic_int_eq(
                *(*left).data.add(index),
                *((*right).data as *const u64).add(index) as i64,
            ) {
                return false;
            }
        } else if !value_eq_inner(*(*left).data.add(index), *(*right).data.add(index), visited) {
            return false;
        }
    }
    true
}

fn generic_int_eq(value: RuntimeValue, expected: i64) -> bool {
    // `expected` is the packed word reinterpreted as i64 -- exactly what
    // `rt_array_get` returns for a u64-packed element -- so negative values are
    // legitimate and must not be excluded here.
    (value.is_int() && value.as_int() == expected)
        || value.as_heap_i64() == Some(expected)
        || value.as_heap_u64().is_some_and(|actual| actual == expected as u64)
}

fn value_compare(a: RuntimeValue, b: RuntimeValue) -> i64 {
    if a.to_raw() == b.to_raw() {
        return 0;
    }

    // Heap-boxed floats carry TAG_HEAP, so the tag-based arms below would sort
    // them by pointer. Compare a heap-boxed float (and any int/float mix that
    // involves one) by numeric value instead. The legacy inline TAG_FLOAT arms
    // are left intact for backward compatibility.
    let a_signed = a.as_heap_i64().or_else(|| a.is_int().then(|| a.as_int()));
    let b_signed = b.as_heap_i64().or_else(|| b.is_int().then(|| b.as_int()));

    if (a.is_float() && a.is_heap()) || (b.is_float() && b.is_heap()) {
        if a.is_float() && b.is_float() {
            return compare_f64(a.as_float(), b.as_float());
        }
        if a.is_float() {
            if let Some(bu) = b.as_heap_u64() {
                return compare_f64(a.as_float(), bu as f64);
            }
            if let Some(bi) = b_signed {
                return compare_f64(a.as_float(), bi as f64);
            }
        }
        if b.is_float() {
            if let Some(au) = a.as_heap_u64() {
                return compare_f64(au as f64, b.as_float());
            }
            if let Some(ai) = a_signed {
                return compare_f64(ai as f64, b.as_float());
            }
        }
        // Float vs non-numeric heap/special: fall through to tag ordering.
    }

    match (a.as_heap_u64(), b.as_heap_u64()) {
        (Some(left), Some(right)) => return compare_u64(left, right),
        (Some(_), None) if b_signed.is_some_and(|bi| bi < 0) => return 1,
        (Some(left), None) if b_signed.is_some() => return compare_u64(left, b_signed.unwrap() as u64),
        (None, Some(_)) if a_signed.is_some_and(|ai| ai < 0) => return -1,
        (None, Some(right)) if a_signed.is_some() => return compare_u64(a_signed.unwrap() as u64, right),
        _ => {}
    }

    if let (Some(ai), Some(bi)) = (a_signed, b_signed) {
        return compare_i64(ai, bi);
    }

    match (a.tag(), b.tag()) {
        (tags::TAG_INT, tags::TAG_INT) => compare_i64(a.as_int(), b.as_int()),
        (tags::TAG_FLOAT, tags::TAG_FLOAT) => compare_f64(a.as_float(), b.as_float()),
        (tags::TAG_HEAP, tags::TAG_HEAP) => {
            compare_heap_strings(a, b).unwrap_or_else(|| compare_i64(a.to_raw() as i64, b.to_raw() as i64))
        }
        (tags::TAG_INT, tags::TAG_FLOAT) => {
            let bf = b.as_float();
            if bf.classify() == std::num::FpCategory::Subnormal {
                compare_i64(a.to_raw() as i64, b.to_raw() as i64)
            } else {
                compare_f64(a.as_int() as f64, bf)
            }
        }
        (tags::TAG_FLOAT, tags::TAG_INT) => {
            let af = a.as_float();
            if af.classify() == std::num::FpCategory::Subnormal {
                compare_i64(a.to_raw() as i64, b.to_raw() as i64)
            } else {
                compare_f64(af, b.as_int() as f64)
            }
        }
        (tags::TAG_SPECIAL, tags::TAG_SPECIAL) => compare_u64(a.payload(), b.payload()),
        _ => compare_i64(a.to_raw() as i64, b.to_raw() as i64),
    }
}

fn compare_heap_strings(a: RuntimeValue, b: RuntimeValue) -> Option<i64> {
    let sa = get_typed_ptr::<RuntimeString>(a, HeapObjectType::String)?;
    let sb = get_typed_ptr::<RuntimeString>(b, HeapObjectType::String)?;
    unsafe {
        let (left, right) = ((*sa).as_bytes(), (*sb).as_bytes());
        crate::sandbox_exit::charge(left.len().min(right.len()));
        Some(compare_bytes(left, right))
    }
}

fn compare_bytes(a: &[u8], b: &[u8]) -> i64 {
    match a.cmp(b) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}

fn compare_i64(a: i64, b: i64) -> i64 {
    match a.cmp(&b) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}

fn compare_u64(a: u64, b: u64) -> i64 {
    match a.cmp(&b) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}

fn compare_f64(a: f64, b: f64) -> i64 {
    if a < b {
        -1
    } else if a > b {
        1
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::collections::{
        rt_array_new, rt_array_new_with_cap_u64, rt_array_push, rt_byte_array_new, rt_string_new,
        rt_typed_bytes_u8_push, rt_typed_words_u64_push,
    };

    /// Convenience constructor for a `Value::text` RuntimeValue in tests.
    fn text(s: &str) -> RuntimeValue {
        rt_string_new(s.as_ptr(), s.len() as u64)
    }

    #[test]
    fn test_int_equality() {
        let a = RuntimeValue::from_int(42);
        let b = RuntimeValue::from_int(42);
        let c = RuntimeValue::from_int(99);

        assert_eq!(rt_value_eq(a, b), 1);
        assert_eq!(rt_value_eq(a, c), 0);
        assert_eq!(rt_value_eq(b, c), 0);
    }

    #[test]
    fn test_float_equality() {
        let a = RuntimeValue::from_float(3.25);
        let b = RuntimeValue::from_float(3.25);
        let c = RuntimeValue::from_float(2.71);

        assert_eq!(rt_value_eq(a, b), 1);
        assert_eq!(rt_value_eq(a, c), 0);
    }

    #[test]
    fn test_bool_equality() {
        let t1 = RuntimeValue::from_bool(true);
        let t2 = RuntimeValue::from_bool(true);
        let f1 = RuntimeValue::from_bool(false);
        let f2 = RuntimeValue::from_bool(false);

        assert_eq!(rt_value_eq(t1, t2), 1);
        assert_eq!(rt_value_eq(f1, f2), 1);
        assert_eq!(rt_value_eq(t1, f1), 0);
        assert_eq!(rt_value_eq(t2, f2), 0);
    }

    #[test]
    fn test_nil_equality() {
        let n1 = RuntimeValue::NIL;
        let n2 = RuntimeValue::NIL;

        assert_eq!(rt_value_eq(n1, n2), 1);
    }

    #[test]
    fn test_different_types_not_equal() {
        let int_val = RuntimeValue::from_int(42);
        let float_val = RuntimeValue::from_float(42.0);
        let bool_val = RuntimeValue::from_bool(true);
        let nil_val = RuntimeValue::NIL;

        assert_eq!(rt_value_eq(int_val, float_val), 0);
        assert_eq!(rt_value_eq(int_val, bool_val), 0);
        assert_eq!(rt_value_eq(int_val, nil_val), 0);
        assert_eq!(rt_value_eq(float_val, bool_val), 0);
        assert_eq!(rt_value_eq(float_val, nil_val), 0);
        assert_eq!(rt_value_eq(bool_val, nil_val), 0);
    }

    #[test]
    fn test_same_value_reference() {
        let val = RuntimeValue::from_int(42);
        assert_eq!(rt_value_eq(val, val), 1);
    }

    #[test]
    fn test_special_float_values() {
        let inf1 = RuntimeValue::from_float(f64::INFINITY);
        let inf2 = RuntimeValue::from_float(f64::INFINITY);
        let neg_inf1 = RuntimeValue::from_float(f64::NEG_INFINITY);
        let neg_inf2 = RuntimeValue::from_float(f64::NEG_INFINITY);

        assert_eq!(rt_value_eq(inf1, inf2), 1);
        assert_eq!(rt_value_eq(neg_inf1, neg_inf2), 1);
        assert_eq!(rt_value_eq(inf1, neg_inf1), 0);
    }

    #[test]
    fn test_zero_equality() {
        let pos_zero = RuntimeValue::from_float(0.0);
        let neg_zero = RuntimeValue::from_float(-0.0);

        assert_eq!(rt_value_eq(pos_zero, neg_zero), 1);
    }

    #[test]
    fn test_enum_equality() {
        use crate::value::objects::rt_enum_new;
        let a = rt_enum_new(0, 42, RuntimeValue::NIL);
        let b = rt_enum_new(0, 42, RuntimeValue::NIL);
        let c = rt_enum_new(0, 99, RuntimeValue::NIL);
        let d = rt_enum_new(1, 42, RuntimeValue::NIL);

        assert_eq!(rt_value_eq(a, b), 1, "same disc should be equal");
        assert_eq!(rt_value_eq(a, c), 0, "diff disc should not be equal");
        assert_eq!(rt_value_eq(a, d), 0, "different enum IDs must not be equal");
        assert_ne!(value_hash(a), value_hash(d), "enum ID must contribute to the hash");
    }

    #[test]
    fn test_value_equality_rejects_forged_heap_values() {
        let forged_heap = RuntimeValue::from_raw(0x1001);
        let other_forged_heap = RuntimeValue::from_raw(0x2001);
        let int_value = RuntimeValue::from_int(1);

        assert_eq!(rt_value_eq(forged_heap, int_value), 0);
        assert_eq!(rt_value_eq(forged_heap, other_forged_heap), 0);
        assert_ne!(rt_value_compare(forged_heap, int_value), 0);
        assert_ne!(rt_value_compare(forged_heap, other_forged_heap), 0);
        assert_eq!(rt_native_eq(forged_heap.to_raw() as i64, int_value.to_raw() as i64), 0);
        assert_eq!(
            rt_native_eq(forged_heap.to_raw() as i64, other_forged_heap.to_raw() as i64),
            0
        );
    }

    #[test]
    fn test_value_compare_primitives() {
        assert_eq!(
            rt_value_compare(RuntimeValue::from_int(1), RuntimeValue::from_int(2)),
            -1
        );
        assert_eq!(
            rt_value_compare(RuntimeValue::from_int(2), RuntimeValue::from_int(1)),
            1
        );
        assert_eq!(
            rt_value_compare(RuntimeValue::from_float(1.5), RuntimeValue::from_float(1.5)),
            0
        );
        assert_eq!(
            rt_value_compare(RuntimeValue::from_int(2), RuntimeValue::from_float(3.0)),
            -1
        );
        assert_eq!(
            rt_value_compare(RuntimeValue::from_float(3.0), RuntimeValue::from_int(2)),
            1
        );
    }

    #[test]
    fn test_native_eq_boxed_u64_lane_equals_inline_int_lane() {
        // fixedvec_splat (inline int via generic T) vs fixedvec_from_array
        // (boxed u8): same number, mixed representation must compare equal.
        let boxed = RuntimeValue::from_u64(13).to_raw() as i64;
        let inline = RuntimeValue::from_int(13).to_raw() as i64;
        let other = RuntimeValue::from_int(14).to_raw() as i64;
        // Guard against vacuity: the u64 side must really be heap-boxed.
        assert_eq!(boxed as u64 & tags::TAG_MASK, tags::TAG_HEAP);
        assert_eq!(inline as u64 & tags::TAG_MASK, tags::TAG_INT);
        assert_eq!(rt_native_eq(boxed, inline), 1);
        assert_eq!(rt_native_eq(inline, boxed), 1);
        assert_eq!(rt_native_eq(boxed, other), 0);
        assert_eq!(rt_native_neq(inline, boxed), 0);
        let neg = RuntimeValue::from_int(-13).to_raw() as i64;
        assert_eq!(rt_native_eq(boxed, neg), 0);
    }

    #[test]
    fn test_native_eq_heap_against_special_and_float_stays_strict() {
        // Mixed routing must not loosen `==`: a heap word against nil/bool
        // is unequal (no registry probe), a boxed uint against an inline
        // float of the same magnitude is unequal, and a forged heap word
        // against an inline int is rejected.
        let boxed = RuntimeValue::from_u64(13).to_raw() as i64;
        let text = crate::value::collections::rt_string_new(b"13".as_ptr(), 2).to_raw() as i64;
        let nil = RuntimeValue::NIL.to_raw() as i64;
        let yes = RuntimeValue::from_bool(true).to_raw() as i64;
        let f13 = RuntimeValue::from_float(13.0).to_raw() as i64;
        let i13 = RuntimeValue::from_int(13).to_raw() as i64;
        assert_eq!(nil as u64 & tags::TAG_MASK, tags::TAG_SPECIAL);
        assert_eq!(rt_native_eq(boxed, nil), 0);
        assert_eq!(rt_native_eq(nil, boxed), 0);
        assert_eq!(rt_native_eq(text, nil), 0);
        assert_eq!(rt_native_neq(text, nil), 1);
        assert_eq!(rt_native_eq(boxed, yes), 0);
        assert_eq!(rt_native_eq(boxed, f13), 0);
        assert_eq!(rt_native_eq(text, i13), 0);
        let forged = (0x10u64 | tags::TAG_HEAP) as i64;
        assert_eq!(rt_native_eq(forged, i13), 0);
        assert_eq!(rt_native_eq(forged, nil), 0);
    }

    #[test]
    fn test_native_equality_uses_value_equality() {
        let a = RuntimeValue::from_int(42).to_raw() as i64;
        let b = RuntimeValue::from_int(42).to_raw() as i64;
        let c = RuntimeValue::from_int(99).to_raw() as i64;

        assert_eq!(rt_native_eq(a, b), 1);
        assert_eq!(rt_native_eq(a, c), 0);
        assert_eq!(rt_native_neq(a, c), 1);
    }

    #[test]
    fn test_array_equality_handles_packed_generic_and_cycles() {
        let packed_bytes = rt_byte_array_new(1);
        let generic_bytes = rt_array_new(1);
        for value in [2, 4, 6, 8, 10] {
            assert!(rt_typed_bytes_u8_push(packed_bytes, value));
            assert!(rt_typed_bytes_u8_push(generic_bytes, value));
        }
        assert_eq!(rt_value_eq(packed_bytes, generic_bytes), 1);

        let packed_words = rt_array_new_with_cap_u64(1);
        let generic_words = rt_array_new(1);
        for value in [-1, 7, 99] {
            assert!(rt_typed_words_u64_push(packed_words, value));
            assert!(rt_typed_words_u64_push(generic_words, value));
        }
        assert_eq!(rt_value_eq(packed_words, generic_words), 1);

        let cycle_left = rt_array_new(1);
        let cycle_right = rt_array_new(1);
        assert!(rt_array_push(cycle_left, cycle_left));
        assert!(rt_array_push(cycle_right, cycle_right));
        assert_eq!(rt_value_eq(cycle_left, cycle_right), 1);

        let wide_left = rt_array_new(300);
        let wide_right = rt_array_new(300);
        for value in 0..300 {
            let child_left = rt_array_new(1);
            let child_right = rt_array_new(1);
            assert!(rt_array_push(child_left, RuntimeValue::from_int(value)));
            assert!(rt_array_push(child_right, RuntimeValue::from_int(value)));
            assert!(rt_array_push(wide_left, child_left));
            assert!(rt_array_push(wide_right, child_right));
        }
        assert_eq!(rt_value_eq(wide_left, wide_right), 1);
    }

    // --- Follow-up to S22 (747a2354ca5): JIT/compiled-path dict composite
    // keys via variables used pointer identity. Root cause: `rt_value_eq`'s
    // `heap_value_eq` had no Object/Tuple case at all (fell through to
    // `_ => false`), and `dict.rs`'s `hash_value` hashed raw pointer bits for
    // every non-string heap value. These tests pin the structural
    // equality/hash added directly to close that gap; `dict.rs`'s own tests
    // (`value::dict::tests`) cover the end-to-end `rt_dict_set`/`rt_dict_get`
    // round trip through a VARIABLE-bound key.

    #[test]
    fn test_object_equality_is_structural_not_pointer_identity() {
        use crate::value::objects::{rt_object_field_set, rt_object_new};

        let a = rt_object_new(7, 2);
        assert!(rt_object_field_set(a, 0, RuntimeValue::from_int(1)));
        assert!(rt_object_field_set(a, 1, text("x")));

        // Separately allocated -- different heap pointer, same class_id and
        // field values.
        let b = rt_object_new(7, 2);
        assert!(rt_object_field_set(b, 0, RuntimeValue::from_int(1)));
        assert!(rt_object_field_set(b, 1, text("x")));
        assert_ne!(a.to_raw(), b.to_raw(), "test setup must use distinct allocations");
        assert_eq!(
            rt_value_eq(a, b),
            1,
            "structurally-equal objects of the same class must compare equal"
        );

        // Different field value -> not equal.
        let c = rt_object_new(7, 2);
        assert!(rt_object_field_set(c, 0, RuntimeValue::from_int(2)));
        assert!(rt_object_field_set(c, 1, text("x")));
        assert_eq!(rt_value_eq(a, c), 0, "differing field value must not compare equal");

        // Same fields, different class_id (different struct type) -> not equal.
        let d = rt_object_new(8, 2);
        assert!(rt_object_field_set(d, 0, RuntimeValue::from_int(1)));
        assert!(rt_object_field_set(d, 1, text("x")));
        assert_eq!(
            rt_value_eq(a, d),
            0,
            "different class_id must not compare equal even with identical fields"
        );
    }

    #[test]
    fn test_object_equality_handles_self_reference_cycle() {
        use crate::value::objects::{rt_object_field_set, rt_object_new};

        let a = rt_object_new(1, 1);
        let b = rt_object_new(1, 1);
        assert!(rt_object_field_set(a, 0, a));
        assert!(rt_object_field_set(b, 0, b));
        // Must terminate (not stack-overflow / infinite-loop) via the same
        // visited-pair cycle guard used for arrays.
        assert_eq!(rt_value_eq(a, b), 1);
    }

    #[test]
    fn test_tuple_equality_is_structural() {
        use crate::value::collections::{rt_tuple_new, rt_tuple_set};

        let a = rt_tuple_new(2);
        assert!(rt_tuple_set(a, 0, RuntimeValue::from_int(1)));
        assert!(rt_tuple_set(a, 1, text("x")));

        let b = rt_tuple_new(2);
        assert!(rt_tuple_set(b, 0, RuntimeValue::from_int(1)));
        assert!(rt_tuple_set(b, 1, text("x")));
        assert_ne!(a.to_raw(), b.to_raw(), "test setup must use distinct allocations");
        assert_eq!(rt_value_eq(a, b), 1, "structurally-equal tuples must compare equal");

        let c = rt_tuple_new(2);
        assert!(rt_tuple_set(c, 0, RuntimeValue::from_int(2)));
        assert!(rt_tuple_set(c, 1, text("x")));
        assert_eq!(rt_value_eq(a, c), 0);
    }

    #[test]
    fn test_nested_object_in_tuple_equality() {
        use crate::value::collections::{rt_tuple_new, rt_tuple_set};
        use crate::value::objects::{rt_object_field_set, rt_object_new};

        fn make(n: i64) -> RuntimeValue {
            let obj = rt_object_new(3, 1);
            rt_object_field_set(obj, 0, RuntimeValue::from_int(n));
            let tup = rt_tuple_new(2);
            rt_tuple_set(tup, 0, obj);
            rt_tuple_set(tup, 1, RuntimeValue::from_int(n));
            tup
        }

        assert_eq!(rt_value_eq(make(5), make(5)), 1);
        assert_eq!(rt_value_eq(make(5), make(6)), 0);
    }

    #[test]
    fn test_value_hash_is_structural_and_consistent_with_equality() {
        use crate::value::collections::{rt_tuple_new, rt_tuple_set};
        use crate::value::objects::{rt_enum_new, rt_object_field_set, rt_object_new};

        // Object: separately-allocated, structurally-equal keys must hash equal.
        let obj_a = rt_object_new(4, 2);
        assert!(rt_object_field_set(obj_a, 0, RuntimeValue::from_int(1)));
        assert!(rt_object_field_set(obj_a, 1, text("x")));
        let obj_b = rt_object_new(4, 2);
        assert!(rt_object_field_set(obj_b, 0, RuntimeValue::from_int(1)));
        assert!(rt_object_field_set(obj_b, 1, text("x")));
        assert_eq!(rt_value_eq(obj_a, obj_b), 1);
        assert_eq!(
            value_hash(obj_a),
            value_hash(obj_b),
            "structurally-equal objects must hash equal, or dict lookup probes the wrong bucket"
        );

        let obj_c = rt_object_new(4, 2);
        assert!(rt_object_field_set(obj_c, 0, RuntimeValue::from_int(2)));
        assert!(rt_object_field_set(obj_c, 1, text("x")));
        assert_ne!(value_hash(obj_a), value_hash(obj_c));

        // Enum: same variant/payload, separately allocated.
        let enum_a = rt_enum_new(0, 1, RuntimeValue::from_int(9));
        let enum_b = rt_enum_new(0, 1, RuntimeValue::from_int(9));
        assert_eq!(rt_value_eq(enum_a, enum_b), 1);
        assert_eq!(value_hash(enum_a), value_hash(enum_b));

        // Tuple: same elements, separately allocated.
        let tup_a = rt_tuple_new(2);
        assert!(rt_tuple_set(tup_a, 0, RuntimeValue::from_int(1)));
        assert!(rt_tuple_set(tup_a, 1, RuntimeValue::from_int(2)));
        let tup_b = rt_tuple_new(2);
        assert!(rt_tuple_set(tup_b, 0, RuntimeValue::from_int(1)));
        assert!(rt_tuple_set(tup_b, 1, RuntimeValue::from_int(2)));
        assert_eq!(rt_value_eq(tup_a, tup_b), 1);
        assert_eq!(value_hash(tup_a), value_hash(tup_b));
    }
}
