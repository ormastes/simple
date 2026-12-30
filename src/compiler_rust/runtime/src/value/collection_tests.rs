//! Tests for collection functionality (arrays, tuples, strings, dicts)

use super::{
    active_collection_simd_tier,
    rt_array_data_ptr,
    rt_array_is_byte_packed,
    rt_typed_bytes_u8_data_at,
    rt_array_clear,
    rt_array_extend_i64,
    rt_array_free,
    rt_array_get,
    rt_array_len,
    rt_array_push_no_grow,
    rt_byte_array_new,
    rt_bytes_u32_le_at,
    rt_bytes_u64_le_at,
    rt_bytes_u8_at,
    rt_bytes_u8_set,
    rt_typed_bytes_u8_push,
    rt_typed_words_u32_at,
    rt_typed_words_u32_push,
    rt_typed_words_u32_set,
    rt_typed_words_u64_at,
    rt_typed_words_u64_data_at_checked,
    rt_typed_words_u64_push,
    rt_typed_words_u64_raw_data_at,
    rt_typed_words_u64_set,
    // Array functions
    rt_array_new,
    rt_array_new_with_cap_u64,
    rt_array_pop,
    rt_array_push,
    rt_array_set,
    // New array functions
    rt_array_reverse,
    rt_array_reversed,
    rt_array_sort,
    rt_array_sorted,
    rt_array_first,
    rt_array_last,
    rt_array_index_of,
    rt_array_concat,
    rt_array_copy,
    rt_array_sum,
    rt_array_min,
    rt_array_max,
    rt_array_count,
    rt_array_zip,
    rt_array_enumerate,
    rt_array_flatten,
    rt_array_unique,
    rt_array_take,
    rt_array_drop,
    rt_array_range,
    rt_array_repeat,
    rt_array_fill,
    rt_array_all_truthy,
    rt_array_any_truthy,
    rt_array_all,
    rt_array_any,
    rt_array_join,
    rt_array_last_index_of,
    rt_array_sort_desc,
    // String functions
    rt_string_concat,
    rt_string_contains,
    rt_string_data,
    rt_string_len,
    rt_string_new,
    rt_string_starts_with,
    rt_string_ends_with,
    rt_string_eq,
    rt_string_find,
    rt_string_index_of,
    rt_string_rfind,
    rt_string_char_at,
    rt_string_split,
    rt_text_find,
    rt_string_repeat,
    rt_string_replace,
    rt_string_trim,
    rt_string_join,
    rt_string_to_upper,
    rt_string_to_lower,
    rt_string_to_int,
    rt_to_string,
    // Index/slice functions
    rt_index_get,
    rt_index_set,
    rt_slice,
    rt_len,
    rt_contains,
    rt_hash_text,
    rt_str_hash,
    // Tuple functions
    rt_tuple_get,
    rt_tuple_len,
    rt_tuple_new,
    rt_tuple_set,
};
// Dict functions are in a sibling module, import via crate path
use crate::value::{
    clear_all_runtime_registries, rt_dict_clear, rt_dict_contains, rt_dict_get, rt_dict_len, rt_dict_new,
    rt_dict_remove, rt_dict_set, RuntimeValue,
};
use crate::value::collections;
use simple_simd::SimdTier;
fn simd_tier_env_lock() -> std::sync::MutexGuard<'static, ()> {
    crate::value::runtime_env_registry_test_lock()
}

struct RuntimeEnvRestoreGuard {
    simd_tier: Option<String>,
    cpu_config_path: Option<String>,
}

impl RuntimeEnvRestoreGuard {
    fn capture() -> Self {
        Self {
            simd_tier: std::env::var("SIMPLE_SIMD_TIER").ok(),
            cpu_config_path: std::env::var("SIMPLE_CPU_CONFIG_PATH").ok(),
        }
    }
}

impl Drop for RuntimeEnvRestoreGuard {
    fn drop(&mut self) {
        match self.simd_tier.as_deref() {
            Some(value) => std::env::set_var("SIMPLE_SIMD_TIER", value),
            None => std::env::remove_var("SIMPLE_SIMD_TIER"),
        }
        match self.cpu_config_path.as_deref() {
            Some(value) => std::env::set_var("SIMPLE_CPU_CONFIG_PATH", value),
            None => std::env::remove_var("SIMPLE_CPU_CONFIG_PATH"),
        }
        clear_all_runtime_registries();
    }
}

fn with_simd_tier_override<T>(value: &str, test: impl FnOnce() -> T) -> T {
    let _guard = simd_tier_env_lock();
    let _restore = RuntimeEnvRestoreGuard::capture();
    std::env::set_var("SIMPLE_SIMD_TIER", value);
    clear_all_runtime_registries();
    test()
}

// ============================================================================
// Array Tests
// ============================================================================

#[test]
fn float_array_numeric_input_preserves_signedness_and_target_rounding() {
    use super::rt_float_array_numeric_input;

    // Decided 2026-12-25 (Fable): `any` never converts integers implicitly;
    // `rt_float_array_numeric_input` accepts runtime floats and rounds to the
    // target precision (32 or 64).
    let half = RuntimeValue::from_float(0.5);
    let exact64 = RuntimeValue::from_float(1.0 + 2.0_f64.powi(-40));
    assert_eq!(rt_float_array_numeric_input(half, 64), 0.5);
    assert_eq!(rt_float_array_numeric_input(exact64, 64), 1.0 + 2.0_f64.powi(-40));
    assert_eq!(
        rt_float_array_numeric_input(exact64, 32),
        f64::from((1.0 + 2.0_f64.powi(-40)) as f32)
    );
}

#[test]
fn float_array_extend_preserves_erased_word_provenance_and_target_precision() {
    use super::{rt_array_new_with_cap_f64, rt_float_array_extend, rt_typed_f64_at, rt_typed_words_i64_push};

    let signed = rt_array_new(1);
    assert!(rt_typed_words_i64_push(signed, i64::MIN));
    let unsigned = rt_array_new_with_cap_u64(2);
    let above_halfway = (1_u64 << 62) + (1_u64 << 38) + 1;
    assert!(rt_typed_words_u64_push(unsigned, above_halfway as i64));
    assert!(rt_typed_words_u64_push(unsigned, -1));
    let packed = rt_array_new_with_cap_f64(1);
    // Statically typed integer arrays pass word_hint = -1 (signed) or 1 (unsigned);
    // erased word_hint = 0 only accepts runtime float arrays/elements.
    assert!(rt_float_array_extend(packed, signed, 64, -1));
    assert_eq!(rt_typed_f64_at(packed, 0), i64::MIN as f64);
    assert!(rt_float_array_extend(packed, packed, 64, 0));
    assert_eq!(rt_typed_f64_at(packed, 1), i64::MIN as f64);
    let boxed = rt_array_new(1);
    assert!(rt_float_array_extend(boxed, unsigned, 32, 1));
    assert_eq!(rt_typed_f64_at(boxed, 0), f64::from(above_halfway as f32));
    assert_eq!(rt_typed_f64_at(boxed, 1), f64::from(u64::MAX as f32));
}

#[test]
fn test_array_new() {
    let array = rt_array_new(10);
    assert!(array.is_heap());
    assert_eq!(rt_array_len(array), 0);
}

#[test]
fn test_low_heap_tagged_values_do_not_crash_collection_runtime() {
    let null_heap = RuntimeValue::from_raw(0x1);
    let low_heap = RuntimeValue::from_raw(0x9);
    let unregistered_heap = RuntimeValue::from_raw(0x10001);
    let key = RuntimeValue::from_int(7);

    assert_eq!(rt_array_len(null_heap), 0);
    assert_eq!(rt_array_len(unregistered_heap), -1);
    assert!(!rt_array_push(null_heap, RuntimeValue::from_int(1)));
    assert!(!rt_array_push(unregistered_heap, RuntimeValue::from_int(1)));
    assert!(rt_array_get(null_heap, 0).is_nil());
    assert!(rt_array_get(unregistered_heap, 0).is_nil());

    assert_eq!(rt_dict_len(null_heap), -1);
    assert_eq!(rt_dict_len(unregistered_heap), -1);
    assert!(rt_dict_get(null_heap, key).is_nil());
    assert!(rt_dict_get(unregistered_heap, key).is_nil());
    assert!(!rt_dict_set(null_heap, key, RuntimeValue::from_int(1)));
    assert!(!rt_dict_set(unregistered_heap, key, RuntimeValue::from_int(1)));
    assert!(rt_dict_remove(null_heap, key).is_nil());
    assert!(rt_dict_remove(unregistered_heap, key).is_nil());

    let dict = rt_dict_new(4);
    assert!(rt_dict_get(dict, low_heap).is_nil());
    assert!(rt_dict_get(dict, null_heap).is_nil());
    assert!(rt_dict_get(dict, unregistered_heap).is_nil());
    assert!(rt_dict_remove(low_heap, key).is_nil());

    assert_eq!(rt_len(low_heap), -1);
    assert_eq!(rt_len(unregistered_heap), -1);
    assert_eq!(rt_contains(low_heap, key), 0);
    assert_eq!(rt_contains(unregistered_heap, key), 0);
}

#[test]
fn test_array_push_and_get() {
    let array = rt_array_new(5);

    // Push some values
    assert!(rt_array_push(array, RuntimeValue::from_int(10)));
    assert!(rt_array_push(array, RuntimeValue::from_int(20)));
    assert!(rt_array_push(array, RuntimeValue::from_int(30)));

    // Check length
    assert_eq!(rt_array_len(array), 3);

    // Get values
    assert_eq!(rt_array_get(array, 0).as_int(), 10);
    assert_eq!(rt_array_get(array, 1).as_int(), 20);
    assert_eq!(rt_array_get(array, 2).as_int(), 30);
}

#[test]
fn test_array_set() {
    let array = rt_array_new(5);

    rt_array_push(array, RuntimeValue::from_int(10));
    rt_array_push(array, RuntimeValue::from_int(20));

    // Set value at index 1
    assert!(rt_array_set(array, 1, RuntimeValue::from_int(99)));

    assert_eq!(rt_array_get(array, 0).as_int(), 10);
    assert_eq!(rt_array_get(array, 1).as_int(), 99);
}

#[test]
fn test_bytes_u8_set_fast_path() {
    let array = rt_array_new(3);

    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(3));

    assert!(rt_bytes_u8_set(array, 1, 0x1ff));
    assert_eq!(rt_bytes_u8_at(array, 1), 0xff);
    assert!(rt_bytes_u8_set(array, -1, 7));
    assert_eq!(rt_bytes_u8_at(array, 2), 7);
    assert!(!rt_bytes_u8_set(array, 3, 9));
}

#[test]
fn checked_word_getters_decode_boxed_and_preserve_packed_bits() {
    let signed_wide = rt_array_new(2);
    for value in [i64::MIN, i64::MAX] {
        let boxed_value = RuntimeValue::from_int(value);
        assert_eq!(boxed_value.as_heap_i64(), Some(value));
        assert!(rt_array_push(signed_wide, boxed_value));
    }
    for (index, value) in [i64::MIN, i64::MAX].into_iter().enumerate() {
        assert_eq!(rt_typed_words_u32_at(signed_wide, index as i64), value & 0xFFFF_FFFF);
        assert_eq!(rt_typed_words_u64_at(signed_wide, index as i64), value);
    }
    rt_array_free(signed_wide);
    let boxed = rt_array_new(6);
    let packed = rt_array_new_with_cap_u64(6);
    let values = [0u64, 8, 9, 0xFF00_0000, 0x8000_0000_0000_0000, u64::MAX];
    for value in values {
        assert!(rt_array_push(boxed, RuntimeValue::from_u64(value)));
        assert!(rt_typed_words_u64_push(packed, value as i64));
    }
    for array in [boxed, packed] {
        for (index, expected) in values.into_iter().enumerate() {
            assert_eq!(rt_typed_words_u32_at(array, index as i64), (expected & 0xFFFF_FFFF) as i64);
            assert_eq!(rt_typed_words_u64_at(array, index as i64) as u64, expected);
        }
        assert_eq!(rt_typed_words_u32_at(array, -1), 0xFFFF_FFFF);
        assert_eq!(rt_typed_words_u64_at(array, -1) as u64, u64::MAX);
        for index in [-7, 6] {
            assert_eq!(rt_typed_words_u32_at(array, index), 0);
            assert_eq!(rt_typed_words_u64_at(array, index), 0);
        }
        rt_array_free(array);
    }
}

#[test]
fn test_typed_words_u32_fast_path() {
    let array = rt_array_new(3);

    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(3));

    assert_eq!(rt_typed_words_u32_at(array, 1), 2);
    assert!(rt_typed_words_u32_set(array, 1, 0x1_0000_0001));
    assert_eq!(rt_typed_words_u32_at(array, 1), 1);
    assert!(rt_typed_words_u32_set(array, -1, 0x8000_0000));
    assert_eq!(rt_typed_words_u32_at(array, 2), 0x8000_0000);
    assert_eq!(rt_typed_words_u32_at(array, 3), 0);
    assert!(!rt_typed_words_u32_set(array, 3, 9));
}

#[test]
fn test_typed_words_u64_fast_path() {
    let array = rt_array_new(3);

    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(3));

    assert_eq!(rt_typed_words_u64_at(array, 1), 2);
    assert!(rt_typed_words_u64_set(array, 1, -1));
    assert_eq!(rt_typed_words_u64_at(array, 1), -1);
    assert!(rt_typed_words_u64_set(array, -1, 123_456_789));
    assert_eq!(rt_typed_words_u64_at(array, 2), 123_456_789);
    assert_eq!(rt_typed_words_u64_at(array, 3), 0);
    assert!(!rt_typed_words_u64_set(array, 3, 9));
}

#[test]
fn test_typed_bytes_u8_push_fast_path() {
    let array = rt_byte_array_new(1);
    assert!(rt_typed_bytes_u8_push(array, 0x101));
    assert!(rt_typed_bytes_u8_push(array, 2));
    assert_eq!(rt_array_len(array), 2);
    assert_eq!(rt_bytes_u8_at(array, 0), 1);
    assert_eq!(rt_bytes_u8_at(array, 1), 2);
}

/// `[u8] + [u8]` under the JIT (SPIR-V head+tail blob): byte-packed operands
/// must stay byte-packed and keep their bytes.
#[test]
fn test_array_concat_byte_packed_keeps_bytes() {
    let a = rt_byte_array_new(1);
    for b in [0x03, 0x02, 0x23, 0x07] {
        assert!(rt_typed_bytes_u8_push(a, b));
    }
    let b = rt_byte_array_new(1);
    for x in [0x01, 0x00, 0xFF] {
        assert!(rt_typed_bytes_u8_push(b, x));
    }
    let c = super::rt_array_concat(a, b);
    assert_eq!(rt_array_len(c), 7);
    let got: Vec<i64> = (0..7).map(|i| rt_bytes_u8_at(c, i)).collect();
    assert_eq!(got, vec![3, 2, 35, 7, 1, 0, 255]);
    let empty = rt_byte_array_new(1);
    let d = super::rt_array_concat(empty, b);
    assert_eq!(rt_array_len(d), 3);
    assert_eq!(rt_bytes_u8_at(d, 2), 255);
}

/// `raw.slice(a, b)` on a byte-packed `[u8]` (h1_client header/body split):
/// the result keeps the bytes and the layout; it used to read the byte buffer
/// as 8-byte tagged slots (garbage, out of bounds).
#[test]
fn test_slice_packed_arrays_keep_elements() {
    let a = rt_byte_array_new(1);
    for b in [72, 84, 84, 80, 47, 49, 46, 49, 255] {
        assert!(rt_typed_bytes_u8_push(a, b));
    }
    let s = super::rt_slice(a, 1, 5, 1);
    assert_eq!(rt_array_len(s), 4);
    let got: Vec<i64> = (0..4).map(|i| rt_bytes_u8_at(s, i)).collect();
    assert_eq!(got, vec![84, 84, 80, 47]);
    let stepped = super::rt_slice(a, 0, 9, 4);
    let got: Vec<i64> = (0..rt_array_len(stepped)).map(|i| rt_bytes_u8_at(stepped, i)).collect();
    assert_eq!(got, vec![72, 47, 255]);
    assert_eq!(rt_array_len(super::rt_slice(a, 5, 2, 1)), 0);

    let w = rt_array_new_with_cap_u64(1);
    for x in [u64::MAX as i64, 5, 7] {
        assert!(rt_typed_words_u64_push(w, x));
    }
    let ws = super::rt_slice(w, -2, 3, 1);
    assert_eq!(rt_array_len(ws), 2);
    assert_eq!(rt_typed_words_u64_at(ws, 0), 5);
    assert_eq!(rt_typed_words_u64_at(ws, 1), 7);
}

/// `x.to_i64()` on an erased receiver decodes the TAGGED value; the old
/// `rt_to_int_dynamic` route returned `n << 3` for every int (JIT inflate).
#[test]
fn test_any_to_int_decodes_tagged_values() {
    assert_eq!(super::rt_any_to_int(RuntimeValue::from_int(203)), 203);
    assert_eq!(super::rt_any_to_int(RuntimeValue::from_int(-7)), -7);
    assert_eq!(super::rt_any_to_int(RuntimeValue::from_bool(true)), 1);
    assert_eq!(super::rt_any_to_int(RuntimeValue::from_float(2.9)), 2);
    let text = unsafe { super::rt_string_new(b"42".as_ptr(), 2) };
    assert_eq!(super::rt_any_to_int(text), 42);
    // the element shape from the incident: a byte read out of a packed [u8]
    let bytes = rt_byte_array_new(1);
    assert!(rt_typed_bytes_u8_push(bytes, 0xCB));
    assert_eq!(super::rt_any_to_int(rt_array_get(bytes, 0)), 203);
}

/// `v as <int>` on an erased value: one-code-point text is its CODE POINT
/// (the cast contract), not the `.to_i64()` parse; other legs match
/// `rt_any_to_int`.
#[test]
fn test_any_cast_int_text_is_code_point() {
    let digit = unsafe { super::rt_string_new(b"6".as_ptr(), 1) };
    assert_eq!(super::rt_any_cast_int(digit), 54);
    assert_eq!(super::rt_any_to_int(digit), 6);
    let accent = unsafe { super::rt_string_new("é".as_ptr(), 2) };
    assert_eq!(super::rt_any_cast_int(accent), 233);
    assert_eq!(super::rt_any_cast_int_checked(digit, 64), 54);
    assert_eq!(super::rt_any_cast_int_checked(accent, -64), 233);
    assert_eq!(super::rt_any_cast_int_checked(RuntimeValue::from_float(2.9), 32), 2);
    let text = unsafe { super::rt_string_new(b"42".as_ptr(), 2) };
    assert_eq!(super::rt_any_cast_int(text), 42);
    assert_eq!(super::rt_any_cast_int(RuntimeValue::from_int(-7)), -7);
    assert_eq!(super::rt_any_cast_int(RuntimeValue::from_bool(true)), 1);
    assert_eq!(super::rt_any_cast_int(RuntimeValue::from_float(2.9)), 2);
    assert_eq!(super::rt_any_cast_int_checked(RuntimeValue::from_char('A'), 64), 65);
    assert_eq!(super::rt_any_cast_int_checked(crate::value::rt_enum_new(999, 5, RuntimeValue::NIL), 64), 5);
}

#[test]
fn test_any_cast_and_unbox_float_checked_and_char_to_string() {
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_int(7), 64).as_float(), 7.0);
    let f_box_64 = RuntimeValue::from_float(2.5);
    let f_cast_64 = super::rt_any_cast_float_checked(f_box_64, 64);
    assert_eq!(f_cast_64.to_raw(), f_box_64.to_raw());
    assert_eq!(f_cast_64.as_float(), 2.5);
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_bool(true), 64).as_float(), 1.0);
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_bool(false), 64).as_float(), 0.0);
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_u64(42), 32).as_float(), 42.0);
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_int(7), -64).as_float(), 7.0);
    let f_box_unbox = RuntimeValue::from_float(3.25);
    let f_cast_unbox = super::rt_any_cast_float_checked(f_box_unbox, -64);
    assert_eq!(f_cast_unbox.to_raw(), f_box_unbox.to_raw());
    assert_eq!(f_cast_unbox.as_float(), 3.25);

    let u = unsafe { super::rt_string_new(b"u".as_ptr(), 1) };
    let u_copy = super::rt_char_to_string(u);
    assert_eq!(super::rt_string_len(u_copy), 1);
    assert_eq!(unsafe { *super::rt_string_data(u_copy) }, b'u');
    // Multi-byte UTF-8 must allocate a fresh owned handle so dropping the
    // conversion result never frees the caller's live char string.
    let e_src = unsafe { super::rt_string_new("é".as_ptr(), 2) };
    let e_copy = super::rt_char_to_string(e_src);
    assert_ne!(e_copy.to_raw(), e_src.to_raw());
    assert_eq!(super::rt_string_len(e_copy), 2);
    super::rt_string_free(e_copy);
    assert_eq!(super::rt_string_len(e_src), 2);
    let from_char = super::rt_char_to_string(RuntimeValue::from_char('é'));
    assert_eq!(super::rt_string_len(from_char), 2);
    let from_raw = super::rt_char_to_string(RuntimeValue::from_raw(66));
    assert_eq!(super::rt_string_len(from_raw), 1);
    assert_eq!(unsafe { *super::rt_string_data(from_raw) }, b'B');
    assert!(super::rt_char_to_string(RuntimeValue::NIL).is_nil());
    let big_u64_f = RuntimeValue::from_float(12_000_000_000_000_000_000.0);
    assert_eq!(super::rt_any_cast_int_checked(big_u64_f, -64) as u64, 12_000_000_000_000_000_000u64);
    assert!(!RuntimeValue::truthy(unsafe { super::rt_string_new(b"".as_ptr(), 0) }));
    assert!(RuntimeValue::truthy(u));
}

#[test]
fn test_any_cast_float_checked_accepts_numeric_and_bool() {
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_float(2.5), 64).as_float(), 2.5);
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_int(7), 64).as_float(), 7.0);
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_int(-3), 32).as_float(), -3.0);
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_bool(true), 64).as_float(), 1.0);
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_bool(false), 64).as_float(), 0.0);
    let wide = crate::rt_value_u64(u64::MAX as i64);
    assert_eq!(super::rt_any_cast_float_checked(wide, 64).as_float(), u64::MAX as f64);
    // Negative bits = implicit scalar slot conversion (allows int/float/wide u64; rejects bool/str/nil)
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_float(2.5), -64).as_float(), 2.5);
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_int(7), -64).as_float(), 7.0);
    assert_eq!(super::rt_any_cast_float_checked(RuntimeValue::from_int(-3), -32).as_float(), -3.0);
    assert_eq!(super::rt_any_cast_float_checked(wide, -64).as_float(), u64::MAX as f64);
}

#[test]
fn test_array_concat_u64_packed_and_mixed_layouts() {
    let a = rt_array_new_with_cap_u64(1);
    assert!(rt_typed_words_u64_push(a, u64::MAX as i64));
    assert!(rt_typed_words_u64_push(a, 5));
    let b = rt_array_new_with_cap_u64(1);
    assert!(rt_typed_words_u64_push(b, 7));
    let c = super::rt_array_concat(a, b);
    assert_eq!(rt_array_len(c), 3);
    assert_eq!(rt_typed_words_u64_at(c, 0), u64::MAX as i64);
    assert_eq!(rt_typed_words_u64_at(c, 2), 7);

    // generic + byte-packed: decoded element-wise into a tagged array.
    let g = rt_array_new(2);
    rt_array_push(g, RuntimeValue::from_int(40));
    let bytes = rt_byte_array_new(1);
    assert!(rt_typed_bytes_u8_push(bytes, 200));
    let m = super::rt_array_concat(g, bytes);
    assert_eq!(rt_array_len(m), 2);
    assert_eq!(rt_array_get(m, 0).as_int(), 40);
    assert_eq!(rt_array_get(m, 1).as_int(), 200);

    // generic + generic: unchanged behaviour.
    let g2 = rt_array_new(1);
    rt_array_push(g2, RuntimeValue::from_int(-3));
    let gg = super::rt_array_concat(g, g2);
    assert_eq!(rt_array_len(gg), 2);
    assert_eq!(rt_array_get(gg, 1).as_int(), -3);
}

#[test]
fn test_typed_words_u32_push_fast_path() {
    let array = rt_array_new(1);
    assert!(rt_typed_words_u32_push(array, 0x1_0000_0001));
    assert!(rt_typed_words_u32_push(array, 0x8000_0000));
    assert_eq!(rt_array_len(array), 2);
    assert_eq!(rt_typed_words_u32_at(array, 0), 1);
    assert_eq!(rt_typed_words_u32_at(array, 1), 0x8000_0000);
}

#[test]
fn test_typed_words_u64_push_fast_path() {
    let array = rt_array_new(1);
    assert!(rt_typed_words_u64_push(array, -1));
    assert!(rt_typed_words_u64_push(array, 123_456_789));
    assert_eq!(rt_array_len(array), 2);
    assert_eq!(rt_typed_words_u64_at(array, 0), -1);
    assert_eq!(rt_typed_words_u64_at(array, 1), 123_456_789);
}

#[test]
fn test_typed_words_u64_packed_storage_fast_path() {
    let array = rt_array_new_with_cap_u64(1);
    assert!(rt_typed_words_u64_push(array, -1));
    assert!(rt_typed_words_u64_push(array, 123_456_789));
    assert_eq!(rt_array_len(array), 2);
    assert_eq!(rt_typed_words_u64_at(array, 0), -1);
    assert_eq!(rt_array_get(array, 1).as_int(), 123_456_789);
    assert!(rt_typed_words_u64_set(array, -1, 42));
    assert_eq!(rt_array_pop(array).as_int(), 42);

    assert!(rt_typed_words_u64_push(array, 77));
    let raw_array = array.to_raw() & !7;
    let data_ptr = unsafe { (*(raw_array as *const super::RuntimeArray)).data as i64 };
    assert_eq!(rt_typed_words_u64_data_at_checked(raw_array as i64, data_ptr, 0), -1);
    assert_eq!(rt_typed_words_u64_data_at_checked(raw_array as i64, data_ptr, 1), 77);
    assert_eq!(rt_typed_words_u64_raw_data_at(data_ptr, 1), 77);
}

#[test]
fn test_typed_words_u64_push_preserves_high_bits_packed_and_unpacked() {
    let words: [u64; 8] = [
        0x8000_0000_0000_0000,
        0xC000_0000_0000_0000,
        u64::MAX,
        13_643_789_653_076_310_793, // 0xbd58_4b84_231b_7c09 (Argon2-like high-bit word)
        0x0FFF_FFFF_FFFF_FFFF,
        0x1000_0000_0000_0000,
        0xF000_0000_0000_0000,
        42,
    ];

    for (is_packed, array) in [(true, rt_array_new_with_cap_u64(1)), (false, rt_array_new(1))] {
        for &word in &words {
            assert!(rt_typed_words_u64_push(array, word as i64));
        }
        assert_eq!(rt_array_len(array), words.len() as i64);

        let raw_array = array.to_raw() & !7;
        let data_ptr = unsafe { (*(raw_array as *const super::RuntimeArray)).data as i64 };
        for (i, &expected) in words.iter().enumerate() {
            let idx = i as i64;
            assert_eq!(rt_typed_words_u64_at(array, idx) as u64, expected, "at[{i}]");
            assert_eq!(
                super::rt_typed_words_u64_unchecked(array, idx) as u64,
                expected,
                "unchecked[{i}]"
            );
            assert_eq!(
                rt_typed_words_u64_data_at_checked(raw_array as i64, data_ptr, idx) as u64,
                expected,
                "data_at_checked[{i}]"
            );
            if is_packed {
                assert_eq!(
                    rt_typed_words_u64_raw_data_at(data_ptr, idx) as u64,
                    expected,
                    "raw_data_at[{i}]"
                );
            } else {
                assert_eq!(
                    super::rt_typed_words_u64_data_at(data_ptr, idx) as u64,
                    expected,
                    "data_at[{i}]"
                );
            }
        }

        // Exercise known-slot push/set/store variants against an unpacked array too.
        assert!(rt_typed_words_u64_set(array, 0, 0xC000_0000_0000_0000u64 as i64));
        assert_eq!(rt_typed_words_u64_at(array, 0) as u64, 0xC000_0000_0000_0000);
        assert!(super::rt_typed_words_u64_store_known_data_at(
            raw_array as i64,
            data_ptr,
            1,
            0x8000_0000_0000_0000u64 as i64
        ));
        assert_eq!(rt_typed_words_u64_at(array, 1) as u64, 0x8000_0000_0000_0000);
        rt_array_free(array);
    }

    // Verify `push_known_at` and `push_known_data_at` with spare capacity on unpacked array.
    let known = rt_array_new(4);
    assert!(super::rt_typed_words_u64_push_known_at(
        known,
        0,
        0x8000_0000_0000_0000u64 as i64
    ));
    let raw_known = known.to_raw() & !7;
    let known_data = unsafe { (*(raw_known as *const super::RuntimeArray)).data as i64 };
    assert!(super::rt_typed_words_u64_push_known_data_at(
        raw_known as i64,
        known_data,
        1,
        13_643_789_653_076_310_793u64 as i64
    ));
    assert_eq!(rt_typed_words_u64_at(known, 0) as u64, 0x8000_0000_0000_0000);
    assert_eq!(rt_typed_words_u64_at(known, 1) as u64, 13_643_789_653_076_310_793);
    rt_array_free(known);
}

#[test]
fn test_typed_words_i64_push_uses_signed_heap_int_when_unpacked() {
    let arr = rt_array_new(4);
    assert!(crate::value::rt_typed_words_i64_push(arr, 0));
    assert!(crate::value::rt_typed_words_i64_push(arr, i64::MAX));
    assert!(crate::value::rt_typed_words_i64_push(arr, i64::MIN));

    let raw = arr.to_raw() & !7;
    let is_packed = unsafe { (*(raw as *const super::RuntimeArray)).is_u64_packed() };
    #[cfg(windows)]
    assert!(!is_packed, "Windows arrays stay unpacked for wide i64 push");
    if !is_packed {
        let max_slot = rt_array_get(arr, 1);
        let min_slot = rt_array_get(arr, 2);
        assert_eq!(max_slot.as_heap_i64(), Some(i64::MAX));
        assert_eq!(max_slot.as_heap_u64(), None);
        assert_eq!(min_slot.as_heap_i64(), Some(i64::MIN));
        assert_eq!(min_slot.as_heap_u64(), None);
        assert_eq!(crate::value::rt_value_eq(max_slot, RuntimeValue::from_int(i64::MAX)), 1);
        assert_eq!(crate::value::rt_value_eq(min_slot, RuntimeValue::from_int(i64::MIN)), 1);
    }

    let min_val = rt_array_min(arr);
    assert_eq!(min_val.as_int(), i64::MIN);
    assert_eq!(min_val.as_heap_i64(), Some(i64::MIN));
    assert_eq!(min_val.as_heap_u64(), None);
    assert_eq!(crate::value::rt_value_eq(min_val, RuntimeValue::from_int(i64::MIN)), 1);
    assert_eq!(crate::value::rt_typed_words_i64_at(arr, 0), 0);
    assert_eq!(crate::value::rt_typed_words_i64_at(arr, 1), i64::MAX);
    assert_eq!(crate::value::rt_typed_words_i64_at(arr, 2), i64::MIN);
    rt_array_free(arr);
}

#[test]
fn extend_re_encodes_every_element_when_the_layouts_differ() {
    use super::{rt_array_new_with_cap_u64, rt_typed_words_u64_push};
    // 0: tagged values, 1: raw bytes, 2: raw words
    let list = |layout: i64, items: &[i64]| {
        let array = match layout {
            1 => rt_byte_array_new(1),
            2 => rt_array_new_with_cap_u64(1),
            _ => rt_array_new(1),
        };
        for item in items {
            if layout == 2 {
                assert!(rt_typed_words_u64_push(array, *item));
            } else {
                assert!(rt_array_push(array, RuntimeValue::from_int(*item)));
            }
        }
        array
    };
    for dst_layout in 0..3 {
        for src_layout in 0..3 {
            let dst = list(dst_layout, &[9]);
            assert!(rt_array_extend_i64(dst, list(src_layout, &[8, 195, 255, 0, 16]), 5));
            let got: Vec<i64> = (0..rt_array_len(dst)).map(|i| rt_array_get(dst, i).as_int()).collect();
            assert_eq!(got, [9, 8, 195, 255, 0, 16], "layouts {dst_layout} <- {src_layout}");
        }
    }
}

#[test]
fn test_byte_array_packed_storage_fast_path() {
    let array = rt_byte_array_new(2);
    let second = rt_byte_array_new(1);

    assert!(rt_array_push(array, RuntimeValue::from_int(1)));
    assert!(rt_array_push(array, RuntimeValue::from_int(0x1ff)));
    assert!(rt_array_push(array, RuntimeValue::from_int(3)));
    assert!(rt_array_push_no_grow(second, RuntimeValue::from_int(4)));
    assert!(rt_array_extend_i64(array, second, 1));

    assert_eq!(rt_array_len(array), 4);
    assert_eq!(rt_array_get(array, 1).as_int(), 0xff);
    assert_eq!(rt_bytes_u8_at(array, -1), 4);
    assert_eq!(rt_bytes_u32_le_at(array, 0), 0x0403_ff01);
    assert_eq!(rt_bytes_u64_le_at(array, 0), 0);
    assert!(rt_bytes_u8_set(array, 0, 0x102));
    assert_eq!(rt_array_get(array, 0).as_int(), 2);
    assert!(rt_array_set(array, 1, RuntimeValue::from_int(0x105)));
    assert_eq!(rt_array_get(array, 1).as_int(), 5);
    assert_eq!(rt_array_pop(array).as_int(), 4);
    rt_array_free(second);
    rt_array_free(array);
}

#[test]
fn test_array_negative_indexing() {
    let array = rt_array_new(5);

    rt_array_push(array, RuntimeValue::from_int(10));
    rt_array_push(array, RuntimeValue::from_int(20));
    rt_array_push(array, RuntimeValue::from_int(30));

    // Negative indices: -1 is last, -2 is second-to-last, etc.
    assert_eq!(rt_array_get(array, -1).as_int(), 30);
    assert_eq!(rt_array_get(array, -2).as_int(), 20);
    assert_eq!(rt_array_get(array, -3).as_int(), 10);
}

#[test]
fn test_array_pop() {
    let array = rt_array_new(5);

    rt_array_push(array, RuntimeValue::from_int(10));
    rt_array_push(array, RuntimeValue::from_int(20));
    rt_array_push(array, RuntimeValue::from_int(30));

    assert_eq!(rt_array_len(array), 3);

    // Pop last element
    let val = rt_array_pop(array);
    assert_eq!(val.as_int(), 30);
    assert_eq!(rt_array_len(array), 2);

    // Pop another
    let val = rt_array_pop(array);
    assert_eq!(val.as_int(), 20);
    assert_eq!(rt_array_len(array), 1);
}

#[test]
fn test_array_pop_empty() {
    let array = rt_array_new(5);

    // Pop from empty array should return NIL
    let val = rt_array_pop(array);
    assert!(val.is_nil());
}

#[test]
fn test_array_clear() {
    let array = rt_array_new(5);

    rt_array_push(array, RuntimeValue::from_int(10));
    rt_array_push(array, RuntimeValue::from_int(20));
    rt_array_push(array, RuntimeValue::from_int(30));

    assert_eq!(rt_array_len(array), 3);

    assert!(rt_array_clear(array));
    assert_eq!(rt_array_len(array), 0);
}

#[test]
fn test_array_out_of_bounds() {
    let array = rt_array_new(5);

    rt_array_push(array, RuntimeValue::from_int(10));

    // Get out of bounds should return NIL
    let val = rt_array_get(array, 100);
    assert!(val.is_nil());

    // Set out of bounds should return false
    assert!(!rt_array_set(array, 100, RuntimeValue::from_int(99)));
}

// Note: Array growth/reallocation not fully implemented at SFFI level yet
// (works in interpreter but rt_array_push fails when capacity exceeded)
// #[test]
// fn test_array_growth() {
//     let array = rt_array_new(2);  // Small initial capacity
//     // Push beyond initial capacity
//     for i in 0..10 {
//         assert!(rt_array_push(array, RuntimeValue::from_int(i)));
//     }
//     assert_eq!(rt_array_len(array), 10);
// }

#[test]
fn test_array_invalid_value() {
    let not_an_array = RuntimeValue::from_int(42);

    // All operations should handle invalid values gracefully
    assert_eq!(rt_array_len(not_an_array), -1); // Non-null invalid handles retain the error sentinel.
    assert!(rt_array_get(not_an_array, 0).is_nil());
    assert!(!rt_array_set(not_an_array, 0, RuntimeValue::from_int(99)));
    assert!(!rt_array_push(not_an_array, RuntimeValue::from_int(99)));
    assert!(rt_array_pop(not_an_array).is_nil());
    assert!(!rt_array_clear(not_an_array));
}

#[test]
fn test_collection_provider_refreshes_when_active_tier_changes() {
    with_simd_tier_override("x86_64_sse2", || {
        assert_eq!(active_collection_simd_tier(), SimdTier::X86_64Sse2);
        // The env override is cached per provider-cache epoch (a per-call
        // getenv on this path was an O(environ) scan per text search -- see
        // read_simd_tier_override_env), so a mid-process change takes effect
        // on the next epoch reset, same as the host-config tier.
        std::env::set_var("SIMPLE_SIMD_TIER", "scalar");
        collections::clear_collection_provider_cache();
        assert_eq!(active_collection_simd_tier(), SimdTier::Scalar);
    });
}

#[test]
fn test_collection_provider_resolves_once_per_tier_epoch_and_reset() {
    with_simd_tier_override("x86_64_sse2", || {
        assert_eq!(collections::collection_provider_resolution_count_for_tests(), 0);
        assert_eq!(active_collection_simd_tier(), SimdTier::X86_64Sse2);
        assert_eq!(active_collection_simd_tier(), SimdTier::X86_64Sse2);
        assert_eq!(collections::collection_provider_resolution_count_for_tests(), 1);

        std::env::set_var("SIMPLE_SIMD_TIER", "scalar");
        // Epoch reset: the provider cache (and its resolution counter) is
        // cleared, so the new tier resolves once for the new epoch.
        collections::clear_collection_provider_cache();
        assert_eq!(active_collection_simd_tier(), SimdTier::Scalar);
        assert_eq!(active_collection_simd_tier(), SimdTier::Scalar);
        assert_eq!(collections::collection_provider_resolution_count_for_tests(), 1);

        collections::clear_collection_provider_cache();
        assert_eq!(collections::collection_provider_resolution_count_for_tests(), 0);
        assert_eq!(active_collection_simd_tier(), SimdTier::Scalar);
        assert_eq!(collections::collection_provider_resolution_count_for_tests(), 1);
    });
}

#[test]
fn test_rt_string_split_reuses_host_and_provider_resolution_without_override() {
    with_simd_tier_override("invalid", || {
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().join("cpu_config.sdn");
        std::env::set_var("SIMPLE_CPU_CONFIG_PATH", &path);
        collections::clear_collection_provider_cache();

        let value_bytes = b"one,two";
        let delimiter_bytes = b",";
        let value = collections::rt_string_new(value_bytes.as_ptr(), value_bytes.len() as u64);
        let delimiter = collections::rt_string_new(delimiter_bytes.as_ptr(), delimiter_bytes.len() as u64);

        let host_epoch_start = simple_simd::host_cpu_config_resolution_count_for_tests();
        let provider_epoch_start = collections::collection_provider_resolution_count_for_tests();
        let invalid_result = collections::rt_string_split(value, delimiter);
        assert_eq!(collections::rt_array_len(invalid_result), 2);
        assert_eq!(
            simple_simd::host_cpu_config_resolution_count_for_tests() - host_epoch_start,
            1
        );
        assert_eq!(
            collections::collection_provider_resolution_count_for_tests() - provider_epoch_start,
            1
        );

        std::env::remove_var("SIMPLE_SIMD_TIER");
        for _ in 0..3 {
            let result = collections::rt_string_split(value, delimiter);
            assert_eq!(collections::rt_array_len(result), 2);
        }
        assert_eq!(
            simple_simd::host_cpu_config_resolution_count_for_tests() - host_epoch_start,
            1
        );
        assert_eq!(
            collections::collection_provider_resolution_count_for_tests() - provider_epoch_start,
            1
        );

        let source = std::fs::read_to_string(&path).unwrap();
        let equivalent_source = source.replacen("version: 1", "version:  1", 1);
        std::fs::write(&path, &equivalent_source).unwrap();
        let result = collections::rt_string_split(value, delimiter);
        assert_eq!(collections::rt_array_len(result), 2);
        assert_eq!(std::fs::read_to_string(&path).unwrap(), equivalent_source);
        assert_eq!(
            simple_simd::host_cpu_config_resolution_count_for_tests() - host_epoch_start,
            1
        );
        assert_eq!(
            collections::collection_provider_resolution_count_for_tests() - provider_epoch_start,
            1
        );

        collections::clear_collection_provider_cache();
        let refreshed_host_epoch_start = simple_simd::host_cpu_config_resolution_count_for_tests();
        let refreshed_provider_epoch_start = collections::collection_provider_resolution_count_for_tests();
        let result = collections::rt_string_split(value, delimiter);
        assert_eq!(collections::rt_array_len(result), 2);
        assert_eq!(
            simple_simd::host_cpu_config_resolution_count_for_tests() - refreshed_host_epoch_start,
            1
        );
        assert_eq!(
            collections::collection_provider_resolution_count_for_tests() - refreshed_provider_epoch_start,
            1
        );
        assert_eq!(std::fs::read_to_string(&path).unwrap(), equivalent_source);
    });
}

// ============================================================================
// Tuple Tests
// ============================================================================

#[test]
fn test_tuple_new() {
    let tuple = rt_tuple_new(3);
    assert!(tuple.is_heap());
    assert_eq!(rt_tuple_len(tuple), 3);
}

#[test]
fn test_tuple_set_and_get() {
    let tuple = rt_tuple_new(3);

    // Set values
    assert!(rt_tuple_set(tuple, 0, RuntimeValue::from_int(10)));
    assert!(rt_tuple_set(tuple, 1, RuntimeValue::from_int(20)));
    assert!(rt_tuple_set(tuple, 2, RuntimeValue::from_int(30)));

    // Get values
    assert_eq!(rt_tuple_get(tuple, 0).as_int(), 10);
    assert_eq!(rt_tuple_get(tuple, 1).as_int(), 20);
    assert_eq!(rt_tuple_get(tuple, 2).as_int(), 30);
}

// Note: Tuple elements not guaranteed to be initialized to NIL
// #[test]
// fn test_tuple_default_nil() {
//     let tuple = rt_tuple_new(2);
//     // Uninitialized tuple elements should be NIL
//     assert!(rt_tuple_get(tuple, 0).is_nil());
//     assert!(rt_tuple_get(tuple, 1).is_nil());
// }

#[test]
fn test_tuple_out_of_bounds() {
    let tuple = rt_tuple_new(2);

    // Get out of bounds should return NIL
    assert!(rt_tuple_get(tuple, 10).is_nil());

    // Set out of bounds should return false
    assert!(!rt_tuple_set(tuple, 10, RuntimeValue::from_int(99)));
}

#[test]
fn test_tuple_invalid_value() {
    let not_a_tuple = RuntimeValue::from_int(42);

    assert_eq!(rt_tuple_len(not_a_tuple), -1); // Returns -1 for invalid
    assert!(rt_tuple_get(not_a_tuple, 0).is_nil());
    assert!(!rt_tuple_set(not_a_tuple, 0, RuntimeValue::from_int(99)));
}

#[test]
fn test_tuple_zero_length() {
    let tuple = rt_tuple_new(0);
    assert!(tuple.is_heap());
    assert_eq!(rt_tuple_len(tuple), 0);
}

// ============================================================================
// String Tests
// ============================================================================

#[test]
fn test_string_new() {
    let text = "Hello, World!";
    let string = rt_string_new(text.as_ptr(), text.len() as u64);

    assert!(string.is_heap());
    assert_eq!(rt_string_len(string), text.len() as i64);
}

#[test]
fn test_string_data() {
    let text = "Hello";
    let string = rt_string_new(text.as_ptr(), text.len() as u64);

    let data_ptr = rt_string_data(string);
    assert!(!data_ptr.is_null());

    // Verify the data
    let retrieved = unsafe { std::slice::from_raw_parts(data_ptr, text.len()) };
    assert_eq!(retrieved, text.as_bytes());
}

#[test]
fn test_string_concat() {
    let s1 = rt_string_new("Hello".as_ptr(), 5);
    let s2 = rt_string_new(" World".as_ptr(), 6);

    let result = rt_string_concat(s1, s2);

    assert!(result.is_heap());
    assert_eq!(rt_string_len(result), 11);

    let data_ptr = rt_string_data(result);
    let retrieved = unsafe { std::slice::from_raw_parts(data_ptr, 11) };
    assert_eq!(retrieved, b"Hello World");
}

#[test]
fn test_string_empty() {
    let string = rt_string_new(std::ptr::null(), 0);

    assert!(string.is_heap());
    assert_eq!(rt_string_len(string), 0);
}

#[test]
fn test_string_unicode() {
    let text = "Hello 世界 🌍";
    let string = rt_string_new(text.as_ptr(), text.len() as u64);

    assert_eq!(rt_string_len(string), text.len() as i64);

    let data_ptr = rt_string_data(string);
    let retrieved = unsafe { std::slice::from_raw_parts(data_ptr, text.len()) };
    assert_eq!(retrieved, text.as_bytes());
}

#[test]
fn test_string_invalid_value() {
    let not_a_string = RuntimeValue::from_int(42);

    assert_eq!(rt_string_len(not_a_string), -1); // Returns -1 for invalid
    assert!(rt_string_data(not_a_string).is_null());
}

#[test]
fn test_string_concat_invalid() {
    let s1 = rt_string_new("Hello".as_ptr(), 5);
    let not_a_string = RuntimeValue::from_int(42);

    // Concat with invalid value should return NIL
    let result = rt_string_concat(s1, not_a_string);
    assert!(result.is_nil());

    let result = rt_string_concat(not_a_string, s1);
    assert!(result.is_nil());
}

// ============================================================================
// Dict Tests
// ============================================================================

#[test]
fn test_dict_new() {
    let dict = rt_dict_new(10);
    assert!(dict.is_heap());
    assert_eq!(rt_dict_len(dict), 0);
}

#[test]
fn test_dict_grows_past_initial_capacity() {
    // Regression: the fixed-capacity dict silently dropped the 9th insert
    // (rt_dict_set returned false, compiled code ignores the bool). This is
    // the exact SymbolTable.scopes failure that broke stage-4 native-build.
    let dict = rt_dict_new(0); // clamps to minimum capacity 8
    for i in 0..100 {
        assert!(
            rt_dict_set(dict, RuntimeValue::from_int(i), RuntimeValue::from_int(i * 10)),
            "insert {i} failed"
        );
    }
    assert_eq!(rt_dict_len(dict), 100);
    for i in 0..100 {
        let v = rt_dict_get(dict, RuntimeValue::from_int(i));
        assert!(v.is_int(), "key {i} missing after growth");
        assert_eq!(v.as_int(), i * 10);
    }
    // Removal still works across the grown table
    assert_eq!(rt_dict_remove(dict, RuntimeValue::from_int(50)).as_int(), 500);
    assert_eq!(rt_dict_len(dict), 99);
    assert!(rt_dict_get(dict, RuntimeValue::from_int(50)).is_nil());
}

#[test]
fn test_dict_set_and_get() {
    let dict = rt_dict_new(10);

    let key1 = rt_string_new("name".as_ptr(), 4);
    let key2 = rt_string_new("age".as_ptr(), 3);

    let val1 = rt_string_new("Alice".as_ptr(), 5);
    let val2 = RuntimeValue::from_int(30);

    // Set values
    assert!(rt_dict_set(dict, key1, val1));
    assert!(rt_dict_set(dict, key2, val2));

    assert_eq!(rt_dict_len(dict), 2);

    // Get values
    let retrieved1 = rt_dict_get(dict, key1);
    assert!(retrieved1.is_heap());

    let retrieved2 = rt_dict_get(dict, key2);
    assert_eq!(retrieved2.as_int(), 30);
}

#[test]
fn test_dict_overwrite() {
    let dict = rt_dict_new(10);

    let key = rt_string_new("counter".as_ptr(), 7);

    // Set initial value
    assert!(rt_dict_set(dict, key, RuntimeValue::from_int(1)));
    assert_eq!(rt_dict_len(dict), 1);

    // Overwrite with new value
    assert!(rt_dict_set(dict, key, RuntimeValue::from_int(2)));
    assert_eq!(rt_dict_len(dict), 1); // Still just one key

    // Verify new value
    assert_eq!(rt_dict_get(dict, key).as_int(), 2);
}

#[test]
fn test_dict_get_missing() {
    let dict = rt_dict_new(10);

    let key = rt_string_new("missing".as_ptr(), 7);

    // Get non-existent key should return NIL
    let val = rt_dict_get(dict, key);
    assert!(val.is_nil());
}

#[test]
fn test_empty_and_single_byte_strings_are_interned() {
    let empty_a = rt_string_new(std::ptr::null(), 0);
    let empty_b = rt_string_new("".as_ptr(), 0);
    assert_eq!(empty_a, empty_b);

    let a_direct = rt_string_new("a".as_ptr(), 1);
    let a_repeat = rt_string_new("a".as_ptr(), 1);
    let b_direct = rt_string_new("b".as_ptr(), 1);
    assert_eq!(a_direct, a_repeat);
    assert_ne!(a_direct, b_direct);

    let source = rt_string_new("za".as_ptr(), 2);
    assert_eq!(rt_string_char_at(source, 1), a_direct);
    assert_eq!(rt_slice(source, 1, 2, 1), a_direct);

    let unicode = "€";
    let unicode_value = rt_string_new(unicode.as_ptr(), unicode.len() as u64);
    assert_eq!(rt_string_len(unicode_value), unicode.len() as i64);
    assert_eq!(
        unsafe { std::slice::from_raw_parts(rt_string_data(unicode_value), unicode.len()) },
        unicode.as_bytes()
    );
}

#[test]
fn test_dict_contains_distinguishes_present_nil_value() {
    let dict = rt_dict_new(10);
    let present = rt_string_new("present".as_ptr(), 7);
    let missing = rt_string_new("missing".as_ptr(), 7);

    assert!(rt_dict_set(dict, present, RuntimeValue::NIL));
    assert!(rt_dict_contains(dict, present));
    assert!(!rt_dict_contains(dict, missing));
}

#[test]
fn test_dict_clear() {
    let dict = rt_dict_new(10);

    let key1 = rt_string_new("a".as_ptr(), 1);
    let key2 = rt_string_new("b".as_ptr(), 1);

    rt_dict_set(dict, key1, RuntimeValue::from_int(1));
    rt_dict_set(dict, key2, RuntimeValue::from_int(2));

    assert_eq!(rt_dict_len(dict), 2);

    assert!(rt_dict_clear(dict));
    assert_eq!(rt_dict_len(dict), 0);

    // Verify keys are gone
    assert!(rt_dict_get(dict, key1).is_nil());
    assert!(rt_dict_get(dict, key2).is_nil());
}

#[test]
fn test_dict_multiple_entries() {
    let dict = rt_dict_new(10);

    // Add 5 entries
    for i in 0..5 {
        let key_text = format!("key{}", i);
        let key = rt_string_new(key_text.as_ptr(), key_text.len() as u64);
        rt_dict_set(dict, key, RuntimeValue::from_int(i as i64 * 10));
    }

    assert_eq!(rt_dict_len(dict), 5);

    // Verify entries
    for i in 0..5 {
        let key_text = format!("key{}", i);
        let key = rt_string_new(key_text.as_ptr(), key_text.len() as u64);
        let val = rt_dict_get(dict, key);
        assert_eq!(val.as_int(), i as i64 * 10);
    }
}

#[test]
fn test_dict_int_keys() {
    let dict = rt_dict_new(10);

    // Use integer keys
    let key1 = RuntimeValue::from_int(1);
    let key2 = RuntimeValue::from_int(2);

    rt_dict_set(dict, key1, rt_string_new("one".as_ptr(), 3));
    rt_dict_set(dict, key2, rt_string_new("two".as_ptr(), 3));

    assert_eq!(rt_dict_len(dict), 2);

    // Retrieve with integer keys
    assert!(rt_dict_get(dict, key1).is_heap());
    assert!(rt_dict_get(dict, key2).is_heap());
}

#[test]
fn test_dict_invalid_value() {
    let not_a_dict = RuntimeValue::from_int(42);

    let key = rt_string_new("test".as_ptr(), 4);
    let val = RuntimeValue::from_int(99);

    assert_eq!(rt_dict_len(not_a_dict), -1); // Returns -1 for invalid
    assert!(!rt_dict_set(not_a_dict, key, val));
    assert!(rt_dict_get(not_a_dict, key).is_nil());
    assert!(!rt_dict_clear(not_a_dict));
}

// Note: Dict growth/reallocation not implemented yet
// #[test]
// fn test_dict_growth() {
//     let dict = rt_dict_new(2);  // Small initial capacity
//     // Add many entries to force growth
//     for i in 0..20 {
//         let key_text = format!("item{}", i);
//         let key = rt_string_new(key_text.as_ptr(), key_text.len() as u64);
//         rt_dict_set(dict, key, RuntimeValue::from_int(i));
//     }
//     assert_eq!(rt_dict_len(dict), 20);
// }

// ============================================================================
// New Array Utility Function Tests
// ============================================================================

#[test]
fn test_array_reverse() {
    let array = rt_array_new(5);
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(3));

    assert!(rt_array_reverse(array));

    assert_eq!(rt_array_get(array, 0).as_int(), 3);
    assert_eq!(rt_array_get(array, 1).as_int(), 2);
    assert_eq!(rt_array_get(array, 2).as_int(), 1);
}

#[test]
fn test_array_reversed() {
    let array = rt_array_new(5);
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(3));

    let result = rt_array_reversed(array);

    // Original unchanged
    assert_eq!(rt_array_get(array, 0).as_int(), 1);

    // New array is reversed
    assert_eq!(rt_array_get(result, 0).as_int(), 3);
    assert_eq!(rt_array_get(result, 1).as_int(), 2);
    assert_eq!(rt_array_get(result, 2).as_int(), 1);
}

#[test]
fn test_array_sort() {
    let array = rt_array_new(5);
    rt_array_push(array, RuntimeValue::from_int(3));
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(4));
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(5));

    assert!(rt_array_sort(array));

    assert_eq!(rt_array_get(array, 0).as_int(), 1);
    assert_eq!(rt_array_get(array, 1).as_int(), 1);
    assert_eq!(rt_array_get(array, 2).as_int(), 3);
    assert_eq!(rt_array_get(array, 3).as_int(), 4);
    assert_eq!(rt_array_get(array, 4).as_int(), 5);
}

#[test]
fn test_array_sorted() {
    let array = rt_array_new(3);
    rt_array_push(array, RuntimeValue::from_int(3));
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));

    let result = rt_array_sorted(array);

    // Original unchanged
    assert_eq!(rt_array_get(array, 0).as_int(), 3);

    // New array is sorted
    assert_eq!(rt_array_get(result, 0).as_int(), 1);
    assert_eq!(rt_array_get(result, 1).as_int(), 2);
    assert_eq!(rt_array_get(result, 2).as_int(), 3);
}

fn text_at(array: RuntimeValue, index: i64) -> String {
    let value = rt_array_get(array, index);
    let len = rt_string_len(value);
    assert!(len >= 0, "element {index} is not text");
    let bytes = unsafe { std::slice::from_raw_parts(rt_string_data(value), len as usize) };
    String::from_utf8(bytes.to_vec()).unwrap()
}

/// Reproduces the JIT `[text].sorted()` no-op: every text pair compared Equal,
/// so the result kept input order (pear,apple,zeta,mango).
#[test]
fn test_array_sorted_orders_text_like_the_interpreter() {
    let array = rt_array_new(4);
    for s in ["pear", "apple", "zeta", "mango"] {
        rt_array_push(array, text_value(s));
    }
    let result = rt_array_sorted(array);
    let got: Vec<String> = (0..4).map(|i| text_at(result, i)).collect();
    assert_eq!(got, ["apple", "mango", "pear", "zeta"]);
    // Non-mutating: the receiver keeps its order.
    assert_eq!(text_at(array, 0), "pear");
}

/// Generalization: in-place `sort` and `sort_desc` share the comparator; byte
/// order puts a prefix first, uppercase before lowercase, and multi-byte UTF-8
/// after ASCII -- exactly Rust `String` ordering, which the interpreter uses.
#[test]
fn test_array_sort_and_sort_desc_order_text_bytewise() {
    let input = ["b", "ab", "a", "B", "\u{e9}", "", "a\0z", "\u{1f600}"];
    let mut expected: Vec<String> = input.iter().map(|s| s.to_string()).collect();
    expected.sort();

    let array = rt_array_new(input.len() as u64);
    for s in input {
        rt_array_push(array, text_value(s));
    }
    assert!(rt_array_sort(array));
    let got: Vec<String> = (0..input.len() as i64).map(|i| text_at(array, i)).collect();
    assert_eq!(got, expected);

    let desc = rt_array_new(input.len() as u64);
    for s in input {
        rt_array_push(desc, text_value(s));
    }
    assert!(rt_array_sort_desc(desc));
    let got_desc: Vec<String> = (0..input.len() as i64).map(|i| text_at(desc, i)).collect();
    let mut expected_desc = expected.clone();
    expected_desc.reverse();
    assert_eq!(got_desc, expected_desc);
}

#[test]
fn test_array_sorted_text_mixed_pairs_preserve_existing_ordering() {
    let text = text_value("pear");
    for other in [RuntimeValue::from_int(7), RuntimeValue::from_float(2.5), RuntimeValue::from_bool(true), RuntimeValue::NIL] {
        for pair in [[text, other], [other, text]] {
            let input = rt_array_new(2);
            for value in pair { assert!(rt_array_push(input, value)); }
            let output = rt_array_sorted(input);
            assert_eq!(rt_array_get(output, 0).to_raw(), pair[0].to_raw());
            assert_eq!(rt_array_get(output, 1).to_raw(), pair[1].to_raw());
        }
    }
    let input = rt_array_new(2);
    assert!(rt_array_push(input, RuntimeValue::from_float(-100.0)));
    assert!(rt_array_push(input, RuntimeValue::from_int(100)));
    let output = rt_array_sorted(input);
    assert_eq!(rt_array_get(output, 0).as_int(), 100);
    assert_eq!(rt_array_get(output, 1).as_float(), -100.0);
}
#[test]
fn test_array_first_last() {
    let array = rt_array_new(3);
    rt_array_push(array, RuntimeValue::from_int(10));
    rt_array_push(array, RuntimeValue::from_int(20));
    rt_array_push(array, RuntimeValue::from_int(30));

    assert_eq!(rt_array_first(array).as_int(), 10);
    assert_eq!(rt_array_last(array).as_int(), 30);

    // Empty array
    let empty = rt_array_new(0);
    assert!(rt_array_first(empty).is_nil());
    assert!(rt_array_last(empty).is_nil());
}

#[test]
fn test_array_index_of() {
    let array = rt_array_new(5);
    rt_array_push(array, RuntimeValue::from_int(10));
    rt_array_push(array, RuntimeValue::from_int(20));
    rt_array_push(array, RuntimeValue::from_int(30));
    rt_array_push(array, RuntimeValue::from_int(20));

    assert_eq!(rt_array_index_of(array, RuntimeValue::from_int(20)), 1);
    assert_eq!(rt_array_index_of(array, RuntimeValue::from_int(30)), 2);
    assert_eq!(rt_array_index_of(array, RuntimeValue::from_int(99)), -1);
}

#[test]
fn test_array_concat() {
    let a = rt_array_new(2);
    rt_array_push(a, RuntimeValue::from_int(1));
    rt_array_push(a, RuntimeValue::from_int(2));

    let b = rt_array_new(2);
    rt_array_push(b, RuntimeValue::from_int(3));
    rt_array_push(b, RuntimeValue::from_int(4));

    let result = rt_array_concat(a, b);

    assert_eq!(rt_array_len(result), 4);
    assert_eq!(rt_array_get(result, 0).as_int(), 1);
    assert_eq!(rt_array_get(result, 1).as_int(), 2);
    assert_eq!(rt_array_get(result, 2).as_int(), 3);
    assert_eq!(rt_array_get(result, 3).as_int(), 4);
}

#[test]
fn test_array_copy() {
    let array = rt_array_new(3);
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(3));

    let copy = rt_array_copy(array);

    assert_eq!(rt_array_len(copy), 3);
    assert_eq!(rt_array_get(copy, 0).as_int(), 1);
    assert_eq!(rt_array_get(copy, 1).as_int(), 2);
    assert_eq!(rt_array_get(copy, 2).as_int(), 3);

    // Modify original, copy should be unchanged
    rt_array_set(array, 0, RuntimeValue::from_int(99));
    assert_eq!(rt_array_get(copy, 0).as_int(), 1);
}

#[test]
fn test_array_sum() {
    let array = rt_array_new(4);
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(3));
    rt_array_push(array, RuntimeValue::from_int(4));

    let sum = rt_array_sum(array);
    assert_eq!(sum.as_int(), 10);

    // Empty array
    let empty = rt_array_new(0);
    assert_eq!(rt_array_sum(empty).as_int(), 0);
}

#[test]
fn test_array_min_max() {
    let array = rt_array_new(5);
    rt_array_push(array, RuntimeValue::from_int(3));
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(4));
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(5));

    assert_eq!(rt_array_min(array).as_int(), 1);
    assert_eq!(rt_array_max(array).as_int(), 5);

    // Empty array
    let empty = rt_array_new(0);
    assert!(rt_array_min(empty).is_nil());
    assert!(rt_array_max(empty).is_nil());
}

#[test]
fn test_array_count() {
    let array = rt_array_new(5);
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(3));
    rt_array_push(array, RuntimeValue::from_int(1));

    assert_eq!(rt_array_count(array, RuntimeValue::from_int(1)), 3);
    assert_eq!(rt_array_count(array, RuntimeValue::from_int(2)), 1);
    assert_eq!(rt_array_count(array, RuntimeValue::from_int(99)), 0);
}

#[test]
fn test_array_zip() {
    let a = rt_array_new(3);
    rt_array_push(a, RuntimeValue::from_int(1));
    rt_array_push(a, RuntimeValue::from_int(2));
    rt_array_push(a, RuntimeValue::from_int(3));

    let b = rt_array_new(3);
    rt_array_push(b, RuntimeValue::from_int(10));
    rt_array_push(b, RuntimeValue::from_int(20));
    rt_array_push(b, RuntimeValue::from_int(30));

    let result = rt_array_zip(a, b);

    assert_eq!(rt_array_len(result), 3);

    // First tuple: (1, 10)
    let t0 = rt_array_get(result, 0);
    assert_eq!(rt_tuple_get(t0, 0).as_int(), 1);
    assert_eq!(rt_tuple_get(t0, 1).as_int(), 10);

    // Second tuple: (2, 20)
    let t1 = rt_array_get(result, 1);
    assert_eq!(rt_tuple_get(t1, 0).as_int(), 2);
    assert_eq!(rt_tuple_get(t1, 1).as_int(), 20);
}

#[test]
fn test_array_enumerate() {
    let array = rt_array_new(3);
    rt_array_push(array, RuntimeValue::from_int(10));
    rt_array_push(array, RuntimeValue::from_int(20));
    rt_array_push(array, RuntimeValue::from_int(30));

    let result = rt_array_enumerate(array);

    assert_eq!(rt_array_len(result), 3);

    // First tuple: (0, 10)
    let t0 = rt_array_get(result, 0);
    assert_eq!(rt_tuple_get(t0, 0).as_int(), 0);
    assert_eq!(rt_tuple_get(t0, 1).as_int(), 10);

    // Third tuple: (2, 30)
    let t2 = rt_array_get(result, 2);
    assert_eq!(rt_tuple_get(t2, 0).as_int(), 2);
    assert_eq!(rt_tuple_get(t2, 1).as_int(), 30);
}

#[test]
fn test_array_flatten() {
    let inner1 = rt_array_new(2);
    rt_array_push(inner1, RuntimeValue::from_int(1));
    rt_array_push(inner1, RuntimeValue::from_int(2));

    let inner2 = rt_array_new(2);
    rt_array_push(inner2, RuntimeValue::from_int(3));
    rt_array_push(inner2, RuntimeValue::from_int(4));

    let outer = rt_array_new(3);
    rt_array_push(outer, inner1);
    rt_array_push(outer, inner2);
    rt_array_push(outer, RuntimeValue::from_int(5)); // Non-array element

    let result = rt_array_flatten(outer);

    assert_eq!(rt_array_len(result), 5);
    assert_eq!(rt_array_get(result, 0).as_int(), 1);
    assert_eq!(rt_array_get(result, 1).as_int(), 2);
    assert_eq!(rt_array_get(result, 2).as_int(), 3);
    assert_eq!(rt_array_get(result, 3).as_int(), 4);
    assert_eq!(rt_array_get(result, 4).as_int(), 5);
}

#[test]
fn test_array_unique() {
    let array = rt_array_new(6);
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(3));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(1));

    let result = rt_array_unique(array);

    assert_eq!(rt_array_len(result), 3);
    assert_eq!(rt_array_get(result, 0).as_int(), 1);
    assert_eq!(rt_array_get(result, 1).as_int(), 2);
    assert_eq!(rt_array_get(result, 2).as_int(), 3);
}

#[test]
fn test_array_take_drop() {
    let array = rt_array_new(5);
    for i in 1..=5 {
        rt_array_push(array, RuntimeValue::from_int(i));
    }

    // Take first 3
    let taken = rt_array_take(array, 3);
    assert_eq!(rt_array_len(taken), 3);
    assert_eq!(rt_array_get(taken, 0).as_int(), 1);
    assert_eq!(rt_array_get(taken, 2).as_int(), 3);

    // Drop first 2
    let dropped = rt_array_drop(array, 2);
    assert_eq!(rt_array_len(dropped), 3);
    assert_eq!(rt_array_get(dropped, 0).as_int(), 3);
    assert_eq!(rt_array_get(dropped, 2).as_int(), 5);
}

#[test]
fn test_array_range() {
    // Basic range
    let r1 = rt_array_range(0, 5, 1);
    assert_eq!(rt_array_len(r1), 5);
    assert_eq!(rt_array_get(r1, 0).as_int(), 0);
    assert_eq!(rt_array_get(r1, 4).as_int(), 4);

    // With step
    let r2 = rt_array_range(0, 10, 2);
    assert_eq!(rt_array_len(r2), 5);
    assert_eq!(rt_array_get(r2, 0).as_int(), 0);
    assert_eq!(rt_array_get(r2, 2).as_int(), 4);

    // Negative step
    let r3 = rt_array_range(5, 0, -1);
    assert_eq!(rt_array_len(r3), 5);
    assert_eq!(rt_array_get(r3, 0).as_int(), 5);
    assert_eq!(rt_array_get(r3, 4).as_int(), 1);
}

#[test]
fn test_array_repeat() {
    let result = rt_array_repeat(RuntimeValue::from_int(42), 5);

    assert_eq!(rt_array_len(result), 5);
    for i in 0..5 {
        assert_eq!(rt_array_get(result, i).as_int(), 42);
    }
}

#[test]
fn test_array_fill() {
    let array = rt_array_new(3);
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(2));
    rt_array_push(array, RuntimeValue::from_int(3));

    assert!(rt_array_fill(array, RuntimeValue::from_int(0)));

    assert_eq!(rt_array_get(array, 0).as_int(), 0);
    assert_eq!(rt_array_get(array, 1).as_int(), 0);
    assert_eq!(rt_array_get(array, 2).as_int(), 0);
}

#[test]
fn test_array_all_any_truthy() {
    let all_true = rt_array_new(3);
    rt_array_push(all_true, RuntimeValue::from_int(1));
    rt_array_push(all_true, RuntimeValue::from_int(2));
    rt_array_push(all_true, RuntimeValue::from_int(3));

    assert_eq!(rt_array_all_truthy(all_true), 1);
    assert_eq!(rt_array_any_truthy(all_true), 1);

    let has_zero = rt_array_new(3);
    rt_array_push(has_zero, RuntimeValue::from_int(1));
    rt_array_push(has_zero, RuntimeValue::from_int(0));
    rt_array_push(has_zero, RuntimeValue::from_int(3));

    assert_eq!(rt_array_all_truthy(has_zero), 0);
    assert_eq!(rt_array_any_truthy(has_zero), 1);

    let all_zero = rt_array_new(2);
    rt_array_push(all_zero, RuntimeValue::from_int(0));
    rt_array_push(all_zero, RuntimeValue::from_int(0));

    assert_eq!(rt_array_all_truthy(all_zero), 0);
    assert_eq!(rt_array_any_truthy(all_zero), 0);
}

/// `rt_array_any`/`rt_array_all` must APPLY the predicate the backends pass.
///
/// Every backend dispatch site emits `rt_array_any(array, closure)`, but the
/// runtime used to take `(array)` only and forward to `rt_array_*_truthy`, so
/// the predicate operand was swallowed by the ABI and never invoked. Both
/// directions are asserted because a truthiness-only implementation is not
/// merely "sometimes wrong" — it is wrong the OTHER way too:
///
/// | receiver  | predicate | truthiness-only | correct (interpreter) |
/// |-----------|-----------|-----------------|-----------------------|
/// | [1,2,3]   | x > 10    | any=1 all=1     | any=0 all=0           |
/// | [0,0,0]   | x == 0    | any=0 all=0     | any=1 all=1           |
///
/// A test asserting only the first row would still pass against an
/// implementation that ignored the predicate and answered a constant 0.
/// The call-count assertions pin the SHORT-CIRCUIT behaviour to the
/// interpreter's early return and, separately, are what make predicate
/// application observable at all: a swallowed predicate registers zero calls.
#[test]
fn test_array_any_all_apply_the_predicate() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static CALLS: AtomicUsize = AtomicUsize::new(0);

    extern "C" fn gt10(_c: RuntimeValue, item: RuntimeValue) -> RuntimeValue {
        CALLS.fetch_add(1, Ordering::SeqCst);
        RuntimeValue::from_bool(item.as_int() > 10)
    }
    extern "C" fn is_zero(_c: RuntimeValue, item: RuntimeValue) -> RuntimeValue {
        CALLS.fetch_add(1, Ordering::SeqCst);
        RuntimeValue::from_bool(item.as_int() == 0)
    }
    extern "C" fn ge2(_c: RuntimeValue, item: RuntimeValue) -> RuntimeValue {
        CALLS.fetch_add(1, Ordering::SeqCst);
        RuntimeValue::from_bool(item.as_int() >= 2)
    }
    extern "C" fn lt2(_c: RuntimeValue, item: RuntimeValue) -> RuntimeValue {
        CALLS.fetch_add(1, Ordering::SeqCst);
        RuntimeValue::from_bool(item.as_int() < 2)
    }
    fn closure(f: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue) -> RuntimeValue {
        crate::value::objects::rt_closure_new(f as *const () as *const u8, 0)
    }
    fn array(items: &[i64]) -> RuntimeValue {
        let a = rt_array_new(items.len().max(1) as u64);
        for v in items {
            rt_array_push(a, RuntimeValue::from_int(*v));
        }
        a
    }

    let a123 = array(&[1, 2, 3]);
    let a000 = array(&[0, 0, 0]);

    // Row 1: elements all truthy, predicate false everywhere.
    assert_eq!(rt_array_any(a123, closure(gt10)), 0, "any([1,2,3], x>10) must be false");
    assert_eq!(rt_array_all(a123, closure(gt10)), 0, "all([1,2,3], x>10) must be false");

    // Row 2: elements all falsy, predicate true everywhere. This is the
    // direction that catches a constant-0 implementation.
    assert_eq!(
        rt_array_any(a000, closure(is_zero)),
        1,
        "any([0,0,0], x==0) must be true"
    );
    assert_eq!(
        rt_array_all(a000, closure(is_zero)),
        1,
        "all([0,0,0], x==0) must be true"
    );

    // Short-circuit: stop at the first decisive element, as the interpreter does.
    CALLS.store(0, Ordering::SeqCst);
    assert_eq!(rt_array_any(a123, closure(ge2)), 1);
    assert_eq!(
        CALLS.load(Ordering::SeqCst),
        2,
        "any must stop at the first truthy element"
    );

    CALLS.store(0, Ordering::SeqCst);
    assert_eq!(rt_array_all(a123, closure(lt2)), 0);
    assert_eq!(
        CALLS.load(Ordering::SeqCst),
        2,
        "all must stop at the first falsy element"
    );

    // Empty receiver is vacuously true for `all`, false for `any`.
    let empty = array(&[]);
    assert_eq!(rt_array_any(empty, closure(gt10)), 0);
    assert_eq!(rt_array_all(empty, closure(gt10)), 1);

    // A non-closure operand still degrades to element truthiness rather than
    // calling through an unvalidated address.
    assert_eq!(rt_array_any(a123, RuntimeValue::NIL), 1);
    assert_eq!(rt_array_all(a000, RuntimeValue::NIL), 0);
}

// ============================================================================
// Additional String Function Tests (for branch coverage)
// ============================================================================

#[test]
fn test_string_starts_with() {
    let s = rt_string_new("Hello, World!".as_ptr(), 13);
    let prefix1 = rt_string_new("Hello".as_ptr(), 5);
    let prefix2 = rt_string_new("World".as_ptr(), 5);
    let prefix3 = rt_string_new("".as_ptr(), 0);

    assert_eq!(rt_string_starts_with(s, prefix1), 1); // true
    assert_eq!(rt_string_starts_with(s, prefix2), 0); // false
    assert_eq!(rt_string_starts_with(s, prefix3), 1); // empty prefix always matches
}

#[test]
fn test_string_starts_with_invalid() {
    let s = rt_string_new("test".as_ptr(), 4);
    let not_a_string = RuntimeValue::from_int(42);

    assert_eq!(rt_string_starts_with(not_a_string, s), 0); // invalid string
    assert_eq!(rt_string_starts_with(s, not_a_string), 0); // invalid prefix
}

#[test]
fn test_string_ends_with() {
    let s = rt_string_new("Hello, World!".as_ptr(), 13);
    let suffix1 = rt_string_new("World!".as_ptr(), 6);
    let suffix2 = rt_string_new("Hello".as_ptr(), 5);
    let suffix3 = rt_string_new("".as_ptr(), 0);

    assert_eq!(rt_string_ends_with(s, suffix1), 1); // true
    assert_eq!(rt_string_ends_with(s, suffix2), 0); // false
    assert_eq!(rt_string_ends_with(s, suffix3), 1); // empty suffix always matches
}

#[test]
fn test_string_ends_with_longer_suffix() {
    let s = rt_string_new("Hi".as_ptr(), 2);
    let suffix = rt_string_new("Hello".as_ptr(), 5);

    assert_eq!(rt_string_ends_with(s, suffix), 0); // suffix longer than string
}

#[test]
fn test_string_ends_with_invalid() {
    let s = rt_string_new("test".as_ptr(), 4);
    let not_a_string = RuntimeValue::from_int(42);

    assert_eq!(rt_string_ends_with(not_a_string, s), 0); // invalid string
    assert_eq!(rt_string_ends_with(s, not_a_string), 0); // invalid suffix
}

#[test]
fn test_string_eq_same() {
    let s1 = rt_string_new("Hello".as_ptr(), 5);
    let s2 = rt_string_new("Hello".as_ptr(), 5);

    assert_eq!(rt_string_eq(s1, s2), 1); // same content
}

#[test]
fn test_string_eq_different() {
    let s1 = rt_string_new("Hello".as_ptr(), 5);
    let s2 = rt_string_new("World".as_ptr(), 5);
    let s3 = rt_string_new("Hi".as_ptr(), 2);

    assert_eq!(rt_string_eq(s1, s2), 0); // different content, same length
    assert_eq!(rt_string_eq(s1, s3), 0); // different length
}

#[test]
fn test_string_eq_invalid() {
    let s = rt_string_new("test".as_ptr(), 4);
    let not_a_string = RuntimeValue::from_int(42);

    assert_eq!(rt_string_eq(not_a_string, s), 0); // invalid first arg
    assert_eq!(rt_string_eq(s, not_a_string), 0); // invalid second arg
    assert_eq!(rt_string_eq(not_a_string, not_a_string), 0); // both invalid
}

#[test]
fn test_string_char_at() {
    let s = rt_string_new("Hello".as_ptr(), 5);

    let c0 = rt_string_char_at(s, 0);
    assert!(c0.is_heap());
    let data0 = rt_string_data(c0);
    assert_eq!(unsafe { *data0 }, b'H');

    let c4 = rt_string_char_at(s, 4);
    let data4 = rt_string_data(c4);
    assert_eq!(unsafe { *data4 }, b'o');
}

#[test]
fn test_string_char_at_out_of_bounds() {
    let s = rt_string_new("Hi".as_ptr(), 2);

    // Forward over-run returns EMPTY TEXT, not nil, since 7d39f8ae3b6
    // ("fix(runtime): rt_string_char_at over-run returns empty text, not nil")
    // aligned the compiled path with the tree-walk interpreter so the
    // pervasive `if ch == "": break` idiom terminates on both.
    assert_eq!(rt_string_len(rt_string_char_at(s, 10)), 0);
    // Negative underflow (|index| past the codepoint count) is still nil.
    assert!(rt_string_char_at(s, -10).is_nil());
}

#[test]
fn test_string_char_at_invalid() {
    let not_a_string = RuntimeValue::from_int(42);
    assert!(rt_string_char_at(not_a_string, 0).is_nil());
}

#[test]
fn test_string_split() {
    let s = rt_string_new("a,b,c".as_ptr(), 5);
    let delim = rt_string_new(",".as_ptr(), 1);

    let result = rt_string_split(s, delim);
    assert!(result.is_heap());
    assert_eq!(rt_array_len(result), 3);

    let part0 = rt_array_get(result, 0);
    let data0 = rt_string_data(part0);
    assert_eq!(unsafe { std::slice::from_raw_parts(data0, 1) }, b"a");

    let part1 = rt_array_get(result, 1);
    let data1 = rt_string_data(part1);
    assert_eq!(unsafe { std::slice::from_raw_parts(data1, 1) }, b"b");
}

#[test]
fn test_string_split_no_delimiter() {
    let s = rt_string_new("hello".as_ptr(), 5);
    let delim = rt_string_new(",".as_ptr(), 1);

    let result = rt_string_split(s, delim);
    assert_eq!(rt_array_len(result), 1);

    let part0 = rt_array_get(result, 0);
    let data0 = rt_string_data(part0);
    assert_eq!(unsafe { std::slice::from_raw_parts(data0, 5) }, b"hello");
}

#[test]
fn test_string_split_empty() {
    let s = rt_string_new("".as_ptr(), 0);
    let delim = rt_string_new(",".as_ptr(), 1);

    let result = rt_string_split(s, delim);
    assert_eq!(rt_array_len(result), 1);
}

#[test]
fn test_text_find_respects_start_and_empty_needle() {
    let haystack = rt_string_new("prefix-needle-needle".as_ptr(), "prefix-needle-needle".len() as u64);
    let needle = rt_string_new("needle".as_ptr(), 6);
    assert_eq!(rt_text_find(haystack, needle, 0), 7);
    assert_eq!(rt_text_find(haystack, needle, 8), 14);
    assert_eq!(rt_text_find(haystack, needle, 30), -1);
    // Negative start clamps to 0 (two-arg index_of contract), not -1.
    assert_eq!(rt_text_find(haystack, needle, -5), 7);
    // Needle at exactly start.
    assert_eq!(rt_text_find(haystack, needle, 7), 7);
    assert_eq!(rt_text_find(haystack, needle, 14), 14);
    let empty = rt_string_new("".as_ptr(), 0);
    assert_eq!(rt_text_find(haystack, empty, 5), 5);
    // Empty needle past the end returns len (min(start, len)).
    assert_eq!(rt_text_find(haystack, empty, 99), 20);
}

#[test]
fn test_reverse_lookup_abi_dispatches_arrays_and_text() {
    use super::{rt_array_new_with_cap_f64, rt_typed_f64_push};

    let ints = rt_array_new(3);
    let floats = rt_array_new_with_cap_f64(3);
    for n in [1, 2, 1] {
        assert!(rt_array_push(ints, RuntimeValue::from_int(n)));
        assert!(rt_typed_f64_push(floats, n as f64 + 0.25));
    }
    assert_eq!(rt_string_rfind(ints, RuntimeValue::from_int(1)), 2);
    assert_eq!(rt_string_rfind(ints, RuntimeValue::from_int(3)), -1);
    assert_eq!(rt_string_rfind(floats, RuntimeValue::from_float(1.25)), 2);
    assert_eq!(rt_string_rfind(floats, RuntimeValue::from_float(1.0)), -1);
    let text = rt_string_new("雪雪".as_ptr(), 6);
    assert_eq!(rt_string_rfind(text, rt_string_new("雪".as_ptr(), 3)), 3);
}

#[test]
fn test_string_find_and_rfind_match_byte_indices() {
    let haystack = rt_string_new("A€😀A€".as_ptr(), "A€😀A€".len() as u64);
    let needle = rt_string_new("A€".as_ptr(), "A€".len() as u64);
    assert_eq!(rt_string_find(haystack, needle), 0);
    assert_eq!(rt_string_rfind(haystack, needle), 8);
    let missing = rt_string_new("zzz".as_ptr(), 3);
    assert_eq!(rt_string_find(haystack, missing), -1);
    assert_eq!(rt_string_rfind(haystack, missing), -1);
    assert_eq!(rt_string_contains(haystack, needle), 1);
    assert_eq!(rt_string_contains(haystack, missing), 0);
}

#[test]
fn test_string_split_empty_delimiter_uses_utf8_boundaries() {
    let s = rt_string_new("A€😀".as_ptr(), "A€😀".len() as u64);
    let delim = rt_string_new("".as_ptr(), 0);
    let result = rt_string_split(s, delim);
    assert_eq!(rt_array_len(result), 4);
    assert_eq!(rt_string_len(rt_array_get(result, 0)), 1);
    assert_eq!(rt_string_len(rt_array_get(result, 1)), "€".len() as i64);
    assert_eq!(rt_string_len(rt_array_get(result, 2)), "😀".len() as i64);
    assert_eq!(rt_string_len(rt_array_get(result, 3)), 0);
}

#[test]
#[ignore] // FIXABLE: Invalid input nil-return not yet implemented
fn test_string_split_invalid() {
    let s = rt_string_new("test".as_ptr(), 4);
    let not_a_string = RuntimeValue::from_int(42);

    assert!(rt_string_split(not_a_string, s).is_nil());
    assert!(rt_string_split(s, not_a_string).is_nil());
}

#[test]
fn test_string_repeat_basic() {
    let s = rt_string_new("ab".as_ptr(), 2);
    let result = rt_string_repeat(s, 3);
    assert_eq!(rt_string_len(result), 6);
    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 6) }, b"ababab");
}

#[test]
fn test_string_repeat_spaces_build_indentation() {
    // The exact shape EasyFix uses to build replacement-text indentation.
    let s = rt_string_new(" ".as_ptr(), 1);
    let result = rt_string_repeat(s, 4);
    assert_eq!(rt_string_len(result), 4);
    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 4) }, b"    ");
}

#[test]
fn test_string_repeat_non_positive_counts_are_empty() {
    let s = rt_string_new("x".as_ptr(), 1);
    assert_eq!(rt_string_len(rt_string_repeat(s, 0)), 0);
    // A negative count must not wrap into a huge allocation.
    assert_eq!(rt_string_len(rt_string_repeat(s, -2)), 0);
    assert_eq!(rt_string_len(rt_string_repeat(s, i64::MIN)), 0);
}

#[test]
fn test_string_repeat_once_and_empty_receiver() {
    let s = rt_string_new("q".as_ptr(), 1);
    assert_eq!(rt_string_len(rt_string_repeat(s, 1)), 1);
    let empty = rt_string_new("".as_ptr(), 0);
    assert_eq!(rt_string_len(rt_string_repeat(empty, 5)), 0);
}

#[test]
fn test_string_repeat_preserves_multibyte_utf8() {
    // Byte-length arithmetic must not split a multi-byte character.
    let s = rt_string_new("\u{e9}".as_bytes().as_ptr(), 2);
    let result = rt_string_repeat(s, 3);
    assert_eq!(rt_string_len(result), 6);
    let data = rt_string_data(result);
    assert_eq!(
        unsafe { std::str::from_utf8(std::slice::from_raw_parts(data, 6)).unwrap() },
        "\u{e9}\u{e9}\u{e9}"
    );
}

#[test]
fn test_string_replace() {
    let s = rt_string_new("Hello World".as_ptr(), 11);
    let old = rt_string_new("World".as_ptr(), 5);
    let new = rt_string_new("Rust".as_ptr(), 4);

    let result = rt_string_replace(s, old, new);
    assert!(result.is_heap());
    assert_eq!(rt_string_len(result), 10); // "Hello Rust"

    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 10) }, b"Hello Rust");
}

#[test]
fn test_string_replace_not_found() {
    let s = rt_string_new("Hello".as_ptr(), 5);
    let old = rt_string_new("xyz".as_ptr(), 3);
    let new = rt_string_new("abc".as_ptr(), 3);

    let result = rt_string_replace(s, old, new);
    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 5) }, b"Hello");
}

#[test]
fn test_string_replace_multiple() {
    let s = rt_string_new("aaa".as_ptr(), 3);
    let old = rt_string_new("a".as_ptr(), 1);
    let new = rt_string_new("b".as_ptr(), 1);

    let result = rt_string_replace(s, old, new);
    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 3) }, b"bbb");
}

#[test]
#[ignore] // FIXABLE: Invalid input nil-return not yet implemented
fn test_string_replace_invalid() {
    let s = rt_string_new("test".as_ptr(), 4);
    let old = rt_string_new("t".as_ptr(), 1);
    let new = rt_string_new("x".as_ptr(), 1);
    let not_a_string = RuntimeValue::from_int(42);

    assert!(rt_string_replace(not_a_string, old, new).is_nil());
    assert!(rt_string_replace(s, not_a_string, new).is_nil());
    assert!(rt_string_replace(s, old, not_a_string).is_nil());
}

#[test]
fn test_string_trim() {
    let s1 = rt_string_new("  hello  ".as_ptr(), 9);
    let result1 = rt_string_trim(s1);
    let data1 = rt_string_data(result1);
    assert_eq!(rt_string_len(result1), 5);
    assert_eq!(unsafe { std::slice::from_raw_parts(data1, 5) }, b"hello");

    let s2 = rt_string_new("\t\ntest\r\n".as_ptr(), 7);
    let result2 = rt_string_trim(s2);
    let data2 = rt_string_data(result2);
    assert_eq!(rt_string_len(result2), 4);
    assert_eq!(unsafe { std::slice::from_raw_parts(data2, 4) }, b"test");
}

#[test]
fn test_string_trim_no_whitespace() {
    let s = rt_string_new("hello".as_ptr(), 5);
    let result = rt_string_trim(s);
    let data = rt_string_data(result);
    assert_eq!(rt_string_len(result), 5);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 5) }, b"hello");
}

#[test]
fn test_string_trim_all_whitespace() {
    let s = rt_string_new("   ".as_ptr(), 3);
    let result = rt_string_trim(s);
    assert_eq!(rt_string_len(result), 0);
}

#[test]
#[ignore] // FIXABLE: Invalid input nil-return not yet implemented
fn test_string_trim_invalid() {
    let not_a_string = RuntimeValue::from_int(42);
    assert!(rt_string_trim(not_a_string).is_nil());
}

#[test]
fn test_string_join() {
    let arr = rt_array_new(3);
    rt_array_push(arr, rt_string_new("a".as_ptr(), 1));
    rt_array_push(arr, rt_string_new("b".as_ptr(), 1));
    rt_array_push(arr, rt_string_new("c".as_ptr(), 1));

    let sep = rt_string_new(",".as_ptr(), 1);
    let result = rt_string_join(arr, sep);

    assert_eq!(rt_string_len(result), 5); // "a,b,c"
    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 5) }, b"a,b,c");
}

#[test]
fn test_string_join_empty_array() {
    let arr = rt_array_new(0);
    let sep = rt_string_new(",".as_ptr(), 1);

    let result = rt_string_join(arr, sep);
    assert_eq!(rt_string_len(result), 0);
}

#[test]
fn test_string_join_single_element() {
    let arr = rt_array_new(1);
    rt_array_push(arr, rt_string_new("only".as_ptr(), 4));

    let sep = rt_string_new(",".as_ptr(), 1);
    let result = rt_string_join(arr, sep);

    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 4) }, b"only");
}

#[test]
#[ignore] // FIXABLE: Invalid input nil-return not yet implemented
fn test_string_join_invalid() {
    let arr = rt_array_new(1);
    rt_array_push(arr, rt_string_new("test".as_ptr(), 4));
    let sep = rt_string_new(",".as_ptr(), 1);
    let not_an_array = RuntimeValue::from_int(42);
    let not_a_string = RuntimeValue::from_int(99);

    assert!(rt_string_join(not_an_array, sep).is_nil());
    assert!(rt_string_join(arr, not_a_string).is_nil());
}

#[test]
fn test_string_to_upper() {
    let s = rt_string_new("hello".as_ptr(), 5);
    let result = rt_string_to_upper(s);

    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 5) }, b"HELLO");
}

#[test]
fn test_string_to_upper_mixed() {
    let s = rt_string_new("Hello123".as_ptr(), 8);
    let result = rt_string_to_upper(s);

    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 8) }, b"HELLO123");
}

#[test]
#[ignore] // FIXABLE: Invalid input nil-return not yet implemented
fn test_string_to_upper_invalid() {
    let not_a_string = RuntimeValue::from_int(42);
    assert!(rt_string_to_upper(not_a_string).is_nil());
}

#[test]
fn test_string_to_lower() {
    let s = rt_string_new("HELLO".as_ptr(), 5);
    let result = rt_string_to_lower(s);

    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 5) }, b"hello");
}

#[test]
fn test_string_to_lower_mixed() {
    let s = rt_string_new("Hello123".as_ptr(), 8);
    let result = rt_string_to_lower(s);

    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 8) }, b"hello123");
}

#[test]
#[ignore] // FIXABLE: Invalid input nil-return not yet implemented
fn test_string_to_lower_invalid() {
    let not_a_string = RuntimeValue::from_int(42);
    assert!(rt_string_to_lower(not_a_string).is_nil());
}

#[test]
fn test_string_to_int() {
    let s1 = rt_string_new("123".as_ptr(), 3);
    assert_eq!(rt_string_to_int(s1), 123);

    let s2 = rt_string_new("-456".as_ptr(), 4);
    assert_eq!(rt_string_to_int(s2), -456);

    let s3 = rt_string_new("0".as_ptr(), 1);
    assert_eq!(rt_string_to_int(s3), 0);
}

#[test]
fn test_string_to_int_invalid_string() {
    let s = rt_string_new("abc".as_ptr(), 3);
    assert_eq!(rt_string_to_int(s), 0); // returns 0 on parse failure

    let not_a_string = RuntimeValue::from_int(42);
    assert_eq!(rt_string_to_int(not_a_string), 0);
}

#[test]
fn test_to_string() {
    let i = RuntimeValue::from_int(42);
    let result = rt_to_string(i);
    assert!(result.is_heap());

    let data = rt_string_data(result);
    assert_eq!(rt_string_len(result), 2);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 2) }, b"42");
}

#[test]
fn test_to_string_negative() {
    let i = RuntimeValue::from_int(-123);
    let result = rt_to_string(i);

    let data = rt_string_data(result);
    assert_eq!(rt_string_len(result), 4);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 4) }, b"-123");
}

#[test]
fn test_to_string_zero() {
    let i = RuntimeValue::from_int(0);
    let result = rt_to_string(i);

    let data = rt_string_data(result);
    assert_eq!(rt_string_len(result), 1);
    assert_eq!(unsafe { *data }, b'0');
}

// ============================================================================
// Index and Slice Function Tests
// ============================================================================

#[test]
fn test_index_get_array() {
    let arr = rt_array_new(3);
    rt_array_push(arr, RuntimeValue::from_int(10));
    rt_array_push(arr, RuntimeValue::from_int(20));
    rt_array_push(arr, RuntimeValue::from_int(30));

    let idx = RuntimeValue::from_int(1);
    let result = rt_index_get(arr, idx);
    assert_eq!(result.as_int(), 20);
}

#[test]
fn test_index_get_tuple() {
    let tup = rt_tuple_new(3);
    rt_tuple_set(tup, 0, RuntimeValue::from_int(10));
    rt_tuple_set(tup, 1, RuntimeValue::from_int(20));
    rt_tuple_set(tup, 2, RuntimeValue::from_int(30));

    let idx = RuntimeValue::from_int(2);
    let result = rt_index_get(tup, idx);
    assert_eq!(result.as_int(), 30);
}

#[test]
fn test_index_get_string() {
    let s = rt_string_new("Hello".as_ptr(), 5);
    let idx = RuntimeValue::from_int(1);

    let result = rt_index_get(s, idx);
    assert!(result.is_heap());

    let data = rt_string_data(result);
    assert_eq!(unsafe { *data }, b'e');
}

#[test]
fn test_index_get_dict() {
    let dict = rt_dict_new(5);
    let key = rt_string_new("name".as_ptr(), 4);
    let val = rt_string_new("Alice".as_ptr(), 5);
    rt_dict_set(dict, key, val);

    let result = rt_index_get(dict, key);
    assert!(result.is_heap());
}

#[test]
fn test_index_get_invalid() {
    let not_a_collection = RuntimeValue::from_int(42);
    let idx = RuntimeValue::from_int(0);

    assert!(rt_index_get(not_a_collection, idx).is_nil());
}

#[test]
fn test_index_set_array() {
    let arr = rt_array_new(3);
    rt_array_push(arr, RuntimeValue::from_int(10));
    rt_array_push(arr, RuntimeValue::from_int(20));

    let idx = RuntimeValue::from_int(1);
    let val = RuntimeValue::from_int(99);

    assert!(rt_index_set(arr, idx, val));
    assert_eq!(rt_array_get(arr, 1).as_int(), 99);
}

#[test]
fn test_index_set_dict() {
    let dict = rt_dict_new(5);
    let key = rt_string_new("key".as_ptr(), 3);
    let val = RuntimeValue::from_int(42);

    assert!(rt_index_set(dict, key, val));
    assert_eq!(rt_dict_get(dict, key).as_int(), 42);
}

#[test]
fn test_index_set_invalid() {
    let not_a_collection = RuntimeValue::from_int(42);
    let idx = RuntimeValue::from_int(0);
    let val = RuntimeValue::from_int(99);

    assert!(!rt_index_set(not_a_collection, idx, val));
}

#[test]
fn test_slice_array() {
    let arr = rt_array_new(5);
    for i in 0..5 {
        rt_array_push(arr, RuntimeValue::from_int(i));
    }

    // Slice [1:4] with step 1
    let result = rt_slice(arr, 1, 4, 1);
    assert_eq!(rt_array_len(result), 3);
    assert_eq!(rt_array_get(result, 0).as_int(), 1);
    assert_eq!(rt_array_get(result, 1).as_int(), 2);
    assert_eq!(rt_array_get(result, 2).as_int(), 3);
}

#[test]
fn test_slice_array_negative_indices() {
    let arr = rt_array_new(5);
    for i in 0..5 {
        rt_array_push(arr, RuntimeValue::from_int(i));
    }

    // Slice [-3:-1] = [2:4]
    let result = rt_slice(arr, -3, -1, 1);
    assert_eq!(rt_array_len(result), 2);
    assert_eq!(rt_array_get(result, 0).as_int(), 2);
    assert_eq!(rt_array_get(result, 1).as_int(), 3);
}

#[test]
fn test_slice_array_step() {
    let arr = rt_array_new(6);
    for i in 0..6 {
        rt_array_push(arr, RuntimeValue::from_int(i));
    }

    // Every other element
    let result = rt_slice(arr, 0, 6, 2);
    assert_eq!(rt_array_len(result), 3);
    assert_eq!(rt_array_get(result, 0).as_int(), 0);
    assert_eq!(rt_array_get(result, 1).as_int(), 2);
    assert_eq!(rt_array_get(result, 2).as_int(), 4);
}

#[test]
fn test_slice_string() {
    let s = rt_string_new("Hello World".as_ptr(), 11);

    // Slice [0:5]
    let result = rt_slice(s, 0, 5, 1);
    assert_eq!(rt_string_len(result), 5);

    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 5) }, b"Hello");
}

#[test]
fn test_slice_string_negative() {
    let s = rt_string_new("Hello".as_ptr(), 5);

    // Slice [-3:] = last 3 chars
    let result = rt_slice(s, -3, 5, 1);
    assert_eq!(rt_string_len(result), 3);

    let data = rt_string_data(result);
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 3) }, b"llo");
}

#[test]
fn test_slice_invalid() {
    let not_a_collection = RuntimeValue::from_int(42);
    assert!(rt_slice(not_a_collection, 0, 2, 1).is_nil());
}

#[test]
fn test_slice_empty_range() {
    let arr = rt_array_new(3);
    for i in 0..3 {
        rt_array_push(arr, RuntimeValue::from_int(i));
    }

    // Empty slice [2:2]
    let result = rt_slice(arr, 2, 2, 1);
    assert_eq!(rt_array_len(result), 0);
}

// ============================================================================
// Additional Array Function Tests
// ============================================================================

#[test]
fn test_array_join() {
    use super::rt_array_join;

    let arr = rt_array_new(3);
    rt_array_push(arr, RuntimeValue::from_int(1));
    rt_array_push(arr, RuntimeValue::from_int(2));
    rt_array_push(arr, RuntimeValue::from_int(3));

    let sep = rt_string_new(",".as_ptr(), 1);
    let result = rt_array_join(arr, sep);

    assert!(result.is_heap());
    let data = rt_string_data(result);
    assert_eq!(rt_string_len(result), 5); // "1,2,3"
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 5) }, b"1,2,3");
}

#[test]
fn test_array_join_empty() {
    use super::rt_array_join;

    let arr = rt_array_new(0);
    let sep = rt_string_new(",".as_ptr(), 1);

    let result = rt_array_join(arr, sep);
    assert_eq!(rt_string_len(result), 0);
}

#[test]
fn test_array_join_invalid() {
    use super::rt_array_join;

    let not_an_array = RuntimeValue::from_int(42);
    let sep = rt_string_new(",".as_ptr(), 1);

    assert!(rt_array_join(not_an_array, sep).is_nil());
}

#[test]
fn test_array_last_index_of() {
    use super::rt_array_last_index_of;

    let arr = rt_array_new(5);
    rt_array_push(arr, RuntimeValue::from_int(1));
    rt_array_push(arr, RuntimeValue::from_int(2));
    rt_array_push(arr, RuntimeValue::from_int(3));
    rt_array_push(arr, RuntimeValue::from_int(2));
    rt_array_push(arr, RuntimeValue::from_int(1));

    assert_eq!(rt_array_last_index_of(arr, RuntimeValue::from_int(2)), 3);
    assert_eq!(rt_array_last_index_of(arr, RuntimeValue::from_int(1)), 4);
    assert_eq!(rt_array_last_index_of(arr, RuntimeValue::from_int(99)), -1);
}

#[test]
fn test_array_sort_desc() {
    use super::rt_array_sort_desc;

    let arr = rt_array_new(5);
    rt_array_push(arr, RuntimeValue::from_int(3));
    rt_array_push(arr, RuntimeValue::from_int(1));
    rt_array_push(arr, RuntimeValue::from_int(4));
    rt_array_push(arr, RuntimeValue::from_int(1));
    rt_array_push(arr, RuntimeValue::from_int(5));

    assert!(rt_array_sort_desc(arr));

    assert_eq!(rt_array_get(arr, 0).as_int(), 5);
    assert_eq!(rt_array_get(arr, 1).as_int(), 4);
    assert_eq!(rt_array_get(arr, 2).as_int(), 3);
    assert_eq!(rt_array_get(arr, 3).as_int(), 1);
    assert_eq!(rt_array_get(arr, 4).as_int(), 1);
}

#[test]
fn test_array_sort_desc_invalid() {
    use super::rt_array_sort_desc;

    let not_an_array = RuntimeValue::from_int(42);
    assert!(!rt_array_sort_desc(not_an_array));
}

// ============================================================================
// rt_len and rt_contains Tests
// ============================================================================

#[test]
fn test_rt_len_array() {
    let arr = rt_array_new(3);
    rt_array_push(arr, RuntimeValue::from_int(1));
    rt_array_push(arr, RuntimeValue::from_int(2));

    assert_eq!(rt_len(arr), 2);
}

#[test]
fn test_rt_len_tuple() {
    let tup = rt_tuple_new(5);
    assert_eq!(rt_len(tup), 5);
}

#[test]
fn test_rt_len_string() {
    let s = rt_string_new("Hello".as_ptr(), 5);
    assert_eq!(rt_len(s), 5);
}

#[test]
fn test_rt_hash_text_uses_stable_byte_hash() {
    // FNV-1a 64-bit (canonical algorithm, matches the C runtime oracle).
    let empty = rt_string_new("".as_ptr(), 0);
    let abc = rt_string_new("abc".as_ptr(), 3);
    let key = rt_string_new("key_7".as_ptr(), 5);

    assert_eq!(rt_hash_text(empty), -3750763034362895579);
    assert_eq!(rt_hash_text(abc), -1792535898324117685);
    assert_eq!(rt_hash_text(key), 8134605878600553210u64 as i64);
    assert_eq!(rt_str_hash(key), rt_hash_text(key));
}

#[test]
fn test_rt_len_dict() {
    let dict = rt_dict_new(5);
    let key = rt_string_new("k".as_ptr(), 1);
    rt_dict_set(dict, key, RuntimeValue::from_int(1));

    assert_eq!(rt_len(dict), 1);
}

#[test]
fn test_rt_len_invalid() {
    let not_a_collection = RuntimeValue::from_int(42);
    assert_eq!(rt_len(not_a_collection), -1);
}

#[test]
fn test_rt_contains_array() {
    let arr = rt_array_new(3);
    rt_array_push(arr, RuntimeValue::from_int(10));
    rt_array_push(arr, RuntimeValue::from_int(20));
    rt_array_push(arr, RuntimeValue::from_int(30));

    assert_eq!(rt_contains(arr, RuntimeValue::from_int(20)), 1);
    assert_eq!(rt_contains(arr, RuntimeValue::from_int(99)), 0);
}

#[test]
fn test_rt_contains_string_matches_window_scan() {
    let hay_text = "fn f():\n  val x = \"\u{a0}\u{2014}\"\n# c\n";
    let hay = rt_string_new(hay_text.as_ptr(), hay_text.len() as u64);
    for needle in ["", "f", "\n#", "  ", "\n\n", "\u{a0}", "\u{2014}\"\n", "\u{3000}", "x = \"", "# c\n", "# c\n!", "zz"] {
        let value = rt_string_new(needle.as_ptr(), needle.len() as u64);
        let expected = needle.is_empty()
            || hay_text.as_bytes().windows(needle.len()).any(|window| window == needle.as_bytes());
        assert_eq!(rt_contains(hay, value), expected as u8, "needle {needle:?}");
    }
}

#[test]
fn test_rt_contains_dict() {
    let dict = rt_dict_new(5);
    let key = rt_string_new("exists".as_ptr(), 6);
    rt_dict_set(dict, key, RuntimeValue::from_int(1));

    assert_eq!(rt_contains(dict, key), 1);

    let missing_key = rt_string_new("missing".as_ptr(), 7);
    assert_eq!(rt_contains(dict, missing_key), 0);
}

#[test]
fn test_rt_contains_string() {
    let s = rt_string_new("Hello".as_ptr(), 5);
    let ell = rt_string_new("ell".as_ptr(), 3);
    let world = rt_string_new("world".as_ptr(), 5);
    let empty = rt_string_new("".as_ptr(), 0);

    // Check if character 'H' (72) is in string
    assert_eq!(rt_contains(s, RuntimeValue::from_int(72)), 1); // 'H'
    assert_eq!(rt_contains(s, RuntimeValue::from_int(101)), 1); // 'e'
    assert_eq!(rt_contains(s, RuntimeValue::from_int(90)), 0); // 'Z'
    assert_eq!(rt_contains(s, ell), 1);
    assert_eq!(rt_contains(s, world), 0);
    assert_eq!(rt_contains(s, empty), 1);
}

#[test]
fn test_rt_contains_invalid() {
    let not_a_collection = RuntimeValue::from_int(42);
    assert_eq!(rt_contains(not_a_collection, RuntimeValue::from_int(1)), 0);
}

#[test]
fn string_index_of_returns_typed_option_variants() {
    let haystack = rt_string_new("abc".as_ptr(), 3);
    let found = rt_string_index_of(haystack, rt_string_new("b".as_ptr(), 1));
    let missing = rt_string_index_of(haystack, rt_string_new("z".as_ptr(), 1));

    assert_eq!(crate::value::objects::rt_enum_id(found), 1);
    assert_eq!(crate::value::objects::rt_enum_payload(found).as_int(), 1);
    assert_eq!(crate::value::objects::rt_enum_id(missing), 1);
    assert!(crate::value::objects::rt_is_none(missing));
}

#[test]
fn test_generic_collection_ops_reject_forged_heap_values() {
    let forged_heap = RuntimeValue::from_raw(0x1001);

    assert!(rt_index_get(forged_heap, RuntimeValue::from_int(0)).is_nil());
    assert!(!rt_index_set(
        forged_heap,
        RuntimeValue::from_int(0),
        RuntimeValue::from_int(1)
    ));
    assert!(rt_slice(forged_heap, 0, 1, 1).is_nil());
    assert_eq!(rt_contains(forged_heap, RuntimeValue::from_int(1)), 0);
}

#[test]
fn test_byte_array_bytes_supports_packed_and_tagged_storage() {
    let bytes = rt_byte_array_new(4);
    assert_eq!(super::byte_array_bytes(bytes).unwrap(), b"");

    let generic = rt_array_new(2);
    rt_array_push(generic, RuntimeValue::from_int(b'A' as i64));
    rt_array_push(generic, RuntimeValue::from_int(b'B' as i64));
    assert_eq!(super::byte_array_bytes(generic).unwrap(), b"AB");
    assert!(super::byte_array_write(generic, b"CD"));
    assert_eq!(super::byte_array_bytes(generic).unwrap(), b"CD");

    let array = super::get_typed_ptr_mut::<super::RuntimeArray>(bytes, super::HeapObjectType::Array).unwrap();
    unsafe { (*array).len = (*array).capacity + 1 };
    assert!(super::byte_array_bytes(bytes).is_none());
    unsafe { (*array).len = 0 };
}

#[test]
fn transient_array_scope_reclaims_only_pre_pause_arrays() {
    assert!(super::rt_transient_array_scope_begin());
    assert!(!super::rt_transient_array_scope_begin());
    let transient = rt_array_new(0);
    assert!(super::rt_transient_array_scope_pause());
    let permanent = rt_array_new(0);
    assert!(super::rt_transient_array_scope_end());
    assert!(!super::rt_transient_array_scope_end());

    assert!(!crate::value::heap::is_registered_heap_ptr(transient.as_heap_ptr()));
    assert!(crate::value::heap::is_registered_heap_ptr(permanent.as_heap_ptr()));
    rt_array_free(permanent);
}

#[test]
fn transient_heap_promotion_retains_reachable_cycle_only() {
    extern "C" {
        fn rt_alloc(size: i64) -> *mut u8;
        fn rt_free(ptr: *mut u8);
    }

    assert!(super::rt_transient_array_scope_begin());
    let kept_a = super::rt_array_new(1);
    let kept_b = super::rt_array_new(1);
    let reclaimed = super::rt_array_new(1);
    let reclaimed_tuple = super::rt_tuple_new(1);
    let reclaimed_dict = crate::value::dict::rt_dict_new(0);
    let reclaimed_enum = crate::value::objects::rt_enum_new(77, 3, RuntimeValue::NIL);
    let reclaimed_object = crate::value::objects::rt_object_new(7, 1);
    let closure_fn = rt_alloc as *const () as *const u8;
    let reclaimed_closure = crate::value::objects::rt_closure_new(closure_fn, 1);
    let reclaimed_float = RuntimeValue::from_float(0.125);
    let raw_child = unsafe { rt_alloc(24) as *mut u64 };
    assert!(!raw_child.is_null());
    unsafe {
        *raw_child = kept_b.0;
        *raw_child.add(1) = 1;
        *raw_child.add(2) = 9;
    }
    assert!(super::rt_array_push(kept_a, RuntimeValue((raw_child as u64) | 1)));
    assert!(super::rt_array_push(kept_b, kept_a));
    assert!(super::rt_transient_array_scope_pause());

    let raw_root = unsafe { rt_alloc(8) as *mut u64 };
    assert!(!raw_root.is_null());
    unsafe { *raw_root = kept_a.0 };
    let root = RuntimeValue((raw_root as u64) | 1);
    assert!(super::rt_transient_heap_promote(root));
    assert!(super::rt_transient_heap_promote(root));
    assert!(super::rt_transient_array_scope_end());

    assert_eq!(super::rt_array_len(kept_a), 1);
    assert_eq!(super::rt_array_len(kept_b), 1);
    assert_eq!(super::rt_array_len(reclaimed), -1);
    assert_eq!(super::rt_tuple_len(reclaimed_tuple), -1);
    assert_eq!(crate::value::dict::rt_dict_len(reclaimed_dict), -1);
    assert_eq!(crate::value::objects::rt_enum_discriminant(reclaimed_enum), -1);
    assert_eq!(crate::value::objects::rt_object_field_count(reclaimed_object), -1);
    assert!(crate::value::objects::rt_closure_func_ptr(reclaimed_closure).is_null());
    assert!(reclaimed_float.heap_type().is_none());
    unsafe {
        rt_free(raw_root as *mut u8);
        rt_free(raw_child as *mut u8);
    }
    super::rt_array_free(kept_a);
    super::rt_array_free(kept_b);
}

#[test]
fn transient_heap_promotion_keeps_scope_owned_heap_root_and_raw_payload() {
    // Stage-2 surface_build crash (2026-10-22): a scope-owned heap root
    // (Result enum) whose payload is a raw struct must survive scope end.
    extern "C" {
        fn rt_alloc(size: i64) -> *mut u8;
        fn rt_free(ptr: *mut u8);
    }

    assert!(super::rt_transient_array_scope_begin());
    let field = super::rt_array_new(1);
    let payload = unsafe { rt_alloc(16) as *mut u64 };
    assert!(!payload.is_null());
    unsafe {
        *payload = field.0;
        *payload.add(1) = 3;
    }
    let root = crate::value::objects::rt_enum_new(1, 0, RuntimeValue((payload as u64) | 1));
    assert!(super::rt_transient_array_scope_pause());
    assert!(super::rt_transient_heap_promote(root));
    assert!(super::rt_transient_array_scope_end());

    assert_eq!(crate::value::objects::rt_enum_discriminant(root), 0);
    assert_eq!(super::rt_array_len(field), 0);
    assert_eq!(unsafe { *payload.add(1) }, 3);
    unsafe { rt_free(payload as *mut u8) };
    super::rt_array_free(field);
}

#[test]
fn transient_heap_promotion_walks_unowned_root_with_owned_children() {
    // Stage-2 reverse_reference_module_publish_v1 SEGV (2026-10-23): the
    // seal re-wraps the batch in a fresh `Some(..)` while the scope is paused
    // (untracked, so not scope-owned); its payload array IS scope-owned and
    // must survive scope end.
    assert!(super::rt_transient_array_scope_begin());
    let owned_child = super::rt_array_new(1);
    assert!(super::rt_array_push(owned_child, RuntimeValue::from_int(7)));
    assert!(super::rt_transient_array_scope_pause());
    let unowned_root = crate::value::objects::rt_enum_new(1, 0, owned_child);
    assert!(super::rt_transient_heap_promote(unowned_root));
    assert!(super::rt_transient_array_scope_end());

    assert_eq!(crate::value::objects::rt_enum_discriminant(unowned_root), 0);
    assert_eq!(super::rt_array_len(owned_child), 1);
    super::rt_array_free(owned_child);
}

// BSM P0 (build_session_memory_model_v1.md §6): scope compaction is deferred
// to scope end. Each case runs on both the indexed path and the forced
// ambiguous-index fallback (the one that used to `retain` per promote).
fn bsm_p0_promote_then_end_frees_only_unpromoted(ambiguous: bool) {
    assert!(super::rt_transient_array_scope_begin());
    let kept = super::rt_array_new(1);
    let kept_child = super::rt_array_new(1);
    assert!(super::rt_array_push(kept, kept_child));
    let dropped = super::rt_array_new(1);
    let dropped_child = super::rt_array_new(1);
    assert!(super::rt_array_push(dropped, dropped_child));
    if ambiguous {
        super::transient_scope_force_index_ambiguous();
    }
    assert!(super::rt_transient_array_scope_pause());
    assert!(super::rt_transient_heap_promote(kept));
    // Double promote is idempotent.
    assert!(super::rt_transient_heap_promote(kept));
    assert!(super::rt_transient_array_scope_end());

    assert_eq!(super::rt_array_len(kept), 1);
    assert_eq!(super::rt_array_len(kept_child), 0);
    assert_eq!(super::rt_array_len(dropped), -1);
    assert_eq!(super::rt_array_len(dropped_child), -1);
    super::rt_array_free(kept_child);
    super::rt_array_free(kept);
}

#[test]
fn bsm_p0_promote_then_end_frees_only_unpromoted_indexed() {
    bsm_p0_promote_then_end_frees_only_unpromoted(false);
}

#[test]
fn bsm_p0_promote_then_end_frees_only_unpromoted_ambiguous() {
    bsm_p0_promote_then_end_frees_only_unpromoted(true);
}

#[test]
fn bsm_p0_ambiguous_unowned_root_keeps_owned_children() {
    assert!(super::rt_transient_array_scope_begin());
    let owned_child = super::rt_array_new(1);
    assert!(super::rt_array_push(owned_child, RuntimeValue::from_int(7)));
    super::transient_scope_force_index_ambiguous();
    assert!(super::rt_transient_array_scope_pause());
    let unowned_root = crate::value::objects::rt_enum_new(1, 0, owned_child);
    assert!(super::rt_transient_heap_promote(unowned_root));
    assert!(super::rt_transient_heap_promote(unowned_root));
    assert!(super::rt_transient_array_scope_end());
    assert_eq!(crate::value::objects::rt_enum_discriminant(unowned_root), 0);
    assert_eq!(super::rt_array_len(owned_child), 1);
    super::rt_array_free(owned_child);
}

/// The `bootstrap_hir_modules_promote_last` pattern
/// (src/compiler/20.hir/hir_lowering/_Items/lowering_helpers.spl): per module,
/// one transient scope builds 7 rows (each an array of 50 small arrays); after
/// pause each row is appended to its persistent outer array, then the row AND
/// all 7 outer arrays are promoted. N from `BSM_BENCH_N` (default 200 to keep
/// the debug suite bounded; the PR measurement uses 2000 in release).
#[test]
fn bsm_p0_promote_last_pattern_benchmark() {
    let n: usize = std::env::var("BSM_BENCH_N").ok().and_then(|v| v.parse().ok()).unwrap_or(200);
    let outers: Vec<RuntimeValue> = (0..7).map(|_| super::rt_array_new(0)).collect();
    let started = std::time::Instant::now();
    for _ in 0..n {
        assert!(super::rt_transient_array_scope_begin());
        let rows: Vec<RuntimeValue> = (0..7)
            .map(|_| {
                let row = super::rt_array_new(50);
                for k in 0..50 {
                    let leaf = super::rt_array_new(1);
                    assert!(super::rt_array_push(leaf, RuntimeValue::from_int(k)));
                    assert!(super::rt_array_push(row, leaf));
                }
                row
            })
            .collect();
        assert!(super::rt_transient_array_scope_pause());
        for (outer, row) in outers.iter().zip(rows.iter()) {
            assert!(super::rt_array_push(*outer, *row));
            assert!(super::rt_transient_heap_promote(*row));
        }
        for outer in &outers {
            assert!(super::rt_transient_heap_promote(*outer));
        }
        assert!(super::rt_transient_array_scope_end());
    }
    let elapsed = started.elapsed();
    eprintln!("bsm-bench: pattern=promote_last n={} wall_ms={}", n, elapsed.as_millis());
    bsm_p0_check_outers(&outers, n);
}

fn bsm_p0_check_outers(outers: &[RuntimeValue], n: usize) {
    for outer in outers {
        assert_eq!(super::rt_array_len(*outer), n as i64);
        let last = super::rt_array_get(*outer, n as i64 - 1);
        assert_eq!(super::rt_array_len(last), 50);
    }
}

/// The path the deferred compaction targets: ONE scope tracking N rows of 50
/// small arrays, ambiguous index, N separate promotes. Before BSM P0 every
/// promote ran `objects.retain` over all ~51*N tracked objects (O(N^2)).
#[test]
fn bsm_p0_ambiguous_many_promotes_benchmark() {
    let n: usize = std::env::var("BSM_BENCH_N").ok().and_then(|v| v.parse().ok()).unwrap_or(200);
    assert!(super::rt_transient_array_scope_begin());
    let rows: Vec<RuntimeValue> = (0..n)
        .map(|_| {
            let row = super::rt_array_new(50);
            for k in 0..50 {
                let leaf = super::rt_array_new(1);
                assert!(super::rt_array_push(leaf, RuntimeValue::from_int(k)));
                assert!(super::rt_array_push(row, leaf));
            }
            row
        })
        .collect();
    // A real header-address collision (free + same-size reuse inside the
    // running scope) makes the index ambiguous for the rest of the scope.
    let mut collided = false;
    for _ in 0..64 {
        let freed = super::rt_array_new(1);
        let addr = freed.as_heap_ptr();
        super::rt_array_free(freed);
        let reused = super::rt_array_new(1);
        if reused.as_heap_ptr() == addr {
            collided = true;
            break;
        }
    }
    if !collided {
        super::transient_scope_force_index_ambiguous();
    }
    assert!(super::rt_transient_array_scope_pause());
    let started = std::time::Instant::now();
    for row in rows.iter().step_by(2) {
        assert!(super::rt_transient_heap_promote(*row));
    }
    assert!(super::rt_transient_array_scope_end());
    let elapsed = started.elapsed();
    eprintln!("bsm-bench: pattern=ambiguous_many_promotes n={} wall_ms={}", n, elapsed.as_millis());
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(super::rt_array_len(*row), if i % 2 == 0 { 50 } else { -1 });
    }
}

// BSM P1: build session heap (T1) twin of src/runtime/test/rt_session_heap_selfcheck.c.
fn bsm_p1_row(width: i64) -> RuntimeValue {
    let row = super::rt_array_new(width as u64);
    for k in 0..width {
        let leaf = super::rt_array_new(1);
        assert!(super::rt_array_push(leaf, RuntimeValue::from_int(k)));
        assert!(super::rt_array_push(row, leaf));
    }
    row
}

fn bsm_p1_live(value: RuntimeValue) -> bool {
    crate::value::heap::is_registered_heap_ptr(value.as_heap_ptr())
}

#[test]
fn bsm_p1_session_outside_module_freed_at_end() {
    let s = super::rt_session_heap_begin();
    assert!(s != 0 && super::rt_session_heap_id() == s);
    let row = bsm_p1_row(4);
    assert!(super::session_heap_owns(row));
    let leaf = super::rt_array_get(row, 0);
    assert!(super::rt_session_heap_end(s));
    assert!(!bsm_p1_live(row) && !bsm_p1_live(leaf));
    assert_eq!(super::rt_session_heap_id(), 0);
    let again = super::rt_session_heap_begin();
    assert!(again != 0 && again != s);
    assert!(super::rt_session_heap_end(again));
}

/// Session retirement preserves unrelated roots and refuses every live-scope
/// case before allocator reclamation. The archive-linked C fixture separately
/// checks the actual glibc call and resident-page experiment.
#[test]
fn bsm_p1_session_reclaim_preserves_unrelated_roots_and_refuses_active_scope() {
    let survivor = super::rt_array_new(4);
    let value = RuntimeValue::from_int(123);
    assert!(super::rt_array_push(survivor, value));
    assert!(!super::rt_session_heap_end(0));
    let session = super::rt_session_heap_begin();
    assert_ne!(session, 0);
    assert_eq!(super::rt_session_heap_begin(), 0);
    assert!(!super::rt_session_heap_end(session.wrapping_add(1)));
    assert!(super::rt_transient_array_scope_begin());
    assert!(!super::rt_session_heap_end(session));
    assert!(super::rt_transient_array_scope_pause());
    assert!(!super::rt_session_heap_end(session));
    assert!(super::rt_transient_array_scope_end());
    let owned = bsm_p1_row(8);
    assert!(super::session_heap_owns(owned));
    assert!(super::rt_session_heap_end(session));
    assert!(!bsm_p1_live(owned));
    assert_eq!(super::rt_session_heap_id(), 0);
    assert!(!super::rt_session_heap_end(session));
    assert!(bsm_p1_live(survivor));
    assert_eq!(super::rt_array_get(survivor, 0), value);
    let next = super::rt_session_heap_begin();
    assert_ne!(next, 0);
    assert_ne!(next, session);
    assert!(!super::rt_session_heap_end(session));
    assert!(super::rt_session_heap_end(next));
    assert_eq!(super::rt_array_get(survivor, 0), value);
    super::rt_array_free(survivor);
}

/// BSM P1 x P4: an rc root leaves the session; session end must not free it.
#[test]
fn bsm_p1_rc_shared_row_survives_session_end() {
    let s = super::rt_session_heap_begin();
    assert!(s != 0);
    let row = bsm_p1_row(3);
    let leaf = super::rt_array_get(row, 0);
    assert!(super::session_heap_owns(row) && super::session_heap_owns(leaf));
    assert!(crate::value::rt_rc_share(row));
    assert!(!super::session_heap_owns(row) && !super::session_heap_owns(leaf));
    assert!(super::rt_session_heap_end(s));
    assert!(bsm_p1_live(row) && bsm_p1_live(leaf), "rc root and its owned graph outlive the session");
    assert_eq!(crate::value::rt_rc_count(row), 1);
    assert!(crate::value::rt_rc_release(row));
    assert!(!bsm_p1_live(row) && !bsm_p1_live(leaf));
}

#[test]
fn bsm_p1_module_scope_inside_session() {
    let s = super::rt_session_heap_begin();
    assert!(super::rt_transient_array_scope_begin());
    let kept = bsm_p1_row(3);
    let dropped = bsm_p1_row(3);
    assert!(!super::session_heap_owns(kept));
    assert!(super::rt_transient_array_scope_pause());
    let paused = super::rt_array_new(1);
    assert!(super::session_heap_owns(paused), "paused-module allocation goes to the session");
    assert!(super::rt_transient_heap_adopt(kept));
    assert!(super::rt_transient_heap_adopt(kept), "adopt is idempotent");
    assert!(super::session_heap_owns(kept));
    assert!(super::rt_transient_array_scope_end());
    assert!(!bsm_p1_live(dropped));
    assert!(bsm_p1_live(kept) && bsm_p1_live(paused));
    assert_eq!(super::rt_array_len(kept), 3);
    let kept_leaf = super::rt_array_get(kept, 0);
    assert!(super::rt_session_heap_end(s));
    assert!(!bsm_p1_live(kept) && !bsm_p1_live(kept_leaf) && !bsm_p1_live(paused));
}

/// (c) adopt prunes (I2) and the outer array grows under the session (I3).
/// N from `BSM_BENCH_N` (default 200); the PR measures 2000 in release.
#[test]
fn bsm_p1_adopt_prunes_at_session_nodes() {
    let n: usize = std::env::var("BSM_BENCH_N").ok().and_then(|v| v.parse().ok()).unwrap_or(200);
    let s = super::rt_session_heap_begin();
    let outer = super::rt_array_new(0);
    assert!(super::session_heap_owns(outer));
    let mut max_outer_visits = 0;
    let mut row_visits = 0;
    let started = std::time::Instant::now();
    for _ in 0..n {
        assert!(super::rt_transient_array_scope_begin());
        let row = bsm_p1_row(50);
        assert!(super::rt_transient_array_scope_pause());
        assert!(super::rt_transient_heap_adopt(row)); // adopt BEFORE publish (I1)
        row_visits = super::session_adopt_visits_debug();
        assert!(super::rt_session_alloc_begin());
        assert!(super::rt_array_push(outer, row));
        assert!(super::rt_session_alloc_end());
        assert!(super::session_heap_owns(outer) && super::session_heap_owns(row));
        assert!(super::rt_transient_heap_adopt(outer));
        max_outer_visits = max_outer_visits.max(super::session_adopt_visits_debug());
        assert!(super::rt_transient_array_scope_end());
    }
    let elapsed = started.elapsed();
    eprintln!(
        "bsm-bench: pattern=session_adopt n={} wall_ms={} max_outer_visits={} row_visits={}",
        n,
        elapsed.as_millis(),
        max_outer_visits,
        row_visits
    );
    assert_eq!(row_visits, 51);
    assert_eq!(max_outer_visits, 1);
    assert_eq!(super::rt_array_len(outer), n as i64);
    let first = super::rt_array_get(outer, 0);
    assert!(super::rt_session_heap_end(s));
    assert!(!bsm_p1_live(outer) && !bsm_p1_live(first));
}

/// Baseline for `bsm_p1_adopt_prunes_at_session_nodes`: the same rows and ONE
/// outer array, published the legacy way (no session, promote row + outer).
#[test]
fn bsm_p1_legacy_promote_one_outer_benchmark() {
    let n: usize = std::env::var("BSM_BENCH_N").ok().and_then(|v| v.parse().ok()).unwrap_or(200);
    let outer = super::rt_array_new(0);
    let started = std::time::Instant::now();
    for _ in 0..n {
        assert!(super::rt_transient_array_scope_begin());
        let row = bsm_p1_row(50);
        assert!(super::rt_transient_array_scope_pause());
        assert!(super::rt_array_push(outer, row));
        assert!(super::rt_transient_heap_promote(row));
        assert!(super::rt_transient_heap_promote(outer));
        assert!(super::rt_transient_array_scope_end());
    }
    eprintln!("bsm-bench: pattern=legacy_promote_one_outer n={} wall_ms={}", n, started.elapsed().as_millis());
    assert_eq!(super::rt_array_len(outer), n as i64);
}

#[test]
fn bsm_p1_promote_without_session_unchanged() {
    assert_eq!(super::rt_session_heap_id(), 0);
    assert!(super::rt_transient_array_scope_begin());
    let row = bsm_p1_row(2);
    assert!(super::rt_transient_array_scope_pause());
    assert!(super::rt_transient_heap_promote(row));
    assert!(super::rt_transient_array_scope_end());
    assert_eq!(super::rt_array_len(row), 2);
    assert!(!super::session_heap_owns(row));
}

#[test]
fn bsm_p1_promote_with_session_moves_to_session() {
    let s = super::rt_session_heap_begin();
    assert!(super::rt_transient_array_scope_begin());
    let child = bsm_p1_row(1);
    assert!(super::rt_transient_array_scope_pause());
    // Unowned root holding a module-owned child: promote keeps the FULL walk.
    let root = crate::value::objects::rt_enum_new(1, 0, child);
    assert!(super::rt_transient_heap_promote(root));
    assert!(super::rt_transient_array_scope_end());
    assert!(bsm_p1_live(child) && super::session_heap_owns(child));
    assert!(super::rt_session_heap_end(s));
    assert!(!bsm_p1_live(child));
}

/// Module-surface promote carriers (parse_phase_rss_growth_2026-12-07.md,
/// "Registry freeze"): enum shells built while the scope is PAUSED and a
/// session is live are adopted by the session and outlived the promote that
/// was their only use, pinning a page each. `rt_enum_box_free` frees them
/// right after the promote. The payload stays promoted; a freed shell
/// address reused inside the same share window is walked, not skipped as
/// committed; session end frees each payload once.
#[test]
fn enum_box_free_releases_paused_born_carrier_shells_after_promote() {
    use crate::value::objects::{rt_enum_box_free, rt_enum_new};
    let s = super::rt_session_heap_begin();
    assert!(s != 0);
    assert!(super::rt_transient_array_scope_begin());
    let first = bsm_p1_row(2);
    let second = bsm_p1_row(3);
    assert!(super::rt_transient_array_scope_pause());
    assert!(super::rt_transient_heap_promote_share_begin());

    let shell = rt_enum_new(1, 0, first);
    let carrier = super::rt_array_new(1);
    assert!(super::rt_array_push(carrier, shell));
    assert!(super::session_heap_owns(shell), "paused-born shell is session-owned");
    assert!(super::rt_transient_heap_promote(carrier));
    assert_eq!(rt_enum_box_free(shell), 1);
    super::rt_array_free(carrier);
    assert!(!bsm_p1_live(shell) && !super::session_heap_owns(shell), "shell no longer outlives the promote");
    assert!(!bsm_p1_live(carrier) && !super::session_heap_owns(carrier));
    assert_eq!(rt_enum_box_free(shell), 0, "double free is refused");

    // Same share window: the next carrier may reuse the freed addresses.
    let shell2 = rt_enum_new(1, 0, second);
    let carrier2 = super::rt_array_new(1);
    assert!(super::rt_array_push(carrier2, shell2));
    assert!(super::rt_transient_heap_promote(carrier2));
    assert_eq!(rt_enum_box_free(shell2), 1);
    super::rt_array_free(carrier2);

    assert!(super::rt_transient_heap_promote_share_end());
    assert!(super::rt_transient_array_scope_end());
    assert!(bsm_p1_live(first) && super::rt_array_len(first) == 2, "payload survives the scope");
    assert!(bsm_p1_live(second) && super::rt_array_len(second) == 3, "reused-address carrier payload was walked");
    assert!(super::session_heap_owns(first) && super::session_heap_owns(second));
    assert!(super::rt_session_heap_end(s));
    assert!(!bsm_p1_live(first) && !bsm_p1_live(second));
}

#[test]
fn enum_box_free_refuses_shared_shapes() {
    use crate::value::objects::{rt_enum_box_free, rt_enum_new, rt_enum_payload};
    let fresh = rt_enum_new(0, 0, RuntimeValue::from_int(77));
    assert_eq!(rt_enum_box_free(fresh), 1);
    assert_eq!(rt_enum_box_free(fresh), 0, "double free is refused");
    assert_eq!(rt_enum_box_free(rt_enum_new(1, 1, RuntimeValue::NIL)), 0, "nil payload is refused");
    assert_eq!(rt_enum_box_free(rt_enum_new(0, 0, RuntimeValue::from_bool(true))), 0, "bool payload is refused");
    assert_eq!(rt_enum_box_free(RuntimeValue::from_int(42)), 0, "non-enum is refused");
    assert_eq!(rt_enum_box_free(RuntimeValue::NIL), 0);
    let array = super::rt_array_new(1);
    assert_eq!(rt_enum_box_free(array), 0, "a heap array is not an enum box");
    assert!(bsm_p1_live(array));
    // The box only: the payload stays registered and usable.
    let payload = bsm_p1_row(1);
    let boxed = rt_enum_new(2, 0, payload);
    assert_eq!(rt_enum_payload(boxed).0, payload.0);
    assert_eq!(rt_enum_box_free(boxed), 1);
    assert!(bsm_p1_live(payload) && super::rt_array_len(payload) == 1);
}

/// `rt_enum_box_free` erases through `unregister_heap_ptr_checked_typed`, so
/// the registration check and the header-type check happen under one
/// registry shard lock. The window between its lookup and the erase is not
/// reproducible deterministically; this pins the typed erase itself: an
/// `Enum`-typed erase never removes a registered non-enum, and a real shell
/// is still erased once.
#[test]
fn enum_box_free_erase_is_type_checked() {
    use crate::value::heap::{unregister_heap_ptr_checked_typed, HeapObjectType};
    use crate::value::objects::{rt_enum_box_free, rt_enum_new};
    let array = super::rt_array_new(1);
    assert!(!unregister_heap_ptr_checked_typed(array.as_heap_ptr(), HeapObjectType::Enum));
    assert!(bsm_p1_live(array), "an Enum-typed erase leaves an array registered");
    let shell = rt_enum_new(3, 0, RuntimeValue::from_int(5));
    assert!(!unregister_heap_ptr_checked_typed(shell.as_heap_ptr(), HeapObjectType::Array));
    assert!(bsm_p1_live(shell), "an Array-typed erase leaves an enum registered");
    assert_eq!(rt_enum_box_free(shell), 1);
    assert!(!bsm_p1_live(shell));
    assert_eq!(rt_enum_box_free(shell), 0, "a freed shell is refused");
    super::rt_array_free(array);
}

#[test]
fn bsm_p1_refusals() {
    assert!(!super::rt_session_heap_end(0));
    assert!(!super::rt_session_alloc_begin());
    assert!(!super::rt_session_alloc_end());
    assert!(!super::rt_transient_heap_adopt(RuntimeValue::from_int(1)));
    let s = super::rt_session_heap_begin();
    assert!(s != 0);
    assert_eq!(super::rt_session_heap_begin(), 0);
    assert!(!super::rt_session_heap_end(s + 1));
    assert!(!super::rt_session_alloc_end());
    assert!(!super::rt_transient_heap_adopt(RuntimeValue::from_int(1)));
    assert!(super::rt_transient_array_scope_begin());
    assert!(!super::rt_transient_heap_adopt(RuntimeValue::from_int(1)));
    assert!(!super::rt_session_heap_end(s));
    assert!(super::rt_transient_array_scope_end());
    let foreign = std::thread::spawn(move || super::rt_session_heap_end(s)).join().unwrap();
    assert!(!foreign, "a foreign thread cannot end this thread's session");
    assert!(super::rt_session_heap_end(s));
    assert!(super::rt_transient_array_scope_begin());
    assert_eq!(super::rt_session_heap_begin(), 0);
    assert!(super::rt_transient_array_scope_end());
}

/// `rt_find` is the receiver-polymorphic `find` the type-blind dispatch tables
/// now emit. Two things have to hold at once and they pull in opposite
/// directions, which is why they are asserted together:
///
/// 1. an ARRAY receiver with a callable closure yields the matching ELEMENT
///    (before this symbol existed the type-blind tables sent it to
///    `rt_string_find`, which answered the -1 receiver-mismatch sentinel for
///    every array, match at index 0 included);
/// 2. TEXT keeps its RAW index answer, bit for bit. A fix that bought the array
///    answer by tagging the text one would be a regression, not a fix.
///
/// The predicate call COUNT is asserted too, so an implementation that answers
/// correctly while never invoking the predicate — the exact shape of the
/// `any`/`all` defect — cannot pass.
#[test]
fn rt_find_dispatches_on_receiver_without_changing_text() {
    use super::{rt_array_new, rt_array_push, rt_find, rt_string_find, rt_string_new};
    use crate::value::core::RuntimeValue;
    use std::sync::atomic::{AtomicI64, Ordering};

    static CALLS: AtomicI64 = AtomicI64::new(0);

    extern "C" fn gt1(_c: RuntimeValue, item: RuntimeValue) -> RuntimeValue {
        CALLS.fetch_add(1, Ordering::SeqCst);
        RuntimeValue::from_bool(item.as_int() > 1)
    }
    extern "C" fn gt99(_c: RuntimeValue, item: RuntimeValue) -> RuntimeValue {
        CALLS.fetch_add(1, Ordering::SeqCst);
        RuntimeValue::from_bool(item.as_int() > 99)
    }
    fn closure(f: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue) -> RuntimeValue {
        crate::value::objects::rt_closure_new(f as *const () as *const u8, 0)
    }
    fn array(items: &[i64]) -> RuntimeValue {
        let a = rt_array_new(items.len().max(1) as u64);
        for v in items {
            rt_array_push(a, RuntimeValue::from_int(*v));
        }
        a
    }
    fn text(s: &str) -> RuntimeValue {
        rt_string_new(s.as_ptr(), s.len() as u64)
    }

    let a123 = array(&[1, 2, 3]);

    // Array + closure: the first element greater than 1 is 2, and the predicate
    // is decisive on the SECOND element, so it runs exactly twice — not once.
    CALLS.store(0, Ordering::SeqCst);
    let found = RuntimeValue::from_raw(rt_find(a123, closure(gt1)) as u64);
    assert_eq!(found.as_int(), 2, "array find must return the matching ELEMENT");
    assert_eq!(CALLS.load(Ordering::SeqCst), 2, "predicate must run until decisive");

    // No match: tagged NIL, predicate seen every element.
    CALLS.store(0, Ordering::SeqCst);
    let missing = RuntimeValue::from_raw(rt_find(a123, closure(gt99)) as u64);
    assert!(missing.is_nil(), "array find with no match must be nil");
    assert_eq!(CALLS.load(Ordering::SeqCst), 3, "predicate must see every element");

    // Text: identical to calling rt_string_find directly. These are the values a
    // tagging-based "fix" would have broken.
    let hay = text("hello world");
    assert_eq!(rt_find(hay, text("world")), 6);
    assert_eq!(rt_find(hay, text("world")), rt_string_find(hay, text("world")));
    assert_eq!(rt_find(hay, text("zzz")), -1);
    assert_eq!(rt_find(hay, text("")), 0);

    // Array receiver with a NON-closure argument keeps its exact previous
    // answer rather than silently acquiring a new one.
    assert_eq!(rt_find(a123, text("x")), -1);
    assert_eq!(rt_find(a123, text("x")), rt_string_find(a123, text("x")));
}

/// `rt_reverse` is the `rev` / `reversed` helper: it COPIES and leaves the
/// receiver alone. Every assertion below is correct and is kept.
///
/// What was wrong was the sentence this comment used to open with — that
/// `rt_reverse` "is what the `reverse` METHOD now lowers to". `reverse` and
/// `rev`/`reversed` are NOT synonyms. `interpreter_method/mod.rs` lists
/// `"reverse"` in `MUTATING_METHODS` and deliberately omits `"rev"` and
/// `"reversed"`, so the interpreter writes the result back to the receiver
/// binding for `reverse` alone. The two spellings share ONE arm in
/// `interpreter_method/collections.rs`, which is exactly why reading that arm
/// made them look identical. Measured on the interpreter:
///
/// ```text
/// var a = [1, 2, 3]
/// a.reverse()   # -> [3,2,1] AND a == [3,2,1]
/// a.rev()       # -> [3,2,1] AND a == [1,2,3]
/// ```
///
/// So routing `reverse` here left the receiver unmodified under JIT/native
/// while the interpreter rebound it. `reverse` now lowers to `rt_reverse_mut`
/// (see the test below); this function keeps serving `rev`/`reversed`, which is
/// the contract these assertions actually describe.
#[test]
fn rt_reverse_copies_and_leaves_the_receiver_alone() {
    use super::{rt_array_get, rt_array_len, rt_array_new, rt_array_push, rt_reverse, rt_string_new};
    use crate::value::core::RuntimeValue;

    let a = rt_array_new(3);
    rt_array_push(a, RuntimeValue::from_int(1));
    rt_array_push(a, RuntimeValue::from_int(2));
    rt_array_push(a, RuntimeValue::from_int(3));

    let rev = rt_reverse(a);
    assert_eq!(rt_array_len(rev), 3);
    assert_eq!(rt_array_get(rev, 0).as_int(), 3);
    assert_eq!(rt_array_get(rev, 2).as_int(), 1);

    // The receiver is untouched — the in-place helper would have reversed it.
    assert_eq!(rt_array_get(a, 0).as_int(), 1, "receiver must NOT be mutated");
    assert_eq!(rt_array_get(a, 2).as_int(), 3, "receiver must NOT be mutated");

    // Text receiver reverses by character and yields a new string.
    let s = "abc";
    let rev_text = rt_reverse(rt_string_new(s.as_ptr(), s.len() as u64));
    assert_eq!(super::rt_string_len(rev_text), 3);
}

/// `rt_sort` is what the `sort` METHOD now lowers to.
///
/// Expectations are hand-computed against the interpreter's OBSERVED end-to-end
/// behaviour, not against `interpreter_method/collections.rs` in isolation —
/// reading that arm alone says `sort` copies and leaves the receiver alone,
/// which is WRONG for the language. `interpreter_method/mod.rs` lists `"sort"`
/// in `MUTATING_METHODS` and writes the result back to the receiver binding, so
/// what a program actually sees is:
///
/// ```text
/// var a = [3, 1, 2]
/// val b = a.sort()     // b = [1, 2, 3]  AND  a = [1, 2, 3]
/// ```
///
/// The receiver-is-sorted assertion is therefore the half that a "make it copy
/// like reverse" change gets wrong.
#[test]
fn rt_sort_sorts_in_place_and_returns_the_receiver() {
    use super::{rt_array_get, rt_array_len, rt_array_new, rt_array_push, rt_sort};
    use crate::value::core::RuntimeValue;

    // [3, 1, 2] -> [1, 2, 3], and the RECEIVER is the sorted array.
    let a = rt_array_new(3);
    rt_array_push(a, RuntimeValue::from_int(3));
    rt_array_push(a, RuntimeValue::from_int(1));
    rt_array_push(a, RuntimeValue::from_int(2));

    let sorted = rt_sort(a);
    assert_eq!(rt_array_len(sorted), 3);
    assert_eq!(rt_array_get(sorted, 0).as_int(), 1);
    assert_eq!(rt_array_get(sorted, 1).as_int(), 2);
    assert_eq!(rt_array_get(sorted, 2).as_int(), 3);

    // The receiver IS sorted, matching the interpreter's write-back.
    assert_eq!(rt_array_get(a, 0).as_int(), 1, "receiver must be sorted in place");
    assert_eq!(rt_array_get(a, 1).as_int(), 2, "receiver must be sorted in place");
    assert_eq!(rt_array_get(a, 2).as_int(), 3, "receiver must be sorted in place");

    // Negatives: Int compares by value, so -5 sorts first.
    let n = rt_array_new(3);
    rt_array_push(n, RuntimeValue::from_int(2));
    rt_array_push(n, RuntimeValue::from_int(-5));
    rt_array_push(n, RuntimeValue::from_int(0));
    let ns = rt_sort(n);
    assert_eq!(rt_array_get(ns, 0).as_int(), -5);
    assert_eq!(rt_array_get(ns, 1).as_int(), 0);
    assert_eq!(rt_array_get(ns, 2).as_int(), 2);

    // A TEXT receiver is NOT exercised here on purpose: `rt_sort` refuses it
    // with exit(70), matching the interpreter's hard "method `sort` not found
    // on type `str`". A process-exit cannot be asserted from an in-process
    // unit test without a fork harness; the refusal is covered by the
    // end-to-end probe recorded in the bug doc.
}

/// `rt_reverse_mut` is what the MUTATING `reverse` spelling lowers to: it
/// reverses the ARRAY in place and returns that same array.
///
/// Hand-computed against the interpreter's observed end-to-end behaviour, not
/// against `interpreter_method/collections.rs` in isolation — that arm is
/// shared with `rev`/`reversed` and shows a copy either way. The receiver-IS-
/// reversed assertion is the half that a copying helper gets wrong, and it is
/// the exact divergence this symbol exists to close.
#[test]
fn rt_reverse_mut_reverses_in_place_and_returns_the_receiver() {
    use super::{rt_array_get, rt_array_len, rt_array_new, rt_array_push, rt_reverse_mut};
    use crate::value::core::RuntimeValue;

    // [1, 2, 3] -> [3, 2, 1], and the RECEIVER is the reversed array.
    let a = rt_array_new(3);
    rt_array_push(a, RuntimeValue::from_int(1));
    rt_array_push(a, RuntimeValue::from_int(2));
    rt_array_push(a, RuntimeValue::from_int(3));

    let rev = rt_reverse_mut(a);
    assert_eq!(rt_array_len(rev), 3);
    assert_eq!(rt_array_get(rev, 0).as_int(), 3);
    assert_eq!(rt_array_get(rev, 1).as_int(), 2);
    assert_eq!(rt_array_get(rev, 2).as_int(), 1);

    // The receiver IS reversed, matching the interpreter's write-back.
    assert_eq!(rt_array_get(a, 0).as_int(), 3, "receiver must be reversed in place");
    assert_eq!(rt_array_get(a, 1).as_int(), 2, "receiver must be reversed in place");
    assert_eq!(rt_array_get(a, 2).as_int(), 1, "receiver must be reversed in place");

    // Odd length keeps the middle element fixed; even length has no middle.
    let b = rt_array_new(2);
    rt_array_push(b, RuntimeValue::from_int(7));
    rt_array_push(b, RuntimeValue::from_int(8));
    rt_reverse_mut(b);
    assert_eq!(rt_array_get(b, 0).as_int(), 8);
    assert_eq!(rt_array_get(b, 1).as_int(), 7);

    // Empty array is a no-op, not a crash.
    let e = rt_array_new(0);
    assert_eq!(rt_array_len(rt_reverse_mut(e)), 0);
}

/// Build a text `RuntimeValue` from a `&str`, for the mutator tests below.
#[cfg(test)]
fn text_value(s: &str) -> crate::value::core::RuntimeValue {
    super::rt_string_new(s.as_ptr(), s.len() as u64)
}

/// Assert a text `RuntimeValue` equals an expected `&str`.
#[cfg(test)]
fn assert_text_eq(actual: crate::value::core::RuntimeValue, expected: &str, what: &str) {
    assert_eq!(
        super::rt_string_eq(actual, text_value(expected)),
        1,
        "{what}: expected {expected:?}"
    );
}

/// `rt_push` is what the type-blind `push` / `append` now lowers to.
///
/// Expectations are HAND-COMPUTED from the language's documented rules, not
/// from cross-engine agreement (the two engines disagreed here, and both were
/// wrong in different ways). The rule for text is stated in
/// `interpreter_method/mod.rs`: "Strings in Simple are value types with NO
/// mutating methods — every 'mutating' string op returns a new string", and
/// `interpreter_method/string.rs`'s own `push` arm has always implemented it
/// ("Returns a new string with the character appended (strings are
/// immutable)").
///
/// ```text
/// var t = "abc"
/// val r = t.push("d")   // r == "abcd"  AND  t == "abc"     (text: value type)
/// var a = [1, 2]
/// val b = a.push(3)     // b == [1,2,3] AND  a == [1,2,3]   (array: in place)
/// ```
///
/// Before the split, the text row measured `r == 0` on the JIT (because
/// `rt_array_push` fails closed to `false` on a text receiver) and
/// `t == "abcd"` on the interpreter (because its generic write-back rebound
/// the receiver). Both halves are covered below.
#[test]
fn rt_push_appends_to_arrays_in_place_and_copies_text() {
    use super::{rt_array_get, rt_array_len, rt_array_new, rt_array_push, rt_push};
    use crate::value::core::RuntimeValue;

    // Array: mutated in place, and the expression IS that array.
    let a = rt_array_new(2);
    rt_array_push(a, RuntimeValue::from_int(1));
    rt_array_push(a, RuntimeValue::from_int(2));
    let r = rt_push(a, RuntimeValue::from_int(3));
    assert_eq!(rt_array_len(r), 3);
    assert_eq!(rt_array_get(r, 2).as_int(), 3);
    assert_eq!(rt_array_len(a), 3, "array receiver must be mutated in place");
    assert_eq!(rt_array_get(a, 2).as_int(), 3);

    // Text: a NEW text, and the receiver is untouched.
    let t = text_value("abc");
    assert_text_eq(rt_push(t, text_value("d")), "abcd", "push on text returns a new text");
    assert_text_eq(t, "abc", "text receiver must NOT be mutated");

    // Empty text is a plain base case, not a special one.
    assert_text_eq(rt_push(text_value(""), text_value("x")), "x", "push onto empty text");
}

/// `rt_pop` is what the type-blind `pop` now lowers to.
///
/// The return shape is the ELEMENT / CHARACTER, never an `Option`. That is
/// hand-computed from the array contract measured on BOTH engines
/// (`[1, 2, 3].pop()` is `3`, not `Some(3)`); the interpreter's text arm was
/// the only `pop` in the language that wrapped, and no compiled lane could
/// express that wrapping. Text does not mutate.
///
/// ```text
/// var t = "abc"
/// val r = t.pop()   // r == "c"  AND  t == "abc"
/// var a = [1, 2]
/// val b = a.pop()   // b == 2    AND  a == [1]
/// ```
#[test]
fn rt_pop_removes_from_arrays_and_peeks_text() {
    use super::{rt_array_get, rt_array_len, rt_array_new, rt_array_push, rt_pop};
    use crate::value::core::RuntimeValue;

    // Array: the popped ELEMENT, receiver shortened.
    let a = rt_array_new(2);
    rt_array_push(a, RuntimeValue::from_int(1));
    rt_array_push(a, RuntimeValue::from_int(2));
    assert_eq!(rt_pop(a).as_int(), 2);
    assert_eq!(rt_array_len(a), 1, "array receiver must lose its last element");
    assert_eq!(rt_array_get(a, 0).as_int(), 1);

    // Text: the last CHARACTER, receiver untouched.
    let t = text_value("abc");
    assert_text_eq(rt_pop(t), "c", "pop on text yields the last character");
    assert_text_eq(t, "abc", "text receiver must NOT be mutated");

    // Empty text has no last character; the empty text is unambiguous here
    // because no real character is ever the empty text.
    assert_text_eq(rt_pop(text_value("")), "", "pop on empty text");
}

/// `rt_clear` is what the type-blind `clear` now lowers to.
///
/// ```text
/// var t = "abc"
/// val r = t.clear()   // r == ""  AND  t == "abc"
/// var a = [1, 2]
/// val b = a.clear()   // b == []  AND  a == []
/// ```
///
/// The text row is the one that used to hand back a plausible-but-wrong value:
/// `clear` sat in the codegen `in_place` set that substitutes the receiver vreg
/// for the call result, and `rt_array_clear` returned `false` on text, so the
/// expression evaluated to the UNCLEARED `"abc"`.
#[test]
fn rt_clear_empties_arrays_in_place_and_copies_text() {
    use super::{rt_array_len, rt_array_new, rt_array_push, rt_clear};
    use crate::value::core::RuntimeValue;

    // Array: emptied in place, and the expression IS that array.
    let a = rt_array_new(2);
    rt_array_push(a, RuntimeValue::from_int(1));
    rt_array_push(a, RuntimeValue::from_int(2));
    assert_eq!(rt_array_len(rt_clear(a)), 0);
    assert_eq!(rt_array_len(a), 0, "array receiver must be emptied in place");

    // Text: the empty text, receiver untouched.
    let t = text_value("abc");
    assert_text_eq(rt_clear(t), "", "clear on text yields the empty text");
    assert_text_eq(t, "abc", "text receiver must NOT be mutated");
}

#[test]
fn test_rt_heap_ref_registered_accepts_live_collection_objects() {
    use crate::value::objects::rt_heap_ref_registered;
    let arr = rt_array_new(4);
    assert_eq!(rt_heap_ref_registered(arr), 1, "live array must pass the liveness probe");
    let s = collections::rt_string_new(b"hello".as_ptr(), 5);
    assert_eq!(rt_heap_ref_registered(s), 1, "live string must pass");
    let d = rt_dict_new(4);
    assert_eq!(rt_heap_ref_registered(d), 1, "live dict must pass");
    // The v19 wild span word is NOT heap-tagged: as a by-value copy it
    // passes by construction. A TAGGED value is accepted when registered;
    // unregistered tagged values (raw AOT struct blocks) also pass -- they
    // are indistinguishable from garbage without allocator tracking (v21).
    // What must NEVER pass is nil / zero-page.
    assert_eq!(rt_heap_ref_registered(RuntimeValue(0x4fb177cf04577128u64)), 1,
        "untagged by-value copy passes the node probe");
    assert_eq!(rt_heap_ref_registered(RuntimeValue(0x999u64)), 0,
        "zero-page tagged value is refused");
}

/// The hoisted-loop `[u8]` read: one layout check, then a pointer whose bit 0
/// says slot layout. Bug: jit_hoisted_u8_data_ptr_ignores_slot_layout_2026-10-19.
#[test]
fn hoisted_u8_read_follows_the_layout_tag() {
    let packed = rt_byte_array_new(4);
    let slot = rt_array_new(4);
    for v in [7i64, 9] {
        assert!(rt_typed_bytes_u8_push(packed, v));
        assert!(rt_array_push(slot, RuntimeValue::from_int(v)));
    }
    assert_eq!(rt_array_is_byte_packed(packed), 1);
    assert_eq!(rt_array_is_byte_packed(slot), 0);
    assert_eq!(rt_typed_bytes_u8_data_at(rt_array_data_ptr(packed), 1), 9);
    assert_eq!(rt_typed_bytes_u8_data_at(rt_array_data_ptr(slot) | 1, 1), 9);
    rt_array_free(packed);
    rt_array_free(slot);
}

/// Contract behind the bit-0 layout tag: packed byte buffers stay 8-aligned
/// across creation and growth (realloc keeps the helper's layout).
#[test]
fn packed_byte_data_pointers_are_8_aligned() {
    for cap in [1u64, 3, 7, 9, 31] {
        let array = rt_byte_array_new(cap);
        assert_eq!(rt_array_data_ptr(array) % 8, 0, "cap {cap}");
        for v in 0..200i64 {
            assert!(rt_typed_bytes_u8_push(array, v & 0xff));
            assert_eq!(rt_array_data_ptr(array) % 8, 0, "cap {cap} after {v} pushes");
        }
        rt_array_free(array);
    }
}

/// Packed `[u8]` / `[u64]` arrays hold RAW 1-byte / 8-byte elements. These
/// generic operations used to view them through `as_slice()` (8-byte tagged
/// slots): reading a `[u8]` ran past its buffer, `reverse` wrote past it (the
/// JIT then crashed or printed foreign bytes), and words were misread as
/// tagged values. Every expected value is pinned numerically against the raw
/// buffer, so a byte-order dependent read or write would also fail here.
/// Bug: doc/08_tracking/bug/runtime_array_hardening_2026-10-19.md
mod packed_array_hardening {
    use super::super::*;
    use crate::value::sffi::rt_value_eq;
    use crate::value::{rt_dict_contains, rt_dict_new, rt_dict_set};

    const BIG: i64 = (1i64 << 60) + 5;
    const BIGGER: i64 = 1i64 << 61;

    fn bytes(values: &[u8]) -> RuntimeValue {
        let arr = rt_byte_array_new(values.len().max(1) as u64);
        for &v in values {
            assert!(rt_typed_bytes_u8_push(arr, v as i64));
        }
        arr
    }

    fn words(values: &[u64]) -> RuntimeValue {
        let arr = rt_array_new_with_cap_u64(values.len().max(1) as i64);
        for &v in values {
            assert!(rt_typed_words_u64_push(arr, v as i64));
        }
        arr
    }

    fn byte_values(arr: RuntimeValue) -> Vec<i64> {
        (0..rt_array_len(arr)).map(|i| rt_array_get(arr, i).as_int()).collect()
    }

    fn text(v: RuntimeValue) -> String {
        let len = rt_string_len(v) as usize;
        let data = rt_string_data(v);
        unsafe { String::from_utf8_lossy(std::slice::from_raw_parts(data, len)).into_owned() }
    }

    #[test]
    fn reverse_reversed_sorted_keep_packed_elements() {
        let a = bytes(&[1, 2, 3, 200]);
        let r = rt_array_reversed(a);
        assert_eq!(byte_values(r), vec![200, 3, 2, 1]);
        assert_eq!(byte_values(a), vec![1, 2, 3, 200]);
        assert!(rt_array_reverse(a));
        assert_eq!(byte_values(a), vec![200, 3, 2, 1]);
        let s = rt_array_sorted(bytes(&[56, 7, 8, 0, 255, 64]));
        assert_eq!(byte_values(s), vec![0, 7, 8, 56, 64, 255]);
        let w = words(&[5, u64::MAX, 40]);
        assert!(rt_array_reverse(w));
        assert_eq!(rt_typed_words_u64_at(w, 0), 40);
        assert_eq!(rt_typed_words_u64_at(w, 1), -1);
        assert_eq!(rt_typed_words_u64_at(w, 2), 5);
        let ws = rt_array_sorted(w);
        assert_eq!(rt_typed_words_u64_at(ws, 2), -1);
        assert_eq!(rt_typed_words_u64_at(ws, 0), 5);
    }

    #[test]
    fn packed_max_min_sum_index_join() {
        let a = bytes(&[56, 7, 8, 0, 255, 64]);
        assert_eq!(rt_array_max(a).as_int(), 255);
        assert_eq!(rt_array_min(a).as_int(), 0);
        assert_eq!(rt_array_sum(bytes(&[56, 8, 255])).as_int(), 319);
        assert_eq!(rt_array_index_of(a, RuntimeValue::from_int(8)), 2);
        assert_eq!(rt_array_last_index_of(a, RuntimeValue::from_int(255)), 4);
        assert_eq!(rt_array_count(a, RuntimeValue::from_int(64)), 1);
        assert_eq!(rt_contains(a, RuntimeValue::from_int(255)), 1);
        assert_eq!(rt_contains(a, RuntimeValue::from_int(256)), 0);
        assert_eq!(rt_contains(a, RuntimeValue::from_int(-1)), 0);
        assert_eq!(rt_array_all_truthy(a), 0);
        assert_eq!(rt_array_any_truthy(a), 1);
        let wide = words(&[5, BIG as u64, u64::MAX]);
        assert_eq!(rt_array_index_of(wide, RuntimeValue::from_int(BIG)), 1);
        assert_eq!(rt_array_index_of(wide, RuntimeValue::from_u64(BIG as u64)), 1);
        assert_eq!(rt_array_index_of(wide, RuntimeValue::from_int(-1)), 2);
        assert_eq!(rt_contains(wide, RuntimeValue::from_int(6)), 0);
        assert_eq!(rt_array_sum(words(&[BIG as u64, 5])).as_int(), BIG + 5);
        assert_eq!(text(rt_array_join(bytes(&[65, 66, 67]), rt_string_new(",".as_ptr(), 1))), "65,66,67");
        let w = words(&[BIG as u64, BIGGER as u64, 5]);
        assert_eq!(rt_array_max(w).as_int(), BIGGER);
        assert_eq!(rt_array_min(w).as_int(), 5);
        assert_eq!(u64_bits(rt_array_max(words(&[5, u64::MAX]))), u64::MAX);
        // generic arrays holding wide (heap-boxed) ints order by value too
        let g = rt_array_new(3);
        for v in [BIGGER, 5, BIG] {
            assert!(rt_array_push(g, RuntimeValue::from_int(v)));
        }
        assert_eq!(rt_array_max(g).as_int(), BIGGER);
        assert_eq!(rt_array_min(g).as_int(), 5);
    }

    fn u64_bits(v: RuntimeValue) -> u64 {
        v.as_int() as u64
    }

    #[test]
    fn wide_ints_compare_and_hash_by_value() {
        let a = RuntimeValue::from_int(BIG);
        let b = RuntimeValue::from_int(BIG);
        assert_ne!(a.to_raw(), b.to_raw());
        assert_eq!(rt_value_eq(a, b), 1);
        assert_eq!(rt_value_eq(a, RuntimeValue::from_u64(BIG as u64)), 1);
        assert_eq!(rt_value_eq(RuntimeValue::from_u64(BIG as u64), a), 1);
        assert_eq!(rt_value_eq(RuntimeValue::from_int(-BIG), RuntimeValue::from_u64((-BIG) as u64)), 0);
        let d = rt_dict_new(4);
        assert!(rt_dict_set(d, a, RuntimeValue::from_int(1)));
        assert!(rt_dict_contains(d, b));
        assert!(rt_dict_contains(d, RuntimeValue::from_u64(BIG as u64)));
        assert!(!rt_dict_contains(d, RuntimeValue::from_int(BIGGER)));
    }
}

/// `[i64]` lane: a wide store packs the tagged array in place (no heap box per
/// store); every consumer that does not understand the packed layout sees the
/// same values through an automatic unpack.
#[cfg(not(windows))] // the lane never packs on Windows
mod typed_i64_lane_tests {
    use super::*;
    use crate::value::collections::RuntimeArray;
    use crate::value::heap::{get_typed_ptr_packed, HeapObjectType};
    use crate::value::{rt_typed_words_i64_at, rt_typed_words_i64_push, rt_typed_words_i64_set};

    const WIDE: i64 = 8_070_450_532_247_928_832;

    /// The user-threads switch is process-global; serialise the tests that
    /// depend on packing so the one that flips it cannot race the others.
    static LANE: std::sync::Mutex<()> = std::sync::Mutex::new(());

    fn lane() -> std::sync::MutexGuard<'static, ()> {
        let guard = LANE.lock().unwrap_or_else(|e| e.into_inner());
        crate::value::collections::honor_spawn_note_for_test();
        crate::value::collections::reset_user_threads_started_for_test();
        guard
    }

    fn packed(array: RuntimeValue) -> bool {
        let ptr = get_typed_ptr_packed::<RuntimeArray>(array, HeapObjectType::Array).expect("array");
        unsafe { (*ptr).is_u64_packed() && (*ptr).is_lazy_words() }
    }

    fn repeat_zero(n: i64) -> RuntimeValue {
        super::super::rt_array_repeat(RuntimeValue::from_int(0), n)
    }

    #[test]
    fn narrow_stores_keep_the_tagged_layout() {
        let _lane = lane();
        let a = repeat_zero(4);
        for (i, v) in [7_i64, -5, (1 << 60) - 1, -(1 << 60)].into_iter().enumerate() {
            assert!(rt_typed_words_i64_set(a, i as i64, v));
        }
        assert!(!packed(a));
        assert_eq!(rt_typed_words_i64_at(a, 2), (1 << 60) - 1);
        assert_eq!(rt_typed_words_i64_at(a, 3), -(1 << 60));
    }

    #[test]
    fn first_wide_store_packs_in_place_and_keeps_every_value() {
        let _lane = lane();
        let a = repeat_zero(6);
        assert!(rt_typed_words_i64_set(a, 0, -3));
        assert!(rt_typed_words_i64_set(a, 1, 1 << 60));
        assert!(packed(a));
        assert!(rt_typed_words_i64_set(a, 2, -(1 << 60) - 1));
        assert!(rt_typed_words_i64_set(a, 3, i64::MAX));
        assert!(rt_typed_words_i64_set(a, 4, i64::MIN));
        assert!(rt_typed_words_i64_set(a, -1, 9));
        let want = [-3, 1 << 60, -(1 << 60) - 1, i64::MAX, i64::MIN, 9];
        for (i, w) in want.iter().enumerate() {
            assert_eq!(rt_typed_words_i64_at(a, i as i64), *w, "slot {i}");
            // the generic reader re-tags (boxing the wide ones) and agrees
            assert_eq!(rt_array_get(a, i as i64).as_int(), *w, "generic slot {i}");
        }
        assert!(!rt_typed_words_i64_set(a, 6, 1));
    }

    #[test]
    fn overwrite_loop_allocates_no_heap_box_per_store() {
        let _lane = lane();
        let a = repeat_zero(64);
        assert!(rt_typed_words_i64_set(a, 0, WIDE));
        let boxes = || crate::value::heap::rt_heap_live_count_by_kind(HeapObjectType::Int as i64);
        // control: the counter does see a heap box, so the equality below is not vacuous
        let control = boxes();
        let _boxed = RuntimeValue::from_int(WIDE + 7);
        assert!(boxes() > control, "from_int of a wide value must register a heap box");
        let before = boxes();
        for n in 0..20_000_i64 {
            assert!(rt_typed_words_i64_set(a, n & 63, WIDE + n));
        }
        // other tests run in parallel and share the registry, so allow slack;
        // the boxing path this guards would add 20_000 here
        assert!(boxes() < before + 10_000, "a wide store into a packed array must not box");
        assert_eq!(rt_typed_words_i64_at(a, 3), WIDE + 19_971);
    }

    #[test]
    fn wide_push_packs_and_grows() {
        let _lane = lane();
        let a = rt_array_new(0);
        for n in 0..1000_i64 {
            assert!(rt_typed_words_i64_push(a, -WIDE - n));
        }
        assert!(packed(a));
        assert_eq!(rt_array_len(a), 1000);
        assert_eq!(rt_typed_words_i64_at(a, 0), -WIDE);
        assert_eq!(rt_typed_words_i64_at(a, 999), -WIDE - 999);
        // len / clone-style readers keep it packed
        assert!(packed(a));
    }

    #[test]
    fn signed_order_survives_sort_min_max_and_copies() {
        let _lane = lane();
        let a = repeat_zero(5);
        for (i, v) in [WIDE, -WIDE, -1, 5, 1 << 60].into_iter().enumerate() {
            assert!(rt_typed_words_i64_set(a, i as i64, v));
        }
        let copy = rt_array_copy(a);
        assert!(packed(copy), "a copy of a packed [i64] stays signed-aware");
        let joined = rt_array_concat(a, copy);
        assert!(packed(joined));
        assert!(rt_array_sort(copy));
        let sorted: Vec<i64> = (0..5).map(|i| rt_typed_words_i64_at(copy, i)).collect();
        assert_eq!(sorted, vec![-WIDE, -1, 5, 1 << 60, WIDE]);
        // the original is untouched and still packed
        assert_eq!(rt_typed_words_i64_at(a, 0), WIDE);
        // min/max understand the packed layout and answer signed without unpacking
        assert_eq!(rt_array_max(a).as_int(), WIDE);
        assert_eq!(rt_array_min(a).as_int(), -WIDE);
        assert!(packed(a));
        // a consumer that does not (extend reads its source as tagged slots)
        // unpacks back to the tagged layout, values intact
        let sink = rt_array_new(8);
        assert!(rt_array_extend_i64(sink, a, 5));
        assert_eq!(rt_array_get(sink, 1).as_int(), -WIDE);
        assert!(!packed(a));
        assert_eq!(rt_typed_words_i64_at(a, 1), -WIDE);
        // and the lane keeps working on the unpacked array (without re-packing it)
        assert!(rt_typed_words_i64_set(a, 1, WIDE - 1));
        assert_eq!(rt_typed_words_i64_at(a, 1), WIDE - 1);
    }

    #[test]
    fn array_with_non_integer_slot_is_never_packed() {
        let _lane = lane();
        let a = rt_array_new(2);
        assert!(rt_array_push(a, RuntimeValue::from_int(1)));
        assert!(rt_array_push(a, RuntimeValue::from_float(1.5)));
        assert!(rt_typed_words_i64_set(a, 0, WIDE));
        assert!(!packed(a));
        assert_eq!(rt_typed_words_i64_at(a, 0), WIDE);
    }

    fn tagged_copy_of(values: &[i64]) -> RuntimeValue {
        let a = rt_array_new(values.len() as u64);
        for v in values {
            assert!(rt_array_push(a, RuntimeValue::from_int(*v)));
        }
        a
    }

    fn packed_of(values: &[i64]) -> RuntimeValue {
        let a = repeat_zero(values.len() as i64);
        for (i, v) in values.iter().enumerate() {
            assert!(rt_typed_words_i64_set(a, i as i64, *v));
        }
        a
    }

    #[test]
    fn packed_and_tagged_arrays_with_the_same_values_are_equal_and_hash_alike() {
        let _lane = lane();
        let values = [WIDE, -3, 1 << 60, i64::MIN, 12];
        let packed_a = packed_of(&values);
        let tagged = tagged_copy_of(&values);
        assert!(packed(packed_a));
        assert_eq!(crate::value::rt_value_eq(packed_a, tagged), 1);
        assert_eq!(crate::value::rt_value_eq(tagged, packed_a), 1);
        assert_eq!(
            crate::value::sffi::equality::value_hash(packed_a),
            crate::value::sffi::equality::value_hash(tagged),
            "equal arrays must hash equal"
        );
        let other = packed_of(&[WIDE, -3, 1 << 60, i64::MIN, 13]);
        assert_eq!(crate::value::rt_value_eq(packed_a, other), 0);
        assert!(packed(packed_a), "equality / hashing must not unpack");
    }

    #[test]
    fn write_span_from_packed_i64_into_tagged_keeps_negative_words() {
        let _lane = lane();
        let src = packed_of(&[-3, WIDE, -WIDE, 5]);
        let dst = tagged_copy_of(&[0, 0, 0, 0]);
        assert_eq!(super::super::rt_array_write_span(dst, src, 0, 0, 4), 4);
        let got: Vec<i64> = (0..4).map(|i| rt_array_get(dst, i).as_int()).collect();
        assert_eq!(got, vec![-3, WIDE, -WIDE, 5]);
        assert_eq!(rt_typed_words_i64_at(dst, 0), -3);
    }

    #[test]
    fn min_max_clear_free_and_length_keep_a_packed_array_packed() {
        let _lane = lane();
        let a = packed_of(&[WIDE, -WIDE, 5]);
        assert_eq!(rt_array_len(a), 3);
        assert_eq!(rt_array_max(a).as_int(), WIDE);
        assert_eq!(rt_array_min(a).as_int(), -WIDE);
        assert!(packed(a));
        assert_eq!(super::super::rt_array_is_byte_packed(a), 0);
        assert!(packed(a));
        assert!(rt_array_clear(a));
        assert_eq!(rt_array_len(a), 0);
        assert!(rt_typed_words_i64_push(a, -WIDE));
        assert_eq!(rt_typed_words_i64_at(a, 0), -WIDE);
        rt_array_free(a);
    }

    #[test]
    fn an_array_unpacked_by_a_generic_consumer_is_not_packed_again() {
        let _lane = lane();
        let a = packed_of(&[WIDE, 2, 3]);
        assert!(packed(a));
        // A consumer that is not packed-aware goes through get_typed_ptr and
        // unpacks (rt_array_extend_i64 reads its source as tagged slots).
        let sink = rt_array_new(4);
        assert!(rt_array_extend_i64(sink, a, 3));
        assert_eq!(rt_array_get(sink, 0).as_int(), WIDE);
        assert!(!packed(a));
        assert!(rt_typed_words_i64_set(a, 1, -WIDE));
        assert!(!packed(a), "a store loop must not re-box the whole array every iteration");
        assert_eq!(rt_typed_words_i64_at(a, 1), -WIDE);
        assert_eq!(rt_typed_words_i64_at(a, 0), WIDE);
    }

    #[test]
    fn starting_user_threads_unpacks_every_packed_array_and_stops_packing() {
        let _lane = lane();
        let a = packed_of(&[WIDE, -WIDE, 5]);
        assert!(packed(a));
        crate::value::note_user_threads_started();
        assert!(!packed(a), "no array may keep a packed layout once threads can share it");
        assert_eq!(
            (0..3).map(|i| rt_typed_words_i64_at(a, i)).collect::<Vec<_>>(),
            vec![WIDE, -WIDE, 5]
        );
        // from here a wide store stays on the tagged layout and is still right
        let b = repeat_zero(4);
        assert!(rt_typed_words_i64_set(b, 2, WIDE));
        assert!(!packed(b));
        assert_eq!(rt_typed_words_i64_at(b, 2), WIDE);
        assert!(rt_typed_words_i64_push(b, -WIDE));
        assert!(!packed(b));
        assert_eq!(rt_typed_words_i64_at(b, 4), -WIDE);
        crate::value::collections::reset_user_threads_started_for_test();
    }

    #[test]
    fn spawn_entry_points_switch_packing_off() {
        let _lane = lane();
        for entry in 0..2 {
            crate::value::collections::reset_user_threads_started_for_test();
            let a = packed_of(&[WIDE, -WIDE]);
            assert!(packed(a));
            // a null closure is rejected, but only after the hook has run
            match entry {
                0 => {
                    crate::executor::rt_thread_spawn_isolated(0, RuntimeValue::NIL);
                }
                _ => {
                    crate::value::collections::simple_note_user_threads_started(); // C pool / pthread path
                }
            }
            assert!(!packed(a), "entry {entry} must unpack and disable packing");
        }
        crate::value::collections::reset_user_threads_started_for_test();
    }

    #[test]
    fn spawn_notes_from_unrelated_threads_do_not_unpack_or_disable_the_lane() {
        let _lane = lane();
        let a = packed_of(&[WIDE, 1]);
        assert!(packed(a));
        // what an executor/actor test on another thread does
        std::thread::spawn(crate::value::collections::note_user_threads_started)
            .join()
            .unwrap();
        assert!(packed(a), "a non-opted-in thread must not flip the process-global switch");
        crate::value::collections::reset_user_threads_started_for_test();
    }

    #[test]
    fn wide_integer_stores_through_generic_writers_stay_packed() {
        let _lane = lane();
        let a = packed_of(&[WIDE, 1]);
        let wide = RuntimeValue::from_int_unscoped(i64::MIN);
        assert!(super::super::rt_array_set(a, 1, wide));
        assert!(super::super::rt_array_push_grow(a, RuntimeValue::from_int_unscoped(i64::MAX)));
        assert!(packed(a));
        assert_eq!(rt_typed_words_i64_at(a, 1), i64::MIN);
        assert_eq!(rt_typed_words_i64_at(a, 2), i64::MAX);
        crate::value::collections::reset_user_threads_started_for_test();
    }

    #[test]
    fn generic_writers_keep_non_integer_values_in_a_packed_array() {
        let _lane = lane();
        let a = packed_of(&[WIDE, 1, 2]);
        assert!(packed(a));
        assert!(super::super::rt_array_set(a, 1, RuntimeValue::NIL));
        assert!(super::super::rt_array_get(a, 1).is_nil(), "set nil");
        assert!(super::super::rt_array_set(a, 2, RuntimeValue::from_float(1.5)));
        assert_eq!(super::super::rt_array_get(a, 2).as_float(), 1.5, "set float");
        assert!(super::super::rt_array_push_grow(a, RuntimeValue::from_float(2.5)));
        assert_eq!(super::super::rt_array_get(a, 3).as_float(), 2.5, "push_grow float");
        assert!(super::super::rt_array_push(a, RuntimeValue::NIL));
        assert!(super::super::rt_array_get(a, 4).is_nil(), "push nil");
        assert_eq!(rt_typed_words_i64_at(a, 0), WIDE);
        crate::value::collections::reset_user_threads_started_for_test();
    }
}

#[test]
fn test_array_insert_in_place() {
    use super::rt_array_insert;
    let array = rt_array_new(0);
    rt_array_push(array, RuntimeValue::from_int(1));
    rt_array_push(array, RuntimeValue::from_int(3));
    assert!(rt_array_insert(array, 1, RuntimeValue::from_int(2)));
    assert!(rt_array_insert(array, 0, RuntimeValue::from_int(0)));
    assert!(rt_array_insert(array, 4, RuntimeValue::from_int(4)));
    assert_eq!(rt_array_len(array), 5);
    for i in 0..5 {
        assert_eq!(rt_array_get(array, i).as_int(), i);
    }
    assert!(!rt_array_insert(array, 6, RuntimeValue::from_int(9)));
    assert!(!rt_array_insert(array, -1, RuntimeValue::from_int(9)));
    assert_eq!(rt_array_len(array), 5);
    assert!(!rt_array_insert(RuntimeValue::NIL, 0, RuntimeValue::from_int(9)));
}

/// Large module scratch retirement must preserve the surrounding session and
/// promoted values; allocator trimming must never replace ownership checks.
#[test]
fn module_scope_large_reclaim_preserves_session_and_promoted_roots() {
    let unrelated = super::rt_array_new(4);
    assert!(super::rt_array_push(unrelated, RuntimeValue::from_int(91)));
    let session = super::rt_session_heap_begin();
    assert_ne!(session, 0);
    let session_root = bsm_p1_row(8);
    assert!(super::rt_transient_array_scope_begin());
    let promoted = bsm_p1_row(16);
    for _ in 0..4096 { let _ = super::rt_array_new(1024); }
    assert!(super::rt_transient_array_scope_pause());
    assert!(super::rt_transient_heap_promote(promoted));
    assert!(super::rt_transient_array_scope_end());
    assert!(!super::rt_transient_array_scope_end());
    assert_eq!(super::rt_session_heap_id(), session);
    assert!(bsm_p1_live(session_root));
    assert!(bsm_p1_live(promoted));
    assert_eq!(super::rt_array_get(unrelated, 0), RuntimeValue::from_int(91));
    assert!(super::rt_session_heap_end(session));
    assert!(!bsm_p1_live(session_root));
    assert!(!bsm_p1_live(promoted));
    assert!(bsm_p1_live(unrelated));
    super::rt_array_free(unrelated);
}

// ADR-005: `s[i]` index policy shared with the interpreter.
#[test]
fn string_index_checked_matches_interpreter_policy() {
    use crate::value::collections::string_index_checked;
    let s = rt_string_new("72é".as_ptr(), "72é".len() as u64);
    let text_of = |v: RuntimeValue| {
        let n = rt_string_len(v) as usize;
        let p = rt_string_data(v);
        String::from_utf8(unsafe { std::slice::from_raw_parts(p, n) }.to_vec()).unwrap()
    };
    assert_eq!(text_of(string_index_checked(s, 0).unwrap()), "7");
    assert_eq!(text_of(string_index_checked(s, 2).unwrap()), "é");
    assert_eq!(text_of(string_index_checked(s, -1).unwrap()), "é");
    assert_eq!(text_of(string_index_checked(s, -3).unwrap()), "7");
    // Out of range in code points, even though index 3 < byte length 4.
    assert!(string_index_checked(s, 3).is_none());
    assert!(string_index_checked(s, 99).is_none());
    assert!(string_index_checked(s, -4).is_none());
    let empty = rt_string_new("".as_ptr(), 0);
    assert!(string_index_checked(empty, 0).is_none());
    // ASCII fast path (memoized flag): same answers as the code-point walk.
    let ascii = rt_string_new("abc".as_ptr(), 3);
    assert_eq!(text_of(string_index_checked(ascii, 0).unwrap()), "a");
    assert_eq!(text_of(string_index_checked(ascii, 2).unwrap()), "c");
    assert_eq!(text_of(string_index_checked(ascii, -1).unwrap()), "c");
    assert_eq!(text_of(string_index_checked(ascii, -3).unwrap()), "a");
    assert!(string_index_checked(ascii, 3).is_none());
    assert!(string_index_checked(ascii, -4).is_none());
}

// ADR-005: `to_digit` on a one-char text is Some(digit) or None, never 0.
#[test]
fn string_to_digit_is_option_not_silent_zero() {
    use crate::value::collections::rt_string_to_digit;
    let opt = |s: &str| rt_string_to_digit(rt_string_new(s.as_ptr(), s.len() as u64));
    let payload = |v: RuntimeValue| {
        let e = v.as_heap_ptr() as *const crate::value::objects::RuntimeEnum;
        unsafe { ((*e).discriminant, (*e).payload) }
    };
    let none = payload(crate::value::objects::rt_option_none()).0;
    let (d7, p7) = payload(opt("7"));
    assert_ne!(d7, none);
    assert_eq!(p7.as_int(), 7);
    assert_eq!(payload(opt("0")).1.as_int(), 0);
    assert_ne!(payload(opt("0")).0, none);
    for bad in ["a", "", "72", "é"] {
        assert_eq!(payload(opt(bad)).0, none, "{bad:?}");
    }
}

fn split_limit_parts(s: &str, sep: &str, limit: i64) -> Vec<String> {
    let result = collections::rt_string_split_limit(text_value(s), text_value(sep), limit);
    (0..rt_array_len(result)).map(|i| text_at(result, i)).collect()
}

/// `text.split(sep, limit)` on the JIT: at most `limit` parts, remainder kept,
/// `limit <= 0` unbounded. An empty separator splits on codepoints, matching
/// the interpreter's bounded arm (interpreter_method/string.rs "split"). Before
/// the fix the empty-separator arm sliced single BYTES and aborted the process
/// ("not a char boundary" inside an `extern "C"` fn) on any multibyte text.
/// doc/08_tracking/bug/text_split_limit_ignored_2026-07-20.md
#[test]
fn test_string_split_limit_matches_interpreter_bounded_split() {
    assert_eq!(split_limit_parts("a:b:c", ":", 2), ["a", "b:c"]);
    assert_eq!(split_limit_parts("a:b:c", ":", 1), ["a:b:c"]);
    assert_eq!(split_limit_parts("a:b:c", ":", 10), ["a", "b", "c"]);
    assert_eq!(split_limit_parts("a:b:c", ":", 0), ["a", "b", "c"]);
    assert_eq!(split_limit_parts("a:b:c", ":", -1), ["a", "b", "c"]);
    assert_eq!(split_limit_parts("abc", ":", 2), ["abc"]);
    assert_eq!(split_limit_parts("é✓x✓y", "✓", 2), ["é", "x✓y"]);
    assert_eq!(split_limit_parts("abc", "", 2), ["a", "bc"]);
    assert_eq!(split_limit_parts("abc", "", 10), ["a", "b", "c", ""]);
    assert_eq!(split_limit_parts("é✓日", "", 2), ["é", "✓日"]);
    assert_eq!(split_limit_parts("é✓日", "", 3), ["é", "✓", "日"]);
    assert_eq!(split_limit_parts("é✓日", "", 1), ["é✓日"]);
}


/// Duplicate tracking must retain O(1) indexed ownership during graph adoption,
/// including a second adoption and an address removed before scope completion.
#[test]
fn bsm_p1_adopt_ambiguous_index_preserves_ownership() {
    let session = super::rt_session_heap_begin();
    assert_ne!(session, 0);
    assert!(super::rt_transient_array_scope_begin());
    let root = super::rt_array_new(0);
    let discarded = super::rt_array_new(0);
    let freed = super::rt_array_new(0);
    super::rt_array_free(freed);
    assert!(!bsm_p1_live(freed));
    let n: usize = std::env::var("BSM_ADOPT_AMBIGUOUS_N")
        .ok().and_then(|v| v.parse().ok()).unwrap_or(256);
    for i in 0..n {
        let child = super::rt_array_new(0);
        assert!(super::rt_array_push(child, RuntimeValue::from_int(i as i64)));
        // Real duplicate entries trigger the exact production ambiguous case.
        super::track_transient_heap(child);
        assert!(super::rt_array_push(root, child));
    }
    super::track_transient_heap(root);
    assert!(super::rt_transient_array_scope_pause());
    let started = std::time::Instant::now();
    assert!(super::rt_transient_heap_adopt(root));
    eprintln!("bsm-bench: pattern=ambiguous_adopt n={} wall_us={}", n, started.elapsed().as_micros());
    assert!(super::session_heap_owns(root));
    assert!(super::rt_transient_heap_adopt(root));
    assert_eq!(super::session_adopt_visits_debug(), 1, "already adopted root must prune");
    assert!(!super::session_heap_owns(discarded));
    assert!(super::rt_transient_array_scope_end());
    assert!(!bsm_p1_live(discarded));
    assert_eq!(super::rt_array_len(root), n as i64);
    for i in 0..n {
        let child = super::rt_array_get(root, i as i64);
        assert!(super::session_heap_owns(child));
        assert_eq!(super::rt_array_get(child, 0).as_int(), i as i64);
    }
    let first = super::rt_array_get(root, 0);
    assert!(super::rt_session_heap_end(session));
    assert!(!bsm_p1_live(root) && !bsm_p1_live(first));
}

// seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27: a byte-packed
// `[u8]` reaching a `[i64]` / `[u64]` / `[u32]` typed reader (an untyped
// caller the static check cannot see) must read the stored byte, as
// rt_array_get and the interpreter do -- not word slots of the byte buffer.
#[test]
fn test_typed_words_readers_decode_byte_packed_arrays() {
    let bytes = rt_byte_array_new(4);
    for b in [1, 255, 128, 7] {
        assert!(rt_typed_bytes_u8_push(bytes, b));
    }
    assert_ne!(rt_array_is_byte_packed(bytes), 0);
    for (i, want) in [1i64, 255, 128, 7].into_iter().enumerate() {
        assert_eq!(collections::rt_typed_words_i64_at(bytes, i as i64), want, "i64 at {i}");
        assert_eq!(rt_typed_words_u64_at(bytes, i as i64), want, "u64 at {i}");
        assert_eq!(rt_typed_words_u32_at(bytes, i as i64), want, "u32 at {i}");
    }
    assert_eq!(collections::rt_typed_words_i64_at(bytes, -1), 7);
    assert_eq!(collections::rt_typed_words_i64_at(bytes, 4), 0);
}

// The hoisted / bound-proved readers: `_unchecked` sees the header flag, and
// the `_data_at` readers see bit 0 of the MIR-tagged loop pointer.
#[test]
fn test_typed_words_hoisted_readers_decode_byte_packed_arrays() {
    let bytes = rt_byte_array_new(4);
    for b in [1, 255, 128, 7] {
        assert!(rt_typed_bytes_u8_push(bytes, b));
    }
    let tagged = rt_array_data_ptr(bytes) | 1;
    let header = bytes.to_raw() as i64;
    for (i, want) in [1i64, 255, 128, 7].into_iter().enumerate() {
        let i = i as i64;
        assert_eq!(
            collections::rt_typed_words_u32_unchecked(bytes, i),
            want,
            "u32 unchecked {i}"
        );
        assert_eq!(
            collections::rt_typed_words_u64_unchecked(bytes, i),
            want,
            "u64 unchecked {i}"
        );
        assert_eq!(
            collections::rt_typed_words_u32_data_at(tagged, i),
            want,
            "u32 data_at {i}"
        );
        assert_eq!(
            collections::rt_typed_words_u64_data_at(tagged, i),
            want,
            "u64 data_at {i}"
        );
        assert_eq!(
            collections::rt_typed_words_u64_raw_data_at(tagged, i),
            want,
            "u64 raw {i}"
        );
        assert_eq!(
            collections::rt_typed_words_u64_data_at_checked(header, tagged, i),
            want,
            "checked {i}"
        );
    }
}

// A typed word write into a byte-packed `[u8]` is a runtime error (owner
// decision): it used to overrun the byte buffer (u32/u64 set) or drop the
// value silently. Each writer runs in a child process, which must exit like the C lane's spl_panic.
const TYPED_WORDS_TRAP_ENV: &str = "SIMPLE_TEST_TYPED_WORDS_TRAP_OP";
const WORD_WRITE_PANIC_LINE: &str =
    "PANIC: typed word write: a [u8] array cannot be written through a word-typed array parameter ([i64]/[u64]/[u32])";

#[test]
fn typed_words_byte_write_trap_child() {
    let Ok(op) = std::env::var(TYPED_WORDS_TRAP_ENV) else {
        return;
    };
    let bytes = rt_byte_array_new(16);
    for b in 0..16 {
        assert!(rt_typed_bytes_u8_push(bytes, b));
    }
    match op.as_str() {
        "u32_set" => drop(rt_typed_words_u32_set(bytes, 1, 77)),
        "u64_set" => drop(rt_typed_words_u64_set(bytes, 1, 77)),
        "i64_set" => drop(collections::rt_typed_words_i64_set(bytes, 1, 77)),
        "u32_push" => drop(collections::rt_typed_words_u32_push(bytes, 77)),
        "u64_push" => drop(collections::rt_typed_words_u64_push(bytes, 77)),
        "i64_push" => drop(collections::rt_typed_words_i64_push(bytes, 77)),
        "u64_push_known_at" => drop(collections::rt_typed_words_u64_push_known_at(bytes, 2, 77)),
        "u32_push_known_at" => drop(collections::rt_typed_words_u32_push_known_at(bytes, 2, 77)),
        "u32_push_known_data_at" => drop(collections::rt_typed_words_u32_push_known_data_at(
            bytes.as_heap_ptr() as i64,
            rt_array_data_ptr(bytes),
            2,
            77,
        )),
        "u64_push_known_data_at" => drop(collections::rt_typed_words_u64_push_known_data_at(
            bytes.as_heap_ptr() as i64,
            rt_array_data_ptr(bytes),
            2,
            77,
        )),
        other => panic!("unknown op {other}"),
    }
    println!("NO-TRAP {op}");
}

#[test]
fn test_typed_words_writers_trap_on_byte_packed_arrays() {
    let exe = std::env::current_exe().expect("test binary");
    for op in [
        "u32_set",
        "u64_set",
        "i64_set",
        "u32_push",
        "u64_push",
        "i64_push",
        "u64_push_known_at",
        "u32_push_known_at",
        "u32_push_known_data_at",
        "u64_push_known_data_at",
    ] {
        let out = std::process::Command::new(&exe)
            .args([
                "--exact",
                "value::collections::tests::typed_words_byte_write_trap_child",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(TYPED_WORDS_TRAP_ENV, op)
            .output()
            .expect("spawn child");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stdout.contains("NO-TRAP"), "{op}: write returned: {stdout}");
        // Same report and status as the C lane's spl_panic (runtime.c).
        assert_eq!(out.status.code(), Some(1), "{op}: status {:?}: {stderr}", out.status);
        assert!(
            stderr.lines().any(|line| line == WORD_WRITE_PANIC_LINE),
            "{op}: {stderr}"
        );
    }
}

#[test]
fn test_array_sorted_survives_orders_that_are_not_total() {
    // NaN and values of different kinds compare equal (C parity), which is
    // not a total order: `slice::sort_by` panicked on these.
    let text = text_value("s");
    let nan = RuntimeValue::from_float(f64::NAN);
    for odd in [text, RuntimeValue::from_bool(true), nan] {
        let input = rt_array_new(64);
        for i in 0..64i64 {
            let value = if i % 3 == 0 { odd } else if odd.is_float() { RuntimeValue::from_float((64 - i) as f64) } else { RuntimeValue::from_int(64 - i) };
            assert!(rt_array_push(input, value));
        }
        let output = rt_array_sorted(input);
        assert_eq!(rt_array_len(output), 64);
    }
}

// Packed `[f64]` lane (`gc_flags::F64_PACKED`): raw doubles in `data`. Twin of
// the C lane's packed f64 selfcheck; plan
// doc/03_plan/compiler/native_codegen/unboxed_f64_array_storage.md § 6-7.
mod packed_f64_tests {
    use super::super::*;
    use crate::value::objects::{rt_closure_new, rt_enum_payload, rt_is_none};
    use crate::value::sffi::equality::{rt_value_eq, value_hash};
    use crate::value::sffi::rt_value_to_string;
    use crate::value::{rt_dict_get, rt_dict_new, rt_dict_set};

    const NAN_PAYLOAD: u64 = 0x7ff8_0000_dead_beef;

    fn edge_values() -> Vec<f64> {
        vec![
            1.5,
            -0.0,
            0.0,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::from_bits(1), // smallest subnormal
            f64::from_bits(NAN_PAYLOAD),
            -2.25,
            1.5,
            0.1,
        ]
    }

    fn packed(values: &[f64]) -> RuntimeValue {
        let array = rt_array_new_with_cap_f64(values.len() as i64);
        for v in values {
            assert!(rt_typed_f64_push(array, *v));
        }
        array
    }

    fn boxed(values: &[f64]) -> RuntimeValue {
        let array = rt_array_new(values.len() as u64);
        for v in values {
            assert!(rt_array_push(array, RuntimeValue::from_float(*v)));
        }
        array
    }

    fn flags(array: RuntimeValue) -> u8 {
        let ptr = get_typed_ptr_packed::<RuntimeArray>(array, HeapObjectType::Array).expect("array");
        unsafe { (*ptr).header.gc_flags }
    }

    fn assert_packed_f64(array: RuntimeValue) {
        let packed_bits = gc_flags::BYTE_PACKED
            | gc_flags::U64_PACKED
            | gc_flags::LAZY_WORDS
            | gc_flags::NO_REPACK
            | gc_flags::F64_PACKED;
        assert_eq!(
            flags(array) & packed_bits,
            gc_flags::U64_PACKED | gc_flags::F64_PACKED,
            "a packed [f64] array keeps exactly U64_PACKED | F64_PACKED"
        );
    }

    fn text(v: RuntimeValue) -> String {
        let len = rt_string_len(v) as usize;
        let data = rt_string_data(v);
        if len == 0 || data.is_null() {
            return String::new();
        }
        String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(data, len) }).into_owned()
    }

    /// Bit-exact structural rendering, so NaN payloads and -0.0 are compared
    /// too. A word-packed array of doubles that lost its f64 flag would render
    /// integers here and fail the comparison with the boxed result.
    fn render(v: RuntimeValue) -> String {
        if v.is_nil() {
            return "nil".into();
        }
        if v.is_bool() {
            return format!("b:{}", v.as_bool());
        }
        if v.is_int() {
            return format!("i:{}", v.as_int());
        }
        if v.is_float() {
            return format!("f:{:016x}", v.as_float().to_bits());
        }
        match v.heap_type() {
            Some(HeapObjectType::Array) => {
                let items: Vec<String> = (0..rt_array_len(v)).map(|i| render(rt_array_get(v, i))).collect();
                format!("[{}]", items.join(","))
            }
            Some(HeapObjectType::Tuple) => {
                let items: Vec<String> = (0..rt_tuple_len(v)).map(|i| render(rt_tuple_get(v, i as u64))).collect();
                format!("({})", items.join(","))
            }
            Some(HeapObjectType::String) => format!("s:{}", text(v)),
            Some(HeapObjectType::Enum) => {
                if rt_is_none(v) {
                    "none".into()
                } else {
                    format!("some({})", render(rt_enum_payload(v)))
                }
            }
            other => format!("?{other:?}"),
        }
    }

    fn f(v: f64) -> RuntimeValue {
        RuntimeValue::from_float(v)
    }

    #[test]
    fn new_array_is_empty_and_carries_the_composite_flag() {
        for cap in [-3, 0, 1, 16] {
            let array = rt_array_new_with_cap_f64(cap);
            assert_eq!(rt_array_len(array), 0);
            assert_packed_f64(array);
        }
    }

    #[test]
    fn typed_round_trip_is_bit_exact() {
        let values = edge_values();
        let array = packed(&values);
        assert_packed_f64(array);
        assert_eq!(rt_array_len(array), values.len() as i64);
        for (i, v) in values.iter().enumerate() {
            assert_eq!(rt_typed_f64_at(array, i as i64).to_bits(), v.to_bits(), "typed read {i}");
            // negative index counts from the end
            let neg = i as i64 - values.len() as i64;
            assert_eq!(rt_typed_f64_at(array, neg).to_bits(), v.to_bits(), "typed read {neg}");
        }
        // typed set, forwards and through a negative index
        for (i, v) in values.iter().rev().enumerate() {
            assert!(rt_typed_f64_set(array, i as i64, *v));
        }
        for (i, v) in values.iter().rev().enumerate() {
            assert_eq!(rt_typed_f64_at(array, i as i64).to_bits(), v.to_bits());
        }
        assert!(rt_typed_f64_set(array, -1, f64::from_bits(NAN_PAYLOAD)));
        assert_eq!(rt_typed_f64_at(array, values.len() as i64 - 1).to_bits(), NAN_PAYLOAD);
        // out of bounds: read 0.0, write refused, nothing changes
        let before = render(array);
        assert_eq!(rt_typed_f64_at(array, values.len() as i64).to_bits(), 0.0f64.to_bits());
        assert_eq!(rt_typed_f64_at(array, -(values.len() as i64) - 1).to_bits(), 0.0f64.to_bits());
        assert!(!rt_typed_f64_set(array, values.len() as i64, 9.0));
        assert!(!rt_typed_f64_set(array, -(values.len() as i64) - 1, 9.0));
        assert_eq!(render(array), before);
        assert_packed_f64(array);
    }

    #[test]
    fn generic_read_boxes_bit_exact_and_generic_float_write_unboxes() {
        let values = edge_values();
        let array = packed(&values);
        let n = values.len() as i64;
        for (i, v) in values.iter().enumerate() {
            let i = i as i64;
            for got in [
                rt_array_get(array, i),
                rt_index_get(array, RuntimeValue::from_int(i)),
                rt_enum_payload(rt_array_at(array, i)),
                rt_enum_payload(rt_get(array, RuntimeValue::from_int(i))),
                rt_enum_payload(rt_at(array, i)),
            ] {
                assert!(got.is_float(), "generic read {i} must be a boxed float");
                assert_eq!(got.as_float().to_bits(), v.to_bits(), "generic read {i}");
            }
        }
        assert!(rt_array_get(array, n).is_nil());
        assert!(rt_is_none(rt_array_at(array, n)));
        assert_eq!(rt_array_first(array).as_float().to_bits(), values[0].to_bits());
        assert_eq!(rt_array_last(array).as_float().to_bits(), values[values.len() - 1].to_bits());

        // Generic float writes: heap-boxed float through every generic writer.
        let w = packed(&[0.0, 0.0, 0.0]);
        assert!(rt_array_set(w, 0, f(f64::from_bits(NAN_PAYLOAD))));
        assert!(rt_index_set(w, RuntimeValue::from_int(1), f(-0.0)));
        assert!(rt_collection_set(w, RuntimeValue::from_int(2), f(f64::from_bits(1))).as_bool());
        assert!(rt_array_push(w, f(f64::NEG_INFINITY)));
        rt_push(w, f(2.5));
        assert!(rt_array_reserve(w, 8));
        assert!(rt_array_push_no_grow(w, f(3.5)));
        assert!(rt_array_insert(w, 1, f(7.25)));
        assert_packed_f64(w);
        let want = [f64::from_bits(NAN_PAYLOAD), 7.25, -0.0, f64::from_bits(1), f64::NEG_INFINITY, 2.5, 3.5];
        assert_eq!(rt_array_len(w), want.len() as i64);
        for (i, v) in want.iter().enumerate() {
            assert_eq!(rt_typed_f64_at(w, i as i64).to_bits(), v.to_bits(), "slot {i}");
        }
        // out-of-range generic set of a float: refused, unchanged
        assert!(!rt_array_set(w, 99, f(1.0)));
        assert_eq!(render(w), render(boxed(&want)));
    }

    #[test]
    fn aliasing_and_copies() {
        let a = packed(&[1.0, 2.0, 3.0]);
        let b = a; // same handle
        let copy = rt_array_copy(a);
        let x = rt_array_get(a, 0); // an `any` taken before the store
        assert!(rt_typed_f64_set(a, 0, 9.5));
        assert_eq!(rt_typed_f64_at(b, 0), 9.5, "an alias sees the store");
        assert_eq!(rt_typed_f64_at(copy, 0), 1.0, "a copy does not");
        assert_eq!(x.as_float(), 1.0, "a value read earlier is not a view into the array");
        assert_packed_f64(copy);
        assert!(rt_typed_f64_push(copy, 4.0));
        assert_eq!(rt_array_len(a), 3);
    }

    #[test]
    fn boxed_and_foreign_values_reach_the_typed_accessors() {
        let values = edge_values();
        let b = boxed(&values);
        for (i, v) in values.iter().enumerate() {
            assert_eq!(rt_typed_f64_at(b, i as i64).to_bits(), v.to_bits());
        }
        assert_eq!(rt_typed_f64_at(b, -1).to_bits(), values[values.len() - 1].to_bits());
        assert!(rt_typed_f64_set(b, 0, f64::from_bits(NAN_PAYLOAD)));
        assert!(rt_typed_f64_set(b, -1, -0.0));
        assert!(!rt_typed_f64_set(b, values.len() as i64, 1.0));
        assert!(rt_typed_f64_push(b, 6.5));
        assert_eq!(flags(b) & (gc_flags::U64_PACKED | gc_flags::F64_PACKED), 0, "a boxed array stays boxed");
        assert_eq!(rt_array_get(b, 0).as_float().to_bits(), NAN_PAYLOAD);
        assert_eq!(rt_array_get(b, values.len() as i64 - 1).as_float().to_bits(), (-0.0f64).to_bits());
        assert_eq!(rt_array_get(b, values.len() as i64).as_float(), 6.5);
        // `rt_f64_array_alloc` stays a boxed array and works through the typed lane.
        let z = rt_f64_array_alloc(3);
        assert_eq!(flags(z) & gc_flags::F64_PACKED, 0);
        assert!(rt_typed_f64_set(z, 1, 4.25));
        assert_eq!(rt_typed_f64_at(z, 1), 4.25);
        assert_eq!(rt_typed_f64_at(z, 0), 0.0);
        // not an array
        assert!(!rt_typed_f64_set(RuntimeValue::NIL, 0, 1.0));
        assert!(!rt_typed_f64_push(RuntimeValue::NIL, 1.0));
        assert!(!rt_typed_f64_push(RuntimeValue::from_int(5), 1.0));
    }

    #[test]
    fn equality_and_hash_match_a_boxed_array() {
        let values = [1.5, -0.0, f64::INFINITY, f64::from_bits(1), -2.25];
        let p = packed(&values);
        let q = packed(&values);
        let b = boxed(&values);
        assert_eq!(rt_value_eq(p, q), 1);
        assert_eq!(rt_value_eq(p, b), 1);
        assert_eq!(rt_value_eq(b, p), 1);
        assert_eq!(rt_value_eq(p, p), 1);
        assert_eq!(value_hash(p), value_hash(b));
        assert_eq!(value_hash(p), value_hash(q));
        // -0.0 == 0.0 by value, with one hash, as for boxed floats
        let zeros_p = packed(&[0.0, -0.0]);
        let zeros_b = boxed(&[-0.0, 0.0]);
        assert_eq!(rt_value_eq(zeros_p, zeros_b), rt_value_eq(boxed(&[0.0, -0.0]), zeros_b));
        assert_eq!(rt_value_eq(zeros_p, zeros_b), 1);
        assert_eq!(value_hash(zeros_p), value_hash(zeros_b));
        // differing value / length
        assert_eq!(rt_value_eq(p, packed(&[1.5, -0.0, f64::INFINITY, f64::from_bits(1), -2.5])), 0);
        assert_eq!(rt_value_eq(p, boxed(&[1.5, -0.0, f64::INFINITY, f64::from_bits(1)])), 0);
        // NaN is unequal to NaN across distinct boxes; packed agrees
        let nan = [f64::from_bits(NAN_PAYLOAD)];
        assert_eq!(rt_value_eq(boxed(&nan), boxed(&nan)), 0);
        assert_eq!(rt_value_eq(packed(&nan), boxed(&nan)), 0);
        assert_eq!(rt_value_eq(packed(&nan), packed(&nan)), 0);
        // a float never equals an integer: packed vs integer arrays (tagged,
        // word-packed, bytes) is unequal in both directions, as boxed is
        let ints = rt_array_new(2);
        rt_array_push(ints, RuntimeValue::from_int(1));
        rt_array_push(ints, RuntimeValue::from_int(2));
        let words = rt_array_new_with_cap_u64(2);
        rt_typed_words_u64_push(words, 1.0f64.to_bits() as i64);
        rt_typed_words_u64_push(words, 2.0f64.to_bits() as i64);
        let bytes = rt_byte_array_new(2);
        rt_typed_bytes_u8_push(bytes, 1);
        rt_typed_bytes_u8_push(bytes, 2);
        let one_two = [1.0, 2.0];
        for other in [ints, words, bytes] {
            assert_eq!(rt_value_eq(boxed(&one_two), other), 0);
            assert_eq!(rt_value_eq(packed(&one_two), other), 0);
            assert_eq!(rt_value_eq(other, packed(&one_two)), 0);
        }
        // dict key: a packed array finds the entry stored under an equal boxed one
        let dict = rt_dict_new(8);
        assert!(rt_dict_set(dict, b, RuntimeValue::from_int(42)));
        assert_eq!(rt_dict_get(dict, p).as_int(), 42);
    }

    extern "C" fn double_it(_c: RuntimeValue, item: RuntimeValue) -> RuntimeValue {
        assert!(item.is_float(), "closure must receive a boxed float");
        RuntimeValue::from_float(item.as_float() * 2.0)
    }
    extern "C" fn is_positive(_c: RuntimeValue, item: RuntimeValue) -> RuntimeValue {
        assert!(item.is_float(), "closure must receive a boxed float");
        RuntimeValue::from_bool(item.as_float() > 0.0)
    }
    extern "C" fn add(_c: RuntimeValue, acc: RuntimeValue, item: RuntimeValue) -> RuntimeValue {
        assert!(item.is_float(), "closure must receive a boxed float");
        RuntimeValue::from_float(acc.as_float() + item.as_float())
    }
    fn closure2(func: extern "C" fn(RuntimeValue, RuntimeValue) -> RuntimeValue) -> RuntimeValue {
        rt_closure_new(func as *const () as *const u8, 0)
    }

    type Op = (&'static str, Box<dyn Fn(RuntimeValue) -> String>);

    /// Every generic array operation the crate exports. Each one gets a fresh
    /// array and answers a rendering of its result plus the array afterwards.
    fn generic_ops() -> Vec<Op> {
        fn op(name: &'static str, run: impl Fn(RuntimeValue) -> RuntimeValue + 'static) -> Op {
            (name, Box::new(move |a| format!("{} / {}", render(run(a)), render(a))))
        }
        fn int(v: i64) -> RuntimeValue {
            RuntimeValue::from_int(v)
        }
        fn flag(v: bool) -> RuntimeValue {
            RuntimeValue::from_bool(v)
        }
        let nan = || f(f64::from_bits(NAN_PAYLOAD));
        vec![
            op("len", |a| int(rt_array_len(a))),
            op("len_safe", |a| int(rt_array_len_safe(a))),
            op("rt_len", |a| int(rt_len(a))),
            op("get", |a| rt_array_get(a, 3)),
            op("get_neg", |a| rt_array_get(a, -2)),
            op("get_oob", |a| rt_array_get(a, 99)),
            op("get_text", |a| rt_array_get_text(a, 1)),
            op("at", |a| rt_array_at(a, 6)),
            op("at_oob", |a| rt_array_at(a, -1)),
            op("rt_at", |a| rt_at(a, 1)),
            op("rt_get", |a| rt_get(a, int(4))),
            op("index_get", |a| rt_index_get(a, int(5))),
            op("rt_find", |a| int(rt_find(a, f(-2.25)))),
            op("arm_get_byte", |a| int(rt_arm_array_get_byte_u32(a, 0))),
            op("slice_text_bytes", |a| rt_slice_text_bytes(a, 1, 3, 1)),
            op("first", |a| rt_array_first(a)),
            op("last", |a| rt_array_last(a)),
            op("set", |a| flag(rt_array_set(a, 2, f(8.5)))),
            op("set_neg", |a| flag(rt_array_set(a, -1, f(-0.0)))),
            op("set_oob", |a| flag(rt_array_set(a, 99, f(8.5)))),
            op("set_text", |a| flag(rt_array_set_text(a, 0, f(4.5)))),
            op("index_set", |a| flag(rt_index_set(a, int(1), f(f64::NAN)))),
            op("collection_set", |a| rt_collection_set(a, int(0), f(6.0))),
            op("push", |a| flag(rt_array_push(a, f(-7.5)))),
            op("push_grow", |a| flag(rt_array_push_grow(a, f(f64::from_bits(1))))),
            op("push_no_grow", |a| {
                rt_array_reserve(a, 4);
                flag(rt_array_push_no_grow(a, f(3.0)))
            }),
            op("rt_push", |a| rt_push(a, f(1.25))),
            op("pop", |a| rt_array_pop(a)),
            op("rt_pop", |a| rt_pop(a)),
            op("remove", |a| rt_array_remove(a, 1)),
            op("remove_oob", |a| rt_array_remove(a, 99)),
            op("collection_remove", |a| rt_collection_remove(a, int(6))),
            op("insert_front", |a| flag(rt_array_insert(a, 0, f(-1.0)))),
            op("insert_mid", |a| flag(rt_array_insert(a, 4, f(f64::INFINITY)))),
            op("insert_end", |a| flag(rt_array_insert(a, rt_array_len(a), f(2.0)))),
            op("clear", |a| flag(rt_array_clear(a))),
            op("rt_clear", |a| rt_clear(a)),
            op("reserve", |a| flag(rt_array_reserve(a, 100))),
            op("copy", |a| rt_array_copy(a)),
            op("slice", |a| rt_slice(a, 1, 8, 1)),
            op("slice_step", |a| rt_slice(a, 0, -1, 3)),
            op("slice_empty", |a| rt_slice(a, 5, 2, 1)),
            op("reverse", |a| flag(rt_array_reverse(a))),
            op("reversed", |a| rt_array_reversed(a)),
            op("rt_reverse", |a| rt_reverse(a)),
            op("rt_reverse_mut", |a| rt_reverse_mut(a)),
            op("sort", |a| flag(rt_array_sort(a))),
            op("sorted", |a| rt_array_sorted(a)),
            op("sort_desc", |a| flag(rt_array_sort_desc(a))),
            op("rt_sort", |a| rt_sort(a)),
            op("index_of", |a| int(rt_array_index_of(a, f(1.5)))),
            op("index_of_zero", |a| int(rt_array_index_of(a, f(0.0)))),
            op("index_of_nan", move |a| int(rt_array_index_of(a, nan()))),
            op("index_of_int", |a| int(rt_array_index_of(a, int(0)))),
            op("index_of_missing", |a| int(rt_array_index_of(a, f(123.0)))),
            op("rt_index_of", |a| int(rt_index_of(a, f(-2.25)))),
            op("last_index_of", |a| int(rt_array_last_index_of(a, f(1.5)))),
            op("last_index_of_zero", |a| int(rt_array_last_index_of(a, f(-0.0)))),
            op("contains", |a| int(rt_contains(a, f(f64::INFINITY)) as i64)),
            op("contains_nan", move |a| int(rt_contains(a, nan()) as i64)),
            op("contains_int", |a| int(rt_contains(a, int(1)) as i64)),
            op("contains_missing", |a| int(rt_contains(a, f(42.0)) as i64)),
            op("count", |a| int(rt_array_count(a, f(1.5)))),
            op("count_zero", |a| int(rt_array_count(a, f(0.0)))),
            op("count_int", |a| int(rt_array_count(a, int(0)))),
            op("sum", |a| rt_array_sum(a)),
            op("min", |a| rt_array_min(a)),
            op("max", |a| rt_array_max(a)),
            op("all_truthy", |a| int(rt_array_all_truthy(a))),
            op("any_truthy", |a| int(rt_array_any_truthy(a))),
            op("all_nil_closure", |a| int(rt_array_all(a, RuntimeValue::NIL))),
            op("any_nil_closure", |a| int(rt_array_any(a, RuntimeValue::NIL))),
            op("all", |a| int(rt_array_all(a, closure2(is_positive)))),
            op("any", |a| int(rt_array_any(a, closure2(is_positive)))),
            op("map", |a| rt_array_map(a, closure2(double_it))),
            op("rt_map", |a| rt_map(a, closure2(double_it))),
            op("filter", |a| rt_array_filter(a, closure2(is_positive))),
            op("find", |a| rt_array_find(a, closure2(is_positive))),
            op("each", |a| rt_array_each(a, closure2(double_it))),
            op("reduce", |a| {
                let add3: extern "C" fn(RuntimeValue, RuntimeValue, RuntimeValue) -> RuntimeValue = add;
                rt_array_reduce(a, f(0.5), rt_closure_new(add3 as *const () as *const u8, 0))
            }),
            op("zip_self", |a| rt_array_zip(a, a)),
            op("enumerate", |a| rt_array_enumerate(a)),
            op("flatten", |a| rt_array_flatten(a)),
            op("unique", |a| rt_array_unique(a)),
            op("take", |a| rt_array_take(a, 4)),
            op("drop", |a| rt_array_drop(a, 7)),
            op("rt_take", |a| rt_take(a, 3)),
            op("rt_drop", |a| rt_drop(a, 2)),
            op("join", |a| rt_array_join(a, rt_string_new(b", ".as_ptr(), 2))),
            op("fill", |a| flag(rt_array_fill(a, f(f64::from_bits(NAN_PAYLOAD))))),
            op("to_string", |a| rt_to_string(a)),
            op("value_to_string", |a| rt_value_to_string(a)),
            op("for_iterable", |a| int((rt_for_iterable(a) == a) as i64)),
            op("hash", |a| int((value_hash(a) >> 4) as i64)),
            op("eq_self", |a| int(rt_value_eq(a, a) as i64)),
            op("concat_self", |a| rt_array_concat(a, a)),
            op("extend_self", |a| flag(rt_array_extend_i64(a, a, 3))),
            op("write_span_self", |a| {
                let n = rt_array_len(a);
                int(rt_array_write_span(a, a, 0, n - n / 2, n / 2))
            }),
            op("free", |a| {
                let copy = rt_array_copy(a);
                rt_array_free(copy);
                RuntimeValue::NIL
            }),
            // (its return value counts freed objects: a packed array has no element boxes)
            op("free_deep", |a| {
                rt_array_free_deep(rt_array_copy(a));
                RuntimeValue::NIL
            }),
            op("rc_children", |a| int(rc_graph_children(a).map_or(-1, |c| c.len() as i64))),
        ]
    }

    #[test]
    fn every_generic_op_matches_the_boxed_array() {
        for values in [edge_values(), vec![2.0, -1.0, 3.5, 2.0], vec![4.0], vec![]] {
            for (name, run) in generic_ops() {
                let p = packed(&values);
                let want = if name == "rc_children" {
                    // a boxed array lists its float boxes; a packed one has no children
                    let b = boxed(&values);
                    format!("{} / {}", render(RuntimeValue::from_int(0)), render(b))
                } else {
                    run(boxed(&values))
                };
                let got = run(p);
                assert_eq!(got, want, "op `{name}` over {} element(s)", values.len());
                // never unpacked, never de-specialised
                assert_packed_f64(p);
            }
        }
    }

    #[test]
    fn mixed_representation_binary_ops_match_boxed() {
        let left = [1.5, -0.0, f64::from_bits(NAN_PAYLOAD)];
        let right = [f64::NEG_INFINITY, 0.25];
        let want_concat = render(rt_array_concat(boxed(&left), boxed(&right)));
        assert_eq!(render(rt_array_concat(packed(&left), packed(&right))), want_concat);
        assert_eq!(render(rt_array_concat(packed(&left), boxed(&right))), want_concat);
        assert_eq!(render(rt_array_concat(boxed(&left), packed(&right))), want_concat);
        assert_packed_f64(rt_array_concat(packed(&left), packed(&right)));
        // a packed [f64] next to a plain word array is rebuilt, not word-copied
        let words = rt_array_new_with_cap_u64(1);
        rt_typed_words_u64_push(words, 7);
        let mixed = rt_array_concat(packed(&right), words);
        assert_eq!(flags(mixed) & gc_flags::U64_PACKED, 0);
        assert_eq!(render(mixed), format!("[f:{:016x},f:{:016x},i:7]", right[0].to_bits(), right[1].to_bits()));

        // extend: packed <- boxed, boxed <- packed, packed <- packed
        for (dst_packed, src_packed) in [(true, false), (false, true), (true, true)] {
            let dst = if dst_packed { packed(&left) } else { boxed(&left) };
            let src = if src_packed { packed(&right) } else { boxed(&right) };
            assert!(rt_array_extend_i64(dst, src, 2));
            assert_eq!(render(dst), want_concat, "extend dst_packed={dst_packed} src_packed={src_packed}");
            if dst_packed {
                assert_packed_f64(dst);
            } else {
                assert_eq!(flags(dst) & (gc_flags::U64_PACKED | gc_flags::F64_PACKED), 0);
            }
        }

        // write_span across representations
        let want_span = {
            let dst = boxed(&left);
            assert_eq!(rt_array_write_span(dst, boxed(&right), 1, 0, 2), 2);
            render(dst)
        };
        // (exactly one packed side is a type error: see the trap test)
        let dst = packed(&left);
        assert_eq!(rt_array_write_span(dst, packed(&right), 1, 0, 2), 2);
        assert_eq!(render(dst), want_span);
        assert_packed_f64(dst);

        // zip of packed with boxed
        assert_eq!(
            render(rt_array_zip(packed(&right), boxed(&left))),
            render(rt_array_zip(boxed(&right), boxed(&left)))
        );
    }

    /// An `[f64]` array reaching `[i64]`/`[u64]`-typed code through `any`: the
    /// word readers see the raw bits, in bounds, and the array stays packed.
    #[test]
    fn packed_f64_through_the_integer_word_accessors_is_memory_safe() {
        let values = edge_values();
        let array = packed(&values);
        for (i, v) in values.iter().enumerate() {
            assert_eq!(rt_typed_words_i64_at(array, i as i64), v.to_bits() as i64);
            assert_eq!(rt_typed_words_u64_at(array, i as i64), v.to_bits() as i64);
        }
        assert_eq!(rt_typed_words_i64_at(array, values.len() as i64), 0);
        assert_eq!(rt_typed_words_i64_at(array, -(values.len() as i64) - 1), 0);
        assert_eq!(rt_typed_words_u32_at(array, 0), (values[0].to_bits() & 0xFFFF_FFFF) as i64);
        // (the word WRITERS trap: see the trap test)
        assert!(!rt_typed_words_i64_set(array, 99, 1), "out of range is refused before the type check");
        assert_packed_f64(array);
        assert_eq!(rt_array_len(array), values.len() as i64);
        // the lazy-word unpack and the thread-start sweep leave it alone
        let ptr = get_typed_ptr_mut_packed::<RuntimeArray>(array, HeapObjectType::Array).unwrap();
        unsafe { unpack_lazy_words(ptr) };
        let _ = get_typed_ptr::<RuntimeArray>(array, HeapObjectType::Array);
        assert_packed_f64(array);
        assert_eq!(rt_typed_f64_at(array, 1).to_bits(), values[1].to_bits());
    }

    /// Since `fac6a8391fa`, one handle to a heap-boxed NaN also rejects
    /// self-equality on the identity fast path, so boxed and packed arrays
    /// agree on NaN copy inequality and `index_of`.
    #[test]
    fn nan_identity_difference_from_boxed_is_pinned() {
        let nan = [f64::from_bits(NAN_PAYLOAD), 1.0];
        let b = boxed(&nan);
        let p = packed(&nan);
        assert_eq!(rt_value_eq(b, rt_array_copy(b)), 0, "boxed NaN no longer equals via shared box");
        assert_eq!(rt_value_eq(p, rt_array_copy(p)), 0, "packed compares NaN by value");
        assert_eq!(rt_array_index_of(b, rt_array_get(b, 0)), -1);
        assert_eq!(rt_array_index_of(p, rt_array_get(p, 0)), -1);
    }

    #[test]
    fn non_floats_are_not_storable() {
        let text = rt_string_new(b"x".as_ptr(), 1);
        for value in [
            text,
            RuntimeValue::from_int(1),
            RuntimeValue::from_int(0),
            RuntimeValue::NIL,
            RuntimeValue::from_bool(true),
            RuntimeValue::from_bool(false),
            rt_array_new(0),
        ] {
            assert!(f64_store_value(value).is_none(), "{} must not be storable", render(value));
        }
        let got = f64_store_value(f(f64::from_bits(NAN_PAYLOAD))).expect("a float is storable");
        assert_eq!(got.to_bits(), NAN_PAYLOAD);
    }

    const F64_TRAP_ENV: &str = "SIMPLE_TEST_F64_STORE_TRAP_OP";
    const F64_STORE_PANIC_LINE: &str =
        "Runtime error: f64 array store: only a float can be stored into a packed [f64] array (an integer is not converted). Refusing to store another type.";
    const TRAP_WRITERS: [&str; 30] = [
        "words_i64_set",
        "words_u32_push_known_at",
        "words_u32_store_known_data_at",
        "words_u32_push_known_data_at",
        "words_u64_push_known_data_at",
        "words_i64_push",
        "words_u64_set",
        "words_u64_push",
        "words_u32_set",
        "words_u32_push",
        "words_u64_push_known_at",
        "words_u64_store_known_data_at",
        "bytes_u8_set",
        "bytes_u8_push",
        "write_span_from_packed",
        "array_set",
        "array_set_text",
        "index_set",
        "collection_set",
        "array_push",
        "array_push_grow",
        "array_push_no_grow",
        "rt_push",
        "array_insert",
        "array_fill",
        "extend",
        "write_span",
        "fill_span",
        "push_i64_raw",
        "trap_entry",
    ];
    const TRAP_KINDS: [&str; 4] = ["text", "int", "nil", "bool"];

    #[test]
    fn packed_f64_store_trap_child() {
        let Ok(op) = std::env::var(F64_TRAP_ENV) else {
            return;
        };
        let (writer, kind) = op.split_once(':').expect("writer:kind");
        let value = match kind {
            "text" => rt_string_new(b"x".as_ptr(), 1),
            "int" => RuntimeValue::from_int(3),
            "nil" => RuntimeValue::NIL,
            "bool" => RuntimeValue::from_bool(true),
            other => panic!("unknown kind {other}"),
        };
        let array = packed(&[1.0, 2.0, 3.0]);
        rt_array_reserve(array, 8);
        // a boxed source holding one float and then the offending value
        let source = rt_array_new(2);
        rt_array_push(source, f(9.0));
        rt_array_push(source, value);
        match writer {
            "array_set" => drop(rt_array_set(array, 1, value)),
            "array_set_text" => drop(rt_array_set_text(array, 1, value)),
            "index_set" => drop(rt_index_set(array, RuntimeValue::from_int(1), value)),
            "collection_set" => drop(rt_collection_set(array, RuntimeValue::from_int(1), value)),
            "array_push" => drop(rt_array_push(array, value)),
            "array_push_grow" => drop(rt_array_push_grow(array, value)),
            "array_push_no_grow" => drop(rt_array_push_no_grow(array, value)),
            "rt_push" => drop(rt_push(array, value)),
            "array_insert" => drop(rt_array_insert(array, 1, value)),
            "array_fill" => drop(rt_array_fill(array, value)),
            "extend" => drop(rt_array_extend_i64(array, source, 2)),
            "write_span" => drop(rt_array_write_span(array, source, 0, 0, 2)),
            "fill_span" => drop(rt_array_fill_span(array, 0, 2, 7)),
            "push_i64_raw" => drop(rt_array_push_i64_raw(array, value.to_raw() as i64)),
            // Integer-word and byte kernels: an integer is not a float.
            "words_i64_set" => drop(rt_typed_words_i64_set(array, 1, 7)),
            "words_i64_push" => drop(rt_typed_words_i64_push(array, 7)),
            "words_u64_set" => drop(rt_typed_words_u64_set(array, 1, 7)),
            "words_u64_push" => drop(rt_typed_words_u64_push(array, 7)),
            "words_u32_set" => drop(rt_typed_words_u32_set(array, 1, 7)),
            "words_u32_push" => drop(rt_typed_words_u32_push(array, 7)),
            "words_u32_push_known_at" => drop(rt_typed_words_u32_push_known_at(array, 3, 7)),
            "words_u64_push_known_at" => drop(rt_typed_words_u64_push_known_at(array, 3, 7)),
            "words_u64_store_known_data_at" => drop(rt_typed_words_u64_store_known_data_at(
                rt_array_header_ptr(array),
                rt_array_data_ptr(array),
                1,
                7,
            )),
            "words_u32_store_known_data_at" => drop(rt_typed_words_u32_store_known_data_at(
                rt_array_header_ptr(array),
                rt_array_data_ptr(array),
                1,
                7,
            )),
            "words_u32_push_known_data_at" => drop(rt_typed_words_u32_push_known_data_at(
                rt_array_header_ptr(array),
                rt_array_data_ptr(array),
                3,
                7,
            )),
            "words_u64_push_known_data_at" => drop(rt_typed_words_u64_push_known_data_at(
                rt_array_header_ptr(array),
                rt_array_data_ptr(array),
                3,
                7,
            )),
            "bytes_u8_set" => drop(rt_bytes_u8_set(array, 1, 7)),
            "bytes_u8_push" => drop(rt_typed_bytes_u8_push(array, 7)),
            // a packed source into a boxed destination is refused too
            "write_span_from_packed" => drop(rt_array_write_span(source, array, 0, 0, 2)),
            "trap_entry" => rt_typed_f64_store_type_trap(),
            other => panic!("unknown writer {other}"),
        }
        println!("NO-TRAP {op} {}", render(array));
    }

    #[test]
    fn non_float_store_into_packed_f64_traps() {
        let exe = std::env::current_exe().expect("test binary");
        for writer in TRAP_WRITERS {
            for kind in TRAP_KINDS {
                let op = format!("{writer}:{kind}");
                let out = std::process::Command::new(&exe)
                    .args([
                        "--exact",
                        "value::collections::tests::packed_f64_tests::packed_f64_store_trap_child",
                        "--nocapture",
                        "--test-threads=1",
                    ])
                    .env(F64_TRAP_ENV, &op)
                    .output()
                    .expect("spawn child");
                let stdout = String::from_utf8_lossy(&out.stdout);
                let stderr = String::from_utf8_lossy(&out.stderr);
                assert!(!stdout.contains("NO-TRAP"), "{op}: store returned: {stdout}");
                // Same report and status as the C lane's rt_typed_f64_store_type_trap.
                assert_eq!(out.status.code(), Some(70), "{op}: status {:?}: {stderr}", out.status);
                assert!(
                    stderr.lines().any(|line| line == F64_STORE_PANIC_LINE),
                    "{op}: {stderr}"
                );
            }
        }
    }

    /// The same child with a float value stores normally: the trap test above
    /// is not passing for an unrelated reason.
    #[test]
    fn float_store_child_shape_does_not_trap() {
        let array = packed(&[1.0, 2.0, 3.0]);
        let source = boxed(&[9.0, 8.0]);
        assert!(rt_array_extend_i64(array, source, 2));
        assert_eq!(rt_array_write_span(array, packed(&[9.0, 8.0]), 0, 0, 2), 2);
        assert!(rt_array_fill(packed(&[1.0]), f(2.0)));
        assert_eq!(render(array), render(boxed(&[9.0, 8.0, 3.0, 9.0, 8.0])));
    }

    const F64_INTO_WORDS_ENV: &str = "SIMPLE_TEST_F64_INTO_WORDS_OP";
    const F64_INTO_WORDS_PANIC_LINE: &str =
        "Runtime error: array extend: a packed [f64] array cannot be copied into a [u64] array (a float is not converted). Refusing to copy.";

    fn words(values: &[i64]) -> RuntimeValue {
        let array = rt_array_new_with_cap_u64(values.len() as i64);
        for v in values {
            assert!(rt_typed_words_u64_push(array, *v));
        }
        array
    }

    /// Child: extend a `[u64]` destination from a packed f64 source. Prints
    /// NO-TRAP and the destination when the extend returns.
    #[test]
    fn packed_f64_extend_into_words_child() {
        let Ok(op) = std::env::var(F64_INTO_WORDS_ENV) else {
            return;
        };
        let dst = words(&[7, 9]);
        let count = if op == "all" { 3 } else { 1 };
        let _ = rt_array_extend_i64(dst, packed(&[1.5, 2.5, 3.5]), count);
        println!("NO-TRAP {op} {}", render(dst));
    }

    /// A packed f64 source extended into a `[u64]` destination is a type
    /// error in both runtimes (the C twin is rt_array_extend_i64's mixed
    /// branch): no float is converted into an integer word.
    #[test]
    fn packed_f64_extend_into_words_traps() {
        let exe = std::env::current_exe().expect("test binary");
        for op in ["one", "all"] {
            let out = std::process::Command::new(&exe)
                .args([
                    "--exact",
                    "value::collections::tests::packed_f64_tests::packed_f64_extend_into_words_child",
                    "--nocapture",
                    "--test-threads=1",
                ])
                .env(F64_INTO_WORDS_ENV, op)
                .output()
                .expect("spawn child");
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(!stdout.contains("NO-TRAP"), "{op}: extend returned: {stdout}");
            assert_eq!(out.status.code(), Some(70), "{op}: status {:?}: {stderr}", out.status);
            assert!(stderr.lines().any(|line| line == F64_INTO_WORDS_PANIC_LINE), "{op}: {stderr}");
        }
    }

    fn tagged(values: &[i64]) -> RuntimeValue {
        let array = rt_array_new(1);
        for v in values {
            assert!(rt_array_push(array, RuntimeValue::from_int(*v)));
        }
        array
    }

    /// `[f64]` in both directions, and integers that do not fit the inline form.
    /// A `[u8]` keeps the low byte of an integer above 255, as push does.
    #[test]
    fn extend_mixed_layouts_keeps_floats_and_wide_integers() {
        let floats = edge_values();
        let count = floats.len() as i64;
        let into_boxed = boxed(&[7.5]);
        assert!(rt_array_extend_i64(into_boxed, packed(&floats), count));
        let into_packed = packed(&[7.5]);
        assert!(rt_array_extend_i64(into_packed, boxed(&floats), count));
        assert_packed_f64(into_packed);
        let want = render(boxed(&[&[7.5], floats.as_slice()].concat()));
        assert_eq!(render(into_boxed), want);
        assert_eq!(render(into_packed), want);

        let wide = [300, -1, (1i64 << 62) + 3, i64::MIN, i64::MAX];
        for source in [tagged(&wide), words(&wide)] {
            for dst in [tagged(&[9]), words(&[9])] {
                assert!(rt_array_extend_i64(dst, source, 5));
                let got: Vec<i64> = (0..rt_array_len(dst)).map(|i| rt_array_get(dst, i).as_int()).collect();
                assert_eq!(got, [9, 300, -1, (1i64 << 62) + 3, i64::MIN, i64::MAX]);
            }
            let bytes = rt_byte_array_new(1);
            let pushed = rt_byte_array_new(1);
            assert!(rt_array_extend_i64(bytes, source, 5));
            for v in wide {
                assert!(rt_array_push(pushed, RuntimeValue::from_int(v)));
            }
            let got: Vec<i64> = (0..5).map(|i| rt_array_get(bytes, i).as_int()).collect();
            assert_eq!(got, [44, 255, 3, 0, 255]);
            assert_eq!(render(bytes), render(pushed));
        }
    }

    /// A u64 above the i64 maximum is a boxed number; its slot is an address.
    #[test]
    fn extend_takes_the_low_byte_of_a_boxed_u64() {
        let source = rt_array_new(1);
        for v in [u64::MAX, (1u64 << 63) + 5] {
            assert!(rt_array_push(source, RuntimeValue::from_u64(v)));
        }
        let bytes = rt_byte_array_new(1);
        assert!(rt_array_extend_i64(bytes, source, 2));
        let got: Vec<i64> = (0..2).map(|i| rt_array_get(bytes, i).as_int()).collect();
        assert_eq!(got, [255, 5]);
    }

    /// Every way one value gets into a byte list: push, push without growing,
    /// index store, and insert at the front and at the end.
    fn stored_bytes(value: RuntimeValue) -> [i64; 5] {
        let bytes = rt_byte_array_new(8);
        assert!(rt_array_push(bytes, value));
        assert!(rt_array_push_no_grow(bytes, value));
        assert!(rt_array_push(bytes, RuntimeValue::from_int(1)));
        assert!(rt_array_set(bytes, 2, value));
        assert!(rt_array_insert(bytes, 0, value));
        assert!(rt_array_insert(bytes, 4, value));
        assert_eq!(rt_array_len(bytes), 5);
        std::array::from_fn(|i| rt_array_get(bytes, i as i64).as_int())
    }

    #[test]
    fn byte_list_stores_the_low_byte_of_every_integer() {
        for v in [0i64, 7, 255, 300, -1, (1 << 61) + 3, i64::MIN + 4] {
            assert_eq!(stored_bytes(RuntimeValue::from_int(v)), [v & 0xff; 5], "{v}");
        }
        for v in [u64::MAX, (1u64 << 63) + 5, 1u64 << 63] {
            assert_eq!(stored_bytes(RuntimeValue::from_u64(v)), [(v & 0xff) as i64; 5], "{v}");
        }
    }

    /// A `[u64]` holding values >= 2^63 preserves unsigned `HeapUInt` across
    /// `rt_array_get`, `rt_array_at`, `rt_array_pop`, `rt_array_remove`,
    /// `rt_array_min`, `rt_array_max`, `rt_array_extend_i64` into a tagged
    /// list, `rt_array_concat`, and display rendering, while a lazily-packed
    /// signed `[i64]` (`LAZY_WORDS`) keeps `-1` signed.
    #[test]
    fn u64_packed_large_values_preserve_unsigned_and_lazy_i64_stays_signed() {
        let display = |v: RuntimeValue| text(crate::value::rt_value_to_string(v));

        let big = words(&[u64::MAX as i64, (1u64 << 63) as i64]);
        assert_eq!(display(big), "[18446744073709551615, 9223372036854775808]");
        assert_eq!(rt_array_get(big, 0).as_heap_u64(), Some(u64::MAX));
        assert_eq!(rt_array_get(big, 1).as_heap_u64(), Some(1u64 << 63));
        assert_eq!(rt_array_min(big).as_heap_u64(), Some(1u64 << 63));
        assert_eq!(rt_array_max(big).as_heap_u64(), Some(u64::MAX));

        let extended = tagged(&[1]);
        assert!(rt_array_extend_i64(extended, big, 2));
        assert_eq!(display(extended), "[1, 18446744073709551615, 9223372036854775808]");
        assert_eq!(rt_array_get(extended, 1).as_heap_u64(), Some(u64::MAX));

        let joined = rt_array_concat(tagged(&[1]), big);
        assert_eq!(display(joined), "[1, 18446744073709551615, 9223372036854775808]");

        let pop_src = words(&[u64::MAX as i64]);
        assert_eq!(rt_array_pop(pop_src).as_heap_u64(), Some(u64::MAX));

        let rem_src = words(&[u64::MAX as i64, 5]);
        assert_eq!(rt_array_remove(rem_src, 0).as_heap_u64(), Some(u64::MAX));

        // Signed control: a lazily-packed `[i64]` array still renders `-1`.
        let signed = tagged(&[-1]);
        let ptr = get_typed_ptr_mut_packed::<RuntimeArray>(signed, HeapObjectType::Array).unwrap();
        unsafe {
            *((*ptr).data as *mut i64) = -1;
            (*ptr).header.gc_flags |= gc_flags::U64_PACKED | gc_flags::LAZY_WORDS;
        }
        assert_eq!(display(signed), "[-1]");
        assert_eq!(rt_array_get(signed, 0).as_heap_u64(), None);
        assert_eq!(rt_array_get(signed, 0).as_int(), -1);
    }

    const EXTEND_TRAP_ENV: &str = "SIMPLE_TEST_EXTEND_TRAP_OP";

    fn byte_list() -> RuntimeValue {
        let bytes = rt_byte_array_new(1);
        assert!(rt_array_push(bytes, RuntimeValue::from_int(7)));
        bytes
    }

    fn joined(op: &str, left: RuntimeValue, right: RuntimeValue, floats: i64) {
        println!("NO-TRAP {op} {}", render(rt_array_concat_checked(left, right, floats)));
    }

    /// Child: extend a packed list by an element it cannot hold, extend with a
    /// non-array source, or store a non-integer into a `[u8]`. Prints NO-TRAP
    /// and the destination when the call returns.
    #[test]
    fn extend_type_trap_child() {
        let Ok(op) = std::env::var(EXTEND_TRAP_ENV) else {
            return;
        };
        let bytes = rt_byte_array_new(1);
        let texts = tagged(&[1]);
        assert!(rt_array_push(texts, rt_string_new(b"a".as_ptr(), 1)));
        let non_int = |kind: &str| match kind {
            "text" => rt_string_new(b"a".as_ptr(), 1),
            "float" => RuntimeValue::from_float(2.5),
            "bool" => RuntimeValue::from_bool(true),
            "nil" => RuntimeValue::NIL,
            other => panic!("unknown non-int {other}"),
        };
        if let Some(rest) = op.strip_prefix("byte_") {
            let (action, kind) = rest.split_once('_').expect("action_kind");
            let dst = byte_list();
            let v = non_int(kind);
            match action {
                "push" => {
                    let _ = rt_array_push(dst, v);
                }
                "pushnogrow" => {
                    let grown = rt_byte_array_new(4);
                    let _ = rt_array_push_no_grow(grown, v);
                    println!("NO-TRAP {op} {}", render(grown));
                    return;
                }
                "set" => {
                    let _ = rt_array_set(dst, 0, v);
                }
                "insert" => {
                    let _ = rt_array_insert(dst, 0, v);
                }
                other => panic!("unknown byte action {other}"),
            }
            println!("NO-TRAP {op} {}", render(dst));
            return;
        }
        if let Some(rest) = op.strip_prefix("extend_nonarray_") {
            let dst = tagged(&[1, 2]);
            let (src, count) = match rest {
                "text_neg" => (rt_string_new(b"ab".as_ptr(), 2), -1),
                "text_pos" => (rt_string_new(b"ab".as_ptr(), 2), 2),
                "int_neg" => (RuntimeValue::from_int(5), -1),
                "nil_zero" => (RuntimeValue::NIL, 0),
                other => panic!("unknown nonarray {other}"),
            };
            let _ = rt_array_extend_i64(dst, src, count);
            println!("NO-TRAP {op} {}", render(dst));
            return;
        }
        let (dst, src) = match op.as_str() {
            "bytes_from_text" => (bytes, texts),
            "words_from_text" => (words(&[7]), texts),
            "bytes_from_f64" => (bytes, packed(&[1.5, 2.5])),
            "f64_from_ints" => (packed(&[1.5]), tagged(&[1, 2])),
            "control" => (bytes, tagged(&[1, 2])),
            "concat_f64_ints" => return joined(&op, packed(&[1.5]), tagged(&[1, 2]), 0),
            "concat_f64_bytes" => return joined(&op, packed(&[1.5]), byte_list(), 0),
            "concat_boxed_floats_words" => return joined(&op, tagged(&[]), words(&[7]), 1),
            "concat_boxed_floats_texts" => return joined(&op, tagged(&[]), texts, 1),
            "concat_text" => return joined(&op, tagged(&[1]), rt_string_new(b"ab".as_ptr(), 2), 0),
            "concat_int" => return joined(&op, tagged(&[1]), RuntimeValue::from_int(5), 0),
            "concat_nil" => return joined(&op, tagged(&[1]), RuntimeValue::NIL, 0),
            "concat_control" => return joined(&op, packed(&[1.5]), packed(&[2.5]), 1),
            "concat_empty_control" => return joined(&op, packed(&[1.5]), words(&[]), 1),
            other => panic!("unknown op {other}"),
        };
        let _ = rt_array_extend_i64(dst, src, 2);
        println!("NO-TRAP {op} {}", render(dst));
    }

    /// The trap ends the process, so each case runs in a child of its own. The
    /// control shows that the child returns when the elements do fit.
    #[test]
    fn extend_by_an_element_of_another_type_traps() {
        let exe = std::env::current_exe().expect("test binary");
        let not_an_integer = "Runtime error: array extend: a list of integers takes only integers. Refusing to copy.";
        let not_an_array = "Runtime error: array concat expects an array argument.";
        let extend_not_an_array = "Runtime error: array extend expects an array argument.";
        for (op, line) in [
            ("bytes_from_text", Some(not_an_integer)),
            ("words_from_text", Some(not_an_integer)),
            ("bytes_from_f64", Some(not_an_integer)),
            ("f64_from_ints", Some(F64_STORE_PANIC_LINE)),
            ("control", None),
            ("extend_nonarray_text_neg", Some(extend_not_an_array)),
            ("extend_nonarray_text_pos", Some(extend_not_an_array)),
            ("extend_nonarray_int_neg", Some(extend_not_an_array)),
            ("extend_nonarray_nil_zero", Some(extend_not_an_array)),
            ("byte_push_text", Some(not_an_integer)),
            ("byte_push_float", Some(not_an_integer)),
            ("byte_push_bool", Some(not_an_integer)),
            ("byte_push_nil", Some(not_an_integer)),
            ("byte_pushnogrow_nil", Some(not_an_integer)),
            ("byte_set_text", Some(not_an_integer)),
            ("byte_set_float", Some(not_an_integer)),
            ("byte_set_bool", Some(not_an_integer)),
            ("byte_set_nil", Some(not_an_integer)),
            ("byte_insert_text", Some(not_an_integer)),
            ("byte_insert_float", Some(not_an_integer)),
            ("byte_insert_bool", Some(not_an_integer)),
            ("byte_insert_nil", Some(not_an_integer)),
            ("concat_f64_ints", Some(F64_STORE_PANIC_LINE)),
            ("concat_f64_bytes", Some(F64_STORE_PANIC_LINE)),
            ("concat_boxed_floats_words", Some(F64_STORE_PANIC_LINE)),
            ("concat_boxed_floats_texts", Some(F64_STORE_PANIC_LINE)),
            ("concat_text", Some(not_an_array)),
            ("concat_int", Some(not_an_array)),
            ("concat_nil", Some(not_an_array)),
            ("concat_control", None),
            ("concat_empty_control", None),
        ] {
            let out = std::process::Command::new(&exe)
                .args([
                    "--exact",
                    "value::collections::tests::packed_f64_tests::extend_type_trap_child",
                    "--nocapture",
                    "--test-threads=1",
                ])
                .env(EXTEND_TRAP_ENV, op)
                .output()
                .expect("spawn child");
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(stdout.contains("NO-TRAP"), line.is_none(), "{op}: {stdout}");
            let status = if line.is_some() { 70 } else { 0 };
            assert_eq!(out.status.code(), Some(status), "{op}: {stderr}");
            if let Some(line) = line {
                assert!(stderr.lines().any(|l| l == line), "{op}: {stderr}");
            }
        }
    }

    /// `packed f64 + [u64]` (reachable only through `any`/unsafe) is the
    /// boxed array of both sides' values, in either order — the C lane's
    /// rt_array_concat answers the same.
    #[test]
    fn concat_packed_f64_with_words_boxes_both_sides() {
        let big: i64 = (1i64 << 62) + 3;
        let left = rt_array_concat(packed(&[1.5, -0.0]), words(&[7, big]));
        let right = rt_array_concat(words(&[7, big]), packed(&[1.5, -0.0]));
        for (r, f0, w0) in [(left, 0, 2), (right, 2, 0)] {
            assert!(!r.is_nil(), "concat must not refuse a mixed pair");
            assert_eq!(rt_array_len(r), 4);
            assert_eq!(flags(r) & (gc_flags::U64_PACKED | gc_flags::F64_PACKED), 0, "result is boxed");
            assert_eq!(rt_array_get(r, f0).as_float(), 1.5);
            assert_eq!(rt_array_get(r, f0 + 1).as_float().to_bits(), (-0.0f64).to_bits());
            assert_eq!(rt_array_get(r, w0).as_int(), 7);
            assert_eq!(crate::value::sffi::value_ops::rt_value_as_u64(rt_array_get(r, w0 + 1)), big);
        }
    }

    #[test]
    fn simd_consumers_read_packed_doubles() {
        use crate::value::simd::rt_vec_sum;
        let values = [1.5, 2.25, -0.75, 4.0];
        assert_eq!(render(rt_vec_sum(packed(&values))), render(rt_vec_sum(boxed(&values))));
    }
}

/// A byte-sliced delimiter can be one byte of a UTF-8 character ("é" is
/// C3 A9); splitting on it slices inside that character, which panicked in
/// `rt_string_split` and `rt_string_split_limit`. The parts are byte ranges.
#[test]
fn split_on_a_byte_inside_a_utf8_character_does_not_panic() {
    let text = "h\u{e9}llo";
    let lone = [0xA9u8];
    let delimiter = super::rt_string_new(lone.as_ptr(), 1);
    let split = collections::rt_string_split(text_value(text), delimiter);
    assert_eq!(rt_array_len(split), 2);
    let limited = collections::rt_string_split_limit(text_value(text), delimiter, 5);
    assert_eq!(rt_array_len(limited), 2);
}

/// `rt_index_get` on a tuple counts a negative index from the end, like the
/// array arm and the interpreter (it answered nil), and an index outside the
/// tuple is nil on every lane but a JIT run, which reports it.
/// Bug: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 3)
#[test]
fn index_get_tuple_negative_index_counts_from_the_end() {
    let tuple = rt_tuple_new(3);
    for i in 0..3u64 {
        rt_tuple_set(tuple, i, RuntimeValue::from_int(10 + i as i64));
    }
    let at = |i: i64| rt_index_get(tuple, RuntimeValue::from_int(i));
    assert_eq!(at(0).as_int(), 10);
    assert_eq!(at(2).as_int(), 12);
    assert_eq!(at(-1).as_int(), 12);
    assert_eq!(at(-3).as_int(), 10);
    assert!(at(3).is_nil());
    assert!(at(-4).is_nil());
}

/// Owner decision 2026-12-04: erased `.to_int()` -- text is Option-shaped
/// (tagged int / NIL), numbers convert to a tagged int.
#[test]
fn rt_any_to_int_opt_text_is_option_and_numbers_convert() {
    let ok = unsafe { super::rt_string_new(b"12".as_ptr(), 2) };
    let bad = unsafe { super::rt_string_new(b"x1".as_ptr(), 2) };
    assert_eq!(super::rt_any_to_int_opt(ok), RuntimeValue::from_int(12));
    assert!(super::rt_any_to_int_opt(bad).is_nil());
    assert_eq!(super::rt_any_to_int_opt(RuntimeValue::from_float(5.9)), RuntimeValue::from_int(5));
    assert_eq!(super::rt_any_to_int_opt(RuntimeValue::from_int(-7)), RuntimeValue::from_int(-7));
}

#[test]
fn object_unscoped_answers_the_creation_owner() {
    // The release decision follows the specific scope that created the value.
    extern "C" {
        fn rt_alloc(size: i64) -> *mut u8;
        fn rt_free(ptr: *mut u8);
    }
    let raw = |p: *mut u8| RuntimeValue((p as u64) | 1);
    let free_block = unsafe { rt_alloc(16) };
    assert_eq!(super::rt_object_unscoped(raw(free_block)), 1);
    assert!(super::rt_transient_array_scope_begin());
    let scoped_block = unsafe { rt_alloc(16) };
    let scoped_array = super::rt_array_new(1);
    let token = -super::rt_transient_array_scope_identity_v1();
    assert!(token < 0);
    assert_eq!(super::rt_object_unscoped(raw(scoped_block)), token);
    assert_eq!(super::rt_object_unscoped(scoped_array), token);
    assert_eq!(super::rt_object_release_ok(token), 1);
    // Made before the scope began: still unowned while it is live.
    assert_eq!(super::rt_object_unscoped(raw(free_block)), 1);
    assert!(super::rt_transient_array_scope_pause());
    let paused_block = unsafe { rt_alloc(16) };
    assert_eq!(super::rt_object_unscoped(raw(paused_block)), 1);
    assert_eq!(super::rt_object_release_ok(token), 1);
    assert!(super::rt_transient_array_scope_end());
    assert_eq!(super::rt_object_release_ok(token), 0);
    assert!(super::rt_transient_array_scope_begin());
    assert_eq!(super::rt_object_release_ok(token), 0);
    assert!(super::rt_transient_array_scope_end());
    assert_eq!(super::rt_object_release_ok(1), 1);
    assert_eq!(super::rt_object_release_ok(0), 0);
    assert_eq!(super::rt_object_unscoped(RuntimeValue::from_int(3)), 0);
    assert_eq!(super::rt_object_unscoped(RuntimeValue::NIL), 0);
    unsafe {
        rt_free(paused_block);
        rt_free(free_block);
    }
    // Freed / unregistered raw pointers must fail closed with 0 both outside and inside a scope.
    assert_eq!(super::rt_object_unscoped(raw(free_block)), 0);
    assert!(super::rt_transient_array_scope_begin());
    assert_eq!(super::rt_object_unscoped(raw(free_block)), 0);
    assert!(super::rt_transient_array_scope_end());
}

#[test]
fn rt_array_u8_index_checked_packed_and_tagged_parity() {
    let vals: [i64; 5] = [0, 8, 24, 30, 248];

    // 1. Packed BYTES [u8]
    let bytes = super::rt_byte_array_new(vals.len() as u64);
    for &v in &vals {
        assert!(super::rt_typed_bytes_u8_push(bytes, v));
    }
    for (i, &want) in vals.iter().enumerate() {
        assert_eq!(super::rt_array_u8_index_checked(bytes, i as i64), want);
        assert_eq!(
            super::rt_array_u8_index_checked(bytes, i as i64 - vals.len() as i64),
            want
        );
    }

    // 2. Word-backed U64_PACKED (includes multiples of 8: 0, 8, 24, 248)
    let words = super::rt_array_new_with_cap_u64(vals.len() as i64);
    for &v in &vals {
        assert!(super::rt_typed_words_u64_push(words, v));
    }
    for (i, &want) in vals.iter().enumerate() {
        assert_eq!(super::rt_array_u8_index_checked(words, i as i64), want);
        assert_eq!(
            super::rt_array_u8_index_checked(words, i as i64 - vals.len() as i64),
            want
        );
    }

    // 3. Tagged array (inline ints + negative wrap)
    let tagged = super::rt_array_new(vals.len() as u64);
    for &v in &vals {
        assert!(super::rt_array_push(tagged, RuntimeValue::from_int(v)));
    }
    for (i, &want) in vals.iter().enumerate() {
        assert_eq!(super::rt_array_u8_index_checked(tagged, i as i64), want);
        assert_eq!(
            super::rt_array_u8_index_checked(tagged, i as i64 - vals.len() as i64),
            want
        );
    }

    // 4. Tagged array with boxed HeapInt (wide u64 / i64)
    let heap_arr = super::rt_array_new(2);
    let big_u = (1u64 << 62) | 0xF8;
    let big_i = -(1i64 << 62) + 24;
    assert!(super::rt_array_push(heap_arr, RuntimeValue::from_u64(big_u)));
    assert!(super::rt_array_push(heap_arr, RuntimeValue::from_int(big_i)));
    assert_eq!(super::rt_array_u8_index_checked(heap_arr, 0), (big_u & 0xFF) as i64);
    assert_eq!(super::rt_array_u8_index_checked(heap_arr, 1), big_i & 0xFF);
    assert_eq!(super::rt_array_u8_index_checked(heap_arr, -1), big_i & 0xFF);
}

#[test]
fn typed_u8_and_u32_readers_decode_boxed_wide_integers() {
    let arr = super::rt_array_new(8);
    let u64_max = u64::MAX; // boxed HeapUInt: low 32 bits = 0xFFFF_FFFF, low 8 bits = 0xFF
    let i64_wide = (1i64 << 61) - 1; // 2^61 - 1, boxed HeapInt: low 32 bits = 0xFFFF_FFFF, low 8 bits = 0xFF
    let mixed_u = (1u64 << 63) | 0x1234_5678u64;
    let mixed_i = (1i64 << 61) | 0x2468_ACE0i64;
    for v in [
        RuntimeValue::from_u64(u64_max),
        RuntimeValue::from_int(i64_wide),
        RuntimeValue::from_u64(mixed_u),
        RuntimeValue::from_int(mixed_i),
        RuntimeValue::from_u64(u64_max),
        RuntimeValue::from_int(i64_wide),
        RuntimeValue::from_u64(mixed_u),
        RuntimeValue::from_int(mixed_i),
    ] {
        assert!(super::rt_array_push(arr, v));
    }
    let data = super::rt_array_data_ptr(arr);
    let u8_slot_tagged = data | 1;

    assert_eq!(super::rt_bytes_u8_at(arr, 0), 0xFF);
    assert_eq!(super::rt_bytes_u8_at(arr, 1), 0xFF);
    assert_eq!(super::rt_bytes_u8_at(arr, 2), 0x78);
    assert_eq!(super::rt_bytes_u8_at(arr, 3), 0xE0);

    assert_eq!(super::rt_typed_bytes_u8_data_at(u8_slot_tagged, 0), 0xFF);
    assert_eq!(super::rt_typed_bytes_u8_data_at(u8_slot_tagged, 1), 0xFF);
    assert_eq!(super::rt_typed_bytes_u8_data_at(u8_slot_tagged, 2), 0x78);
    assert_eq!(super::rt_typed_bytes_u8_data_at(u8_slot_tagged, 3), 0xE0);

    assert_eq!(super::rt_typed_words_u32_unchecked(arr, 0), 0xFFFF_FFFF);
    assert_eq!(super::rt_typed_words_u32_unchecked(arr, 1), 0xFFFF_FFFF);
    assert_eq!(super::rt_typed_words_u32_unchecked(arr, 2), 0x1234_5678);
    assert_eq!(super::rt_typed_words_u32_unchecked(arr, 3), 0x2468_ACE0);

    assert_eq!(super::rt_typed_words_u32_data_at(data, 0), 0xFFFF_FFFF);
    assert_eq!(super::rt_typed_words_u32_data_at(data, 1), 0xFFFF_FFFF);
    assert_eq!(super::rt_typed_words_u32_data_at(data, 2), 0x1234_5678);
    assert_eq!(super::rt_typed_words_u32_data_at(data, 3), 0x2468_ACE0);

    let want_le32 = u32::from_le_bytes([0xFF, 0xFF, 0x78, 0xE0]) as i64;
    assert_eq!(super::rt_bytes_u32_le_at(arr, 0), want_le32);
    let want_le64 = u64::from_le_bytes([0xFF, 0xFF, 0x78, 0xE0, 0xFF, 0xFF, 0x78, 0xE0]) as i64;
    assert_eq!(super::rt_bytes_u64_le_at(arr, 0), want_le64);
}

#[test]
fn transient_untrack_pops_trailing_nil_tombstones_without_indexing_tail() {
    super::rt_transient_array_scope_begin();
    // Seed > TRANSIENT_UNTRACK_WINDOW live arrays so window_start > 0.
    let mut kept = Vec::new();
    for _ in 0..80 {
        kept.push(super::rt_array_new(2));
    }
    let baseline_len = super::TRANSIENT_HEAP_SCOPE
        .with(|slot| slot.borrow().as_ref().map(|s| s.objects.len()).unwrap_or(0));
    assert!(baseline_len >= 80);

    // Allocate and immediately free 200 temporary arrays; trailing NILs must
    // pop back to baseline_len and leave the live tail unindexed.
    for _ in 0..200 {
        let tmp = super::rt_array_new(2);
        super::rt_array_free(tmp);
    }
    let (after_len, indexed_after) = super::TRANSIENT_HEAP_SCOPE.with(|slot| {
        let b = slot.borrow();
        let s = b.as_ref().expect("open transient scope");
        (s.objects.len(), s.indexed)
    });
    assert_eq!(after_len, baseline_len);
    assert!(indexed_after <= baseline_len - super::TRANSIENT_UNTRACK_WINDOW + 1);

    // Freeing an older entry below window_start still clears it safely.
    super::rt_array_free(kept[0]);
    let older_cleared = super::TRANSIENT_HEAP_SCOPE.with(|slot| {
        let b = slot.borrow();
        let s = b.as_ref().expect("open transient scope");
        s.objects[0] == RuntimeValue::NIL
    });
    assert!(older_cleared);
    super::rt_transient_array_scope_end();
}

#[test]
fn array_extend_steal_empty_dst_moves_buffer_in_o1_across_layouts() {
    let steal = super::RT_ARRAY_EXTEND_STEAL_EMPTY_DST;

    // 1) Tagged array: empty dst steals src's backing pointer verbatim (0 copies).
    let dst = rt_array_new(4);
    assert!(rt_array_push(dst, RuntimeValue::from_int(99)));
    assert!(rt_array_clear(dst));
    let src = rt_array_new(8);
    for i in 0..8 {
        assert!(rt_array_push(src, RuntimeValue::from_int(100 + i)));
    }
    let old_dst_ptr = rt_array_data_ptr(dst);
    let old_src_ptr = rt_array_data_ptr(src);
    assert_ne!(old_dst_ptr, 0);
    assert_ne!(old_src_ptr, 0);
    assert_ne!(old_dst_ptr, old_src_ptr);

    assert!(rt_array_extend_i64(dst, src, steal));
    assert_eq!(rt_array_data_ptr(dst), old_src_ptr, "dst must take src's buffer pointer in O(1)");
    assert_eq!(rt_array_data_ptr(src), old_dst_ptr, "src must receive dst's old empty buffer");
    assert_eq!(rt_array_len(dst), 8);
    assert_eq!(rt_array_len(src), 0);
    for i in 0..8 {
        assert_eq!(rt_array_get(dst, i).as_int(), 100 + i);
    }
    assert!(rt_array_clear(src));
    rt_array_free(src);
    for i in 0..8 {
        assert_eq!(rt_array_get(dst, i).as_int(), 100 + i);
    }
    rt_array_free(dst);

    // 2) Packed [u8] array: empty dst steals src's byte buffer verbatim.
    let dst_b = rt_byte_array_new(4);
    assert!(rt_typed_bytes_u8_push(dst_b, 1));
    assert!(rt_array_clear(dst_b));
    let src_b = rt_byte_array_new(8);
    for i in 0..6 {
        assert!(rt_typed_bytes_u8_push(src_b, 10 + i));
    }
    let old_src_b_ptr = rt_array_data_ptr(src_b);
    assert!(rt_array_extend_i64(dst_b, src_b, steal));
    assert_eq!(rt_array_data_ptr(dst_b), old_src_b_ptr);
    assert_eq!(rt_array_len(dst_b), 6);
    assert_eq!(rt_array_len(src_b), 0);
    assert!(rt_array_clear(src_b));
    rt_array_free(src_b);
    for i in 0..6 {
        assert_eq!(rt_bytes_u8_at(dst_b, i), 10 + i);
    }
    rt_array_free(dst_b);

    // 3) Packed [u64] array: empty dst steals src's word buffer verbatim.
    let dst_u = rt_array_new_with_cap_u64(4);
    let src_u = rt_array_new_with_cap_u64(8);
    for i in 0..5 {
        assert!(rt_typed_words_u64_push(src_u, (1_i64 << 40) + i));
    }
    let old_src_u_ptr = rt_array_data_ptr(src_u);
    assert!(rt_array_extend_i64(dst_u, src_u, steal));
    assert_eq!(rt_array_data_ptr(dst_u), old_src_u_ptr);
    assert_eq!(rt_array_len(dst_u), 5);
    assert_eq!(rt_array_len(src_u), 0);
    assert!(rt_array_clear(src_u));
    rt_array_free(src_u);
    for i in 0..5 {
        assert_eq!(rt_typed_words_u64_at(dst_u, i), (1_i64 << 40) + i);
    }
    rt_array_free(dst_u);

    // 4) Packed [f64] array: empty dst steals src's double buffer verbatim.
    let dst_f = super::rt_array_new_with_cap_f64(4);
    let src_f = super::rt_array_new_with_cap_f64(8);
    for i in 0..4 {
        assert!(rt_array_push(src_f, RuntimeValue::from_float((i as f64) + 0.5)));
    }
    let old_src_f_ptr = rt_array_data_ptr(src_f);
    assert!(rt_array_extend_i64(dst_f, src_f, steal));
    assert_eq!(rt_array_data_ptr(dst_f), old_src_f_ptr);
    assert_eq!(rt_array_len(dst_f), 4);
    assert_eq!(rt_array_len(src_f), 0);
    assert!(rt_array_clear(src_f));
    rt_array_free(src_f);
    for i in 0..4 {
        assert_eq!(rt_array_get(dst_f, i).as_float(), (i as f64) + 0.5);
    }
    rt_array_free(dst_f);
}

#[test]
fn array_extend_steal_falls_back_when_unsafe_or_normal_sentinel() {
    let steal = super::RT_ARRAY_EXTEND_STEAL_EMPTY_DST;

    // 1) Normal -1 sentinel copies and leaves src untouched.
    let dst = rt_array_new(4);
    let src = rt_array_new(4);
    assert!(rt_array_push(src, RuntimeValue::from_int(7)));
    assert!(rt_array_push(src, RuntimeValue::from_int(8)));
    let src_ptr = rt_array_data_ptr(src);
    assert!(rt_array_extend_i64(dst, src, -1));
    assert_ne!(rt_array_data_ptr(dst), src_ptr);
    assert_eq!(rt_array_len(src), 2);
    assert_eq!(rt_array_len(dst), 2);
    rt_array_free(dst);
    rt_array_free(src);

    // 2) RC-rooted src must NOT be stolen (copies instead; src stays live and intact).
    let dst_rc = rt_array_new(4);
    let src_rc = rt_array_new(4);
    assert!(rt_array_push(src_rc, RuntimeValue::from_int(11)));
    assert!(rt_array_push(src_rc, RuntimeValue::from_int(22)));
    assert!(super::super::rc_graph::rt_rc_share(src_rc));
    let src_rc_ptr = rt_array_data_ptr(src_rc);
    assert!(rt_array_extend_i64(dst_rc, src_rc, steal));
    assert_ne!(rt_array_data_ptr(dst_rc), src_rc_ptr, "RC-rooted src must not be stolen");
    assert_eq!(rt_array_len(src_rc), 2);
    assert_eq!(rt_array_get(src_rc, 0).as_int(), 11);
    assert_eq!(rt_array_len(dst_rc), 2);
    assert_eq!(rt_array_get(dst_rc, 1).as_int(), 22);
    assert!(super::super::rc_graph::rt_rc_release(src_rc));
    rt_array_free(dst_rc);

    // 3) Non-empty dst appends without stealing.
    let dst_ne = rt_array_new(4);
    assert!(rt_array_push(dst_ne, RuntimeValue::from_int(1)));
    let src_ne = rt_array_new(4);
    assert!(rt_array_push(src_ne, RuntimeValue::from_int(2)));
    let src_ne_ptr = rt_array_data_ptr(src_ne);
    assert!(rt_array_extend_i64(dst_ne, src_ne, steal));
    assert_ne!(rt_array_data_ptr(dst_ne), src_ne_ptr);
    assert_eq!(rt_array_len(dst_ne), 2);
    assert_eq!(rt_array_len(src_ne), 1);
    rt_array_free(dst_ne);
    rt_array_free(src_ne);

    // 4) Layout mismatch ([u8] dst <- tagged [i64] src) falls back to element copy.
    let dst_m = rt_byte_array_new(4);
    let src_m = rt_array_new(4);
    assert!(rt_array_push(src_m, RuntimeValue::from_int(42)));
    assert!(rt_array_push(src_m, RuntimeValue::from_int(43)));
    assert!(rt_array_extend_i64(dst_m, src_m, steal));
    assert_eq!(rt_array_len(dst_m), 2);
    assert_eq!(rt_bytes_u8_at(dst_m, 0), 42);
    assert_eq!(rt_bytes_u8_at(dst_m, 1), 43);
    assert_eq!(rt_array_len(src_m), 2);
    rt_array_free(dst_m);
    rt_array_free(src_m);

    // 5) Self-extend (dst == src, empty) is a safe no-op.
    let self_arr = rt_array_new(4);
    assert!(rt_array_extend_i64(self_arr, self_arr, steal));
    assert_eq!(rt_array_len(self_arr), 0);
    rt_array_free(self_arr);
}
