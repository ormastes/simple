use super::*;

fn text(value: &str) -> RuntimeValue {
    unsafe { rt_string_new(value.as_ptr(), value.len() as u64) }
}

fn text_bytes(value: RuntimeValue) -> Vec<u8> {
    unsafe { std::slice::from_raw_parts(rt_string_data(value), rt_string_len(value) as usize).to_vec() }
}

#[test]
fn signed_add_retains_full_width_and_wraps() {
    for (left, right, expected) in [
        (5, 3, 8),
        ((1i64 << 60) - 1, 1, 1i64 << 60),
        (i64::MAX, 1, i64::MIN),
        (i64::MIN, -1, i64::MAX),
        (i64::MIN, i64::MAX, -1),
    ] {
        assert_eq!(rt_tagged_add(RuntimeValue::from_int(left), RuntimeValue::from_int(right)).as_int(), expected);
    }
    // Keep the existing Rust tagged rt_any_add behavior separately intact.
    assert_eq!(rt_any_add(RuntimeValue::from_int(5), RuntimeValue::from_int(3)).as_int(), 8);
}

#[test]
fn float_and_mixed_add_preserve_registered_numeric_values() {
    for (left, right, expected) in [
        (RuntimeValue::from_float(2.5), RuntimeValue::from_float(0.5), 3.0),
        (RuntimeValue::from_float(2.5), RuntimeValue::from_int(3), 5.5),
        (RuntimeValue::from_int(3), RuntimeValue::from_float(2.5), 5.5),
        (RuntimeValue::from_float(f64::from_bits(0x3ff0000000000001)), RuntimeValue::from_float(0.0), f64::from_bits(0x3ff0000000000001)),
    ] {
        let result = rt_tagged_add(left, right);
        assert!(result.is_float());
        assert_eq!(result.as_float().to_bits(), f64::to_bits(expected));
    }
}

#[test]
fn registered_text_coerces_wide_signed_unsigned_float_and_nil() {
    for (value, expected) in [
        (RuntimeValue::from_int(1i64 << 60), "n=1152921504606846976"),
        (RuntimeValue::from_int(i64::MIN), "n=-9223372036854775808"),
        (RuntimeValue::from_u64(u64::MAX), "n=18446744073709551615"),
        (RuntimeValue::from_float(2.5), "n=2.5"),
        (RuntimeValue::NIL, "n="),
    ] {
        assert_eq!(text_bytes(rt_tagged_add(text("n="), value)), expected.as_bytes());
    }
}

#[test]
fn unsigned_add_and_any_ops_preserve_full_u64_range() {
    let big = RuntimeValue::from_u64(9_223_372_036_854_775_818);
    let add_u1 = rt_tagged_add(big, RuntimeValue::from_int(1));
    assert_eq!(add_u1.as_heap_u64(), Some(9_223_372_036_854_775_819));

    let wrap = rt_tagged_add(RuntimeValue::from_u64(u64::MAX), RuntimeValue::from_int(1));
    assert_eq!(wrap.as_heap_u64(), Some(0));

    let mixed_flt = rt_tagged_add(RuntimeValue::from_u64(8), RuntimeValue::from_float(0.5));
    assert!(mixed_flt.is_float());
    assert_eq!(mixed_flt.as_float(), 8.5);

    let big_flt = rt_tagged_add(big, RuntimeValue::from_float(0.5));
    assert!(big_flt.is_float() && big_flt.as_float() > 9.0e18);

    assert_eq!(rt_any_add(big, RuntimeValue::from_int(1)).as_heap_u64(), Some(9_223_372_036_854_775_819));
    assert_eq!(rt_any_sub(big, RuntimeValue::from_int(1)).as_heap_u64(), Some(9_223_372_036_854_775_817));
    assert_eq!(rt_any_sub(RuntimeValue::from_u64(0), RuntimeValue::from_int(1)).as_heap_u64(), Some(u64::MAX));
    assert_eq!(rt_any_div(big, RuntimeValue::from_int(2)).as_heap_u64(), Some(4_611_686_018_427_387_909));
    assert_eq!(rt_any_mod(big, RuntimeValue::from_int(10)).as_int(), 8);
    assert_eq!(rt_any_gt(big, RuntimeValue::from_int(8)), 1);
    assert_eq!(rt_any_lt(big, RuntimeValue::from_int(8)), 0);
    assert_eq!(rt_any_gt(big, RuntimeValue::from_int(-1)), 1);
    assert_eq!(rt_any_lt(RuntimeValue::from_int(-1), big), 1);

    // [S10] Mixed-sign u64 >= 2^63 with negative i64 promotes to wrapping u64,
    // never falling back to a signed (int64_t) cast on big u64.
    assert_eq!(rt_any_sub(big, RuntimeValue::from_int(-1)).as_heap_u64(), Some(9_223_372_036_854_775_819));
    assert_eq!(rt_any_div(big, RuntimeValue::from_int(-1)).as_int(), 0);

    // [S9] Compact u64 boxing keeps u < 2^60 inline TAG_INT and boxes >= 2^60.
    let small_u = crate::value::rt_value_u64_compact(42);
    assert!(small_u.is_int() && small_u.as_int() == 42);
    let wide_u = crate::value::rt_value_u64_compact(9_223_372_036_854_775_818u64 as i64);
    assert_eq!(wide_u.as_heap_u64(), Some(9_223_372_036_854_775_818));

    // [S6]/[S8] HeapUnit nominal identity, equality, hashing, and casts.
    let dist_5 = crate::value::rt_value_unit((4i64 << 48) | 0x1111, RuntimeValue::from_int(5));
    let dist_5_b = crate::value::rt_value_unit((4i64 << 48) | 0x1111, RuntimeValue::from_int(5));
    let len_5 = crate::value::rt_value_unit((4i64 << 48) | 0x2222, RuntimeValue::from_int(5));
    assert_eq!(crate::value::rt_value_eq(dist_5, dist_5_b), 1);
    assert_eq!(crate::value::rt_value_eq(dist_5, len_5), 0);
    assert_eq!(crate::value::rt_value_eq(dist_5, RuntimeValue::from_int(5)), 0);
    assert_eq!(rt_any_cast_int_checked(dist_5, 64), 5);
    assert_eq!(crate::value::rt_value_as_int(dist_5), 5);
    assert_eq!(rt_any_cast_float_checked(dist_5, 64).as_float(), 5.0);
}

#[test]
fn invalid_numeric_operands_use_exact_failure_protocol() {
    let executable = std::env::current_exe().unwrap();
    for mode in ["nil", "bool", "unregistered"] {
        let output = std::process::Command::new(&executable)
            .args(["--exact", "value::collections::tagged_add_tests::negative_child", "--nocapture"])
            .env("SIMPLE_TAGGED_ADD_NEGATIVE", mode)
            .output().unwrap();
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(String::from_utf8(output.stderr).unwrap(),
            "panic: rt_tagged_add: operands require signed integer, float or text\n");
    }
}

#[test]
fn negative_child() {
    let Ok(mode) = std::env::var("SIMPLE_TAGGED_ADD_NEGATIVE") else { return; };
    let value = match mode.as_str() {
        "nil" => RuntimeValue::NIL,
        "bool" => RuntimeValue::from_bool(true),
        // tags.rs: TAG_INT=0 and TAG_HEAP=1; 4096 is aligned/unregistered.
        "unregistered" => RuntimeValue::from_raw(4096 | 1),
        _ => panic!("unexpected negative mode"),
    };
    rt_tagged_add(value, RuntimeValue::from_int(1));
    panic!("negative numeric operand returned");
}

/// `rt_any_add` is what the seed JIT emits for `any + any`. It had the string
/// and integer lanes only, so two floats were added as shifted heap pointers
/// (`anyf(2) + anyf(4)` printed `657650110958`), while `rt_any_sub`/`mul`/`div`
/// already promoted. A float operand must promote both sides to f64.
#[test]
fn any_add_promotes_float_operands_like_the_other_any_operators() {
    for (left, right, expected) in [
        (RuntimeValue::from_float(2.5), RuntimeValue::from_float(5.0), 7.5),
        (RuntimeValue::from_float(2.5), RuntimeValue::from_int(1), 3.5),
        (RuntimeValue::from_int(1), RuntimeValue::from_float(2.5), 3.5),
    ] {
        let sum = rt_any_add(left, right);
        assert!(sum.is_float(), "float operand must give a float sum");
        assert_eq!(sum.as_float(), expected);
    }
    // The integer and text lanes are unchanged.
    assert_eq!(rt_any_add(RuntimeValue::from_int(40), RuntimeValue::from_int(2)).as_int(), 42);
    assert_eq!(text_bytes(rt_any_add(text("a"), RuntimeValue::from_int(1))), b"a1");
}

#[test]
fn any_add_concatenates_array_operands() {
    use super::{rt_array_get, rt_array_len, rt_array_new, rt_array_push};

    let a = rt_array_new(4);
    assert!(rt_array_push(a, RuntimeValue::from_int(10)));
    assert!(rt_array_push(a, RuntimeValue::from_int(20)));
    let b = rt_array_new(4);
    assert!(rt_array_push(b, RuntimeValue::from_int(30)));
    let c = rt_any_add(a, b);
    assert_eq!(rt_array_len(c), 3);
    assert_eq!(rt_array_get(c, 0).as_int(), 10);
    assert_eq!(rt_array_get(c, 1).as_int(), 20);
    assert_eq!(rt_array_get(c, 2).as_int(), 30);
}
