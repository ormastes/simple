//! Tests for object functionality (objects, closures, enums, unique)

use super::{
    rt_closure_func_ptr,
    rt_closure_get_capture,
    // Closure functions
    rt_closure_new,
    rt_closure_set_capture,
    rt_enum_discriminant,
    rt_enum_id,
    rt_enum_check_variant,
    // Enum functions
    rt_enum_new,
    rt_enum_payload,
    rt_enum_release_fresh,
    rt_float_release_fresh,
    rt_object_class_id,
    rt_object_field_count,
    rt_object_field_get,
    rt_object_field_set,
    // Object functions
    rt_object_new,
    rt_unique_get,
    // Unique functions
    rt_unique_new,
    rt_unique_set,
};
use crate::value::RuntimeValue;

// ============================================================================
// Object Tests
// ============================================================================

#[test]
fn test_object_new() {
    let class_id = 42;
    let field_count = 3;
    let obj = rt_object_new(class_id, field_count);

    assert!(obj.is_heap());
    assert_eq!(rt_object_class_id(obj), class_id as i64);
    assert_eq!(rt_object_field_count(obj), field_count as i64);
}

#[test]
fn test_object_field_set_and_get() {
    let obj = rt_object_new(1, 3);

    // Set fields
    assert!(rt_object_field_set(obj, 0, RuntimeValue::from_int(10)));
    assert!(rt_object_field_set(obj, 1, RuntimeValue::from_int(20)));
    assert!(rt_object_field_set(obj, 2, RuntimeValue::from_int(30)));

    // Get fields
    assert_eq!(rt_object_field_get(obj, 0).as_int(), 10);
    assert_eq!(rt_object_field_get(obj, 1).as_int(), 20);
    assert_eq!(rt_object_field_get(obj, 2).as_int(), 30);
}

#[test]
fn test_object_field_out_of_bounds() {
    let obj = rt_object_new(1, 2);

    // Get out of bounds should return NIL
    let val = rt_object_field_get(obj, 10);
    assert!(val.is_nil());

    // Set out of bounds should return false
    assert!(!rt_object_field_set(obj, 10, RuntimeValue::from_int(99)));
}

#[test]
fn test_object_zero_fields() {
    let obj = rt_object_new(5, 0);

    assert!(obj.is_heap());
    assert_eq!(rt_object_class_id(obj), 5);
    assert_eq!(rt_object_field_count(obj), 0);
}

#[test]
fn test_object_invalid_value() {
    let not_an_object = RuntimeValue::from_int(42);

    assert_eq!(rt_object_class_id(not_an_object), -1);
    assert_eq!(rt_object_field_count(not_an_object), -1);
    assert!(rt_object_field_get(not_an_object, 0).is_nil());
    assert!(!rt_object_field_set(not_an_object, 0, RuntimeValue::from_int(99)));
}

#[test]
fn test_object_multiple_instances() {
    let obj1 = rt_object_new(1, 2);
    let obj2 = rt_object_new(2, 3);

    // Different class IDs
    assert_eq!(rt_object_class_id(obj1), 1);
    assert_eq!(rt_object_class_id(obj2), 2);

    // Different field counts
    assert_eq!(rt_object_field_count(obj1), 2);
    assert_eq!(rt_object_field_count(obj2), 3);

    // Independent field storage
    rt_object_field_set(obj1, 0, RuntimeValue::from_int(100));
    rt_object_field_set(obj2, 0, RuntimeValue::from_int(200));

    assert_eq!(rt_object_field_get(obj1, 0).as_int(), 100);
    assert_eq!(rt_object_field_get(obj2, 0).as_int(), 200);
}

// ============================================================================
// Closure Tests
// ============================================================================

// Test helper function to use as closure body
extern "C" fn test_closure_func(_arg: RuntimeValue) -> RuntimeValue {
    RuntimeValue::from_int(42)
}

extern "C" fn add_captures(_arg: RuntimeValue) -> RuntimeValue {
    // In real usage, would access captures
    RuntimeValue::from_int(99)
}

#[test]
fn test_closure_new() {
    let func_ptr = test_closure_func as *const u8;
    let capture_count = 2;
    let closure = rt_closure_new(func_ptr, capture_count);

    assert!(closure.is_heap());

    // Verify function pointer
    let retrieved_ptr = rt_closure_func_ptr(closure);
    assert_eq!(retrieved_ptr, func_ptr);
}

#[test]
fn test_closure_captures() {
    let func_ptr = add_captures as *const u8;
    let closure = rt_closure_new(func_ptr, 3);

    // Set capture values
    assert!(rt_closure_set_capture(closure, 0, RuntimeValue::from_int(10)));
    assert!(rt_closure_set_capture(closure, 1, RuntimeValue::from_int(20)));
    assert!(rt_closure_set_capture(closure, 2, RuntimeValue::from_int(30)));

    // Get capture values
    assert_eq!(rt_closure_get_capture(closure, 0).as_int(), 10);
    assert_eq!(rt_closure_get_capture(closure, 1).as_int(), 20);
    assert_eq!(rt_closure_get_capture(closure, 2).as_int(), 30);
}

#[test]
fn test_closure_zero_captures() {
    let func_ptr = test_closure_func as *const u8;
    let closure = rt_closure_new(func_ptr, 0);

    assert!(closure.is_heap());
    assert_eq!(rt_closure_func_ptr(closure), func_ptr);
}

#[test]
fn test_closure_capture_out_of_bounds() {
    let func_ptr = test_closure_func as *const u8;
    let closure = rt_closure_new(func_ptr, 2);

    // Get out of bounds should return NIL
    let val = rt_closure_get_capture(closure, 10);
    assert!(val.is_nil());

    // Set out of bounds should return false
    assert!(!rt_closure_set_capture(closure, 10, RuntimeValue::from_int(99)));
}

#[test]
fn test_closure_invalid_value() {
    let not_a_closure = RuntimeValue::from_int(42);

    assert!(rt_closure_func_ptr(not_a_closure).is_null());
    assert!(rt_closure_get_capture(not_a_closure, 0).is_nil());
    assert!(!rt_closure_set_capture(not_a_closure, 0, RuntimeValue::from_int(99)));
}

#[test]
fn test_closure_null_func_ptr() {
    let closure = rt_closure_new(std::ptr::null(), 1);

    assert!(closure.is_heap());
    assert!(rt_closure_func_ptr(closure).is_null());
}

// ============================================================================
// Enum Tests
// ============================================================================

#[test]
fn test_enum_new_with_payload() {
    let enum_id = 1; // Enum type ID
    let discriminant = 1;
    let payload = RuntimeValue::from_int(42);
    let enum_val = rt_enum_new(enum_id, discriminant, payload);

    assert!(enum_val.is_heap());
    assert_eq!(rt_enum_id(enum_val), enum_id as i64);
    assert_eq!(rt_enum_discriminant(enum_val), discriminant as i64);
    assert_eq!(rt_enum_payload(enum_val).as_int(), 42);
}

#[test]
fn test_result_unwrap_returns_payload() {
    let payload = RuntimeValue::from_int(42);
    // Pure-Simple MIR uses legacy enum id 0; the C constructor reserves id 2.
    // Both carry positional Ok=0 and must unwrap to the payload, not the enum.
    for enum_id in [super::RESULT_ENUM_ID, 2] {
        let result = rt_enum_new(enum_id, 0, payload);
        assert!(crate::value::heap::is_registered_heap_ptr(result.as_heap_ptr()));
        assert_eq!(super::rt_unwrap_or_trap(result).as_int(), 42);
    }
}

/// #6953: a user enum's declared index is 0/1 for its first two variants
/// (`MirConstValue.Int` = 0, `.Float` = 1). Unwrapping it — `rt_tuple_get<T>(..)
/// .unwrap()` over a user-enum slot — must return the enum itself, not treat it
/// as Result.Ok/Err (payload swap / "called unwrap on Err" abort).
#[test]
fn test_user_enum_with_ordinal_zero_or_one_is_not_a_result() {
    let user_enum_id = 851_885_673;
    for disc in [0, 1] {
        let value = rt_enum_new(user_enum_id, disc, RuntimeValue::from_int(40));
        assert_eq!(rt_enum_id(super::rt_unwrap_or_trap(value)), i64::from(user_enum_id));
        assert_eq!(rt_enum_id(super::rt_expect_or_trap(value, RuntimeValue::NIL)), i64::from(user_enum_id));
    }
}

/// #6953 round 3: an erased `?` passes expected id 0 and Err index 1. Only a
/// real Result (id 0 or 2) is absent there; a user enum's index-1 variant
/// (`MirConstValue.Float`) is a present value, not an early return.
#[test]
fn test_erased_try_treats_only_result_ids_as_err() {
    let user = rt_enum_new(851_885_673, 1, RuntimeValue::from_int(40));
    assert!(!super::rt_try_is_absent(user, 0, 1));
    for result_id in [super::RESULT_ENUM_ID, 2] {
        assert!(super::rt_try_is_absent(rt_enum_new(result_id, 1, RuntimeValue::NIL), 0, 1));
        assert!(!super::rt_try_is_absent(rt_enum_new(result_id, 0, RuntimeValue::NIL), 0, 1));
    }
}

/// The C runtime builds Result with id 2; the id-0-only readers mis-handled
/// its Err (`.unwrap_or(d)` returned the enum, `.?` said present).
#[test]
fn test_result_readers_accept_the_c_result_id() {
    let err = rt_enum_new(2, 1, RuntimeValue::from_int(9));
    let ok = rt_enum_new(2, 0, RuntimeValue::from_int(42));
    assert_eq!(super::rt_unwrap_or_value(err, RuntimeValue::from_int(7)).as_int(), 7);
    assert_eq!(super::rt_unwrap_or_value(ok, RuntimeValue::from_int(7)).as_int(), 42);
    assert!(!super::rt_is_present(err));
    assert_eq!(super::rt_option_map(err, RuntimeValue::NIL), err);
}

#[test]
fn test_option_unwrap_returns_positional_payload() {
    let result = rt_enum_new(super::OPTION_ENUM_ID, 0, RuntimeValue::from_int(42));
    assert_eq!(super::rt_unwrap_or_trap(result).as_int(), 42);
}

#[test]
fn test_enum_new_nil_payload() {
    let enum_id = 1;
    let discriminant = 0;
    let enum_val = rt_enum_new(enum_id, discriminant, RuntimeValue::NIL);

    assert!(enum_val.is_heap());
    assert_eq!(rt_enum_id(enum_val), enum_id as i64);
    assert_eq!(rt_enum_discriminant(enum_val), discriminant as i64);
    assert!(rt_enum_payload(enum_val).is_nil());
}

#[test]
fn test_enum_multiple_variants() {
    let enum_id = 1; // Same enum type for all variants

    // Variant 0: None
    let none_variant = rt_enum_new(enum_id, 0, RuntimeValue::NIL);
    assert_eq!(rt_enum_discriminant(none_variant), 0);
    assert!(rt_enum_payload(none_variant).is_nil());

    // Variant 1: Some(42)
    let some_variant = rt_enum_new(enum_id, 1, RuntimeValue::from_int(42));
    assert_eq!(rt_enum_discriminant(some_variant), 1);
    assert_eq!(rt_enum_payload(some_variant).as_int(), 42);

    // Variant 2: Error("message")
    use crate::value::rt_string_new;
    let msg = rt_string_new("error".as_ptr(), 5);
    let error_variant = rt_enum_new(enum_id, 2, msg);
    assert_eq!(rt_enum_discriminant(error_variant), 2);
    assert!(rt_enum_payload(error_variant).is_heap());
}

#[test]
fn test_enum_invalid_value() {
    let not_an_enum = RuntimeValue::from_int(42);

    assert_eq!(rt_enum_id(not_an_enum), -1);
    assert_eq!(rt_enum_discriminant(not_an_enum), -1);
    assert!(rt_enum_payload(not_an_enum).is_nil());
}

#[test]
fn test_enum_check_variant_rejects_cross_enum_collision_and_preserves_legacy_zero() {
    let shared_discriminant = 0x183f_6f19;
    let scalar_kind = rt_enum_new(0x3e9d_690b, shared_discriminant, RuntimeValue::NIL);
    let vec16i_kind = rt_enum_new(0x13c7_1209, shared_discriminant, RuntimeValue::NIL);
    let legacy = rt_enum_new(0, shared_discriminant, RuntimeValue::NIL);

    assert!(rt_enum_check_variant(scalar_kind, 0x3e9d_690b, shared_discriminant as i64));
    assert!(!rt_enum_check_variant(vec16i_kind, 0x3e9d_690b, shared_discriminant as i64));
    assert!(!rt_enum_check_variant(scalar_kind, 0x3e9d_690b, (shared_discriminant + 1) as i64));
    assert!(rt_enum_check_variant(legacy, 0x3e9d_690b, shared_discriminant as i64));
    assert!(rt_enum_check_variant(scalar_kind, 0, shared_discriminant as i64));
}

#[test]
fn test_unwrap_or_self_only_unwraps_canonical_option() {
    let option_some = rt_enum_new(super::OPTION_ENUM_ID, 0, RuntimeValue::from_int(42));
    assert_eq!(super::rt_unwrap_or_self(option_some).as_int(), 42);

    let user_enum = rt_enum_new(77, 0, RuntimeValue::from_int(42));
    assert_eq!(super::rt_unwrap_or_self(user_enum), user_enum);
}

#[test]
fn test_unwrap_or_value_checks_enum_identity_and_typed_controls() {
    let payload = RuntimeValue::from_int(42);
    let default = RuntimeValue::from_int(-1);
    let ok_disc = super::hash_variant_discriminant("Ok");
    let err_disc = super::hash_variant_discriminant("Err");
    let some_disc = super::hash_variant_discriminant("Some");
    let none_disc = super::hash_variant_discriminant("None");

    // Variant names are not identities: user Ok/Err values remain opaque.
    let user_ok = rt_enum_new(77, ok_disc, payload);
    let user_err = rt_enum_new(77, err_disc, payload);
    assert_eq!(super::rt_unwrap_or_value(user_ok, default), user_ok);
    assert_eq!(super::rt_unwrap_or_value(user_err, default), user_err);

    let result_ok = rt_enum_new(super::RESULT_ENUM_ID, ok_disc, payload);
    let result_err = rt_enum_new(super::RESULT_ENUM_ID, err_disc, payload);
    assert_eq!(super::rt_unwrap_or_value(result_ok, default), payload);
    assert_eq!(super::rt_unwrap_or_value(result_err, default), default);

    // Both Option encodings are live: compiler constructors use hashed names,
    // while core collection providers still emit ordinal Some=0/None=1.
    for (some, none) in [
        (
            rt_enum_new(super::OPTION_ENUM_ID, some_disc, payload),
            rt_enum_new(super::OPTION_ENUM_ID, none_disc, RuntimeValue::NIL),
        ),
        (
            rt_enum_new(super::OPTION_ENUM_ID, 0, payload),
            rt_enum_new(super::OPTION_ENUM_ID, 1, RuntimeValue::NIL),
        ),
    ] {
        assert_eq!(super::rt_unwrap_or_value(some, default), payload);
        assert_eq!(super::rt_unwrap_or_value(none, default), default);
        assert!(super::rt_is_none(none));
    }
}

#[test]
fn test_unwrap_or_else_lazy_option_result_and_user_enum() {
    use std::sync::atomic::{AtomicI64, Ordering};

    static ZERO_CALLS: AtomicI64 = AtomicI64::new(0);
    static ONE_CALLS: AtomicI64 = AtomicI64::new(0);

    extern "C" fn fallback_zero(closure: RuntimeValue) -> RuntimeValue {
        ZERO_CALLS.fetch_add(1, Ordering::SeqCst);
        let cap = super::rt_closure_get_capture(closure, 0);
        RuntimeValue::from_int(cap.as_int() + 10)
    }
    extern "C" fn fallback_one(closure: RuntimeValue, err: RuntimeValue) -> RuntimeValue {
        ONE_CALLS.fetch_add(1, Ordering::SeqCst);
        let cap = super::rt_closure_get_capture(closure, 0);
        RuntimeValue::from_int(cap.as_int() + err.as_int())
    }

    ZERO_CALLS.store(0, Ordering::SeqCst);
    ONE_CALLS.store(0, Ordering::SeqCst);

    let zero_closure = super::rt_closure_new(fallback_zero as *const u8, 1);
    super::rt_closure_set_capture(zero_closure, 0, RuntimeValue::from_int(5));

    let one_closure = super::rt_closure_new(fallback_one as *const u8, 1);
    super::rt_closure_set_capture(one_closure, 0, RuntimeValue::from_int(100));

    // Flat-nullable present payloads (including 0 and false) return unchanged without calling closure.
    let zero_int = RuntimeValue::from_int(0);
    let false_bool = RuntimeValue::from_bool(false);
    assert_eq!(super::rt_unwrap_or_else(zero_int, zero_closure), zero_int);
    assert_eq!(super::rt_unwrap_or_else(false_bool, zero_closure), false_bool);
    assert_eq!(ZERO_CALLS.load(Ordering::SeqCst), 0);

    // Absent flat nil invokes 0-arg closure with its capture.
    assert_eq!(super::rt_unwrap_or_else(RuntimeValue::NIL, zero_closure).as_int(), 15);
    assert_eq!(ZERO_CALLS.load(Ordering::SeqCst), 1);

    // Boxed Option Some/None (both hashed and ordinal discriminants).
    let some_disc = super::hash_variant_discriminant("Some");
    let none_disc = super::hash_variant_discriminant("None");
    let payload = RuntimeValue::from_int(42);
    for (some, none) in [
        (
            rt_enum_new(super::OPTION_ENUM_ID, some_disc, payload),
            rt_enum_new(super::OPTION_ENUM_ID, none_disc, RuntimeValue::NIL),
        ),
        (
            rt_enum_new(super::OPTION_ENUM_ID, 0, payload),
            rt_enum_new(super::OPTION_ENUM_ID, 1, RuntimeValue::NIL),
        ),
    ] {
        let before = ZERO_CALLS.load(Ordering::SeqCst);
        assert_eq!(super::rt_unwrap_or_else(some, zero_closure), payload);
        assert_eq!(ZERO_CALLS.load(Ordering::SeqCst), before, "Some must not invoke closure");
        assert_eq!(super::rt_unwrap_or_else(none, zero_closure).as_int(), 15);
        assert_eq!(ZERO_CALLS.load(Ordering::SeqCst), before + 1);
    }

    // Boxed Result Ok/Err: Ok is lazy, Err passes error payload to 1-arg closure.
    let ok_disc = super::hash_variant_discriminant("Ok");
    let err_disc = super::hash_variant_discriminant("Err");
    let result_ok = rt_enum_new(super::RESULT_ENUM_ID, ok_disc, payload);
    let result_err = rt_enum_new(super::RESULT_ENUM_ID, err_disc, RuntimeValue::from_int(7));
    assert_eq!(super::rt_unwrap_or_else(result_ok, one_closure), payload);
    assert_eq!(ONE_CALLS.load(Ordering::SeqCst), 0, "Ok must not invoke closure");
    assert_eq!(super::rt_unwrap_or_else(result_err, one_closure).as_int(), 107);
    assert_eq!(ONE_CALLS.load(Ordering::SeqCst), 1);

    // Arbitrary user enum stays opaque and never invokes closure.
    let user_err = rt_enum_new(77, err_disc, payload);
    assert_eq!(super::rt_unwrap_or_else(user_err, one_closure), user_err);
    assert_eq!(ONE_CALLS.load(Ordering::SeqCst), 1);
}

#[test]
fn test_option_probes_reject_forged_heap_handles_without_dereference() {
    // Flat optional payloads are not necessarily tagged RuntimeValues. Values
    // congruent to one modulo eight therefore look heap-shaped even though
    // their masked addresses are invalid. Presence checks and migration-form
    // unwrapping must treat them as raw payloads, never dereference them.
    for raw in [9_u64, 17, (-7_i64) as u64, u64::MAX] {
        let payload = RuntimeValue::from_raw(raw);
        assert!(super::rt_is_some(payload));
        assert!(!super::rt_is_none(payload));
        assert_eq!(super::rt_unwrap_or_self(payload), payload);
    }
}

#[test]
fn test_enum_large_discriminant() {
    let enum_id = 5;
    let discriminant = 999;
    let enum_val = rt_enum_new(enum_id, discriminant, RuntimeValue::from_int(123));

    assert_eq!(rt_enum_discriminant(enum_val), discriminant as i64);
    assert_eq!(rt_enum_payload(enum_val).as_int(), 123);
}

// ============================================================================
// Unique Tests
// ============================================================================

#[test]
fn test_unique_new() {
    let value = RuntimeValue::from_int(42);
    let unique = rt_unique_new(value);

    assert!(unique.is_heap());
}

#[test]
fn test_unique_get() {
    let value = RuntimeValue::from_int(42);
    let unique = rt_unique_new(value);

    let retrieved = rt_unique_get(unique);
    assert_eq!(retrieved.as_int(), 42);
}

#[test]
fn test_unique_set() {
    let initial = RuntimeValue::from_int(10);
    let unique = rt_unique_new(initial);

    // Verify initial value
    assert_eq!(rt_unique_get(unique).as_int(), 10);

    // Set new value
    let new_value = RuntimeValue::from_int(20);
    let result = rt_unique_set(unique, new_value);

    // Should return success (true as bool)
    assert!(result.as_bool());

    // New value should be stored
    assert_eq!(rt_unique_get(unique).as_int(), 20);
}

#[test]
fn test_unique_nil_value() {
    let unique = rt_unique_new(RuntimeValue::NIL);

    assert!(unique.is_heap());
    assert!(rt_unique_get(unique).is_nil());
}

#[test]
fn test_unique_heap_value() {
    use crate::value::rt_array_new;
    let array = rt_array_new(5);
    let unique = rt_unique_new(array);

    let retrieved = rt_unique_get(unique);
    assert!(retrieved.is_heap());
}

#[test]
fn test_unique_multiple_sets() {
    let unique = rt_unique_new(RuntimeValue::from_int(1));

    // Multiple set operations
    let result1 = rt_unique_set(unique, RuntimeValue::from_int(2));
    assert!(result1.as_bool());
    assert_eq!(rt_unique_get(unique).as_int(), 2);

    let result2 = rt_unique_set(unique, RuntimeValue::from_int(3));
    assert!(result2.as_bool());
    assert_eq!(rt_unique_get(unique).as_int(), 3);

    let result3 = rt_unique_set(unique, RuntimeValue::from_int(4));
    assert!(result3.as_bool());

    // Final value
    assert_eq!(rt_unique_get(unique).as_int(), 4);
}

#[test]
fn test_unique_invalid_value() {
    let not_unique = RuntimeValue::from_int(42);

    // Get from non-unique should return NIL
    assert!(rt_unique_get(not_unique).is_nil());

    // Set on non-unique should return false
    let result = rt_unique_set(not_unique, RuntimeValue::from_int(99));
    assert!(!result.as_bool());
}

#[test]
fn test_unique_independent_instances() {
    let unique1 = rt_unique_new(RuntimeValue::from_int(100));
    let unique2 = rt_unique_new(RuntimeValue::from_int(200));

    // Should be independent
    assert_eq!(rt_unique_get(unique1).as_int(), 100);
    assert_eq!(rt_unique_get(unique2).as_int(), 200);

    // Modifying one doesn't affect the other
    rt_unique_set(unique1, RuntimeValue::from_int(999));

    assert_eq!(rt_unique_get(unique1).as_int(), 999);
    assert_eq!(rt_unique_get(unique2).as_int(), 200);
}

// ============================================================================
// Option Map Tests
// ============================================================================

#[test]
fn test_option_map_none() {
    use super::rt_option_map;

    // None.map(closure) should return None/nil
    let none_val = RuntimeValue::NIL;
    let closure = rt_closure_new(std::ptr::null(), 0);
    let result = rt_option_map(none_val, closure);
    assert!(result.is_nil() || super::rt_is_none(result));
}

#[test]
fn test_option_map_none_enum() {
    use super::rt_option_map;

    // Create a proper None enum
    let none_disc = {
        super::hash_variant_discriminant("None") as u32
    };
    let none_val = rt_enum_new(super::OPTION_ENUM_ID, none_disc, RuntimeValue::NIL);
    let custom_none = rt_enum_new(super::OPTION_ENUM_ID + 1, none_disc, RuntimeValue::NIL);
    assert!(super::rt_is_none(none_val));
    assert!(!super::rt_is_none(custom_none));
    let closure = rt_closure_new(std::ptr::null(), 0);
    let result = rt_option_map(none_val, closure);
    // Should return the original None
    assert!(super::rt_is_none(result));
}

#[test]
fn test_option_map_some_with_identity() {
    use super::rt_option_map;

    // Create Some(42) enum
    let some_disc = {
        super::hash_variant_discriminant("Some") as u32
    };
    let some_val = rt_enum_new(super::OPTION_ENUM_ID, some_disc, RuntimeValue::from_int(42));

    // Identity closure: returns its second arg (the payload)
    extern "C" fn identity(_closure: RuntimeValue, payload: RuntimeValue) -> RuntimeValue {
        payload
    }

    let closure = rt_closure_new(identity as *const u8, 0);
    let result = rt_option_map(some_val, closure);

    // Result should be Some(42)
    assert!(!super::rt_is_none(result));
    assert_eq!(rt_enum_id(result), super::OPTION_ENUM_ID as i64);
    let payload = rt_enum_payload(result);
    assert_eq!(payload.as_int(), 42);
}

static RESULT_MAP_CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

extern "C" fn result_map_increment(_closure: RuntimeValue, payload: RuntimeValue) -> RuntimeValue {
    RESULT_MAP_CALLS.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    RuntimeValue::from_int(payload.as_int() + 1)
}

#[test]
fn test_result_map_preserves_err_and_wraps_mapped_ok() {
    RESULT_MAP_CALLS.store(0, std::sync::atomic::Ordering::SeqCst);
    let ok_disc = super::hash_variant_discriminant("Ok");
    let err_disc = super::hash_variant_discriminant("Err");
    let err = rt_enum_new(super::RESULT_ENUM_ID, err_disc, RuntimeValue::from_int(42));
    let ok = rt_enum_new(super::RESULT_ENUM_ID, ok_disc, RuntimeValue::from_int(42));
    let closure = rt_closure_new(result_map_increment as *const u8, 0);

    let mapped_err = super::rt_option_map(err, closure);
    assert_eq!(mapped_err, err);
    let dispatched_err = crate::value::rt_map(err, closure);
    assert_eq!(dispatched_err, err);
    assert_eq!(RESULT_MAP_CALLS.load(std::sync::atomic::Ordering::SeqCst), 0);

    for mapped_ok in [super::rt_option_map(ok, closure), crate::value::rt_map(ok, closure)] {
        assert_eq!(rt_enum_id(mapped_ok), super::RESULT_ENUM_ID as i64);
        assert_eq!(rt_enum_discriminant(mapped_ok), ok_disc as i64);
        assert_eq!(rt_enum_payload(mapped_ok).as_int(), 43);
    }
    assert_eq!(RESULT_MAP_CALLS.load(std::sync::atomic::Ordering::SeqCst), 2);
}


/// `.?` presence, the ONE definition both native backends call
/// (`rt_is_present`), pinned against the tree-walk interpreter's
/// `Expr::ExistsCheck` arm (`compiler/src/interpreter/expr.rs`).
///
/// Regression: doc/08_tracking/bug/native_codegen_dotq_true_on_empty_array_2026-09-13.md
/// — `rt_is_some` answered TRUE for an empty-but-allocated array, so a natively
/// compiled `while arr.?:` never terminated while `.len()` read 0 in the same
/// binary and the interpreter said false.
#[test]
fn dotq_presence_matches_interpreter_exists_check_rule() {
    use crate::value::collections::{rt_array_new, rt_array_pop, rt_array_push, rt_string_new};
    use crate::value::dict::{rt_dict_new, rt_dict_set};

    // Absent: nil and None.
    assert!(!super::rt_is_present(RuntimeValue::NIL));
    assert!(!super::rt_is_present(super::rt_option_none()));

    // Empty collections are ABSENT — this is the whole defect.
    let empty_array = rt_array_new(4);
    assert!(super::rt_is_some(empty_array), "precondition: rt_is_some is the WRONG predicate here");
    assert!(!super::rt_is_present(empty_array), "empty array must be absent for `.?`");

    let empty_dict = rt_dict_new(4);
    assert!(!super::rt_is_present(empty_dict), "empty dict must be absent for `.?`");

    let empty_str = rt_string_new(b"".as_ptr(), 0);
    assert!(!super::rt_is_present(empty_str), "empty string must be absent for `.?`");

    // Non-empty collections are present, and drain back to absent.
    let arr = rt_array_new(4);
    rt_array_push(arr, RuntimeValue::from_int(7));
    assert!(super::rt_is_present(arr));
    rt_array_pop(arr);
    assert!(!super::rt_is_present(arr), "array drained by pop must be absent for `.?`");

    let dict = rt_dict_new(4);
    rt_dict_set(dict, rt_string_new(b"k".as_ptr(), 1), RuntimeValue::from_int(1));
    assert!(super::rt_is_present(dict));

    let text = rt_string_new(b"x".as_ptr(), 1);
    assert!(super::rt_is_present(text));

    // NOT empty-tested, because the interpreter does not test them either:
    // a falsy-but-present payload stays present ("0 is falsy" landmine,
    // doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md).
    assert!(super::rt_is_present(RuntimeValue::from_int(0)));
    assert!(super::rt_is_present(RuntimeValue::from_bool(false)));
    assert!(super::rt_is_present(super::rt_option_some(RuntimeValue::from_int(0))));

    // The Option layer is unwrapped first: Some(<empty array>) is absent,
    // while an explicit Some("") stays present per the `.?` rule.
    assert!(!super::rt_is_present(super::rt_option_some(rt_array_new(4))));
    assert!(super::rt_is_present(super::rt_option_some(arr_with_one())));
    assert!(
        super::rt_is_present(super::rt_option_some(empty_str)),
        "Some(\"\") must be present for `.?`"
    );

    // Result unwraps Ok(v) to check v; Err(_) and Ok("") / Ok([]) are absent.
    let ok_empty_str = rt_enum_new(super::RESULT_ENUM_ID, 0, empty_str);
    let ok_nonempty_str = rt_enum_new(super::RESULT_ENUM_ID, 0, text);
    let ok_empty_arr = rt_enum_new(super::RESULT_ENUM_ID, 0, empty_array);
    assert!(!super::rt_is_present(ok_empty_str), "Ok(\"\") must be absent for `.?`");
    assert!(super::rt_is_present(ok_nonempty_str), "Ok(\"x\") must be present for `.?`");
    assert!(!super::rt_is_present(ok_empty_arr), "Ok([]) must be absent for `.?`");
}

fn arr_with_one() -> RuntimeValue {
    use crate::value::collections::{rt_array_new, rt_array_push};
    let a = rt_array_new(2);
    rt_array_push(a, RuntimeValue::from_int(1));
    a
}

/// `rt_try_is_absent` must be exactly `rt_is_none || rt_enum_check_variant`
/// for every value shape `?` can see (falsy-present payloads included) -- except
/// that an erased `?` (expected id 0) only counts a real Result's Err (#6953:
/// `rt_enum_check_variant` keeps its id-0 wildcard for erased user case arms).
#[test]
fn try_is_absent_equals_is_none_or_err_check() {
    use super::{hash_variant_discriminant, rt_enum_new, rt_is_none, rt_try_is_absent};
    let err = hash_variant_discriminant("Err") as i64;
    let payload = RuntimeValue::from_int(0);
    let values = [
        RuntimeValue::NIL,
        RuntimeValue::from_int(0),
        RuntimeValue::from_int(3),
        rt_enum_new(super::OPTION_ENUM_ID, hash_variant_discriminant("Some"), payload),
        rt_enum_new(super::OPTION_ENUM_ID, hash_variant_discriminant("None"), RuntimeValue::NIL),
        rt_enum_new(super::OPTION_ENUM_ID, 0, payload),
        rt_enum_new(super::OPTION_ENUM_ID, 1, RuntimeValue::NIL),
        rt_enum_new(super::RESULT_ENUM_ID, hash_variant_discriminant("Ok"), payload),
        rt_enum_new(super::RESULT_ENUM_ID, err as u32, payload),
        rt_enum_new(7, err as u32, payload),
        rt_enum_new(7, 1, payload),
    ];
    for v in values {
        for expected_id in [0i64, 1, 7] {
            assert_eq!(
                rt_try_is_absent(v, expected_id, err),
                rt_is_none(v)
                    || (rt_enum_check_variant(v, expected_id, err)
                        && (expected_id != 0 || super::is_result_enum_id(super::rt_enum_id(v) as u32))),
                "value {:#x} expected_id {expected_id}",
                v.0
            );
        }
    }
}

#[test]
fn test_unwrap_or_value_nil_flat_nullable_returns_default() {
    // Absent flat-nullable optional (`i64? = nil`, failed parse_int) is bare nil.
    let default = RuntimeValue::from_int(-1);
    assert_eq!(super::rt_unwrap_or_value(RuntimeValue::NIL, default), default);
    // A present bare payload is still returned unchanged.
    let five = RuntimeValue::from_int(5);
    assert_eq!(super::rt_unwrap_or_value(five, default), five);
}

/// Enum discriminant convention (bug
/// enum_discriminant_convention_split_hashed_seed_vs_positional_pure_simple_2026-08-08):
/// the builtin Option/Result variants use the POSITIONAL convention shared with
/// the pure-Simple compiler (`Result: Ok=0, Err=1`, `Option: Some=0, None=1`)
/// and the C runtime, so a seed-built value read by the other toolchain (or
/// vice versa) decodes to the same variant.
#[test]
fn test_builtin_variant_discriminants_are_positional() {
    assert_eq!(super::hash_variant_discriminant("Ok"), 0);
    assert_eq!(super::hash_variant_discriminant("Err"), 1);
    assert_eq!(super::hash_variant_discriminant("Some"), 0);
    assert_eq!(super::hash_variant_discriminant("None"), 1);

    let some = super::rt_option_some(RuntimeValue::from_int(5));
    let none = super::rt_option_none();
    assert_eq!(rt_enum_discriminant(some), 0);
    assert_eq!(rt_enum_discriminant(none), 1);
    assert_eq!(rt_enum_id(some), super::OPTION_ENUM_ID as i64);
}

/// User variants keep a name-derived tag that can never alias the positional
/// builtin slots 0/1, so a user enum's `Circle` can never decode as `Err`/`None`.
#[test]
fn test_user_variant_discriminants_never_alias_builtin_slots() {
    for name in ["Circle", "Bold", "Ready", "Pending", "A", "Z", "Nothing", "Error", "ok", "none"] {
        let d = super::hash_variant_discriminant(name);
        assert!(d > 1, "user variant {name} aliased a builtin positional slot: {d}");
    }
}

#[test]
fn user_enum_discriminants_equal_declaration_index() {
    use super::{hash_variant_discriminant, register_enum_variants};
    register_enum_variants(["UePosRed", "UePosGreen", "UePosBlue"]);
    assert_eq!(hash_variant_discriminant("UePosRed"), 0);
    assert_eq!(hash_variant_discriminant("UePosGreen"), 1);
    assert_eq!(hash_variant_discriminant("UePosBlue"), 2);
}

#[test]
fn user_enum_shared_variant_same_index_stays_positional() {
    use super::{hash_variant_discriminant, register_enum_variants};
    register_enum_variants(["UeShA", "UeShIdle"]);
    register_enum_variants(["UeShB", "UeShIdle", "UeShC"]);
    assert_eq!(hash_variant_discriminant("UeShIdle"), 1);
}

#[test]
fn user_enum_conflicting_index_is_ambiguous_and_pinned() {
    use super::{hash_variant_discriminant, register_enum_variants};
    register_enum_variants(["UeCfX", "UeCfY"]);
    register_enum_variants(["UeCfY", "UeCfX"]);
    let x = hash_variant_discriminant("UeCfX");
    assert!(x > 1, "ambiguous names keep the name-derived tag, got {x}");
    // A first answer is pinned: later registrations never change it.
    register_enum_variants(["UePinOnly"]);
    let first = hash_variant_discriminant("UePinOnly");
    register_enum_variants(["UePinZ", "UePinOnly"]);
    assert_eq!(first, 0);
    assert_eq!(hash_variant_discriminant("UePinOnly"), first);
}

/// #6953 review: two enums sharing a variant name at different indexes,
/// both declared before any lookup, resolve deterministically (name-derived,
/// never one enum's index leaking into the other).
#[test]
fn user_enum_shared_name_different_index_is_deterministic() {
    use super::{hash_variant_discriminant, register_enum_variants};
    register_enum_variants(["UeDdX", "UeDdShared"]);
    register_enum_variants(["UeDdShared", "UeDdZ"]);
    let d = hash_variant_discriminant("UeDdShared");
    assert!(d > 1, "conflicting shared name must not take either enum's index, got {d}");
    assert_eq!(hash_variant_discriminant("UeDdShared"), d);
    assert_eq!(hash_variant_discriminant("UeDdX"), 0);
    assert_eq!(hash_variant_discriminant("UeDdZ"), 1);
}
/// `rt_is_none_variant` is `rt_is_none` plus the stamp `rt_enum_new_none`
/// leaves on a user variant named `None`: same enum id and discriminant built
/// by plain `rt_enum_new` (another enum's first variant, a `Result`) never
/// match, `rt_is_none` ignores the stamp, and an isolated-thread clone keeps it.
/// seed_jit_any_match_bare_none_arm_misses_user_enum_none_2026-11-27
#[test]
fn none_variant_stamp_is_read_only_by_rt_is_none_variant() {
    use super::{rt_enum_new, rt_enum_new_none, rt_is_none, rt_is_none_variant};
    let q_none = rt_enum_new_none(77, 0, RuntimeValue::NIL);
    let q_none_payload = rt_enum_new_none(77, 2, RuntimeValue::from_int(4));
    let col_red = rt_enum_new(79, 0, RuntimeValue::NIL);
    let same_id_other = rt_enum_new(77, 0, RuntimeValue::NIL);
    assert!(rt_is_none_variant(q_none) && rt_is_none_variant(q_none_payload));
    assert!(!rt_is_none_variant(col_red) && !rt_is_none_variant(same_id_other));
    // The stamp is invisible to the typed-optional test and the enum accessors.
    assert!(!rt_is_none(q_none));
    assert_eq!((super::rt_enum_id(q_none), super::rt_enum_discriminant(q_none)), (77, 0));
    // nil and the builtin None, in both discriminant forms.
    assert!(rt_is_none_variant(RuntimeValue::NIL) && rt_is_none_variant(super::rt_option_none()));
    assert!(rt_is_none_variant(rt_enum_new(1, 1, RuntimeValue::NIL)));
    assert!(!rt_is_none_variant(rt_enum_new(1, 0, RuntimeValue::from_int(3))));
    // Result (id 0) with either discriminant, raw words.
    assert!(!rt_is_none_variant(rt_enum_new(0, 0, RuntimeValue::from_int(3))));
    assert!(!rt_is_none_variant(rt_enum_new(0, 1, RuntimeValue::NIL)));
    assert!(!rt_is_none_variant(RuntimeValue::from_int(0)) && !rt_is_none_variant(RuntimeValue::from_int(5)));
    let cloned = q_none.clone_for_isolated_thread().expect("enum clones");
    assert!(cloned.0 != q_none.0 && rt_is_none_variant(cloned));
    assert!(!rt_is_none_variant(col_red.clone_for_isolated_thread().expect("enum clones")));
}

/// `rt_enum_release_fresh` (twin of the C selfcheck
/// src/runtime/test/rt_enum_release_fresh_selfcheck.c): frees a fresh box
/// once, refuses a double release, unit payloads and non-enum values.
#[test]
fn enum_release_fresh_frees_once_and_refuses_shared_shapes() {
    let fresh = rt_enum_new(0, 0, RuntimeValue::from_int(123_456));
    assert_eq!(rt_enum_payload(fresh).as_int(), 123_456);
    assert_eq!(rt_enum_release_fresh(fresh), 1);
    assert_eq!(rt_enum_release_fresh(fresh), 0, "double release is refused");
    let none = rt_enum_new(1, 1, RuntimeValue::NIL);
    assert_eq!(rt_enum_release_fresh(none), 0, "nil payload is refused");
    let ok_true = rt_enum_new(0, 0, RuntimeValue::from_bool(true));
    assert_eq!(rt_enum_release_fresh(ok_true), 0, "bool payload is refused");
    assert_eq!(rt_enum_release_fresh(RuntimeValue::from_int(42)), 0, "non-enum is refused");
    assert_eq!(rt_enum_release_fresh(RuntimeValue::NIL), 0);
}

#[test]
fn float_release_fresh_frees_once_and_refuses_non_float() {
    let f = RuntimeValue::from_float(0.1);
    assert!(f.is_heap());
    assert_eq!(rt_float_release_fresh(f), 1);
    assert_eq!(rt_float_release_fresh(f), 0, "double release is refused");
    assert_eq!(rt_float_release_fresh(RuntimeValue::from_int(42)), 0);
    assert_eq!(rt_float_release_fresh(RuntimeValue::NIL), 0);
    let e = rt_enum_new(0, 0, RuntimeValue::from_int(7));
    assert_eq!(rt_float_release_fresh(e), 0, "non-float heap object is refused");
    assert_eq!(rt_enum_release_fresh(e), 1);
}

/// Todo 1124: a float box made while a transient scope is live gets no
/// ownership token (its scope may free it and the address be reused).
#[test]
fn float_unscoped_token_is_zero_for_a_scoped_box() {
    use super::rt_float_unscoped_token;
    use crate::value::{rt_transient_array_scope_begin, rt_transient_array_scope_end};
    let f = RuntimeValue::from_float(0.25);
    assert_eq!(rt_float_unscoped_token(f).to_raw(), f.to_raw());
    assert_eq!(rt_float_unscoped_token(RuntimeValue::from_int(3)).to_raw(), 0);
    assert!(rt_transient_array_scope_begin());
    assert_eq!(rt_float_unscoped_token(f).to_raw(), f.to_raw(), "an unrelated scope does not own f");
    let scoped = RuntimeValue::from_float(0.5);
    let token = rt_float_unscoped_token(scoped);
    assert!(rt_transient_array_scope_end());
    assert_eq!(token.to_raw(), 0, "a scope-owned box has no token");
    assert_eq!(rt_float_release_fresh(token), 0);
    assert_eq!(rt_float_release_fresh(rt_float_unscoped_token(f)), 1);
}

#[test]
fn closure_text_borrow_checks_arity_and_keeps_float_facts_and_captures() {
    use super::{rt_closure_borrows_text, rt_closure_boundary_facts, rt_closure_free, rt_closure_new_text_borrow, rt_closure_set_boundary_facts};
    let ordinary = rt_closure_new(std::ptr::null(), 1);
    let marked = rt_closure_new_text_borrow(std::ptr::null(), 1, 0x1802);
    assert_eq!(rt_closure_borrows_text(ordinary, 0x1802), 0);
    assert_eq!(rt_closure_borrows_text(marked, 0x1002), 0);
    assert_eq!(rt_closure_borrows_text(marked, 0x1801), 0);
    assert!(rt_closure_set_capture(marked, 0, RuntimeValue::from_int(6)));
    rt_closure_set_boundary_facts(marked, 0x9803);
    assert_eq!(rt_closure_boundary_facts(marked), 0x9803);
    assert_eq!(rt_closure_borrows_text(marked, 0x1802), 1);
    assert_eq!(rt_closure_get_capture(marked, 0).as_int(), 6);
    rt_closure_free(marked);
    rt_closure_free(ordinary);
}

#[test]
fn closure_boundary_facts_round_trip_and_default_zero() {
    use super::{rt_closure_boundary_facts, rt_closure_set_boundary_facts};
    let closure = rt_closure_new(test_closure_func as *const u8, 1);
    assert_eq!(rt_closure_boundary_facts(closure), 0, "a new closure carries no facts");
    assert_eq!(rt_closure_set_boundary_facts(closure, 0x9803), 1);
    assert_eq!(rt_closure_boundary_facts(closure), 0x9803);
    assert_eq!(rt_closure_func_ptr(closure), test_closure_func as *const u8, "the entry is untouched");
    // Only the 16-bit word is kept.
    assert_eq!(rt_closure_set_boundary_facts(closure, 0x1_0001), 1);
    assert_eq!(rt_closure_boundary_facts(closure), 1);
    // Not a closure: refused, answers 0.
    assert_eq!(rt_closure_set_boundary_facts(RuntimeValue::from_int(5), 0x9803), 0);
    assert_eq!(rt_closure_boundary_facts(RuntimeValue::from_int(5)), 0);
    assert_eq!(rt_closure_boundary_facts(RuntimeValue::from_float(0.25)), 0);
}

#[test]
fn closure_release_fresh_frees_only_an_unpinned_registered_closure() {
    use super::{rt_closure_release, rt_closure_release_fresh, rt_closure_retain};
    let closure = rt_closure_new(test_closure_func as *const u8, 2);
    assert_eq!(rt_closure_release_fresh(closure), 1);
    // Unregistered by the first release (the live count is process-wide and
    // other tests run in parallel, so the registry refusal is the witness).
    assert_eq!(rt_closure_release_fresh(closure), 0, "a second release is refused");
    // A pinned closure belongs to its consumer.
    let pinned = rt_closure_new(test_closure_func as *const u8, 0);
    assert_eq!(rt_closure_retain(pinned), 1);
    assert_eq!(rt_closure_release_fresh(pinned), 0);
    assert_eq!(rt_closure_func_ptr(pinned), test_closure_func as *const u8, "still alive");
    rt_closure_release(pinned);
    // Not a closure: refused.
    assert_eq!(rt_closure_release_fresh(RuntimeValue::from_int(5)), 0);
    assert_eq!(rt_closure_release_fresh(RuntimeValue::from_float(0.5)), 0);
}

#[test]
fn closure_unscoped_answers_zero_for_a_scope_owned_closure() {
    use super::rt_closure_unscoped;
    use crate::value::collections::{rt_transient_array_scope_begin, rt_transient_array_scope_end};
    let free = rt_closure_new(test_closure_func as *const u8, 0);
    assert_eq!(rt_closure_unscoped(free), 1);
    assert!(rt_transient_array_scope_begin());
    let scoped = rt_closure_new(test_closure_func as *const u8, 0);
    assert_eq!(rt_closure_unscoped(scoped), 0, "the scope owns it and frees it at its end");
    assert!(rt_transient_array_scope_end());
    assert_eq!(rt_closure_unscoped(RuntimeValue::from_int(3)), 0);
}

#[test]
fn option_release_local_reclaims_wide_int_and_uint_payload_boxes() {
    use super::{rt_option_release_local, rt_option_some, HeapObjectType};

    let wide_i = RuntimeValue::from_int((1i64 << 62) + 7);
    assert_eq!(wide_i.heap_type(), Some(HeapObjectType::Int));
    let opt_i = rt_option_some(wide_i);
    assert_eq!(opt_i.heap_type(), Some(HeapObjectType::Enum));
    assert_eq!(rt_option_release_local(opt_i), 1);
    assert_eq!(opt_i.heap_type(), None);
    assert_eq!(wide_i.heap_type(), None);
    assert_eq!(rt_option_release_local(opt_i), 0);

    let wide_u = RuntimeValue::from_u64(42u64);
    assert_eq!(wide_u.heap_type(), Some(HeapObjectType::UInt));
    let opt_u = rt_option_some(wide_u);
    assert_eq!(opt_u.heap_type(), Some(HeapObjectType::Enum));
    assert_eq!(rt_option_release_local(opt_u), 1);
    assert_eq!(opt_u.heap_type(), None);
    assert_eq!(wide_u.heap_type(), None);
    assert_eq!(rt_option_release_local(opt_u), 0);

    // Negative UAF control: an RC-rooted wide HeapInt/HeapUInt payload must survive
    // even when the outer unrooted Option box is released.
    let rooted_wide_i = RuntimeValue::from_int((1i64 << 62) + 19);
    assert!(crate::value::rc_graph::rt_rc_share(rooted_wide_i));
    let opt_rooted_i = rt_option_some(rooted_wide_i);
    assert_eq!(rt_option_release_local(opt_rooted_i), 1);
    assert_eq!(opt_rooted_i.heap_type(), None);
    assert_eq!(rooted_wide_i.heap_type(), Some(HeapObjectType::Int));
    assert_eq!(rooted_wide_i.as_int(), (1i64 << 62) + 19);
    crate::value::rc_graph::rt_rc_release(rooted_wide_i);
    assert_eq!(rooted_wide_i.heap_type(), None);

    let rooted_wide_u = RuntimeValue::from_u64(1337u64);
    assert!(crate::value::rc_graph::rt_rc_share(rooted_wide_u));
    let opt_rooted_u = rt_option_some(rooted_wide_u);
    assert_eq!(rt_option_release_local(opt_rooted_u), 1);
    assert_eq!(opt_rooted_u.heap_type(), None);
    assert_eq!(rooted_wide_u.heap_type(), Some(HeapObjectType::UInt));
    assert_eq!(rooted_wide_u.as_heap_u64(), Some(1337u64));
    crate::value::rc_graph::rt_rc_release(rooted_wide_u);
    assert_eq!(rooted_wide_u.heap_type(), None);
}

#[test]
fn raw_f64_option_flag_formats_and_boxes_for_any() {
    use super::{
        rt_box_tagged_option_for_any, rt_enum_id, rt_option_float_bits, rt_option_float_pack, rt_option_float_tag,
        rt_option_float_tagged, rt_option_release_local, OPTION_ENUM_ID, RT_ENUM_FLAG_RAW_F64_PAYLOAD,
    };
    use crate::value::collections::rt_string_data;
    use crate::value::sffi::io_print::{rt_opt_value_to_string, rt_value_to_string};

    let packed = rt_option_float_pack(RuntimeValue::from_raw(0), 1, 1.5);
    assert_eq!(rt_enum_id(packed), OPTION_ENUM_ID as i64);
    let ptr = packed.as_heap_ptr() as *const super::RuntimeEnum;
    assert_ne!(unsafe { (*ptr).header.reserved } & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
    assert_eq!(rt_option_float_tag(packed), 1);
    assert_eq!(rt_option_float_bits(packed) as u64, 1.5_f64.to_bits());
    assert_eq!(rt_option_float_tagged(packed).as_float(), 1.5);

    let to_str = |s: RuntimeValue| unsafe {
        let len = crate::value::collections::rt_string_len(s).max(0) as usize;
        let bytes = std::slice::from_raw_parts(rt_string_data(s), len);
        std::str::from_utf8(bytes).unwrap().to_owned()
    };
    assert_eq!(to_str(rt_value_to_string(packed)), "Option::Some(1.5)");
    assert_eq!(to_str(rt_opt_value_to_string(packed)), "Option::Some(1.5)");
    let boxed_for_any = rt_box_tagged_option_for_any(packed);
    assert_eq!(to_str(rt_value_to_string(boxed_for_any)), "Option::Some(1.5)");
    assert_eq!(rt_option_release_local(packed), 1);
    assert_eq!(rt_option_release_local(boxed_for_any), 1);
}

#[test]
fn option_release_local_respects_scope_tokens_and_quarantines_retired_scopes() {
    use super::{rt_option_none, rt_option_release_local, rt_option_some, HeapObjectType};
    use crate::value::collections::{
        rt_object_release_ok, rt_object_unscoped, rt_transient_array_scope_begin, rt_transient_array_scope_end,
        rt_transient_array_scope_pause,
    };

    // Unscoped wide Some gets token 1 and releases cleanly even after an inner scope closes.
    let outer_wide = RuntimeValue::from_int((1i64 << 62) + 11);
    let outer_opt = rt_option_some(outer_wide);
    let outer_token = rt_object_unscoped(outer_opt);
    assert_eq!(outer_token, 1);

    // Scope-owned wide Some gets negative scope-id token; early release while live works,
    // and scope_end does not double-free it.
    assert!(rt_transient_array_scope_begin());
    let live_wide = RuntimeValue::from_u64(99u64);
    let live_opt = rt_option_some(live_wide);
    let live_token = rt_object_unscoped(live_opt);
    assert!(live_token < 0);
    assert_eq!(rt_object_release_ok(live_token), 1);
    assert_eq!(rt_option_release_local(live_opt), 1);
    assert_eq!(live_opt.heap_type(), None);
    assert_eq!(live_wide.heap_type(), None);

    // A second scope-owned wide Some kept until scope_end is reclaimed by scope_end;
    // its retired token is quarantined (rt_object_release_ok == 0) so no UAF occurs.
    let scoped_wide = RuntimeValue::from_int((1i64 << 62) + 22);
    let scoped_opt = rt_option_some(scoped_wide);
    let retired_token = rt_object_unscoped(scoped_opt);
    assert_eq!(retired_token, live_token);

    // Paused-born wide Some gets token 1 and survives scope_end.
    assert!(rt_transient_array_scope_pause());
    let paused_wide = RuntimeValue::from_u64(123u64);
    let paused_opt = rt_option_some(paused_wide);
    let paused_token = rt_object_unscoped(paused_opt);
    assert_eq!(paused_token, 1);

    assert!(rt_transient_array_scope_end());

    // Negative control: retired scope token must be refused after scope_end.
    assert_eq!(rt_object_release_ok(retired_token), 0);
    assert_eq!(rt_object_release_ok(0), 0);
    assert_eq!(rt_option_release_local(rt_option_none()), 0);

    // Outer and paused-born boxes remain live until released via rt_option_release_local.
    assert_eq!(rt_object_release_ok(outer_token), 1);
    assert_eq!(rt_option_release_local(outer_opt), 1);
    assert_eq!(outer_opt.heap_type(), None);
    assert_eq!(outer_wide.heap_type(), None);

    assert_eq!(paused_opt.heap_type(), Some(HeapObjectType::Enum));
    assert_eq!(paused_wide.heap_type(), Some(HeapObjectType::UInt));
    assert_eq!(rt_object_release_ok(paused_token), 1);
    assert_eq!(rt_option_release_local(paused_opt), 1);
    assert_eq!(paused_opt.heap_type(), None);
    assert_eq!(paused_wide.heap_type(), None);
}

// A copy that hashed to the source's registry shard (1 in 64) used to deadlock:
// the clone allocated while still holding that shard's lock. 1000 copies of one
// source make such a collision certain in practice.
#[test]
fn isolated_thread_leaf_clone_never_allocates_under_the_registry_lock() {
    let (done, finished) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let leaves = [
            crate::value::rt_string_new(b"leaf".as_ptr(), 4),
            RuntimeValue::from_float(0.1),
            RuntimeValue::from_u64(u64::MAX),
            RuntimeValue::from_int(i64::MAX),
        ];
        for leaf in leaves {
            for _ in 0..1000 {
                let copy = leaf.clone_for_isolated_thread().expect("leaf clones");
                assert_ne!(copy.0, leaf.0);
                assert_eq!(copy.heap_type(), leaf.heap_type());
            }
        }
        done.send(()).unwrap();
    });
    finished
        .recv_timeout(std::time::Duration::from_secs(60))
        .expect("leaf clone deadlocked on its registry shard");
}

#[test]
fn rt_enum_new_raw_f64_stamps_flag_formats_and_compares_by_float_value() {
    use super::{
        hash_variant_discriminant, rt_enum_discriminant, rt_enum_id, rt_enum_new, rt_enum_new_raw_f64,
        rt_enum_payload, rt_enum_payload_tagged, RuntimeEnum, RESULT_ENUM_ID, RT_ENUM_FLAG_RAW_F64_PAYLOAD,
    };
    use crate::value::collections::{rt_string_data, rt_string_len};
    use crate::value::sffi::equality::{rt_value_eq, value_hash};
    use crate::value::sffi::io_print::rt_value_to_string;

    let ok_disc = hash_variant_discriminant("Ok");
    let ok_25 = rt_enum_new_raw_f64(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_raw(2.5_f64.to_bits()));
    let ok_pos0 = rt_enum_new_raw_f64(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_raw(0.0_f64.to_bits()));
    let ok_neg0 = rt_enum_new_raw_f64(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_raw((-0.0_f64).to_bits()));
    let ok_nan = rt_enum_new_raw_f64(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_raw(f64::NAN.to_bits()));
    let ok_nan_2 = rt_enum_new_raw_f64(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_raw(f64::NAN.to_bits()));
    let ok_int0 = rt_enum_new(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_int(0));
    let ok_boxed_25 = rt_enum_new(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_float(2.5));

    assert_eq!(rt_enum_id(ok_25), RESULT_ENUM_ID as i64);
    assert_eq!(rt_enum_discriminant(ok_25), ok_disc as i64);
    assert_eq!(rt_enum_payload(ok_25).to_raw(), 2.5_f64.to_bits());
    let tagged_25 = rt_enum_payload_tagged(ok_25);
    assert!(tagged_25.as_heap_float_ptr().is_some());
    assert_eq!(tagged_25.as_float(), 2.5);
    assert_eq!(rt_enum_payload_tagged(ok_int0).as_int(), 0);
    assert_eq!(rt_enum_payload_tagged(ok_boxed_25).to_raw(), rt_enum_payload(ok_boxed_25).to_raw());

    let ptr = ok_25.as_heap_ptr() as *const RuntimeEnum;
    assert_ne!(unsafe { (*ptr).header.reserved } & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
    let ptr_int0 = ok_int0.as_heap_ptr() as *const RuntimeEnum;
    assert_eq!(unsafe { (*ptr_int0).header.reserved } & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);

    // IEEE equality & hash consistency across raw and boxed float payloads
    assert_eq!(rt_value_eq(ok_pos0, ok_neg0), 1);
    assert_eq!(value_hash(ok_pos0), value_hash(ok_neg0));
    assert_eq!(rt_value_eq(ok_pos0, ok_int0), 0);
    assert_eq!(rt_value_eq(ok_nan, ok_nan_2), 0);
    assert_eq!(rt_value_eq(ok_25, ok_boxed_25), 1);
    assert_eq!(value_hash(ok_25), value_hash(ok_boxed_25));

    let to_str = |s: RuntimeValue| unsafe {
        let len = rt_string_len(s).max(0) as usize;
        let bytes = std::slice::from_raw_parts(rt_string_data(s), len);
        std::str::from_utf8(bytes).unwrap().to_owned()
    };
    assert_eq!(to_str(rt_value_to_string(ok_25)), "Result::Ok(2.5)");
    assert_eq!(to_str(rt_value_to_string(ok_int0)), "Result::Ok(0)");
}

static LAST_MAP_IN_RAW: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static LAST_MAP_OUT_RAW: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

extern "C" fn unwrap_err_closure_identity(_closure: RuntimeValue, err: RuntimeValue) -> RuntimeValue {
    assert!(
        err.as_heap_float_ptr().is_some(),
        "closure must receive a boxed HeapFloat, not raw f64 bits"
    );
    LAST_MAP_IN_RAW.store(err.to_raw(), std::sync::atomic::Ordering::SeqCst);
    LAST_MAP_OUT_RAW.store(err.to_raw(), std::sync::atomic::Ordering::SeqCst);
    err
}

extern "C" fn map_add_one_float_closure(_closure: RuntimeValue, val: RuntimeValue) -> RuntimeValue {
    assert!(
        val.as_heap_float_ptr().is_some(),
        "closure must receive a boxed HeapFloat, not raw f64 bits"
    );
    LAST_MAP_IN_RAW.store(val.to_raw(), std::sync::atomic::Ordering::SeqCst);
    let out = RuntimeValue::from_float(val.as_float() + 1.0);
    LAST_MAP_OUT_RAW.store(out.to_raw(), std::sync::atomic::Ordering::SeqCst);
    out
}

extern "C" fn map_const_forged_float_closure(_closure: RuntimeValue, _val: RuntimeValue) -> RuntimeValue {
    RuntimeValue::from_float(1.0_f64 + f64::EPSILON)
}

#[test]
fn raw_f64_enum_unwrap_family_release_clone_and_rc_children() {
    use super::{
        hash_variant_discriminant, rt_closure_new, rt_enum_box_free, rt_enum_new_raw_f64, rt_enum_payload,
        rt_enum_release_fresh, rt_expect_or_trap, rt_is_present, rt_option_map, rt_unwrap_or_else,
        rt_unwrap_or_trap_tagged, rt_unwrap_or_value, RuntimeEnum, OPTION_ENUM_ID, RESULT_ENUM_ID,
        RT_ENUM_FLAG_RAW_F64_PAYLOAD,
    };

    let ok_disc = hash_variant_discriminant("Ok");
    let err_disc = hash_variant_discriminant("Err");
    // 1.0 + EPSILON has raw bits 0x3ff0_0000_0000_0001 (low 3 bits == 0b001 == TAG_HEAP!)
    let forged_heap_float = 1.0_f64 + f64::EPSILON;
    assert_eq!(forged_heap_float.to_bits() & 7, 1);
    let ok_forged = rt_enum_new_raw_f64(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_raw(forged_heap_float.to_bits()));
    let err_forged = rt_enum_new_raw_f64(RESULT_ENUM_ID, err_disc, RuntimeValue::from_raw(forged_heap_float.to_bits()));
    let ok_01 = rt_enum_new_raw_f64(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_raw(0.1_f64.to_bits()));
    let ok_zero = rt_enum_new_raw_f64(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_raw(0.0_f64.to_bits()));
    // Subnormal with raw bits == 3 (SPECIAL_NIL!)
    let ok_subnormal_3 = rt_enum_new_raw_f64(RESULT_ENUM_ID, ok_disc, RuntimeValue::from_raw(3));
    let some_subnormal_3 = rt_enum_new_raw_f64(OPTION_ENUM_ID, 0, RuntimeValue::from_raw(3));

    // Presence check (.?) must see raw f64 bits == 3 (SPECIAL_NIL) as present
    assert!(rt_is_present(ok_subnormal_3));
    assert!(rt_is_present(some_subnormal_3));
    assert!(rt_is_present(ok_forged));

    // Tagged unwrap helpers box raw f64 payloads into lossless HeapFloat without forging TAG_HEAP
    let u_trap = rt_unwrap_or_trap_tagged(ok_forged);
    assert!(u_trap.as_heap_float_ptr().is_some());
    assert_eq!(u_trap.as_float().to_bits(), forged_heap_float.to_bits());

    let u_expect = rt_expect_or_trap(ok_01, RuntimeValue::NIL);
    assert!(u_expect.as_heap_float_ptr().is_some());
    assert_eq!(u_expect.as_float().to_bits(), 0.1_f64.to_bits());

    let u_val = rt_unwrap_or_value(ok_subnormal_3, RuntimeValue::from_float(9.0));
    assert!(u_val.as_heap_float_ptr().is_some());
    assert_eq!(u_val.as_float().to_bits(), 3);

    let err_closure = rt_closure_new(unwrap_err_closure_identity as *const () as *const u8, 0);
    let u_else_ok = rt_unwrap_or_else(ok_forged, err_closure);
    assert!(u_else_ok.as_heap_float_ptr().is_some());
    assert_eq!(u_else_ok.as_float().to_bits(), forged_heap_float.to_bits());

    let u_else_err = rt_unwrap_or_else(err_forged, err_closure);
    assert!(u_else_err.as_heap_float_ptr().is_some());
    assert_eq!(u_else_err.as_float().to_bits(), forged_heap_float.to_bits());

    // rt_option_map must box raw f64 payload before calling closure and stamp
    // RT_ENUM_FLAG_RAW_F64_PAYLOAD on Result::Ok float outputs while keeping
    // Option::Some outputs tagged HeapFloat (so rt_unwrap_or_self never leaks
    // raw float bits). With ClosureCallFacts(consumes(0) | fresh_result()),
    // temporary HeapFloats are reclaimed cleanly with zero leak or double-free.
    let facts_both = (2 << super::CLOSURE_FACTS_ARITY_SHIFT) | 1 | super::CLOSURE_FACTS_FRESH_RESULT_BIT;
    let facts_consume_only = (2 << super::CLOSURE_FACTS_ARITY_SHIFT) | 1;

    let add_one_closure = rt_closure_new(map_add_one_float_closure as *const () as *const u8, 0);
    super::rt_closure_set_boundary_facts(add_one_closure, facts_both);
    let mapped_added = rt_option_map(ok_forged, add_one_closure);
    let expected_added = forged_heap_float + 1.0;
    assert_eq!(rt_enum_payload(mapped_added).to_raw(), expected_added.to_bits());
    let added_in = RuntimeValue::from_raw(LAST_MAP_IN_RAW.load(std::sync::atomic::Ordering::SeqCst));
    let added_out = RuntimeValue::from_raw(LAST_MAP_OUT_RAW.load(std::sync::atomic::Ordering::SeqCst));
    assert_eq!(super::rt_float_release_fresh(added_in), 0, "consumed input HeapFloat must already be freed");
    assert_eq!(super::rt_float_release_fresh(added_out), 0, "fresh output HeapFloat must already be freed");

    // Identity closure with consumes(0)+fresh_result() must not double-free payload == result
    let id_closure_facts = rt_closure_new(unwrap_err_closure_identity as *const () as *const u8, 0);
    super::rt_closure_set_boundary_facts(id_closure_facts, facts_both);
    let mapped_forged = rt_option_map(ok_forged, id_closure_facts);
    // Check freed BEFORE allocating any new HeapFloat (avoid LIFO address reuse)
    let id_in = RuntimeValue::from_raw(LAST_MAP_IN_RAW.load(std::sync::atomic::Ordering::SeqCst));
    assert_eq!(super::rt_float_release_fresh(id_in), 0, "identity input HeapFloat freed once cleanly");
    assert_eq!(rt_enum_payload(mapped_forged).to_raw(), forged_heap_float.to_bits());
    let mapped_tagged = super::rt_enum_payload_tagged(mapped_forged);
    assert!(mapped_tagged.as_heap_float_ptr().is_some());
    assert_eq!(mapped_tagged.as_float().to_bits(), forged_heap_float.to_bits());

    // Option::Some mapped to a float must stay tagged HeapFloat (no RAW_F64 flag)
    let opt_int = super::rt_option_some(RuntimeValue::from_int(1));
    let opt_map_closure = rt_closure_new(map_const_forged_float_closure as *const () as *const u8, 0);
    let opt_mapped = rt_option_map(opt_int, opt_map_closure);
    let opt_mapped_ptr = opt_mapped.as_heap_ptr() as *const RuntimeEnum;
    assert_eq!(unsafe { (*opt_mapped_ptr).header.reserved } & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);
    let opt_unwrapped = super::rt_unwrap_or_self(opt_mapped);
    assert!(opt_unwrapped.as_heap_float_ptr().is_some());
    assert_eq!(opt_unwrapped.as_float().to_bits(), forged_heap_float.to_bits());

    // rt_unwrap_or_else with consumes(0) releases temporary boxed_err when not returned,
    // and keeps ownership with caller when identity returns boxed_err itself
    let add_one_consume = rt_closure_new(map_add_one_float_closure as *const () as *const u8, 0);
    super::rt_closure_set_boundary_facts(add_one_consume, facts_consume_only);
    let u_else_added = rt_unwrap_or_else(err_forged, add_one_consume);
    assert!(u_else_added.as_heap_float_ptr().is_some());
    assert_eq!(u_else_added.as_float().to_bits(), expected_added.to_bits());
    let err_in = RuntimeValue::from_raw(LAST_MAP_IN_RAW.load(std::sync::atomic::Ordering::SeqCst));
    assert_eq!(super::rt_float_release_fresh(err_in), 0, "unwrap_or_else consumed Err HeapFloat must be freed");

    let id_consume = rt_closure_new(unwrap_err_closure_identity as *const () as *const u8, 0);
    super::rt_closure_set_boundary_facts(id_consume, facts_consume_only);
    let u_else_id = rt_unwrap_or_else(err_forged, id_consume);
    assert!(u_else_id.as_heap_float_ptr().is_some());
    assert_eq!(u_else_id.as_float().to_bits(), forged_heap_float.to_bits());
    assert_eq!(super::rt_float_release_fresh(u_else_id), 1, "returned Err HeapFloat must remain live for caller");

    // Thread clone keeps raw f64 bits verbatim and preserves RT_ENUM_FLAG_RAW_F64_PAYLOAD
    let cloned = ok_forged
        .clone_for_isolated_thread()
        .expect("raw f64 enum with TAG_HEAP low bit must clone cleanly");
    assert_eq!(rt_enum_payload(cloned).to_raw(), forged_heap_float.to_bits());
    let cloned_ptr = cloned.as_heap_ptr() as *const RuntimeEnum;
    assert_ne!(unsafe { (*cloned_ptr).header.reserved } & RT_ENUM_FLAG_RAW_F64_PAYLOAD, 0);

    // RC graph walk treats raw f64 payload as leaf (0 children)
    assert_eq!(crate::value::collections::rc_graph_children(ok_forged), Some(Vec::new()));

    // 0.0 and raw-bits-3 boxes are never unit singletons and must reclaim cleanly
    assert_eq!(rt_enum_release_fresh(ok_zero), 1);
    assert_eq!(rt_enum_box_free(ok_subnormal_3), 1);
}
