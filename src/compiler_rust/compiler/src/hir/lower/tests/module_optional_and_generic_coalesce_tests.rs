//! Regression tests for:
//! - `seed_module_optional_three_reads_absent_2026-12-25`: module-level optional
//!   constants (`T?` and `Option<T>`) must store tagged `RuntimeValue` words (or
//!   fall back to dynamic init for boxed floats/large u64) so `3` never collides
//!   with `RuntimeValue::NIL` (0x3) and multiples of 8 are never mis-unboxed.
//! - `seed_jit_generic_option_coalesce_refused_2026-12-24`: `x ?? d` of an
//!   `Option<A>` with non-optional `d: A` coalesces to `A` (`TypeId::ANY`) just
//!   like `A?`, while an optional default retains `Option<A>`.

use super::{parse_and_lower, parse_and_lower_lenient};
use simple_runtime::RuntimeValue;

#[test]
fn module_optional_constants_are_tagged_for_both_question_and_option_forms() {
    let src = r#"
val K: i64? = 3
val KO: Option<i64> = 3
const CKO: Option<i64> = 3
var MKO: Option<i64> = 8
val K_I8: Option<i8> = 3
val K_U32: Option<u32> = 3
val K_U64: Option<u64> = 3
val K_N: i64? = nil
val KO_N: Option<i64> = nil
val K_B: bool? = true
val KO_B: Option<bool> = true
val KO_BF: Option<bool> = false
val KO_F: Option<f64> = 3
val K_F: f64? = 3
val PLAIN_I64: i64 = 3
val PLAIN_BOOL: bool = true
"#;
    let hir = parse_and_lower_lenient(src).expect("module with optional constants must lower");
    assert_eq!(hir.global_init_values.get("K").copied(), Some(24));
    assert_eq!(hir.global_init_values.get("KO").copied(), Some(24));
    assert_eq!(hir.global_init_values.get("CKO").copied(), Some(24));
    assert_eq!(hir.global_init_values.get("MKO").copied(), Some(64));
    assert_eq!(hir.global_init_values.get("K_I8").copied(), Some(24));
    assert_eq!(hir.global_init_values.get("K_U32").copied(), Some(24));
    assert_eq!(hir.global_init_values.get("K_U64").copied(), Some(24));
    assert_eq!(hir.global_init_values.get("K_N").copied(), Some(3));
    assert_eq!(hir.global_init_values.get("KO_N").copied(), Some(3));
    assert_eq!(
        hir.global_init_values.get("K_B").copied(),
        Some(RuntimeValue::from_bool(true).to_raw() as i64)
    );
    assert_eq!(
        hir.global_init_values.get("KO_B").copied(),
        Some(RuntimeValue::from_bool(true).to_raw() as i64)
    );
    assert_eq!(
        hir.global_init_values.get("KO_BF").copied(),
        Some(RuntimeValue::from_bool(false).to_raw() as i64)
    );
    assert!(
        !hir.global_init_values.contains_key("KO_F"),
        "Option<f64> = 3 must use dynamic init for float boxing"
    );
    assert!(
        !hir.global_init_values.contains_key("K_F"),
        "f64? = 3 must use dynamic init for float boxing"
    );
    assert!(hir.dynamic_init_globals.contains("KO_F"));
    assert!(hir.dynamic_init_globals.contains("K_F"));
    // Plain non-optional globals must stay raw.
    assert_eq!(hir.global_init_values.get("PLAIN_I64").copied(), Some(3));
    assert_eq!(hir.global_init_values.get("PLAIN_BOOL").copied(), Some(1));
}

#[test]
fn generic_option_coalesce_returns_generic_parameter() {
    let src = r#"
fn opt<A>(x: Option<A>, d: A) -> A:
    x ?? d

fn opt_q<A>(x: A?, d: A) -> A:
    x ?? d

fn keep_opt<A>(x: Option<A>, d: Option<A>) -> Option<A>:
    x ?? d
"#;
    parse_and_lower_lenient(src).expect("Option<A> ?? A must satisfy -> A return");
    parse_and_lower(src).expect("Option<A> ?? A must also lower in strict mode");
}

#[test]
fn generic_option_without_coalesce_or_with_optional_default_still_rejected() {
    let src_unwrapped = r#"
fn bad<A>(x: Option<A>) -> A:
    x
"#;
    let err = parse_and_lower_lenient(src_unwrapped).expect_err("raw Option<A> return for -> A must fail");
    assert!(
        err.to_string().contains("E1003"),
        "expected E1003 for raw Option<A> return, got: {err}"
    );

    let src_opt_default = r#"
fn bad_opt_default<A>(x: Option<A>, d: Option<A>) -> A:
    x ?? d
"#;
    let err = parse_and_lower_lenient(src_opt_default)
        .expect_err("Option<A> ?? Option<A> return for -> A must remain optional and fail");
    assert!(
        err.to_string().contains("E1003"),
        "expected E1003 when default is optional, got: {err}"
    );

    let erased_option_defaults = [
        ("Some(d)", "fn bad<A>(x: Option<A>, d: A) -> A:\n    x ?? Some(d)\n"),
        ("Option.Some(d)", "fn bad<A>(x: Option<A>, d: A) -> A:\n    x ?? Option.Some(d)\n"),
        ("Option::Some(d)", "fn bad<A>(x: Option<A>, d: A) -> A:\n    x ?? Option::Some(d)\n"),
        ("Option::None", "fn bad<A>(x: Option<A>) -> A:\n    x ?? Option::None\n"),
        ("Option.None", "fn bad<A>(x: Option<A>) -> A:\n    x ?? Option.None\n"),
        ("nil", "fn bad<A>(x: Option<A>) -> A:\n    x ?? nil\n"),
        ("None", "fn bad<A>(x: Option<A>) -> A:\n    x ?? None\n"),
    ];
    for (label, src) in erased_option_defaults {
        let err = parse_and_lower_lenient(src)
            .expect_err(&format!("Option<A> ?? {label} returned from -> A must fail with E1003"));
        assert!(
            err.to_string().contains("E1003"),
            "expected E1003 for Option<A> ?? {label}, got: {err}"
        );
    }
}
