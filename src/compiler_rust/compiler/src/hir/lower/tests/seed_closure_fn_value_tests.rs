//! Regression & prevention tests for the four P2 closure / fn-value HIR lowering bugs (2026-12-10).

use super::parse_and_lower;

#[test]
fn array_literal_lambda_into_typed_fn_local_is_accepted() {
    let source = "fn main() -> i64:
    val names: [text] = [\"a\"]
    var f: fn(i64) -> [text] = \\x: names
    f = \\x: []
    0
";
    if let Err(e) = parse_and_lower(source) {
        panic!("tail-only array literal lambda into typed fn local must lower: {e}");
    }
}

#[test]
fn array_literal_lambda_with_early_return_mismatch_into_typed_fn_local_is_rejected() {
    let source = "fn main() -> i64:
    val names: [text] = [\"a\"]
    var f: fn(i64) -> [text] = \\x: names
    f = \\x:
        if x > 0:
            return [1]
        []
    0
";
    let err = parse_and_lower(source)
        .expect_err("lambda with early return [1] must still fail against [text]")
        .to_string();
    assert!(err.contains("E1003"), "{err}");
    assert!(err.contains("result differs"), "{err}");
}

#[test]
fn bound_closure_direct_call_with_float_into_int_is_rejected() {
    let source = "fn api(f: fn(i64) -> i64) -> i64:
    f(1)

fn main() -> i64:
    val e = \\x: x
    val a = api(e)
    e(2.5)
    a
";
    let err = parse_and_lower(source)
        .expect_err("direct call e(2.5) after binding e to fn(i64) -> i64 must fail")
        .to_string();
    assert!(err.contains("E1003"), "{err}");
    assert!(err.contains("argument 1 of `e`"), "{err}");
}

#[test]
fn bound_closure_direct_call_with_matching_int_is_accepted() {
    let source = "fn api(f: fn(i64) -> i64) -> i64:
    f(1)

fn main() -> i64:
    val e = \\x: x
    val a = api(e)
    val b = e(5)
    a + b
";
    if let Err(e) = parse_and_lower(source) {
        panic!("direct call e(5) after binding e to fn(i64) -> i64 must lower: {e}");
    }
}

#[test]
fn closure_alias_shares_one_signature_binding() {
    let source = "fn api(f: fn(i64) -> i64) -> i64:
    f(1)

fn apf(f: fn(f64) -> f64) -> f64:
    f(1.5)

fn main() -> i64:
    val e = \\x: x
    val g = e
    val a = api(e)
    val b = apf(g)
    a
";
    let err = parse_and_lower(source)
        .expect_err("alias g must share e's fn(i64) -> i64 binding and reject apf(g)")
        .to_string();
    assert!(err.contains("E1003"), "{err}");
    assert!(err.contains("apf"), "{err}");
}

#[test]
fn closure_alias_created_before_call_with_matching_signature_is_accepted() {
    let source = "fn api1(f: fn(i64) -> i64) -> i64:
    f(1)

fn api2(f: fn(i64) -> i64) -> i64:
    f(2)

fn main() -> i64:
    val e = \\x: x
    val g = e
    api1(e) + api2(g)
";
    if let Err(e) = parse_and_lower(source) {
        panic!("alias g passed to matching fn(i64) -> i64 slot must lower: {e}");
    }
}

#[test]
fn named_fn_unannotated_array_literal_result_is_accepted() {
    let source = "fn empty_names(x: i64):
    []

fn gett(f: fn(i64) -> [text]) -> [text]:
    f(1)

fn main() -> i64:
    val out = gett(empty_names)
    out.len()
";
    if let Err(e) = parse_and_lower(source) {
        panic!("named unannotated fn returning tail-only [] into fn(i64) -> [text] must lower: {e}");
    }
}

#[test]
fn named_fn_unannotated_mismatched_array_literal_result_is_rejected() {
    let source = "fn int_list(x: i64):
    [1, 2]

fn gett(f: fn(i64) -> [text]) -> [text]:
    f(1)

fn main() -> i64:
    val out = gett(int_list)
    out.len()
";
    let err = parse_and_lower(source)
        .expect_err("named unannotated fn returning [i64] must still fail against [text]")
        .to_string();
    assert!(err.contains("E1003"), "{err}");
    assert!(err.contains("int_list"), "{err}");
}
