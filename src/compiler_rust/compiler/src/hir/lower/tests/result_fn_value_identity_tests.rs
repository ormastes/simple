//! A `Result`-returning closure passed to a `fn(..) -> Result<..>` slot
//! (2026-12-19): two valid shapes were rejected with E1003 "Result vs Result",
//! which made `orchestrator caret-serve` fail HIR lowering on the seed.

use super::parse_and_lower;

#[test]
fn generic_result_passthrough_call_in_lambda_is_accepted() {
    // `fn f<T>(r: Result<T, text>) -> Result<T, text>` is instantiated from
    // its argument, not left as `Result<any, text>`.
    let source = "fn passthru<T>(result: Result<T, text>, tag: text) -> Result<T, text>:
    if result.is_err(): return Err(tag)
    result

fn read_obj(d: text) -> Result<text, text>:
    Ok(d)

fn decode(m: text, read_object: fn(text) -> Result<text, text>) -> Result<text, text>:
    read_object(m)

fn main() -> i64:
    val r = decode(\"x\", \\d: passthru(read_obj(d), d))
    0
";
    if let Err(e) = parse_and_lower(source) {
        panic!("generic Result passthrough in a lambda must lower: {e}");
    }
}

#[test]
fn try_operator_in_closure_with_other_ok_type_is_accepted() {
    // `?` returns only the Err: `Result<i64, text>?` fits `Result<text, text>`.
    let source = "fn verify(n: i64) -> Result<i64, text>:
    Ok(n)

fn publish(guard: fn() -> Result<text, text>) -> i64:
    0

fn main() -> i64:
    val g = fn() -> Result<text, text>:
        val checked = verify(3)?
        Ok(\"ok\")
    publish(g)
";
    if let Err(e) = parse_and_lower(source) {
        panic!("`?` with a different Ok type inside a closure must lower: {e}");
    }
}

#[test]
fn try_operator_in_closure_with_other_err_type_is_rejected() {
    let source = "fn verify(n: i64) -> Result<i64, i64>:
    Ok(n)

fn publish(guard: fn() -> Result<text, text>) -> i64:
    0

fn main() -> i64:
    val g = fn() -> Result<text, text>:
        val checked = verify(3)?
        Ok(\"ok\")
    publish(g)
";
    let err = parse_and_lower(source).expect_err("`?` of an i64 error into a text-error slot must fail").to_string();
    assert!(err.contains("E1003"), "{err}");
}

#[test]
fn explicit_return_of_other_ok_type_is_still_rejected() {
    let source = "fn verify(n: i64) -> Result<i64, text>:
    Ok(n)

fn publish(guard: fn() -> Result<text, text>) -> i64:
    0

fn main() -> i64:
    val g = fn() -> Result<text, text>:
        if true:
            return verify(3)
        Ok(\"ok\")
    publish(g)
";
    let err = parse_and_lower(source).expect_err("returning Result<i64, text> into Result<text, text> must fail").to_string();
    assert!(err.contains("E1003"), "{err}");
}

#[test]
fn wrapper_with_type_variable_in_another_param_is_not_refined() {
    // `f(r, 5)` may return `Ok(d)` with an i64 payload: the call must not be
    // typed as the wrapped argument's `Result<text, text>`.
    let source = "fn f<T>(r: Result<T, text>, d: T) -> Result<T, text>:
    Ok(d)

fn read_obj(d: text) -> Result<text, text>:
    Ok(d)

fn decode(m: text, read_object: fn(text) -> Result<text, text>) -> Result<text, text>:
    read_object(m)

fn main() -> i64:
    val r = decode(\"x\", \\d: f(read_obj(d), 5))
    0
";
    let err = parse_and_lower(source).expect_err("T used by another parameter must not refine the wrapper").to_string();
    assert!(err.contains("E1003"), "{err}");
}

#[test]
fn wrapper_argument_with_other_fixed_binding_is_not_refined() {
    // `Result<i64, i64>` into `Result<T, text>` does not make the call
    // `Result<i64, i64>`.
    let source = "fn passthru<T>(result: Result<T, text>) -> Result<T, text>:
    result

fn read_i(d: text) -> Result<i64, i64>:
    Ok(1)

fn decode(m: text, read_object: fn(text) -> Result<i64, i64>) -> i64:
    0

fn main() -> i64:
    decode(\"x\", \\d: passthru(read_i(d)))
";
    let err = parse_and_lower(source).expect_err("a different E binding must not be propagated").to_string();
    assert!(err.contains("E1003"), "{err}");
}

#[test]
fn try_operator_with_erased_error_type_is_accepted() {
    // `mk` erases E to `any`: a `?` of `Result<i64, any>` fits a text-error slot.
    let source = "fn mk<E>(e: E) -> Result<i64, E>:
    Err(e)

fn publish(guard: fn() -> Result<text, text>) -> i64:
    0

fn main() -> i64:
    val g = fn() -> Result<text, text>:
        val v = mk(\"bad\")?
        Ok(\"ok\")
    publish(g)
";
    if let Err(e) = parse_and_lower(source) {
        panic!("`?` with an erased error type must lower: {e}");
    }
}

#[test]
fn explicit_return_of_erased_ok_result_is_still_rejected() {
    // Only a `?` early return is judged by E alone, not `return v` whose Ok
    // type is merely erased.
    let source = "fn mk<T>(x: T, tag: text) -> Result<T, text>:
    Ok(x)

fn publish(guard: fn() -> Result<text, text>) -> i64:
    0

fn main() -> i64:
    val g = fn() -> Result<text, text>:
        if true:
            return mk(5, \"t\")
        Ok(\"ok\")
    publish(g)
";
    let err = parse_and_lower(source).expect_err("explicit return of Result<any, text> must not use the `?` rule").to_string();
    assert!(err.contains("E1003"), "{err}");
}
