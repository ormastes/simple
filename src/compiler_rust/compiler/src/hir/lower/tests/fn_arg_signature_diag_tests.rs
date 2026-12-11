//! E1003 on a function argument must name the position that differs.
//! Stage 2 blocker (2026-12-11): `native_build_worker_entry.spl` passed a
//! lambda whose failure arm returned `(rc, [], "...")`; the untyped `[]`
//! defaulted to `[i32]`, and the seed reported the mismatch as
//! "declared `fn(_, _) -> _` but is passed a function `fn(_, _) -> _`".

use super::parse_and_lower;

const LIB: &str = "struct Task:
    paths: [text]

fn run_loop(f: fn(Task) -> (i64, [text], text)) -> i64:
    val r = f(Task(paths: []))
    r.0
";

#[test]
fn fn_arg_mismatch_names_the_differing_result_position() {
    let source = format!(
        "{LIB}
fn main() -> i64:
    val runner: fn(Task) -> (i64, [text], text) = \\t:
        if t.paths.len() > 0:
            (1, [], \"failed\")
        else:
            (0, t.paths, \"\")
    run_loop(runner)
"
    );
    let err = parse_and_lower(&source)
        .expect_err("premise: untyped [] in an if-arm tuple still defaults to [i32]; if this now lowers, delete this test and close the inference-gap bug")
        .to_string();
    assert!(err.contains("E1003"), "{err}");
    assert!(!err.contains("fn(_) -> _"), "signature printed opaquely: {err}");
    assert!(err.contains("result differs"), "no differing position named: {err}");
    assert!(err.contains("[text]") && err.contains("[i32]"), "{err}");
}

#[test]
fn fn_arg_with_typed_empty_array_is_accepted() {
    let source = format!(
        "{LIB}
fn main() -> i64:
    val runner: fn(Task) -> (i64, [text], text) = \\t:
        if t.paths.len() > 0:
            val none: [text] = []
            (1, none, \"failed\")
        else:
            (0, t.paths, \"\")
    run_loop(runner)
"
    );
    if let Err(e) = parse_and_lower(&source) {
        panic!("typed empty array must satisfy the declared signature: {e}");
    }
}

// Todo 1140: an array literal's inferred type carries `size: Some(n)`, so a
// lambda answering `[x, x]` was typed `fn(f64) -> [f64; 2]` and rejected
// against a declared `fn(f64) -> [f64]`, printed as two identical
// signatures. The size is not part of an array's identity (one runtime
// handle; `val a: [f64; 3] = [1.0, 2.0]` is accepted); the element still is.

const APPLY: &str = "fn apply(g: fn(f64) -> [f64], x: f64) -> f64:
    g(x)[0]
";

#[test]
fn array_literal_result_fits_unsized_array_slot() {
    let lambda = format!("{APPLY}\nfn main() -> i64:\n    val r = apply(\\x: [x, x], 2.0)\n    0\n");
    if let Err(e) = parse_and_lower(&lambda) {
        panic!("lambda answering [x, x] must fit fn(f64) -> [f64]: {e}");
    }
    let named =
        format!("{APPLY}\nfn mk(x: f64):\n    [x, x]\n\nfn main() -> i64:\n    val r = apply(mk, 2.0)\n    0\n");
    if let Err(e) = parse_and_lower(&named) {
        panic!("unannotated fn answering [x, x] must fit fn(f64) -> [f64]: {e}");
    }
    let defined_later =
        format!("{APPLY}\nfn main() -> i64:\n    val r = apply(mk, 2.0)\n    0\n\nfn mk(x: f64):\n    [x, x]\n");
    if let Err(e) = parse_and_lower(&defined_later) {
        panic!("unannotated fn defined after its caller must fit fn(f64) -> [f64]: {e}");
    }
    let reassigned = "fn main() -> i64:\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = \\x: [x, x]\n    0\n";
    if let Err(e) = parse_and_lower(reassigned) {
        panic!("[x, x] lambda must be assignable to a fn(f64) -> [f64] local holding [x]: {e}");
    }
}

#[test]
fn array_result_with_other_element_is_still_rejected() {
    let lambda = format!("{APPLY}\nfn main() -> i64:\n    val r = apply(\\x: [\"a\", \"b\"], 2.0)\n    0\n");
    let err = parse_and_lower(&lambda)
        .err()
        .map(|e| e.to_string())
        .unwrap_or_default();
    assert!(
        err.contains("E1003"),
        "[text] result must not fit fn(f64) -> [f64]: {err:?}"
    );
    let named =
        format!("{APPLY}\nfn mk(x: f64):\n    [\"a\"]\n\nfn main() -> i64:\n    val r = apply(mk, 2.0)\n    0\n");
    let err = parse_and_lower(&named).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(
        err.contains("E1003"),
        "unannotated fn answering [text] must not fit: {err:?}"
    );
    let nested = "fn apply2(g: fn(f64) -> [[f64]], x: f64) -> i64:\n    g(x).len()\n\nfn main() -> i64:\n    val r = apply2(\\x: [[\"a\"]], 2.0)\n    0\n";
    let err = parse_and_lower(nested).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(
        err.contains("E1003"),
        "[[text]] result must not fit fn(f64) -> [[f64]]: {err:?}"
    );
    let reassigned = "fn main() -> i64:\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = \\x: [\"a\"]\n    0\n";
    let err = parse_and_lower(reassigned)
        .err()
        .map(|e| e.to_string())
        .unwrap_or_default();
    assert!(
        err.contains("E1003"),
        "[text] lambda must not be assignable to fn(f64) -> [f64]: {err:?}"
    );
}

/// Both sizes given: they must be equal. A declared `[f64; 3]` result is
/// read at index 2 (and binds a const-generic size), so a lambda answering
/// two elements must not fit it; three elements do.
#[test]
fn sized_array_result_needs_the_same_size() {
    let apply3 = "fn apply(g: fn(f64) -> [f64; 3], x: f64) -> f64:\n    g(x)[2]\n";
    let short = format!("{apply3}\nfn main() -> i64:\n    val r = apply(\\x: [x, x], 2.0)\n    0\n");
    let err = parse_and_lower(&short).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(err.contains("E1003"), "[f64; 2] result must not fit fn(f64) -> [f64; 3]: {err:?}");
    let exact = format!("{apply3}\nfn main() -> i64:\n    val r = apply(\\x: [x, x, x], 2.0)\n    0\n");
    if let Err(e) = parse_and_lower(&exact) {
        panic!("[f64; 3] result must fit fn(f64) -> [f64; 3]: {e}");
    }
}
