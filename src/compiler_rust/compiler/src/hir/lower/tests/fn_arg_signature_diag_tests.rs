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
