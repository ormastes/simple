//! A function value whose body ends in an array LITERAL is accepted where a
//! fn-typed parameter declares the matching unsized array result.
//!
//! The todo-1123 argument check compared the lambda's inferred signature with
//! the declared one structurally. `[]` is typed `[i32; 0]` and `["a"]` is
//! typed `[text; 1]`, so `\task, cache: (0, [], "")` passed to
//! `fn(Task, Cache) -> (i64, [text], text)` was E1003, printed as
//! `fn(_, _) -> _` on both sides. That stopped the Stage 2 build at
//! `src/app/cli/native_build_worker_entry.spl` (`task_runner`).
//! Bug: seed_fn_value_arg_array_literal_result_false_e1003_2026-12-10.
//!
//! The negative half pins what must stay a type error (todo 1110/1123: a
//! function value keeps one signature; nothing is widened). Every negative goes
//! through `hir::lower`; of the two positive legs only the JIT one does (the
//! interpreter leg evaluates the AST and never runs this check).

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};

fn lower(main: &str) -> Result<mir::MirModule, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, main).unwrap();
    simple_compiler::interpreter::clear_module_cache();
    simple_compiler::interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    let hir_module = hir::lower(&module).map_err(|e| e.to_string())?;
    mir::lower_to_mir(&hir_module).map_err(|e| e.to_string())
}

fn interp_run(src: &str) -> Result<i64, String> {
    simple_compiler::interpreter::clear_module_cache();
    simple_compiler::interpreter::clear_interpreter_state();
    let source = format!("{src}\nmain = main()\n");
    let module = simple_parser::Parser::new(&source).parse().map_err(|e| e.to_string())?;
    simple_compiler::interpreter::evaluate_module(&module.items)
        .map(i64::from)
        .map_err(|e| e.to_string())
}

fn jit_run(src: &str) -> Result<i64, String> {
    let m = lower(src)?;
    let mut jit = JitCompiler::new_static().map_err(|e| e.to_string())?;
    jit.compile_module(&m).map_err(|e| format!("{e:?}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| e.to_string()) }
}

/// Every case on the interpreter AND the Cranelift JIT.
fn check_both(cases: &[(String, i64)]) {
    let mut failures = Vec::new();
    for (src, want) in cases {
        for (engine, got) in [("interpreter", interp_run(src)), ("jit", jit_run(src))] {
            match got {
                Ok(v) if v == *want => {}
                Ok(v) => failures.push(format!("[{engine}] {src:?}: got {v}, want {want}")),
                Err(e) => failures.push(format!("[{engine}] {src:?}: error: {e}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn assert_type_mismatch(src: &str) {
    let err = lower(src).expect_err("the call must not lower");
    assert!(err.contains("E1003") && err.contains("type mismatch"), "unexpected error: {err}");
}

/// The shape of `win_shm_worker_stdio_loop_v1` and its `task_runner`.
const PRELUDE: &str = "struct Task:
    n: i64
    paths: [text]

struct Cache:
    root: text

fn run(id: text, f: fn(Task, Cache) -> (i64, [text], text)) -> i64:
    val r = f(Task(n: 4, paths: [id, id]), Cache(root: id))
    r[0] * 10 + r[1].len()

fn count(f: fn(i64) -> [text]) -> i64:
    f(1).len()

fn count_ints(f: fn(i64) -> [i64]) -> i64:
    f(1).len()

fn ints(x: i64) -> [i64]:
    [x]

fn second_len(f: fn(i64) -> [text]) -> i64:
    f(1)[1].len()

fn first_float(f: fn(i64) -> [f64]) -> f64:
    f(1)[0]

fn first_n(f: fn(i64) -> [Task]) -> i64:
    f(1)[0].n

";

fn with_main(body: &str) -> String {
    format!("{PRELUDE}fn main() -> i64:\n{body}")
}

#[test]
fn an_array_literal_in_a_tuple_result_matches_the_declared_unsized_array() {
    check_both(&[
        // `[]` in the tuple: a lambda literal, and a local with the declared type.
        (with_main("    run(\"a\", \\task, cache: (task.n, [], \"\"))\n"), 40),
        (
            with_main("    val t: fn(Task, Cache) -> (i64, [text], text) = \\task, cache: (task.n, [], \"\")\n    run(\"a\", t)\n"),
            40,
        ),
        // The Stage 2 blocker: `if` arms, one with `[]`, one with a real array.
        (
            with_main(
                "    val t: fn(Task, Cache) -> (i64, [text], text) = \\task, cache:\n        val rc = task.n - 4\n        if rc != 0:\n            (rc, [], \"failed {rc}\")\n        else:\n            (7, task.paths, \"\")\n    run(\"a\", t)\n",
            ),
            72,
        ),
        // A non-empty literal is `[text; 1]`.
        (with_main("    run(\"a\", \\task, cache: (task.n, [\"x\"], \"\"))\n"), 41),
        // No tuple around the array.
        (with_main("    count(\\x: []) + count(\\x: [\"p\", \"q\"])\n"), 2),
        // An element of the accepted array is read back with the slot's
        // element type: text, f64 and a struct.
        (with_main("    second_len(\\x: [\"p\", \"qq\"])\n"), 2),
        (with_main("    if first_float(\\x: [1.5, 2.5]) == 1.5:\n        1\n    else:\n        0\n"), 1),
        (with_main("    first_n(\\x: [Task(n: 9, paths: [\"z\"])])\n"), 9),
        (with_main("    val mk = \\x: [Task(n: x + 6, paths: [\"z\"])]\n    first_n(mk)\n"), 7),
        // One `[]` closure per slot type.
        (with_main("    val e = \\x: []\n    val g = \\x: []\n    count(e) + count_ints(g)\n"), 0),
    ]);
}

#[test]
fn a_tuple_result_of_another_type_stays_a_type_mismatch() {
    // An array literal of another element type.
    assert_type_mismatch(&with_main("    run(\"a\", \\task, cache: (task.n, [1], \"\"))\n"));
    assert_type_mismatch(&with_main("    count(\\x: [1, 2])\n"));
    // Another scalar element; the `[]` beside it excuses nothing.
    assert_type_mismatch(&with_main("    run(\"a\", \\task, cache: (0.5, [], \"\"))\n"));
    assert_type_mismatch(&with_main("    run(\"a\", \\task, cache: (task.n, [], 3))\n"));
    // Another arity.
    assert_type_mismatch(&with_main("    run(\"a\", \\task, cache: (task.n, []))\n"));
    // A local declared with another signature.
    assert_type_mismatch(&with_main(
        "    val t: fn(Task, Cache) -> (i64, [i64], text) = \\task, cache: (task.n, [1], \"\")\n    run(\"a\", t)\n",
    ));
    // A closure local is bound by the first slot it is passed to.
    assert_type_mismatch(&with_main("    val e = \\x: []\n    count(e) + count_ints(e)\n"));
    assert_type_mismatch(&with_main("    val e = \\x: []\n    count_ints(e) + count(e)\n"));
    // An early `return` of another type: the lambda's type is its TAIL type
    // (`[i32; 0]` here), which says nothing about `return [1, 2]`. Accepting it
    // read an int as text (`second_len` printed -1).
    assert_type_mismatch(&with_main(
        "    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        []\n    second_len(t)\n",
    ));
    assert_type_mismatch(&with_main(
        "    second_len(\\x:\n        if x > 0:\n            return [1, 2]\n        [])\n",
    ));
    assert_type_mismatch(&with_main(
        "    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        []\n    val g = t\n    second_len(g)\n",
    ));
    // A named function keeps the result type it declares.
    assert_type_mismatch(&with_main("    count(ints)\n"));
    // An unsized array is not a declared fixed-length one.
    assert_type_mismatch(
        "fn two(f: fn(i64) -> [text; 2]) -> i64:\n    f(1).len()\n\nfn main() -> i64:\n    val names = [\"a\", \"b\", \"c\"]\n    val dyn: [text] = names\n    two(\\x: dyn)\n",
    );
    // The message names the differing position (release `fn_signature_difference`).
    let err = lower(&with_main("    run(\"a\", \\task, cache: (task.n, [1], \"\"))\n")).expect_err("must not lower");
    assert!(
        err.contains("result differs") && err.contains("[text]") && err.contains("[i64]") && !err.contains("fn(_, _) -> _"),
        "the error must name the differing result position: {err}"
    );
}

/// Bug: seed_lambda_early_return_not_judged_against_fn_slot_2026-12-10.
/// An explicit `return` inside a lambda body must be judged against the
/// fn-typed slot's declared result type, even when the lambda's tail matches
/// the slot (`names: [text]`), across call arguments (#1123) and fn-typed slot
/// writes (#1110).
#[test]
fn a_lambda_early_return_of_another_type_is_a_type_mismatch() {
    let extra = "struct Holder:\n    cb: fn(i64) -> [text]\n\nfn ok_fn(x: i64) -> [text]:\n    [\"ok\", \"yy\"]\n\n";
    let with_extra = |body: &str| format!("{PRELUDE}{extra}fn main() -> i64:\n{body}");

    for body in [
        // 1. Exact reproducer: immutable local with matching `[text]` tail, mismatched `[1, 2]` early return (#1123).
        "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    second_len(t)\n",
        // 2. Immutable alias passed as call argument.
        "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    val g = t\n    second_len(g)\n",
        // 3. Mutable local passed as call argument.
        "    val names: [text] = [\"abc\", \"de\"]\n    var t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    second_len(t)\n",
        // 4. Inline lambda passed directly to a fn-typed parameter.
        "    val names: [text] = [\"abc\", \"de\"]\n    second_len(\\x:\n        if x > 0:\n            return [1, 2]\n        names)\n",
        // 5. Written to an annotated fn-typed slot (`val s: fn(i64) -> [text] = t`, #1110).
        "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    val s: fn(i64) -> [text] = t\n    second_len(s)\n",
        // 6. Contextual inline lambda in an annotated fn-typed binding.
        "    val names: [text] = [\"abc\", \"de\"]\n    val s: fn(i64) -> [text] = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    second_len(s)\n",
        // 7. Reassigned into a fn-typed `var` local (#1110 assign).
        "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    var s: fn(i64) -> [text] = \\x: names\n    s = t\n    second_len(s)\n",
        // 8. Reassigned inline lambda into a fn-typed `var` local.
        "    val names: [text] = [\"abc\", \"de\"]\n    var s: fn(i64) -> [text] = ok_fn\n    s = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    second_len(s)\n",
        // 9. Struct field initialization.
        "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    val h = Holder(cb: t)\n    second_len(h.cb)\n",
        // 10. Struct field assignment.
        "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    var h = Holder(cb: ok_fn)\n    h.cb = t\n    second_len(h.cb)\n",
        // 11. Joined in an `if` expression with a concrete fn.
        "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    val c = false\n    val f = if c: ok_fn else: t\n    second_len(f)\n",
        // 12. All-return branches with heterogeneous types.
        "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        else:\n            return names\n    second_len(t)\n",
        // 13. Open tail `ANY` with incompatible concrete early return.
        "    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        x\n    second_len(t)\n",
        // 14. Bare `return` (nil) in a non-void/non-optional fn slot.
        "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return\n        names\n    second_len(t)\n",
    ] {
        assert_type_mismatch(&with_extra(body));
    }

    // 15-16. Returned from a function declared `-> fn(i64) -> [text]` (explicit & implicit).
    assert_type_mismatch(&format!(
        "{PRELUDE}fn mk_explicit() -> fn(i64) -> [text]:\n    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    return t\n\nfn main() -> i64:\n    second_len(mk_explicit())\n"
    ));
    assert_type_mismatch(&format!(
        "{PRELUDE}fn mk_implicit() -> fn(i64) -> [text]:\n    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    t\n\nfn main() -> i64:\n    second_len(mk_implicit())\n"
    ));
}

#[test]
fn matching_lambda_early_returns_and_nested_lambdas_run_on_both_engines() {
    check_both(&[
        // Matching non-empty literal early return (`return ["p", "qqq"]`) with `[text]` tail.
        (
            with_main(
                "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [\"p\", \"qqq\"]\n        names\n    val s: fn(i64) -> [text] = t\n    second_len(t) * 10 + second_len(s)\n",
            ),
            33,
        ),
        // Empty literal early return (`return []`) with `[text]` tail.
        (
            with_main(
                "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return []\n        names\n    val s: fn(i64) -> [text] = t\n    count(t) + count(s)\n",
            ),
            0,
        ),
        // Contextual inline lambda with matching `return ["p", "qqq"]` and `return []`.
        (
            with_main(
                "    val names: [text] = [\"abc\", \"de\"]\n    val s: fn(i64) -> [text] = \\x:\n        if x > 10:\n            return []\n        if x > 0:\n            return [\"p\", \"qqq\"]\n        names\n    second_len(s)\n",
            ),
            3,
        ),
        // Matching early return with `[]` tail.
        (
            with_main(
                "    val t = \\x:\n        if x > 0:\n            return [\"p\", \"qq\"]\n        []\n    second_len(t)\n",
            ),
            2,
        ),
        // All-return branches with matching types (`["p", "qqq"]` and `names`).
        (
            with_main(
                "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        if x > 0:\n            return [\"p\", \"qqq\"]\n        else:\n            return names\n    second_len(t)\n",
            ),
            3,
        ),
        // Nested lambda's own `return [1, 2]` must NOT leak into outer lambda.
        (
            with_main(
                "    val names: [text] = [\"abc\", \"de\"]\n    val t = \\x:\n        val inner = \\y:\n            if y > 0:\n                return [1, 2]\n            [3, 4]\n        val _ = inner(x)\n        names\n    val s: fn(i64) -> [text] = t\n    second_len(t) * 10 + second_len(s)\n",
            ),
            22,
        ),
        // Nested lambda inside a contextual `val s: fn(i64) -> [text] = \x: ...`.
        (
            with_main(
                "    val names: [text] = [\"abc\", \"de\"]\n    val s: fn(i64) -> [text] = \\x:\n        val inner = \\y:\n            if y > 0:\n                return 42\n            y\n        val _ = inner(x)\n        names\n    second_len(s)\n",
            ),
            2,
        ),
        // Early return in a lambda returning `[f64]` inside `fn main() -> i64`
        // must NOT be judged against `main`'s `i64` return type.
        (
            with_main(
                "    val t = \\x:\n        if x > 0:\n            return [1.5, 2.5]\n        [3.5]\n    if first_float(t) == 1.5:\n        1\n    else:\n        0\n",
            ),
            1,
        ),
    ]);
}

