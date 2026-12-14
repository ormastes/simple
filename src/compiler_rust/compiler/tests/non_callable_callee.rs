//! Calling a value that is statically a tuple/unit is a compile error in MIR
//! lowering instead of an indirect call through a non-pointer (JIT SIGSEGV).
//! `pass(4)` in expression position parses as `()(4)`, which is how the bug
//! was found.
//! Bug: seed_jit_call_to_function_named_pass_segfaults_2026-11-28.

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

fn assert_not_callable(src: &str) {
    let err = lower(src).expect_err("calling a tuple value must not lower");
    assert!(err.contains("is not callable"), "unexpected error: {err}");
}

#[test]
fn calling_pass_in_expression_position_is_a_compile_error() {
    assert_not_callable("fn main() -> i64:\n    val r = pass(4)\n    0\n");
}

#[test]
fn calling_a_unit_literal_is_a_compile_error() {
    assert_not_callable("fn main() -> i64:\n    val r = ()(4)\n    0\n");
}

#[test]
fn calling_a_tuple_local_is_a_compile_error() {
    assert_not_callable("fn main() -> i64:\n    val u = (1, 2)\n    val r = u(4)\n    0\n");
}

#[test]
fn calling_non_callable_scalar_or_text_local_is_a_compile_error() {
    assert_not_callable("fn main() -> i64:\n    val n = 5\n    val r = n(4)\n    0\n");
    assert_not_callable("fn main() -> i64:\n    val n: i64 = 8\n    val r = n(4)\n    0\n");
    assert_not_callable("fn main() -> i64:\n    val s = \"x\"\n    val r = s(4)\n    0\n");
    assert_not_callable("fn main() -> i64:\n    val b = true\n    val r = b(4)\n    0\n");
    assert_not_callable("fn main() -> i64:\n    val f = 1.5\n    val r = f(4)\n    0\n");
}

#[test]
fn calling_a_function_value_still_works() {
    let mir_module = lower("fn add1(o: i64) -> i64:\n    o + 1\n\nfn main() -> i64:\n    val f = add1\n    f(4)\n")
        .expect("function value call lowers");
    let mut jit = JitCompiler::new_static().expect("JIT");
    jit.compile_module(&mir_module).expect("JIT compile");
    assert_eq!(unsafe { jit.call_i64_void("main").expect("run") }, 5);
}

fn run(src: &str) -> i64 {
    let mir_module = lower(src).expect("callable value call lowers");
    let mut jit = JitCompiler::new_static().expect("JIT");
    jit.compile_module(&mir_module).expect("JIT compile");
    unsafe { jit.call_i64_void("main").expect("run") }
}

#[test]
fn callable_shapes_are_not_rejected() {
    // capturing lambda
    assert_eq!(
        run("fn main() -> i64:\n    val k = 10\n    val f = \\x: x + k\n    f(4)\n"),
        14
    );
    // function-typed parameter
    assert_eq!(
        run("fn apply(f: fn(i64) -> i64, v: i64) -> i64:\n    f(v)\n\nfn add1(o: i64) -> i64:\n    o + 1\n\nfn main() -> i64:\n    apply(add1, 4)\n"),
        5
    );
    // immediately invoked parenthesised lambda
    assert_eq!(run("fn main() -> i64:\n    (\\x: x * 2)(4)\n"), 8);
    // call through a tuple element
    assert_eq!(
        run("fn add1(o: i64) -> i64:\n    o + 1\n\nfn main() -> i64:\n    val pair = (add1, 3)\n    val f = pair.0\n    f(4)\n"),
        5
    );
}

/// A local bound to a lambda carries the lambda BODY's type in HIR (its
/// function type lives only in HIR's `lambda_local_fn_types`), so a scalar
/// body must not make the local look like a non-callable scalar.
/// Bug: todo 1107 (`fresh_array_local_release` failed 37/39 at MIR lowering).
#[test]
fn lambda_locals_with_scalar_bodies_stay_callable() {
    let cases: &[(&str, i64)] = &[
        // i64 body, zero params
        ("fn main() -> i64:\n    val f = \\: 7\n    f()\n", 7),
        // i64 body over a capture
        ("fn main() -> i64:\n    val r = [1, 2, 3]\n    val f = \\: r.len()\n    f()\n", 3),
        // bool body
        ("fn main() -> i64:\n    val f = \\: 2 > 1\n    if f():\n        1\n    else:\n        0\n", 1),
        // f64 body
        ("fn main() -> i64:\n    val f = \\: 2.5\n    val x = f()\n    if x > 2.0:\n        1\n    else:\n        0\n", 1),
        // text body
        ("fn main() -> i64:\n    val f = \\: \"abc\"\n    val s = f()\n    s.len()\n", 3),
        // reassigned var
        ("fn main() -> i64:\n    var f = \\: 1\n    f = \\: 2\n    f()\n", 2),
        // alias of a lambda local
        ("fn main() -> i64:\n    val f = \\: 6\n    val g = f\n    g()\n", 6),
        // lambda local called inside another lambda's body
        ("fn main() -> i64:\n    val h = \\: 9\n    val w = \\: h()\n    w()\n", 9),
        // lambda local declared and called inside a for body
        ("fn main() -> i64:\n    var t = 0\n    for i in [1, 2]:\n        val f = \\: i\n        t = t + f()\n    t\n", 3),
        // immediately invoked zero-param lambda
        ("fn main() -> i64:\n    (\\: 4)()\n", 4),
        // lambda chosen by a match expression
        ("fn main() -> i64:\n    val x = 2\n    val f = match x:\n        case 1: \\: 1\n        case _: \\: 5\n    f()\n", 5),
    ];
    let mut failures = Vec::new();
    for (src, want) in cases {
        match lower(src) {
            Err(e) => failures.push(format!("{src:?}: lowering failed: {e}")),
            Ok(m) => {
                let mut jit = JitCompiler::new_static().expect("JIT");
                jit.compile_module(&m).expect("JIT compile");
                let got = unsafe { jit.call_i64_void("main").expect("run") };
                if got != *want {
                    failures.push(format!("{src:?}: got {got}, want {want}"));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// A local that holds a lambda on one path and a scalar on another is not
/// callable. Since todo 1110 the lambda is function-typed in HIR, so the
/// write or the arm join is itself an E1003 type mismatch; a call through an
/// int-typed local stays a MIR "is not callable" error.
#[test]
fn locals_mixing_lambda_and_scalar_writes_stay_compile_errors() {
    // var reassigned from a lambda to an int
    assert_not_callable("fn main() -> i64:\n    var f = \\: 1\n    f = 5\n    f()\n");
    // if expression with a lambda arm and an int arm
    assert_type_mismatch("fn main() -> i64:\n    val c = true\n    val f = if c: \\: 1 else: 5\n    f()\n");
    // alias of such a local
    assert_not_callable("fn main() -> i64:\n    var f = \\: 1\n    f = 5\n    val g = f\n    g()\n");
    // an inner int shadowing an outer lambda local
    assert_not_callable("fn main() -> i64:\n    val f = \\: 1\n    if true:\n        val f = 3\n        return f()\n    0\n");
}

/// A lambda bound by tuple destructuring is still callable.
/// Todo 1109: `val (f, n) = (\: 1, 2); f()` failed with "value is not callable".
#[test]
fn tuple_destructured_lambda_local_is_callable() {
    assert_eq!(run("fn main() -> i64:\n    val (f, n) = (\\: 1, 2)\n    f() + n\n"), 3);
    assert_eq!(run("fn main() -> i64:\n    val (n, f) = (2, \\x: x * 3)\n    f(n)\n"), 6);
}

/// Writing a scalar into a destructured lambda local keeps the call a
/// compile error, like the plain `var f = \: 1; f = 5; f()` shape above.
#[test]
fn destructured_lambda_local_overwritten_by_a_scalar_stays_a_compile_error() {
    assert_not_callable("fn main() -> i64:\n    var (f, n) = (\\: 1, 2)\n    f = 5\n    f()\n");
}

/// A local first bound to a named function and then overwritten by a scalar
/// is not callable either.
#[test]
fn function_value_local_overwritten_by_a_scalar_is_a_compile_error() {
    assert_not_callable("fn add1(o: i64) -> i64:\n    o + 1\n\nfn main() -> i64:\n    var f = add1\n    f = 5\n    f()\n");
}

#[test]
fn closure_from_a_pipe_written_into_a_fn_local_is_not_rejected() {
    // `3 |> mk` yields mk's closure, but HIR types the pipe from its operand
    // (an integer), so the todo 1109 scalar-write check must not treat it as
    // a scalar. (Lowering only: the Cranelift JIT does not dispatch `|>`.)
    lower("fn add1(o: i64) -> i64:\n    o + 1\n\nfn mk(k: i64) -> fn(i64) -> i64:\n    \\x: x + k\n\nfn main() -> i64:\n    var f = add1\n    f = 3 |> mk\n    f(1)\n")
        .expect("a pipe that yields a closure lowers into a fn local");
}

#[test]
fn arithmetic_or_negated_scalar_written_into_a_fn_local_stays_a_compile_error() {
    assert_not_callable("fn main() -> i64:\n    var (f, n) = (\\: 1, 2)\n    f = 1 + 2\n    f()\n");
    assert_not_callable("fn add1(o: i64) -> i64:\n    o + 1\n\nfn main() -> i64:\n    var f = add1\n    f = -5\n    f(1)\n");
}

// ---------------------------------------------------------------------------
// Todo 1110 stages 2-5. Owner decision 2026-12-08 ("like Rust"): a local bound
// to a lambda has the lambda's function type. Writing a non-callable value or
// a function of a DIFFERENT signature into it is an E1003 type mismatch at
// HIR, whether or not the local is called afterwards; a same-signature lambda
// may replace it.
// ---------------------------------------------------------------------------

fn assert_type_mismatch(src: &str) {
    let err = lower(src).expect_err("the write must not lower");
    assert!(err.contains("E1003") && err.contains("type mismatch"), "unexpected error: {err}");
}

#[test]
fn scalar_written_into_a_lambda_local_is_a_type_mismatch() {
    assert_type_mismatch("fn main() -> i64:\n    var f = \\: 1\n    f = 5\n    0\n");
    assert_type_mismatch("fn main() -> i64:\n    var f = \\x: x + 1\n    f = \"s\"\n    0\n");
    // not only literals: any value whose type is not callable
    assert_type_mismatch("fn main() -> i64:\n    var f = \\: 1\n    val n = 5\n    f = n\n    0\n");
}

#[test]
fn lambda_of_another_signature_written_into_a_lambda_local_is_a_type_mismatch() {
    // arity differs
    assert_type_mismatch("fn main() -> i64:\n    var f = \\x: x + 1\n    f = \\: 2\n    0\n");
    // result type differs
    assert_type_mismatch("fn main() -> i64:\n    var f = \\: 1\n    f = \\: 2.5\n    0\n");
    assert_type_mismatch("fn main() -> i64:\n    var f = \\x: x * 10\n    f = \\x: x > 1\n    0\n");
}

#[test]
fn if_arms_mixing_a_lambda_and_a_scalar_are_a_type_mismatch() {
    assert_type_mismatch("fn main() -> i64:\n    val c = true\n    val f = if c: \\: 1 else: 5\n    0\n");
}

#[test]
fn same_signature_lambda_shapes_run() {
    let cases: &[(&str, i64)] = &[
        // same-signature reassignment
        ("fn main() -> i64:\n    var f = \\x: x + 1\n    f = \\y: y * 2\n    f(3)\n", 6),
        // capturing closures, reassigned
        ("fn main() -> i64:\n    val k = 10\n    var f = \\x: x + k\n    f = \\x: x - k\n    f(30)\n", 20),
        // alias
        ("fn main() -> i64:\n    val f = \\x: x + 1\n    val g = f\n    g(4)\n", 5),
        // if-chosen lambdas of one signature
        ("fn main() -> i64:\n    val c = false\n    val f = if c: \\x: x + 1 else: \\x: x * 2\n    f(3)\n", 6),
        // match-chosen lambdas of one signature
        ("fn main() -> i64:\n    val n = 1\n    val f = match n:\n        case 1: \\x: x + 7\n        case _: \\x: x\n    f(3)\n", 10),
        // call result returning a lambda
        ("fn mk(k: i64) -> fn(i64) -> i64:\n    \\x: x + k\n\nfn main() -> i64:\n    val g = mk(2)\n    g(3)\n", 5),
        // annotated fn local reassigned to a lambda (params inferred from the local)
        ("fn main() -> i64:\n    var f: fn(i64) -> i64 = \\x: x + 1\n    f = \\x: x * 2\n    f(5)\n", 10),
        // named fn local reassigned to a lambda (params inferred from the local)
        ("fn add1(o: i64) -> i64:\n    o + 1\n\nfn main() -> i64:\n    var f = add1\n    f = \\x: x + 2\n    f(1)\n", 3),
        // lambda local handed to a fn-typed parameter
        ("fn apply(f: fn(i64) -> i64, v: i64) -> i64:\n    f(v)\n\nfn main() -> i64:\n    val f = \\x: x + 1\n    apply(f, 4)\n", 5),
        // tuple-destructured lambda
        ("fn main() -> i64:\n    val (f, n) = (\\x: x * 3, 2)\n    f(n)\n", 6),
    ];
    let mut failures = Vec::new();
    for (src, want) in cases {
        match lower(src) {
            Err(e) => failures.push(format!("{src:?}: lowering failed: {e}")),
            Ok(m) => {
                let mut jit = JitCompiler::new_static().expect("JIT");
                match jit.compile_module(&m) {
                    Err(e) => failures.push(format!("{src:?}: JIT compile failed: {e:?}")),
                    Ok(_) => {
                        let got = unsafe { jit.call_i64_void("main").expect("run") };
                        if got != *want {
                            failures.push(format!("{src:?}: got {got}, want {want}"));
                        }
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Function-valued operators are typed from an operand in HIR; a local bound
/// to their result must stay callable once the MIR closure-local workaround
/// (todo 1107) is gone. (Lowering only: the Cranelift JIT does not dispatch
/// `|>`.)
#[test]
fn local_bound_to_a_pipe_result_stays_callable() {
    lower("fn mk(k: i64) -> fn(i64) -> i64:\n    \\x: x + k\n\nfn main() -> i64:\n    val h = 3 |> mk\n    h(1)\n")
        .expect("a pipe that yields a closure is callable");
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
fn check_both(cases: &[(&str, i64)]) {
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

/// A lambda element of a LABELED tuple: the tuple slot must record the
/// lambda's function type, not its body type, or the field read is typed as a
/// scalar (int- or float-bodied) and the call through it is refused or the
/// handle is unboxed as a number. Base: "value is not callable: the callee
/// has an integer type" / "... a float type". (`t.f()` with method syntax is
/// a field load plus a call since todo 1130, see
/// `calling_a_labeled_tuple_function_field_with_method_syntax`.)
#[test]
fn labeled_tuple_lambda_elements_are_callable() {
    check_both(&[
        ("fn main() -> i64:\n    val t = (f: \\: 1, n: 2)\n    val g = t.f\n    g() + t.n\n", 3),
        ("fn main() -> i64:\n    val t = (f: \\: 1, n: 2)\n    t.n\n", 2),
        (
            "fn main() -> i64:\n    val t = (f: \\: 1.5, n: 2)\n    val g = t.f\n    val x = g() + 0.25\n    if x == 1.75:\n        t.n\n    else:\n        0\n",
            2,
        ),
    ]);
}

/// Stage 4 moved a lambda-local call onto its declared `fn(any) -> ..`
/// signature (arguments boxed into the `ANY` slot by MIR): f64, text, bool
/// and struct arguments keep their values on both engines.
#[test]
fn lambda_local_calls_keep_argument_values_of_every_kind() {
    check_both(&[
        ("fn main() -> i64:\n    val f = \\x: x * 1.5\n    val r = f(2.0) + f(4.0)\n    if r == 9.0:\n        1\n    else:\n        0\n", 1),
        ("fn main() -> i64:\n    val f = \\x: \"v\" + x\n    (f(\"a\") + f(\"bc\")).len()\n", 5),
        ("fn main() -> i64:\n    val f = \\b: if b: 1 else: 2\n    f(true) * 10 + f(false)\n", 12),
        ("struct P:\n    a: i64\n    b: i64\n\nfn main() -> i64:\n    val f = \\p: p.a + p.b\n    f(P(a: 3, b: 4))\n", 7),
    ]);
}

/// The one-signature rule also judges NAMED function values (if-arm joins,
/// reassignment); identical signatures over struct, array and optional types
/// still join and run.
#[test]
fn named_function_values_of_one_signature_still_join() {
    check_both(&[(
        "struct P:\n    a: i64\n\nfn g1(p: P) -> P:\n    P(a: p.a + 1)\n\nfn g2(p: P) -> P:\n    P(a: p.a * 2)\n\nfn h1(xs: [i64]) -> i64?:\n    xs.first()\n\nfn h2(xs: [i64]) -> i64?:\n    xs.last()\n\nfn main() -> i64:\n    val c = false\n    val g = if c: g1 else: g2\n    var h = h1\n    h = h2\n    val r = g(P(a: 5))\n    r.a + (h([1, 2, 3]) ?? 0)\n",
        13,
    )]);
}

/// With MIR's closure-local workaround (todo 1107) deleted, HIR is the only
/// guard: a nil or scalar that would end up called through a lambda local is
/// still a compile error, in `unsafe` code too for scalars (nil alone stays
/// allowed there).
#[test]
fn nil_or_unsafe_scalar_in_a_lambda_slot_is_a_type_mismatch() {
    assert_type_mismatch("fn main() -> i64:\n    var f = \\: 1\n    f = nil\n    f()\n");
    assert_type_mismatch("fn main() -> i64:\n    val c = true\n    val f = if c: \\: 1 else: nil\n    f()\n");
    assert_type_mismatch("fn main() -> i64:\n    unsafe:\n        var f = \\: 1\n        f = 5\n    0\n");
}

const FN_VALUES: &str = "struct H:\n    cb: fn(i64) -> i64\n\nfn dbl(x: i64) -> i64:\n    x * 2\n\nfn half(x: f64) -> f64:\n    x * 0.5\n\nfn bang(s: text) -> text:\n    s + \"!\"\n\n";

fn with_fn_values(main_body: &str) -> String {
    format!("{FN_VALUES}fn main() -> i64:\n{main_body}")
}

/// "Like Rust" (todo 1110): a parameter or result an unannotated lambda left
/// open is not a signature of its own. A value known to be a lambda closure
/// (a lambda literal, an immutable local bound to one, or an alias of it)
/// unifies with a concrete signature: written into a concretely typed local,
/// and beside a concrete arm, whose type the join takes.
#[test]
fn an_open_lambda_unifies_with_a_concrete_signature() {
    let cases: Vec<(String, i64)> = vec![
        (with_fn_values("    var f = dbl\n    val t = \\x: x + 100\n    f = t\n    f(2)\n"), 102),
        (with_fn_values("    val t = \\x: x + 100\n    val u = t\n    var f = dbl\n    f = u\n    f(2)\n"), 102),
        (with_fn_values("    val c = false\n    val g = if c: dbl else: \\x: x + 1\n    g(5)\n"), 6),
        (with_fn_values("    val c = true\n    val g = if c: \\x: x + 1 else: dbl\n    g(5)\n"), 6),
        (
            with_fn_values(
                "    val k = 1\n    val g = match k:\n        case 0: dbl\n        case 1: \\x: x + 1\n        case _: \\x: 0\n    g(5)\n",
            ),
            6,
        ),
        (
            with_fn_values(
                "    var g = half\n    val u = \\x: x + 0.25\n    g = u\n    if g(2.0) == 2.25:\n        1\n    else:\n        0\n",
            ),
            1,
        ),
        (
            with_fn_values(
                "    val c = false\n    val g = if c: \\x: x + 1.5 else: half\n    if g(4.0) == 2.0:\n        1\n    else:\n        0\n",
            ),
            1,
        ),
        (with_fn_values("    var s = bang\n    val w = \\x: x + \"?\"\n    s = w\n    s(\"q\").len()\n"), 2),
        (with_fn_values("    val h = H(cb: dbl)\n    var f = \\x: x\n    f = h.cb\n    f(3)\n"), 6),
        (with_fn_values("    var f = \\x: x\n    f = dbl\n    f(3)\n"), 6),
        (with_fn_values("    var f = \\x: x\n    f = dbl\n    f(4)\n"), 8),
    ];
    let borrowed: Vec<(&str, i64)> = cases.iter().map(|(src, want)| (src.as_str(), *want)).collect();
    check_both(&borrowed);
}

/// Todo 1121 infers a top-level open lambda local whose same-function uses all
/// agree on one concrete signature (the two `f = h.cb` / `f = dbl` cases above).
/// Uses that escape into an untyped alias or array element, or leave a position
/// open, still keep the local open: it takes no concrete function, because an
/// alias or element of it would otherwise carry the function into a local of
/// another signature (JIT: a raw f64 function called with an i64). Those want
/// an annotation.
#[test]
fn an_open_lambda_local_with_escaping_or_open_uses_rejects_concrete_writes() {
    for body in [
        "    var f = \\x: x\n    f = half\n    val g = f\n    var h = dbl\n    h = g\n    h(3)\n",
        "    var f = \\x: x\n    f = half\n    var h = dbl\n    h = [f][0]\n    h(3)\n",
        "    var f = \\x: x + 1\n    f = \\x: 5\n    0\n",
    ] {
        assert_type_mismatch(&with_fn_values(body));
    }
}

/// An open lambda binds to ONE concrete signature, and concrete signatures
/// never mix: on a write, across arms, and inside `unsafe`.
#[test]
fn function_values_of_two_concrete_signatures_never_share_a_slot() {
    for body in [
        "    val t = \\x: x\n    var f = dbl\n    f = t\n    var g = bang\n    g = t\n    0\n",
        "    val k = 1\n    val g = match k:\n        case 0: dbl\n        case 1: \\x: x\n        case _: bang\n    0\n",
        "    val k = 1\n    val g = match k:\n        case 0: \\x: x\n        case 1: dbl\n        case _: half\n    0\n",
        "    val c = true\n    val g = if c: dbl else: half\n    0\n",
        "    var f = dbl\n    f = \\x: \"t\"\n    0\n",
        "    var f = dbl\n    unsafe:\n        f = half\n    0\n",
    ] {
        assert_type_mismatch(&with_fn_values(body));
    }
}

/// Only a known lambda closure adapts to the boundary it is called through.
/// Any other value typed `fn(_) -> _` -- a parameter, an element, a mutable
/// local -- may be a function compiled for one concrete signature (call
/// arguments are not checked), so it keeps strict equality.
#[test]
fn an_open_typed_value_that_is_not_a_known_lambda_keeps_strict_equality() {
    for src in [
        "fn half(x: f64) -> f64:\n    x * 0.5\n\nfn usep(g: fn(any) -> any) -> f64:\n    var f = half\n    f = g\n    f(2.0)\n\nfn main() -> i64:\n    0\n",
        "fn half(x: f64) -> f64:\n    x * 0.5\n\nfn usea(g: fn(any) -> any, c: bool) -> f64:\n    val f = if c: half else: g\n    f(2.0)\n\nfn main() -> i64:\n    0\n",
        "fn dbl(x: i64) -> i64:\n    x * 2\n\nfn main() -> i64:\n    val fs = [\\x: x + 100]\n    var f = dbl\n    f = fs[0]\n    0\n",
        "fn dbl(x: i64) -> i64:\n    x * 2\n\nfn main() -> i64:\n    var t = \\x: x\n    var f = dbl\n    f = t\n    0\n",
    ] {
        assert_type_mismatch(src);
    }
}

/// `nil` stays writable into a function-valued local inside `unsafe` (nil is
/// unsafe-only); calling through it is a run-time "not callable", not a jump.
#[test]
fn nil_written_into_a_lambda_local_inside_unsafe_still_lowers() {
    lower("fn main() -> i64:\n    var f = \\: 1\n    val a = f()\n    unsafe:\n        f = nil\n    a\n")
        .expect("an unsafe nil write into a lambda local lowers");
}

const APPLY: &str = "fn apply(g: fn(i64) -> i64, v: i64) -> i64:\n    g(v)\n\nfn applyf(g: fn(f64) -> f64, v: f64) -> f64:\n    g(v)\n\nfn applymix(g: fn(i64) -> f64, v: i64) -> f64:\n    g(v)\n\nfn twice(k: fn(fn(i64) -> i64) -> i64) -> i64:\n    k(dbl)\n\nfn mapone<T, U>(f: fn(T) -> U, v: T) -> U:\n    f(v)\n\nfn erased(f: fn(any) -> any) -> i64:\n    0\n\n";

fn with_apply(main_body: &str) -> String {
    format!("{FN_VALUES}{APPLY}fn main() -> i64:\n{main_body}")
}

/// todo 1123: a function value passed to a fn-typed parameter is judged
/// against the declared parameter type, "like Rust" (todo 1110): the same
/// signature, a lambda (literal or known lambda local) whose open positions
/// unify with it, a fn-typed parameter passed onward, or an erased generic
/// slot are accepted, on both engines.
#[test]
fn a_function_value_argument_of_the_declared_signature_is_accepted() {
    let cases: Vec<(String, i64)> = vec![
        (with_apply("    apply(dbl, 7)\n"), 14),
        (with_apply("    val f = dbl\n    apply(f, 7)\n"), 14),
        (with_apply("    apply(\\x: x + 1, 7)\n"), 8),
        (with_apply("    val t = \\x: x + 3\n    apply(t, 4)\n"), 7),
        (with_apply("    val h = H(cb: dbl)\n    apply(h.cb, 5)\n"), 10),
        (with_apply("    if applyf(half, 3.0) == 1.5:\n        1\n    else:\n        0\n"), 1),
        (with_apply("    twice(\\g: g(4))\n"), 8),
        (with_apply("    mapone(dbl, 5)\n"), 10),
        (with_apply("    erased(dbl) + erased(bang)\n"), 0),
        (
            format!("{FN_VALUES}{APPLY}fn outer(g: fn(i64) -> i64) -> i64:\n    apply(g, 2)\n\nfn main() -> i64:\n    outer(dbl)\n"),
            4,
        ),
        // A function declared AFTER the call is a forward reference whose
        // value HIR types by its result (`i64`), not as a function: it is
        // not a non-callable argument (src/compiler/80.driver/cache/
        // cache_validator.spl `validate_shb(.., cache_validator_zero_interface_hash)`).
        (
            format!("{FN_VALUES}{APPLY}fn main() -> i64:\n    apply(later, 3)\n\nfn later(x: i64) -> i64:\n    x + 40\n"),
            43,
        ),
        // ... judged by its declared signature, not by its result type:
        // `mk` returns a function, but is itself a `fn() -> fn(i64) -> i64`.
        (
            format!(
                "{FN_VALUES}{APPLY}fn takemk(m: fn() -> fn(i64) -> i64) -> i64:\n    val f = m()\n    f(5)\n\nfn main() -> i64:\n    takemk(mk)\n\nfn mk() -> fn(i64) -> i64:\n    dbl\n"
            ),
            10,
        ),
        // a callee declared after the call
        (
            format!("{FN_VALUES}fn main() -> i64:\n    apply_late(dbl, 2)\n\nfn apply_late(g: fn(i64) -> i64, v: i64) -> i64:\n    g(v)\n"),
            4,
        ),
    ];
    let borrowed: Vec<(&str, i64)> = cases.iter().map(|(src, want)| (src.as_str(), *want)).collect();
    check_both(&borrowed);
}

/// todo 1123: a function value of ANOTHER signature passed to a fn-typed
/// parameter is E1003 (base: accepted, and the JIT called `half` with a raw
/// i64 and returned garbage). Function-type positions are invariant: the
/// int -> f64 conversion applies to a scalar argument, not inside a function
/// type, since the callee calls through the declared parameter type and no
/// conversion happens there. A non-callable argument is E1003 too.
#[test]
fn a_function_value_argument_of_another_signature_is_a_type_mismatch() {
    for body in [
        "    apply(half, 7)\n",
        "    apply(bang, 7)\n",
        "    val h = half\n    apply(h, 7)\n",
        "    applyf(dbl, 2.0)\n    0\n",
        "    applymix(half, 2)\n    0\n",
        "    apply(5, 7)\n",
        "    apply(\"s\", 7)\n",
        "    apply(\\x: \"t\", 7)\n",
        "    val t = \\x: x\n    var g = bang\n    g = t\n    apply(t, 7)\n",
    ] {
        assert_type_mismatch(&with_apply(body));
    }
    // declaration order does not matter: a function argument or a callee
    // declared after the call is judged by its declared signature
    assert_type_mismatch(&format!(
        "{FN_VALUES}{APPLY}fn main() -> i64:\n    apply(half2, 7)\n\nfn half2(x: f64) -> f64:\n    x * 0.5\n"
    ));
    assert_type_mismatch(&format!(
        "{FN_VALUES}fn main() -> i64:\n    apply_late(half, 2)\n\nfn apply_late(g: fn(i64) -> i64, v: i64) -> i64:\n    g(v)\n"
    ));
    // a no-return function slot still judges the parameters
    assert_type_mismatch(&format!(
        "{FN_VALUES}fn run1(f: fn(i64)) -> i64:\n    f(1)\n    1\n\nfn main() -> i64:\n    run1(bang)\n"
    ));
}

/// Fable review of todo 1123: shapes that ran correctly on the base seed and
/// must keep lowering. A no-return slot (`fn()`, `fn(i64)`) or a function
/// whose result is unannotated (`fn inc(x: i64): x + 1`) leaves the result
/// unjudged (params only); a value whose open positions unify with the slot
/// is accepted even when it is not a lambda literal (a `var` lambda, an
/// array element, a generic function); a local bound to a forward-declared
/// function is that function.
#[test]
fn function_value_arguments_the_base_seed_ran_keep_lowering() {
    let cases: Vec<(String, i64)> = vec![
        (
            format!("{FN_VALUES}fn run(f: fn()) -> i64:\n    f()\n    1\n\nfn main() -> i64:\n    run(\\: print(1))\n"),
            1,
        ),
        (
            format!(
                "{FN_VALUES}fn each(xs: [i64], f: fn(i64)):\n    for x in xs:\n        f(x)\n\nfn main() -> i64:\n    var out: [i64] = []\n    each([1, 2, 3], \\x: out.push(x))\n    3\n"
            ),
            3,
        ),
        (format!("{FN_VALUES}{APPLY}fn inc(x: i64):\n    x + 1\n\nfn main() -> i64:\n    apply(inc, 4)\n"), 5),
        (with_apply("    val k = 1\n    var m = \\x: x - k\n    apply(m, 7)\n"), 6),
        (with_apply("    val fs = [\\x: x + 100]\n    apply(fs[0], 1)\n"), 101),
        (format!("{FN_VALUES}{APPLY}fn id<T>(x: T) -> T:\n    x\n\nfn main() -> i64:\n    apply(id, 9)\n"), 9),
        (
            format!("{FN_VALUES}{APPLY}fn usep(g: fn(any) -> any) -> i64:\n    apply(g, 7)\n\nfn main() -> i64:\n    usep(dbl)\n"),
            14,
        ),
    ];
    let borrowed: Vec<(&str, i64)> = cases.iter().map(|(src, want)| (src.as_str(), *want)).collect();
    check_both(&borrowed);
}

/// Fable second review of todo 1123: a function with no annotated result is
/// judged by the result its body infers, before or after it is lowered, and
/// through a local bound to it. Base: accepted, and the JIT returned garbage
/// (`3166029504434`) for a text result read as `i64`.
#[test]
fn an_unannotated_function_argument_is_judged_by_its_inferred_result() {
    let label = "fn label(x: i64):\n    \"n{x}\"\n";
    let ratio = "fn ratio(x: i64):\n    1.5\n";
    let apply = "fn apply(g: fn(i64) -> i64, v: i64) -> i64:\n    g(v) + 1\n";
    for src in [
        format!("{apply}\nfn main() -> i64:\n    apply(label, 7)\n\n{label}"),
        format!("{apply}\n{label}\nfn main() -> i64:\n    apply(label, 7)\n"),
        format!("{apply}\nfn main() -> i64:\n    val f = label\n    apply(f, 7)\n\n{label}"),
        format!("{apply}\n{label}\nfn main() -> i64:\n    val f = label\n    apply(f, 7)\n"),
        format!("{apply}\nfn main() -> i64:\n    apply(ratio, 7)\n\n{ratio}"),
        format!("{apply}\n{ratio}\nfn main() -> i64:\n    apply(ratio, 7)\n"),
    ] {
        assert_type_mismatch(&src);
    }
    let inc = "fn inc(x: i64):\n    x + 1\n";
    let cases: Vec<(String, i64)> = vec![
        (format!("{apply}\nfn main() -> i64:\n    apply(inc, 7)\n\n{inc}"), 9),
        (format!("{apply}\n{inc}\nfn main() -> i64:\n    apply(inc, 7)\n"), 9),
        (format!("{apply}\nfn main() -> i64:\n    val f = inc\n    apply(f, 7)\n\n{inc}"), 9),
        // a no-return slot takes any result
        (
            format!("fn run(f: fn(i64)) -> i64:\n    f(1)\n    1\n\n{label}\nfn main() -> i64:\n    run(label)\n"),
            1,
        ),
    ];
    let borrowed: Vec<(&str, i64)> = cases.iter().map(|(src, want)| (src.as_str(), *want)).collect();
    check_both(&borrowed);
}

/// Fable round-3 review of todo 1123: a method of the same name never stands
/// in for a free function's inferred result (it overwrote it under the bare
/// name), in either order of declaration.
#[test]
fn a_same_named_method_does_not_replace_a_free_functions_inferred_result() {
    let apply = "fn apply(g: fn(i64) -> i64, v: i64) -> i64:\n    g(v) + 1\n";
    let main = "fn main() -> i64:\n    apply(h, 7)\n";
    let free_int = "fn h(x: i64):\n    x + 1\n";
    let free_text = "fn h(x: i64):\n    \"n{x}\"\n";
    let class_int = "class K:\n    v: i64\n    fn h(x: i64):\n        x + 1\n";
    let class_text = "class K:\n    v: i64\n    fn h(x: i64):\n        \"n{x}\"\n";
    check_both(&[(format!("{free_int}\n{class_text}\n{apply}\n{main}").as_str(), 9)]);
    assert_type_mismatch(&format!("{free_text}\n{class_int}\n{apply}\n{main}"));
    assert_type_mismatch(&format!("{apply}\n{main}\n{free_text}\n{class_int}"));
}

/// Fable round-3 review of todo 1123: an inferred integer result fits a
/// fn-typed slot's integer result only when it cannot be narrowed: a
/// narrower or equal width of the same signedness, or an unsigned one
/// strictly narrower than a signed slot. Base: `x + 5000000000` read through
/// `fn(i64) -> i32` gave 5000000008 (interpreter) and 705032712 (JIT).
#[test]
fn an_inferred_integer_result_fits_only_a_slot_that_holds_it() {
    let into_i32 = "fn apply(g: fn(i64) -> i32, v: i64) -> i64:\n    val t = g(v)\n    t + 1\n";
    let into_i64 = "fn apply(g: fn(i64) -> i64, v: i64) -> i64:\n    g(v) + 1\n";
    let main = "fn main() -> i64:\n    apply(h, 7)\n";
    assert_type_mismatch(&format!("fn h(x: i64):\n    x + 5000000000\n\n{into_i32}\n{main}"));
    assert_type_mismatch(&format!("{into_i32}\n{main}\nfn h(x: i64):\n    x + 5000000000\n"));
    // u64 into a signed slot of the same width
    assert_type_mismatch(&format!("fn h(x: i64):\n    val y: u64 = 5\n    y\n\n{into_i64}\n{main}"));
    let is_neg4 = "fn main() -> i64:\n    if apply(h, 7) == -4:\n        1\n    else:\n        0\n";
    check_both(&[
        (format!("fn h(x: i64):\n    val y: i32 = -5\n    y\n\n{into_i64}\n{is_neg4}").as_str(), 1),
        (format!("{into_i64}\n{is_neg4}\nfn h(x: i64):\n    val y: i32 = -5\n    y\n").as_str(), 1),
        (format!("fn h(x: i64):\n    val y: u8 = 200\n    y\n\n{into_i64}\n{main}").as_str(), 201),
        (format!("{into_i64}\n{main}\nfn h(x: i64):\n    val y: u32 = 7\n    y\n").as_str(), 8),
    ]);
}

/// Fable round-4 review of todo 1123: an unsuffixed literal result (`5`,
/// `2.5`) has no width of its own (it is typed i64 / f64 only by default),
/// so it fits any integer / float slot: `fn h(x: i32): 5` passed as
/// `fn(i32) -> i32` was a false E1003 (the interpreter printed 6). A
/// computed result keeps its width (an `i64` sum into `i32` stays E1003), and
/// a literal is still only a number (`5` into a `text` result is E1003).
#[test]
fn an_unsuffixed_literal_result_fits_a_narrower_slot() {
    let into_i32 = "fn apply(g: fn(i32) -> i32, v: i32) -> i64:\n    val t = g(v)\n    t + 1\n";
    let into_f32 = "fn applyf(g: fn(f32) -> f32, v: f32) -> i64:\n    val t = g(v)\n    if t == 2.5:\n        1\n    else:\n        0\n";
    check_both(&[
        (format!("fn h(x: i32):\n    5\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 7)\n").as_str(), 6),
        (format!("{into_i32}\nfn main() -> i64:\n    apply(h, 7)\n\nfn h(x: i32):\n    5\n").as_str(), 6),
        (format!("fn h(x: i32):\n    x + 1\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 7)\n").as_str(), 9),
        (format!("fn hf(x: f32):\n    2.5\n\n{into_f32}\nfn main() -> i64:\n    applyf(hf, 1.0)\n").as_str(), 1),
    ]);
    assert_type_mismatch(&format!("fn h(x: i64):\n    x + 1\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 7)\n"));
    assert_type_mismatch(
        "fn h(x: i32):\n    5\n\nfn apply(g: fn(i32) -> text, v: i32) -> i64:\n    val t = g(v)\n    1\n\nfn main() -> i64:\n    apply(h, 7)\n",
    );
}

/// Fable round-5 review of todo 1123: a literal result fits a slot only when
/// its value does: `5000000000` into `i32` and `300` / `-1` into `u8` would
/// be truncated (the JIT printed 705032705 and 45), while `-1` (a negated
/// literal) into `i32`, `255` into `u8` and `5i64` into `i32` are values of
/// the slot.
#[test]
fn a_literal_result_fits_only_a_slot_whose_range_holds_it() {
    let into_i32 = "fn apply(g: fn(i32) -> i32, v: i32) -> i64:\n    val t = g(v)\n    t + 1\n";
    let into_u8 = "fn applyu(g: fn(u8) -> u8, v: u8) -> i64:\n    val t = g(v)\n    if t == 255:\n        1\n    else:\n        0\n";
    check_both(&[
        (format!("fn h(x: i32):\n    -1\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 7)\n").as_str(), 0),
        (format!("fn h(x: i32):\n    5i64\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 7)\n").as_str(), 6),
        (format!("fn hu(x: u8):\n    255\n\n{into_u8}\nfn main() -> i64:\n    applyu(hu, 7)\n").as_str(), 1),
    ]);
    assert_type_mismatch(&format!("fn h(x: i32):\n    5000000000\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 7)\n"));
    assert_type_mismatch(&format!("fn hu(x: u8):\n    300\n\n{into_u8}\nfn main() -> i64:\n    applyu(hu, 7)\n"));
    assert_type_mismatch(&format!("fn hu(x: u8):\n    -1\n\n{into_u8}\nfn main() -> i64:\n    applyu(hu, 7)\n"));
    assert_type_mismatch(&format!("{into_u8}\nfn main() -> i64:\n    applyu(hu, 7)\n\nfn hu(x: u8):\n    300\n"));
}

/// Fable review of todo 1123 (fix 3): a local bound to a function declared
/// after it (`val f = later_fn`) holds that function, not its result.
#[test]
fn a_local_bound_to_a_forward_declared_function_is_a_function_argument() {
    check_both(&[(
        format!("{FN_VALUES}{APPLY}fn main() -> i64:\n    val f = later_fn\n    apply(f, 7)\n\nfn later_fn(x: i64) -> i64:\n    x + 1\n").as_str(),
        8,
    )]);
}

/// todo 1130: `t.f(args)` where `f` is a function-valued field of a labeled
/// tuple is a field load plus a call (no method `f` exists on a tuple), on
/// both engines. Base: "method call on a tuple" failed on both.
#[test]
fn calling_a_labeled_tuple_function_field_with_method_syntax() {
    let cases: Vec<(String, i64)> = vec![
        (with_fn_values("    val t = (f: \\: 1, n: 2)\n    t.f() + t.n\n"), 3),
        (with_fn_values("    val t = (f: \\x: x + 1, n: 2)\n    t.f(4) + t.n\n"), 7),
        (with_fn_values("    val t = (f: dbl, n: 1)\n    t.f(3)\n"), 6),
        (
            with_fn_values("    val t = (f: half, n: 1)\n    if t.f(3.0) == 1.5:\n        1\n    else:\n        0\n"),
            1,
        ),
        (with_fn_values("    val t = (n: 2, s: bang)\n    t.s(\"a\").len() + t.n\n"), 4),
        // a builtin tuple method of the same name wins over the label
        (with_fn_values("    val t = (len: \\: 9, n: 2)\n    t.len()\n"), 2),
    ];
    let borrowed: Vec<(&str, i64)> = cases.iter().map(|(src, want)| (src.as_str(), *want)).collect();
    check_both(&borrowed);
}

/// todo 1130: the field call is an ordinary call: a non-callable field is
/// refused, and a field holding a function of another signature passed to a
/// fn-typed parameter is E1003 (todo 1123).
#[test]
fn a_labeled_tuple_field_call_keeps_the_call_checks() {
    let err = lower(&with_fn_values("    val t = (f: 5, n: 2)\n    t.f()\n")).expect_err("non-callable field");
    assert!(err.contains("not callable") || err.contains("E1003"), "unexpected error: {err}");
    assert_type_mismatch(&with_apply("    val t = (f: half, n: 1)\n    apply(t.f, 7)\n"));
}


/// Todo 1133: a literal on EVERY return path is range-checked, not only a
/// top-level tail. Base: an unannotated `h` with `if x > 3: return
/// 5000000000` (or an if/else tail) passed as `fn(i64) -> i32` was accepted
/// and the JIT truncated it; a declared `-> i32` fn returning `5000000000`
/// on any path (tail, `return`, nested `return`, if/else tail) was accepted
/// too.
#[test]
fn a_literal_on_any_return_path_must_fit_the_result() {
    let into_i32 = "fn apply(g: fn(i64) -> i32, v: i64) -> i64:\n    val t = g(v)\n    t + 1\n";
    let into_i64 = "fn apply(g: fn(i64) -> i64, v: i64) -> i64:\n    val t = g(v)\n    t + 1\n";
    // unannotated fn used as a function value
    assert_type_mismatch(&format!(
        "fn h(x: i64):\n    if x > 3:\n        return 5000000000\n    7\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 9)\n"
    ));
    assert_type_mismatch(&format!(
        "fn h(x: i64):\n    if x > 3:\n        5000000000\n    else:\n        7\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 9)\n"
    ));
    assert_type_mismatch(&format!(
        "fn h(x: i64):\n    match x:\n        case 1: 7\n        case _: 5000000000\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 9)\n"
    ));
    assert_type_mismatch(&format!(
        "fn h(x: i64):\n    while x > 3:\n        return 5000000000\n    7\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 9)\n"
    ));
    // declared result
    for body in [
        "    if x > 3:\n        return 5000000000\n    7\n",
        "    5000000000\n",
        "    return 5000000000\n",
        "    if x > 3:\n        5000000000\n    else:\n        7\n",
        "    if x > 3:\n        7\n    elif x > 1:\n        -5000000000\n    else:\n        8\n",
        "    match x:\n        case 1: 7\n        case _: 5000000000\n",
        "    match x:\n        case 1: 5000000000\n        case _: 7\n",
        "    match x:\n        case 1:\n            return 5000000000\n        case _: 7\n",
    ] {
        assert_type_mismatch(&format!("fn f(x: i64) -> i32:\n{body}\nfn main() -> i64:\n    val t = f(9)\n    t + 1\n"));
    }
    assert_type_mismatch("fn f(x: i64) -> u8:\n    if x > 3:\n        return 300\n    7\n\nfn main() -> i64:\n    val t = f(9)\n    t + 1\n");
    assert_type_mismatch("fn f(x: i64) -> u8:\n    if x > 3:\n        return -1\n    7\n\nfn main() -> i64:\n    val t = f(9)\n    t + 1\n");
    // in-range literals, i64 slots and int -> f64 stay accepted. `main`
    // keeps its result inside i32: the interpreter harness reads it as an
    // i32 exit value.
    check_both(&[
        (format!("fn h(x: i64):\n    if x > 3:\n        return 50\n    7\n\n{into_i32}\nfn main() -> i64:\n    apply(h, 9) * 100 + apply(h, 1)\n").as_str(), 5108),
        (format!("fn h(x: i64):\n    if x > 3:\n        return 5000000000\n    7\n\n{into_i64}\nfn main() -> i64:\n    apply(h, 9) - 4999999000\n").as_str(), 1001),
        ("fn f(x: i64) -> i32:\n    if x > 3:\n        return 2147483647\n    -2147483648\n\nfn main() -> i64:\n    val a: i64 = f(9)\n    val b: i64 = f(1)\n    a + b\n", -1),
        ("fn f(x: i64) -> i64:\n    if x > 3:\n        return 5000000000\n    7\n\nfn main() -> i64:\n    f(9) - 4999999000\n", 1000),
        ("fn f(x: i64) -> i32:\n    match x:\n        case 1: 2147483647\n        case _: 7\n\nfn main() -> i64:\n    val t: i64 = f(9)\n    t\n", 7),
        ("fn f(x: i64) -> u8:\n    if x > 3:\n        return 255\n    0\n\nfn main() -> i64:\n    val t: i64 = f(9)\n    t\n", 255),
        ("fn f(x: i64) -> f64:\n    if x > 3:\n        return 5\n    2.5\n\nfn main() -> i64:\n    (f(9) * 2.0) as i64\n", 10),
    ]);
    // a negated in-range literal on an if/else tail: lowered (no E1003) and
    // returned on both engines (`t + 1` is
    // `a_negative_main_result_reads_back_sign_extended`, todo 1135).
    let neg_tail_eq = "fn f(x: i64) -> i32:\n    if x > 3:\n        -7\n    else:\n        7\n\nfn main() -> i64:\n    val t: i64 = f(9)\n    if t == -7:\n        1\n    else:\n        0\n";
    check_both(&[(neg_tail_eq, 1)]);
}


/// Todo 1134: an integer literal is range-checked into every narrow integer
/// slot, not only a return: a typed binding, an assignment, a function or
/// method argument, and the arms of a value `if` / `match` (also behind
/// `return`). Base: all of these were accepted and the JIT truncated the
/// value (`val y: i32 = 5000000000` printed 705032704). The range is the
/// smallest..largest literal the value can produce (a negated literal is a
/// literal); a non-integer slot and `u64` are not judged.
#[test]
fn an_out_of_range_literal_into_any_narrow_integer_slot_is_a_type_mismatch() {
    for src in [
        "fn main() -> i64:\n    val y: i32 = 5000000000\n    0\n",
        "fn main() -> i64:\n    var y: u8 = 300\n    0\n",
        "fn main() -> i64:\n    val y: u8 = -1\n    0\n",
        "fn main() -> i64:\n    val y: i8 = -129\n    0\n",
        "fn main() -> i64:\n    var y: i32 = 0\n    y = 5000000000\n    0\n",
        "fn main() -> i64:\n    val x = 9\n    val y: i32 = if x > 3: 5000000000 else: 7\n    0\n",
        "fn main() -> i64:\n    val x = 9\n    val y: u8 = match x:\n        case 1: 7\n        case _: 300\n    0\n",
        "fn k(a: i32) -> i64:\n    a\n\nfn main() -> i64:\n    k(5000000000)\n",
        "fn f(a: u8) -> i64:\n    a\n\nfn main() -> i64:\n    f(300)\n",
        "fn f(a: u8) -> i64:\n    a\n\nfn main() -> i64:\n    f(-1)\n",
        "fn f(a: i64, b: u8) -> i64:\n    a\n\nfn main() -> i64:\n    val x = 9\n    f(1, if x > 3: 300 else: 7)\n",
        "fn f(x: i64) -> i32:\n    return if x > 3: 5000000000 else: 7\n\nfn main() -> i64:\n    val t = f(9)\n    t + 1\n",
        "fn f(x: i64) -> i32:\n    return match x:\n        case 1: 7\n        case _: 5000000000\n\nfn main() -> i64:\n    val t = f(9)\n    t + 1\n",
        "fn f(x: i64) -> u8:\n    if x > 3:\n        return if x > 5: 300 else: 7\n    0\n\nfn main() -> i64:\n    val t = f(9)\n    t + 1\n",
    ] {
        assert_type_mismatch(src);
    }
}

/// Todo 1134: in-range literals stay accepted in the same slots, at both
/// ends of each range, and int -> f64 stays allowed.
#[test]
fn an_in_range_literal_into_a_narrow_integer_slot_still_runs() {
    check_both(&[
        ("fn main() -> i64:\n    val y: u8 = 255\n    y\n", 255),
        ("fn main() -> i64:\n    val y: i32 = -1\n    if y == -1:\n        1\n    else:\n        0\n", 1),
        ("fn main() -> i64:\n    val y: i8 = -128\n    if y == -128:\n        1\n    else:\n        0\n", 1),
        ("fn main() -> i64:\n    var y: i32 = 0\n    y = 2147483647\n    if y == 2147483647:\n        1\n    else:\n        0\n", 1),
        ("fn main() -> i64:\n    val x = 9\n    val y: i32 = if x > 3: 2147483647 else: -2147483648\n    if y == 2147483647:\n        1\n    else:\n        0\n", 1),
        ("fn main() -> i64:\n    val x = 9\n    val y: u8 = match x:\n        case 1: 0\n        case _: 255\n    y\n", 255),
        ("fn k(a: i32) -> i64:\n    a\n\nfn main() -> i64:\n    if k(-1) == -1:\n        1\n    else:\n        0\n", 1),
        ("fn f(a: u8) -> i64:\n    a\n\nfn main() -> i64:\n    f(255)\n", 255),
        ("fn f(x: i64) -> i32:\n    return if x > 3: 2147483647 else: 7\n\nfn main() -> i64:\n    val t: i64 = f(9)\n    t - 2147483640\n", 7),
        ("fn main() -> i64:\n    val y: f64 = 5000000000\n    (y / 1000000000.0) as i64\n", 5),
        ("fn main() -> i64:\n    val y: i64 = 5000000000\n    y - 4999999999\n", 1),
    ]);
}

/// Todo 1135: `main` is compiled with a C `int` (i32) return
/// (`build_mir_signature`), and `JitCompiler::call_i64_void` read it as
/// `fn() -> i64`, taking undefined upper bits: a bare `main` returning -6
/// read as 4294967290, which looked like `t + 1` mis-widening an i32 call
/// result (`t` itself compared equal to -7). The entry read now takes the
/// i32 and sign-extends it.
#[test]
fn a_negative_main_result_reads_back_sign_extended() {
    check_both(&[
        ("fn main() -> i64:\n    -6\n", -6),
        ("fn main() -> i64:\n    val a: i64 = 0\n    a - 6\n", -6),
    ]);
    let tail = "fn f(x: i64) -> i32:\n    if x > 3:\n        -7\n    else:\n        7\n";
    let ret = "fn f(x: i64) -> i32:\n    return -7\n";
    for f in [tail, ret] {
        check_both(&[
            (format!("{f}\nfn main() -> i64:\n    val t: i64 = f(9)\n    t + 1\n").as_str(), -6),
            (format!("{f}\nfn main() -> i64:\n    val t: i64 = f(9)\n    val u: i64 = t + 1\n    u * 2\n").as_str(), -12),
        ]);
    }
}

/// Fable review of todo 1134: a compound assignment's right operand is not
/// the stored value, so it is not range-checked against the target slot
/// (`x -= 200` on an i8 holding 100 stores -100). Base of the review:
/// all three were a false E1003.
#[test]
fn a_compound_assignment_operand_is_not_range_checked_as_the_stored_value() {
    check_both(&[
        ("fn main() -> i64:\n    var x: i8 = 100\n    x -= 200\n    if x == -100:\n        1\n    else:\n        0\n", 1),
        ("fn main() -> i64:\n    var x: u8 = 5\n    x += -1\n    x\n", 4),
    ]);
    lower("fn main() -> i64:\n    var h: i32 = 0\n    h -= 4294967295\n    0\n").expect("compound operand is not the stored value");
    // a plain assignment of the same literal stays E1003
    assert_type_mismatch("fn main() -> i64:\n    var x: i8 = 100\n    x = 200\n    0\n");
}

/// A compound assignment narrows the computed value when storing it into a field.
#[test]
fn compound_assignment_wraps_at_the_unsigned_field_width() {
    let cases = [
        (
            concat!(
                "struct Counter:\n    value: u8\n",
                "fn main() -> i64:\n",
                "    var point = Counter(value: 4)\n",
                "    point.value *= 300\n",
                "    point.value as i64\n",
            ),
            176,
        ),
        (
            concat!(
                "struct Counter:\n    value: u8\n",
                "struct BoxedCounter:\n    counter: Counter\n",
                "fn main() -> i64:\n",
                "    var box = BoxedCounter(counter: Counter(value: 4))\n",
                "    box.counter.value *= 300u16\n",
                "    box.counter.value as i64\n",
            ),
            176,
        ),
        (
            concat!(
                "class Counter:\n    value: u8\n",
                "fn main() -> i64:\n",
                "    var point = Counter(value: 4)\n",
                "    point.value *= 300\n",
                "    point.value %= 100\n",
                "    point.value as i64\n",
            ),
            76,
        ),
        (
            concat!(
                "struct Counter:\n    value: u8\n",
                "fn main() -> i64:\n",
                "    var point = Counter(value: 176)\n",
                "    point.value /= 300u16\n",
                "    point.value as i64\n",
            ),
            0,
        ),
        (
            concat!(
                "struct Counter:\n    value: u8\n",
                "fn main() -> i64:\n",
                "    var point = Counter(value: 176)\n",
                "    point.value %= 300u16\n",
                "    point.value as i64\n",
            ),
            176,
        ),
    ];
    check_both(&cases);
}

#[test]
fn narrow_integer_literal_destinations_1147() {
    for source in [
        "val X: i32 = 5000000000\nfn main() -> i32:\n    X\n",
        "fn main() -> i32:\n    val x: u8? = 300\n    0\n",
        "fn main() -> i32:\n    val a: [u8] = [300]\n    0\n",
        "class C:\n    v: i64\n    fn take(a: u8, b: i64) -> i64:\n        b\nfn main() -> i64:\n    val c = C(v: 1)\n    c.take(b: 8, a: 256)\n",
        "class C:\n    v: i64\n    static fn take(a: u8, b: i64) -> i64:\n        b\nfn main() -> i64:\n    C.take(b: 8, a: 256)\n",
        "trait Sink:\n    fn put(a: u8, b: i64) -> i64\nfn write(s: Sink) -> i64:\n    s.put(b: 8, a: 256)\nfn main() -> i64:\n    0\n",
        "const OVER: u8 = 256\nfn main() -> i32:\n    0\n",
        "static UNDER: i8 = -129\nfn main() -> i32:\n    0\n",
        "trait Output:\n    fn record_value(a: u8, b: i64) -> i64\nfn write(s: Output) -> i64:\n    s.record_value(b: 8, a: 256)\nfn main() -> i64:\n    0\n",
    ] {
        let err = lower(source).expect_err("out-of-range literal lowered");
        assert!(err.contains("E1003") && err.contains("out of range for"), "{source}\n{err}");
    }
    lower("val X: u8 = 255\nfn main() -> i32:\n    val a: [i8] = [-128, 127]\n    0\n")
        .expect("inclusive integer boundaries");

    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("accmod.spl"),
        "pub class Acc:\n    v: i64\n    fn take(a: u8) -> i64:\n        self.v\n\nexport Acc\n").unwrap();
    let src = "use accmod.{Acc}\nfn main() -> i64:\n    val a = Acc(v: 1)\n    a.take(256)\n";
    let path = dir.path().join("main.spl");
    fs::write(&path, src).unwrap();
    let ast = simple_parser::Parser::new(src).parse().expect("import fixture parses");
    let err = hir::lower_with_context(&ast, &path).expect_err("imported method truncates its argument").to_string();
    assert!(err.contains("E1003") && err.contains("out of range for"), "{err}");
}

#[test]
fn direct_interpreter_integer_literal_destinations_1147() {
    for source in [
        "val narrow: u8 = 300",
        "const OVER: u8 = 256",
        "static UNDER: i8 = -129",
        "fn read_slot(a: u8) -> i64:\n    a\nmain = read_slot(300)",
        "fn read_slot() -> i64:\n    val narrow: u8 = 300\n    narrow\nmain = read_slot()",
    ] {
        simple_compiler::interpreter::clear_module_cache();
        simple_compiler::interpreter::clear_interpreter_state();
        let ast = simple_parser::Parser::new(source).parse().expect("interpreter fixture parses");
        let err = simple_compiler::interpreter::evaluate_module(&ast.items)
            .expect_err("interpreter accepted an invalid literal").to_string();
        assert!(err.contains("E1003") && err.contains("out of range for"), "{source}\n{err}");
    }
}

#[test]
fn array_method_literal_range_1147() {
    for source in [
        "class C:\n    x: i64\n    static fn take(a: [u8]) -> i64:\n        0\nfn main() -> i64:\n    C.take([300])\n",
        "class C:\n    x: i64\n    fn take(a: [u8]) -> i64:\n        self.x\nfn main() -> i64:\n    val c = C(x: 0)\n    c.take([300])\n",
        "trait Output:\n    fn write_values(a: [u8]) -> i64\nfn write(s: Output) -> i64:\n    s.write_values([300])\nfn main() -> i64:\n    0\n",
    ] {
        let err = lower(source).expect_err("method accepted an oversized array element");
        assert!(err.contains("E1003") && err.contains("out of range for"), "{err}");
    }
}
