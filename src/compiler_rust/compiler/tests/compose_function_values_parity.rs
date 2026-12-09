//! `>>` between function values is composition (`f >> g` = `\x: g(f(x))`) on
//! every seed engine, while integer `>>` stays an arithmetic shift.
//!
//! The parser emits `BinOp::ShiftRight` for `>>`. The interpreter composed
//! function operands at runtime, but HIR/MIR lowered every `>>` as an integer
//! shift, so the Cranelift JIT failed with "value is not callable".

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

fn jit_run(src: &str) -> Result<i64, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    let hir_module = hir::lower(&module).map_err(|e| e.to_string())?;
    let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| e.to_string())?;
    let mut jit = JitCompiler::new_static().map_err(|e| e.to_string())?;
    jit.compile_module(&mir_module).map_err(|e| e.to_string())?;
    unsafe { jit.call_i64_void("main").map_err(|e| e.to_string()) }
}

fn interp_run(src: &str) -> Result<i64, String> {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{src}\nmain = main()\n");
    let module = Parser::new(&source).parse().map_err(|e| e.to_string())?;
    interpreter::evaluate_module(&module.items)
        .map(i64::from)
        .map_err(|e| e.to_string())
}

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

const ADD1: &str = "fn add1(o: i64) -> i64:\n    o + 1\n\nfn dbl(o: i64) -> i64:\n    o * 2\n\n";

#[test]
fn compose_function_values_on_both_engines() {
    let named_var = format!("{ADD1}fn main() -> i64:\n    var f = add1\n    f = add1 >> add1\n    f(1)\n");
    let named_val = format!("{ADD1}fn main() -> i64:\n    val h = add1 >> dbl\n    h(5)\n");
    // order matters: (5 * 2) + 1 = 11, not (5 + 1) * 2 = 12
    let named_order = format!("{ADD1}fn main() -> i64:\n    val h = dbl >> add1\n    h(5)\n");
    let chain = format!("{ADD1}fn main() -> i64:\n    val h = add1 >> dbl >> add1\n    h(1)\n");
    let self_compose = format!("{ADD1}fn main() -> i64:\n    var f = add1\n    f = f >> dbl\n    f(5)\n");
    let named_into_fn_local = format!("{ADD1}fn main() -> i64:\n    var f = add1\n    f = add1 >> dbl\n    f(5)\n");
    let mixed = format!("{ADD1}fn main() -> i64:\n    val g = \\x: x + 10\n    val h = add1 >> g\n    h(1)\n");
    let cases: Vec<(&str, i64)> = vec![
        ("fn main() -> i64:\n    val g = \\x: x + 1\n    val h = g >> g\n    h(1)\n", 3),
        ("fn main() -> i64:\n    val k = 7\n    val g = \\x: x + k\n    val d = \\x: x * 3\n    val h = g >> d\n    h(1)\n", 24),
        (named_var.as_str(), 3),
        (named_val.as_str(), 12),
        (named_order.as_str(), 11),
        (chain.as_str(), 5),
        (mixed.as_str(), 12),
        // a composed local composes again
        ("fn main() -> i64:\n    val g = \\x: x + 1\n    val h = g >> g\n    val k = h >> g\n    k(1)\n", 4),
        // the operand is evaluated once, before the write
        (self_compose.as_str(), 12),
        (named_into_fn_local.as_str(), 12),
    ];
    check_both(&cases);
}

/// PR #15507 review: `reject_scalar_into_function_local` exempted
/// `BinOp::Compose`, which the parser never produces, so composing two lambda
/// locals into a fn local failed HIR lowering with E1003 ("holds a function but
/// is assigned an integer value") while the interpreter returned 20.
#[test]
fn composing_lambda_locals_into_a_fn_local_is_not_a_scalar_write() {
    let src = format!(
        "{ADD1}fn main() -> i64:\n    val base = 10\n    val first = \\x: base + 1\n    val second = \\y: base * 2\n    var f = add1\n    f = first >> second\n    f(0)\n"
    );
    check_both(&[(src.as_str(), 20)]);
}

/// Integer `>>` still lowers to one plain MIR shift: no closure is built and
/// nothing is called, so integer shift codegen (and its cost) is unchanged.
#[test]
fn integer_shift_right_lowers_to_a_plain_mir_shift() {
    use simple_compiler::mir::MirInst;
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(
        &main_path,
        "fn sh(x: i64, n: i64) -> i64:\n    x >> n\n\nfn main() -> i64:\n    sh(96, 5)\n",
    )
    .unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    let mir_module = mir::lower_to_mir(&hir::lower(&module).unwrap()).unwrap();
    let sh = mir_module
        .functions
        .iter()
        .find(|f| f.name == "sh")
        .expect("sh lowered");
    let insts: Vec<&MirInst> = sh.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let shifts = insts
        .iter()
        .filter(|i| matches!(i, MirInst::BinOp { op, .. } if format!("{op:?}") == "ShiftRight"))
        .count();
    assert_eq!(shifts, 1, "{insts:#?}");
    assert!(
        !insts.iter().any(|i| matches!(
            i,
            MirInst::ClosureCreate { .. } | MirInst::IndirectCall { .. } | MirInst::Call { .. }
        )),
        "{insts:#?}"
    );
}

#[test]
fn integer_shift_right_is_unchanged_on_both_engines() {
    check_both(&[
        ("fn main() -> i64:\n    val a = 256\n    a >> 3\n", 32),
        ("fn main() -> i64:\n    var a = 1024\n    a = a >> 2\n    a\n", 256),
        ("fn main() -> i64:\n    val a: i64 = -16\n    a >> 2\n", -4),
        (
            "fn sh(x: i64, n: i64) -> i64:\n    x >> n\n\nfn main() -> i64:\n    sh(96, 5)\n",
            3,
        ),
    ]);
}

/// Composition outside a plain `val`: called directly, passed as an argument,
/// returned while capturing a local, built inside a lambda and rebuilt in a
/// loop (each closure holds its own operands, not the loop's slot).
#[test]
fn composition_escapes_and_nests_on_both_engines() {
    let direct = format!("{ADD1}fn main() -> i64:\n    (add1 >> dbl)(5)\n");
    let as_arg = format!(
        "{ADD1}fn app(f: fn(i64) -> i64, v: i64) -> i64:\n    f(v)\n\nfn main() -> i64:\n    app(add1 >> dbl, 5)\n"
    );
    let returned = format!(
        "{ADD1}fn mk(k: i64) -> fn(i64) -> i64:\n    val a = \\x: x + k\n    a >> dbl\n\nfn main() -> i64:\n    val h = mk(3)\n    val h2 = mk(10)\n    h(1) + h2(1) * 100\n"
    );
    let typed_params = format!(
        "{ADD1}fn comp(f: fn(i64) -> i64, g: fn(i64) -> i64) -> fn(i64) -> i64:\n    f >> g\n\nfn main() -> i64:\n    val h = comp(add1, dbl)\n    h(5)\n"
    );
    let in_lambda = format!("{ADD1}fn main() -> i64:\n    val m = \\k: (add1 >> dbl)(k)\n    m(5)\n");
    let in_loop = format!("{ADD1}fn main() -> i64:\n    var f = add1\n    for i in 0..3:\n        f = f >> dbl\n    f(1)\n");
    let keep = format!(
        "{ADD1}fn main() -> i64:\n    var f = add1\n    val keep = f >> dbl\n    f = f >> add1\n    keep(1) * 100 + f(1)\n"
    );
    check_both(&[
        (direct.as_str(), 12),
        (as_arg.as_str(), 12),
        (returned.as_str(), 2208),
        (typed_params.as_str(), 12),
        (in_lambda.as_str(), 12),
        (in_loop.as_str(), 16),
        (keep.as_str(), 403),
        // an integer shift inside a lambda, next to a lambda local, stays a shift
        ("fn main() -> i64:\n    val g = \\x: x + 1\n    val s = \\a: a >> 2\n    s(64) + g(0)\n", 17),
        ("fn main() -> i64:\n    val g = \\x: x + 1\n    g(7) >> 2\n", 2),
    ]);
}

/// A `>>` with exactly one function operand is an error on both engines,
/// never a closure handle or a shifted pointer.
#[test]
fn compose_with_one_integer_operand_is_rejected_on_both_engines() {
    for body in ["val r = 5 >> add1\n    r", "val r = add1 >> 5\n    7"] {
        let src = format!("{ADD1}fn main() -> i64:\n    {body}\n");
        assert!(interp_run(&src).is_err(), "interpreter accepted {src:?}");
        assert!(jit_run(&src).is_err(), "jit accepted {src:?}");
    }
}

const ADD2: &str = "fn add(a: i64, b: i64) -> i64:\n    a + b\n\n";

/// Todo 1126: a local that aliases a function value (`val g2 = g`) is itself
/// statically fn-valued, so `g2 >> g2` composes on the JIT too.
#[test]
fn composing_function_aliases_on_both_engines() {
    let alias_named = format!("{ADD1}fn main() -> i64:\n    val f = add1\n    val f2 = f\n    val h = f2 >> dbl\n    h(5)\n");
    let alias_var = format!("{ADD1}fn main() -> i64:\n    var f = add1\n    val f2 = f\n    f = dbl\n    val h = f2 >> f\n    h(5)\n");
    check_both(&[
        ("fn main() -> i64:\n    val g = \\x: x + 1\n    val g2 = g\n    val h = g2 >> g2\n    h(1)\n", 3),
        ("fn main() -> i64:\n    val g = \\x: x + 1\n    val g2 = g\n    val g3 = g2\n    (g3 >> g2)(1)\n", 3),
        (alias_named.as_str(), 12),
        (alias_var.as_str(), 12),
    ]);
}

/// Todo 1126: a call composes when its callee DECLARES a function return type,
/// whichever order the two functions are declared in.
#[test]
fn composing_declared_function_results_on_both_engines() {
    let before = "fn mk() -> fn(i64) -> i64:\n    |x: i64| x + 1\n\nfn main() -> i64:\n    val h = mk() >> mk()\n    h(1)\n";
    let after = "fn main() -> i64:\n    val h = mk() >> mk()\n    h(1)\n\nfn mk() -> fn(i64) -> i64:\n    |x: i64| x + 1\n";
    let named = format!("{ADD1}fn pick() -> fn(i64) -> i64:\n    add1\n\nfn main() -> i64:\n    (pick() >> dbl)(5)\n");
    // a forward call to a function returning a function is typed as that
    // function, not as its result (a declared function's `globals` entry is
    // its return type)
    let forward_call = "fn main() -> i64:\n    val h = mk()\n    h(1)\n\nfn mk() -> fn(i64) -> i64:\n    |x: i64| x + 1\n";
    let back = format!("{ADD1}fn pick() -> fn(i64) -> i64:\n    add1\n\nfn main() -> i64:\n    (pick() << dbl)(5)\n");
    check_both(&[(before, 3), (after, 3), (named.as_str(), 12), (back.as_str(), 11), (forward_call, 2)]);
}

/// Todo 1126 decision: a call to a function with NO return annotation has an
/// unknown type when its callers are lowered (returns are pre-registered as
/// unknown and a forward-referenced callee is not lowered yet), so `>>` is not
/// guessed to be composition. The JIT refuses the program with a compile error
/// (an unannotated function returning a closure cannot cross the closure ABI;
/// a forward reference is "not callable"), never a wrong value. The fix is to
/// declare the return type (above). The interpreter composes dynamically.
#[test]
fn composing_unannotated_function_results_is_a_jit_compile_error() {
    let before = "fn mk():\n    |x: i64| x + 1\n\nfn main() -> i64:\n    val h = mk() >> mk()\n    h(1)\n";
    let after = "fn main() -> i64:\n    val h = mk() >> mk()\n    h(1)\n\nfn mk():\n    |x: i64| x + 1\n";
    let named = format!("{ADD1}fn pick():\n    add1\n\nfn main() -> i64:\n    (pick() >> dbl)(5)\n");
    for (src, want) in [(before, 3), (after, 3), (named.as_str(), 12)] {
        assert_eq!(interp_run(src), Ok(want), "interpreter: {src:?}");
        assert!(jit_run(src).is_err(), "jit accepted {src:?}");
    }
}

/// Todo 1126 decision: an unannotated parameter's type is unknown in the body,
/// so `f >> g` / `f << g` over them is never guessed to be composition. The
/// JIT lane requires the annotation (a compile error, for an integer use too);
/// annotated `fn(..)` parameters compose.
#[test]
fn untyped_parameter_shift_or_compose_is_a_jit_compile_error() {
    for op in [">>", "<<"] {
        let comp = format!("{ADD1}fn comp(f, g):\n    f {op} g\n\nfn main() -> i64:\n    val h = comp(add1, dbl)\n    h(5)\n");
        let sh = format!("fn sh(x, n):\n    x {op} n\n\nfn main() -> i64:\n    sh(96, 5)\n");
        for src in [comp, sh] {
            let err = jit_run(&src).expect_err(&src);
            assert!(err.contains("requires explicit type annotation"), "{src:?}: {err}");
        }
    }
    let typed = format!(
        "{ADD1}fn comp(f: fn(i64) -> i64, g: fn(i64) -> i64) -> fn(i64) -> i64:\n    f << g\n\nfn main() -> i64:\n    comp(add1, dbl)(5)\n"
    );
    check_both(&[(typed.as_str(), 11)]);
}

/// Todo 1126: `(f >> g)(a, b)` = `g(f(a, b))` — the composition takes what
/// its left operand takes.
#[test]
fn composing_a_two_argument_left_operand_on_both_engines() {
    let named = format!("{ADD1}{ADD2}fn main() -> i64:\n    (add >> dbl)(2, 3)\n");
    let bound = format!("{ADD1}{ADD2}fn main() -> i64:\n    val h = add >> dbl >> add1\n    h(2, 3)\n");
    let lambda = format!("{ADD1}fn main() -> i64:\n    val m = \\a, b: a * b\n    val h = m >> dbl\n    h(3, 4)\n");
    let back = format!("{ADD1}{ADD2}fn main() -> i64:\n    (dbl << add)(2, 3)\n");
    check_both(&[
        (named.as_str(), 10),
        (bound.as_str(), 11),
        (lambda.as_str(), 24),
        (back.as_str(), 10),
    ]);
}

/// Todo 1126: backward composition `f << g` = `\x: f(g(x))` between function
/// values; an integer `<<` stays a shift.
#[test]
fn backward_composition_on_both_engines() {
    // order matters: add1(dbl(5)) = 11, dbl(add1(5)) = 12
    let named = format!("{ADD1}fn main() -> i64:\n    (add1 << dbl)(5)\n");
    let named_rev = format!("{ADD1}fn main() -> i64:\n    val h = dbl << add1\n    h(5)\n");
    let chain = format!("{ADD1}fn main() -> i64:\n    val h = add1 << dbl << add1\n    h(1)\n");
    let mixed = format!("{ADD1}fn main() -> i64:\n    val h = (add1 << dbl) >> dbl\n    h(5)\n");
    let into_fn_local = format!("{ADD1}fn main() -> i64:\n    var f = add1\n    f = f << dbl\n    f(5)\n");
    check_both(&[
        (named.as_str(), 11),
        (named_rev.as_str(), 12),
        (chain.as_str(), 5),
        (mixed.as_str(), 22),
        (into_fn_local.as_str(), 11),
        ("fn main() -> i64:\n    val g = \\x: x + 1\n    val d = \\x: x * 3\n    val h = g << d\n    h(2)\n", 7),
        ("fn main() -> i64:\n    val a = 3\n    a << 4\n", 48),
        ("fn main() -> i64:\n    var a = 1\n    a = a << 10\n    a\n", 1024),
        ("fn sh(x: i64, n: i64) -> i64:\n    x << n\n\nfn main() -> i64:\n    sh(3, 5)\n", 96),
        ("fn main() -> i64:\n    val g = \\x: x + 1\n    g(7) << 2\n", 32),
    ]);
}

/// Integer `<<` still lowers to one plain MIR shift (no closure, no call).
#[test]
fn integer_shift_left_lowers_to_a_plain_mir_shift() {
    use simple_compiler::mir::MirInst;
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(
        &main_path,
        "fn sh(x: i64, n: i64) -> i64:\n    x << n\n\nfn main() -> i64:\n    sh(3, 5)\n",
    )
    .unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    let mir_module = mir::lower_to_mir(&hir::lower(&module).unwrap()).unwrap();
    let sh = mir_module
        .functions
        .iter()
        .find(|f| f.name == "sh")
        .expect("sh lowered");
    let insts: Vec<&MirInst> = sh.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let shifts = insts
        .iter()
        .filter(|i| matches!(i, MirInst::BinOp { op, .. } if format!("{op:?}") == "ShiftLeft"))
        .count();
    assert_eq!(shifts, 1, "{insts:#?}");
    assert!(
        !insts.iter().any(|i| matches!(
            i,
            MirInst::ClosureCreate { .. } | MirInst::IndirectCall { .. } | MirInst::Call { .. }
        )),
        "{insts:#?}"
    );
}

/// A `<<` with exactly one function operand is an error on both engines.
#[test]
fn backward_compose_with_one_integer_operand_is_rejected_on_both_engines() {
    for body in ["val r = 5 << add1\n    r", "val r = add1 << 5\n    7"] {
        let src = format!("{ADD1}fn main() -> i64:\n    {body}\n");
        assert!(interp_run(&src).is_err(), "interpreter accepted {src:?}");
        assert!(jit_run(&src).is_err(), "jit accepted {src:?}");
    }
}


