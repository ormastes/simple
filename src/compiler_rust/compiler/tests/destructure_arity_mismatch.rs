//! A tuple/array destructuring pattern whose arity differs from the value it
//! destructures must never bind a garbage element.
//!
//! * The source arity is statically known (a tuple type): HIR lowering
//!   rejects the binding with an E1003 type mismatch, in both directions
//!   (too few and too many values), at any nesting depth, for `val`, `var`
//!   and `for`. The JIT used to read past the tuple
//!   (`val (a, b, c) = (1, 2); c` answered 3) or silently drop the extra
//!   element.
//! * The arity is not statically known (untyped call result, array): the
//!   element read is bounds-checked at run time. That run-time failure exits
//!   the process, so it is pinned by the subprocess test
//!   `driver/tests/destructure_arity_parity.rs`, not here.
//!
//! Valid shapes (exact arity, wildcards, rest in an array pattern, nested
//! patterns) are unchanged.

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

/// HIR lowering only: the static arity check fires here, before any code runs.
fn hir_lower(src: &str) -> Result<(), String> {
    let module = Parser::new(src).parse().map_err(|e| e.to_string())?;
    hir::lower(&module).map(|_| ()).map_err(|e| e.to_string())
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

fn is_arity_type_error(e: &str) -> bool {
    e.contains("error[E1003]") && e.contains("destructur") && e.contains("type mismatch")
}

/// Statically known arity mismatch: lowering rejects it with E1003.
fn assert_static_arity_error(src: &str, failures: &mut Vec<String>) {
    match hir_lower(src) {
        Err(e) if is_arity_type_error(&e) => {}
        Err(e) => failures.push(format!("[hir] {src:?}: wrong error: {e}")),
        Ok(()) => failures.push(format!("[hir] {src:?}: lowered without an arity error")),
    }
    match jit_run(src) {
        Err(e) if is_arity_type_error(&e) => {}
        Err(e) => failures.push(format!("[jit] {src:?}: wrong error: {e}")),
        Ok(v) => failures.push(format!("[jit] {src:?}: ran and answered {v}")),
    }
}

#[test]
fn too_few_values_with_static_tuple_type_is_a_type_error() {
    let cases = [
        "fn main() -> i64:\n    val (a, b, c) = (1, 2)\n    c\n",
        "fn main() -> i64:\n    var (a, b, c) = (1, 2)\n    c = c + 1\n    c\n",
        "fn main() -> i64:\n    val ((x, a, q), b) = ((1, 2), 3)\n    q\n",
        "fn main() -> i64:\n    val t = (1, 2)\n    val (a, b, c) = t\n    c\n",
        "fn main() -> i64:\n    var s = 0\n    for (a, b, c) in [(1, 2)]:\n        s = s + c\n    s\n",
    ];
    let mut failures = Vec::new();
    for src in cases {
        assert_static_arity_error(src, &mut failures);
        // The interpreter rejects these too (the missing name is unbound).
        if let Ok(v) = interp_run(src) {
            if !src.contains("for (") {
                failures.push(format!("[interpreter] {src:?}: ran and answered {v}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn too_many_values_with_static_tuple_type_is_a_type_error() {
    let cases = [
        "fn main() -> i64:\n    val (a, b) = (1, 2, 3)\n    a + b\n",
        "fn main() -> i64:\n    var (a, b) = (1, 2, 3)\n    a + b\n",
        "fn main() -> i64:\n    val ((x, a), b) = ((1, 2, 9), 3)\n    x + a + b\n",
        "fn main() -> i64:\n    var s = 0\n    for (a, b) in [(1, 2, 3)]:\n        s = s + a + b\n    s\n",
    ];
    let mut failures = Vec::new();
    for src in cases {
        assert_static_arity_error(src, &mut failures);
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn matching_arity_destructuring_is_unchanged_on_both_engines() {
    let cases: [(&str, i64); 9] = [
        ("fn main() -> i64:\n    val (a, b, c) = (1, 2, 3)\n    a * 100 + b * 10 + c\n", 123),
        ("fn main() -> i64:\n    val (a, _) = (1, 2)\n    a\n", 1),
        ("fn main() -> i64:\n    val (_, (b, _)) = (1, (2, 3))\n    b\n", 2),
        ("fn main() -> i64:\n    val [a, b] = [1, 2]\n    a * 10 + b\n", 12),
        ("fn main() -> i64:\n    val [a, ...] = [1, 2, 3]\n    a\n", 1),
        ("fn mk():\n    (1, 2, 3)\n\nfn main() -> i64:\n    val (a, b, c) = mk()\n    a * 100 + b * 10 + c\n", 123),
        ("fn mk() -> (i64, i64):\n    (4, 5)\n\nfn main() -> i64:\n    val (a, b) = mk()\n    a * 10 + b\n", 45),
        ("fn main() -> i64:\n    var s = 0\n    for (a, b) in [(1, 2), (3, 4)]:\n        s = s + a * b\n    s\n", 14),
        ("fn main() -> i64:\n    var (a, b) = (1, 2)\n    a = a + b\n    a\n", 3),
    ];
    let mut failures = Vec::new();
    for (src, want) in cases {
        for (engine, got) in [("interpreter", interp_run(src)), ("jit", jit_run(src))] {
            match got {
                Ok(v) if v == want => {}
                Ok(v) => failures.push(format!("[{engine}] {src:?}: got {v}, want {want}")),
                Err(e) => failures.push(format!("[{engine}] {src:?}: error: {e}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// A method return type the untyped-receiver suffix search BORROWED from a
/// same-named method of another type is not evidence of the arity: `o` is a
/// `Bb` at run time, the guess types `o.pair()` by `A.pair()`. The static
/// check must leave these programs alone, directly, through a local, nested,
/// and through the element of a guessed array.
#[test]
fn guessed_method_return_arity_is_not_a_type_error() {
    const CLASSES: &str = "class A:\n    x: i64\n    fn pair() -> (i64, i64):\n        (1, 2)\n    fn both() -> ((i64, i64), i64):\n        ((1, 2), 3)\n    fn pairs() -> [(i64, i64)]:\n        [(1, 2)]\n\nclass Bb:\n    x: i64\n    fn pair() -> (i64, i64, i64):\n        (4, 5, 6)\n    fn both() -> ((i64, i64, i64), i64):\n        ((4, 5, 6), 7)\n    fn pairs() -> [(i64, i64, i64)]:\n        [(4, 5, 6)]\n\nfn mk():\n    Bb(x: 1)\n\n";
    let bodies: [(&str, i64); 4] = [
        ("fn main() -> i64:\n    val o = mk()\n    val (a, b, c) = o.pair()\n    a * 100 + b * 10 + c\n", 456),
        ("fn main() -> i64:\n    val o = mk()\n    val t = o.pair()\n    val (a, b, c) = t\n    a * 100 + b * 10 + c\n", 456),
        ("fn main() -> i64:\n    val o = mk()\n    val ((a, b, c), d) = o.both()\n    a * 1000 + b * 100 + c * 10 + d\n", 4567),
        ("fn main() -> i64:\n    val o = mk()\n    var s = 0\n    for (a, b, c) in o.pairs():\n        s = s + a * 100 + b * 10 + c\n    s\n", 456),
    ];
    let mut failures = Vec::new();
    for (body, want) in bodies {
        let src = format!("{CLASSES}{body}");
        if let Err(e) = hir_lower(&src) {
            failures.push(format!("[hir] {body:?}: {e}"));
        }
        match interp_run(&src) {
            Ok(v) if v == want => {}
            other => failures.push(format!("[interpreter] {body:?}: {other:?}, want {want}")),
        }
        // Codegen may still refuse the ambiguous bare method: that is a JIT
        // capability gap the driver demotes to the interpreter. An E1003 is
        // a verdict the driver propagates, so it must not appear.
        match jit_run(&src) {
            Ok(v) if v == want => {}
            Ok(v) => failures.push(format!("[jit] {body:?}: got {v}, want {want}")),
            Err(e) if e.contains("error[E1003]") => failures.push(format!("[jit] {body:?}: {e}")),
            Err(_) => {}
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The bare `tuple` type name declares no arity (it lowers to a tuple type
/// with no elements), so destructuring a `-> tuple` result is not a static
/// mismatch. `src/os/crypto/ml_kem_kpke.spl` (`ml_kem_g`, `_sample_cbd_vec`)
/// relies on it.
#[test]
fn bare_tuple_type_name_has_no_static_arity() {
    let cases = [
        "fn mk(x: i64) -> tuple:\n    (x, x + 1, x + 2)\n\nfn main() -> i64:\n    val (a, b, c) = mk(1)\n    a * 100 + b * 10 + c\n",
        "fn mk(x: i64) -> tuple:\n    (x, x + 1, x + 2)\n\nfn main() -> i64:\n    val t: tuple = mk(1)\n    val (a, b, c) = t\n    a * 100 + b * 10 + c\n",
    ];
    let mut failures = Vec::new();
    for src in cases {
        if let Err(e) = hir_lower(src) {
            failures.push(format!("[hir] {src:?}: {e}"));
        }
        match interp_run(src) {
            Ok(123) => {}
            other => failures.push(format!("[interpreter] {src:?}: {other:?}")),
        }
        match jit_run(src) {
            Ok(123) => {}
            Ok(v) => failures.push(format!("[jit] {src:?}: got {v}, want 123")),
            Err(e) if e.contains("error[E1003]") => failures.push(format!("[jit] {src:?}: {e}")),
            Err(_) => {}
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The private type ids a guessed tuple shape gets must stay ordinary tuple
/// and array types for codegen. With a single owner of the method the JIT
/// compiles the call, so every use of the guessed value runs on both engines:
/// exact-arity destructure, return through a declared tuple type, a typed
/// tuple parameter, an annotated local, a loop over a guessed array of tuples
/// (with `.len()` and an index), and the payload of a guessed optional tuple.
#[test]
fn guessed_single_owner_tuple_returns_run_on_both_engines() {
    const CLASS: &str = "class A:\n    x: i64\n    fn pair() -> (i64, i64):\n        (1, 2)\n    fn pairs() -> [(i64, i64)]:\n        [(1, 2), (3, 4)]\n    fn maybe() -> (i64, i64)?:\n        Some((1, 2))\n\nfn mk():\n    A(x: 1)\n\nfn sum(p: (i64, i64)) -> i64:\n    p.0 + p.1\n\nfn fwd() -> (i64, i64):\n    val o = mk()\n    o.pair()\n\n";
    let bodies: [(&str, i64); 6] = [
        ("fn main() -> i64:\n    val o = mk()\n    val (a, b) = o.pair()\n    a * 10 + b\n", 12),
        ("fn main() -> i64:\n    val (a, b) = fwd()\n    a * 10 + b\n", 12),
        ("fn main() -> i64:\n    val o = mk()\n    sum(o.pair())\n", 3),
        ("fn main() -> i64:\n    val o = mk()\n    val t: (i64, i64) = o.pair()\n    t.0 * 10 + t.1\n", 12),
        ("fn main() -> i64:\n    val o = mk()\n    val ps = o.pairs()\n    var s = ps.len()\n    for (a, b) in ps:\n        s = s + a * 10 + b\n    s + ps[0].1\n", 50),
        ("fn main() -> i64:\n    val o = mk()\n    val (a, b) = o.maybe().unwrap()\n    a * 10 + b\n", 12),
    ];
    let mut failures = Vec::new();
    for (body, want) in bodies {
        let src = format!("{CLASS}{body}");
        for (engine, got) in [("interpreter", interp_run(&src)), ("jit", jit_run(&src))] {
            match got {
                Ok(v) if v == want => {}
                Ok(v) => failures.push(format!("[{engine}] {body:?}: got {v}, want {want}")),
                Err(e) => failures.push(format!("[{engine}] {body:?}: error: {e}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
