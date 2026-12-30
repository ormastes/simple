//! Compiled (HIR -> MIR) lane of a co-compiled overload set that mixes a
//! generic candidate with a concrete class-typed one: `kind(Box)` selects the
//! generic definition instead of failing "select none of them" (which demoted
//! the module to the interpreter), `kind(Other)` still selects the concrete
//! one, and a wrong-owner class offered only to concrete class-typed
//! overloads is still a compile error.
//! Bug: doc/08_tracking/bug/interpreter_generic_overload_candidate_never_scores_2026-11-30.md.

use std::collections::HashSet;
use std::fs;
use std::path::Path;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};

fn write(root: &Path, rel: &str, body: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, body).unwrap();
}

fn lower_hir(files: &[(&str, &str)], main: &str) -> hir::HirModule {
    // This suite exercises legacy seed overload scoring when top-level
    // overloads are explicitly opted into via SIMPLE_DUPLICATE_FUNCTION_CHECK=off.
    simple_compiler::impl_duplicate_check::with_duplicate_function_check_level("off", || {
        let dir = tempfile::tempdir().expect("tempdir");
        let src = dir.path().join("src");
        for (rel, body) in files {
            write(&src, rel, body);
        }
        let main_path = src.join("main.spl");
        fs::write(&main_path, main).unwrap();
        simple_compiler::interpreter::clear_module_cache();
        simple_compiler::interpreter::clear_interpreter_state();
        let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
            .expect("flatten");
        hir::lower_with_context_lenient(&module, &main_path).expect("hir")
    })
}

const KLIB: &str = "pub class Other:\n    k: i64\n\npub fn kind<T>(value: T) -> i64:\n    1\n\npub fn kind(o: Other) -> i64:\n    2\n";

fn lower(files: &[(&str, &str)], main: &str) -> Result<mir::MirModule, String> {
    mir::lower_to_mir(&lower_hir(files, main)).map_err(|e| e.to_string())
}

fn run_main(mir_module: &mir::MirModule) -> i64 {
    let mut jit = JitCompiler::new_static().expect("JIT");
    jit.compile_module(mir_module).expect("JIT compile");
    unsafe { jit.call_i64_void("main").expect("run") }
}

const BOX: &str = "class Box:\n    n: i64\n\n";

#[test]
fn generic_candidate_selects_an_unaccepted_class_without_select_none() {
    // Before the fix MIR lowering failed "... select none of them" and the
    // module dropped to the interpreter. The result is asserted on the JIT,
    // not through demotion.
    let mir_module = lower(
        &[("klib.spl", KLIB)],
        &format!("use klib.{{Other, kind}}\n\n{BOX}fn main() -> i64:\n    kind(Box(n: 1))\n"),
    )
    .expect("the generic candidate selects Box");
    assert_eq!(run_main(&mir_module), 1);
}

#[test]
fn concrete_candidate_still_selects_its_own_class() {
    let mir_module = lower(
        &[("klib.spl", KLIB)],
        &format!("use klib.{{Other, kind}}\n\n{BOX}fn main() -> i64:\n    kind(Other(k: 1))\n"),
    )
    .expect("the concrete candidate selects Other");
    assert_eq!(run_main(&mir_module), 2);
}

#[test]
fn wrong_owner_class_to_concrete_only_overloads_is_still_a_compile_error() {
    let qb = "pub class Thing:\n    n: i64\n\npub fn show(n: i64) -> i64:\n    22\n\npub fn show(t: Thing) -> i64:\n    11\n";
    let qc = "pub class Thing:\n    n: i64\n";
    let error = lower(
        &[("qb.spl", qb), ("qc.spl", qc)],
        "use qc.{Thing}\nuse qb.{show}\n\nfn main() -> i64:\n    show(Thing(n: 1))\n",
    )
    .expect_err("no concrete overload accepts qc's Thing");
    assert!(error.contains("select none of them"), "{error}");
}

#[test]
fn array_argument_compiles_like_the_interpreter_or_demotes() {
    // `f<T>(xs: [T])` beside `f<T>(v: T)`: the interpreter runs the `[T]`
    // body (100) for an array. The compiled lane must agree or report the
    // call (and demote); it must never pick the bare-`T` body (200).
    let glib = "pub fn f<T>(xs: [T]) -> i64:\n    100\n\npub fn f<T>(v: T) -> i64:\n    200\n";
    match lower(&[("glib.spl", glib)], "use glib.{f}\n\nfn main() -> i64:\n    f([1, 2])\n") {
        Ok(mir_module) => assert_eq!(run_main(&mir_module), 100),
        Err(error) => assert!(error.contains("select none of them"), "{error}"),
    }
}

#[test]
fn any_typed_argument_to_a_mixed_set_matches_the_interpreter_or_demotes() {
    // `relay(v)` forwards an untyped (Any) argument to `kind`. The interpreter
    // dispatches on the runtime value and runs `kind(o: Other)` (2) for an
    // `Other`; MIR must not pick the generic body statically. It must agree
    // (2) or report the call so the module demotes.
    match lower(
        &[("klib.spl", KLIB)],
        "use klib.{Other, kind}\n\nfn relay(v) -> i64:\n    kind(v)\n\nfn main() -> i64:\n    relay(Other(k: 1))\n",
    ) {
        Ok(mir_module) => assert_eq!(run_main(&mir_module), 2),
        Err(error) => assert!(error.contains("select none of them"), "{error}"),
    }
}

#[test]
fn statically_typed_class_argument_still_compiles_directly() {
    // A parameter annotated `Other` gives the argument a concrete static type:
    // the concrete candidate is selected at compile time (no demotion).
    let mir_module = lower(
        &[("klib.spl", KLIB)],
        "use klib.{Other, kind}\n\nfn relay(v: Other) -> i64:\n    kind(v)\n\nfn main() -> i64:\n    relay(Other(k: 1))\n",
    )
    .expect("a statically typed Other selects the concrete candidate");
    assert_eq!(run_main(&mir_module), 2);
}

#[test]
fn any_argument_with_a_scalar_rival_that_cannot_accept_still_compiles_directly() {
    // `f(x, n: i64)` beside `f(x, s: text)`, called `f(v, 3)` with `v`
    // untyped: the `text` overload can never accept the `3`, so the exact
    // match on the Any slot is unambiguous and must not demote.
    let flib = "pub fn f(x, n: i64) -> i64:\n    1\n\npub fn f(x, s: text) -> i64:\n    2\n";
    let mir_module = lower(
        &[("flib.spl", flib)],
        "use flib.{f}\n\nfn relay(v) -> i64:\n    f(v, 3)\n\nfn main() -> i64:\n    relay(5)\n",
    )
    .expect("the text rival provably rejects the i64 argument");
    assert_eq!(run_main(&mir_module), 1);
}

#[test]
fn text_argument_to_an_untyped_beside_i64_set_selects_the_untyped_body() {
    // Probe c: `f(a: i64)` beside `f(x)`. The interpreter runs `f(x)` (2) for
    // `f("s")`; the `i64` rival provably rejects text, so the compiled lane
    // selects `f(x)` directly instead of demoting.
    let la = "pub fn f(a: i64) -> i64:\n    1\n\npub fn f(x) -> i64:\n    2\n";
    let mir_module = lower(&[("la.spl", la)], "use la.{f}\n\nfn main() -> i64:\n    f(\"s\")\n")
        .expect("the i64 rival rejects text");
    assert_eq!(run_main(&mir_module), 2);
}

const BOX_MAKE: &str = "class Other:\n    k: i64\n\nclass Thing:\n    n: i64\n\nclass Box<T>:\n    v: T\n\n    static fn make(v: T) -> i64:\n        1\n\n    static fn make(t: Thing) -> i64:\n        2\n\n";

fn run_box_make(call: &str) -> Result<i64, String> {
    let src = format!("{BOX_MAKE}fn main() -> i64:\n    {call}\n");
    lower(&[("pad.spl", "pub fn pad() -> i64:\n    0\n")], &src).map(|m| run_main(&m))
}

#[test]
fn static_method_overload_selects_the_concrete_class_parameter() {
    // Interpreter: `Box.make(Thing(..))` runs `make(t: Thing)` (2). Both
    // definitions used to be emitted under the one name `Box.make`, so the
    // JIT ran the first (1).
    assert_eq!(run_box_make("Box.make(Thing(n: 1))").expect("compiles"), 2);
}

#[test]
fn static_method_overload_falls_back_to_the_generic_parameter() {
    // The interpreter runs `make(v: T)` (1) for a class the concrete overload
    // rejects, and for scalars and text.
    assert_eq!(run_box_make("Box.make(Other(k: 1))").expect("compiles"), 1);
    assert_eq!(run_box_make("Box.make(5)").expect("compiles"), 1);
    assert_eq!(run_box_make("Box.make(\"s\")").expect("compiles"), 1);
}

#[test]
fn bare_static_method_name_resolves_to_the_exact_overload() {
    // `Box__make` is the interpreter-registered bare name of `Box.make`; it
    // used to be an unresolved external symbol that demoted the module.
    assert_eq!(run_box_make("Box__make(Thing(n: 1))").expect("compiles"), 2);
}

#[test]
fn bare_static_method_name_falls_back_to_the_generic_parameter() {
    // The interpreter selects like `Box.make` for the bare name: the generic
    // `make(v: T)` (1) for a class the concrete overload rejects, and scalars.
    assert_eq!(run_box_make("Box__make(Other(k: 1))").expect("compiles"), 1);
    assert_eq!(run_box_make("Box__make(5)").expect("compiles"), 1);
}

#[test]
fn bare_static_method_call_keeps_the_declared_return_type() {
    // The bare name carries `Box.make`'s `i64` return type, so interpolating it
    // renders "2" (length 1) rather than treating the raw value as untyped.
    let len = run_box_make("\"{Box__make(Thing(n: 1))}\".len()").expect("compiles");
    assert_eq!(len, 1);
}
