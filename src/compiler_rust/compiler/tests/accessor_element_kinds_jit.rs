//! `pop`, `first` and `last` over element types that are no plain scalar, in
//! the JIT against the interpreter: a tested binding over a dict, and an
//! element that answers a test method itself (a `Result`, or a type that
//! declares `is_some`, `unwrap`, `expect` or `and_then`).
//! Bugs: seed_jit_if_val_over_optional_dict_binds_the_option_2026-12-24,
//! seed_jit_accessor_of_result_or_own_test_method_element_reads_as_option_2026-12-24.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter::evaluate_module;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

const OWN_METHODS: &str = "own true false 107\nown false false\nown direct true false false\n\
expect none\nexpect true true\nexpect ok\nexpect some\nexpect bound true 100\n\
node 1 5\nnode done\n\
result 5\nresult true 3\nresult some\nresult true\nresult true true";

fn source(path: &str) -> String {
    let path = format!("{}/../../../test/fixtures/{path}.spl", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).expect(&path)
}

/// What the program prints in the JIT. No fallback to the interpreter.
fn jit(path: &str) -> String {
    let ast = Parser::new(&source(path)).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile");
    rt_capture_stdout_start();
    unsafe { jit.call_i64_void("main").expect("execute main") };
    rt_capture_stdout_stop().trim_end().to_string()
}

fn interpreted(path: &str) -> String {
    let ast = Parser::new(&source(path)).parse().expect("parse");
    rt_capture_stdout_start();
    let result = evaluate_module(&ast.items);
    let out = rt_capture_stdout_stop();
    result.expect("interpreter");
    out.trim_end().to_string()
}

#[test]
fn an_element_answers_only_the_test_method_it_declares() {
    let path = "compiler/seed_group2/empty_accessor/own_test_methods";
    assert_eq!(interpreted(path), OWN_METHODS, "interpreter");
    assert_eq!(jit(path), OWN_METHODS, "JIT");
}

#[test]
fn a_tested_binding_of_every_element_kind_agrees_with_the_interpreter() {
    let path = "compiler/seed_group2/empty_accessor/tested_elements";
    let oracle = interpreted(path);
    for line in ["dict first if val 1", "dict last coalesce 3", "dict pop none", "stored true true true true"] {
        assert!(oracle.lines().any(|l| l == line), "interpreter lacks `{line}`:\n{oracle}");
    }
    assert_eq!(jit(path), oracle);
}

#[test]
fn if_val_and_coalesce_over_an_optional_dict_give_the_dict() {
    assert_eq!(jit("repro/boot_seed/if_val_over_optional_dict"), "dict 1\ncoalesce 1");
}

/// `unwrap_or` on a tested binding of a Result stays the default for an absent
/// element; it is not `Result.unwrap_or`.
#[test]
fn unwrap_or_on_a_result_binding_is_the_default_for_an_absent_element() {
    let path = "compiler/seed_group2/empty_accessor/result_default";
    let expected = "5\nResult::Ok(7)\nResult::Ok(7)\nResult::Ok(1)\nResult::Ok(2)";
    assert_eq!(interpreted(path), expected);
    assert_eq!(jit(path), expected);
}

#[test]
fn unwrap_or_with_a_default_of_another_type_is_refused() {
    let ast = Parser::new(&source("compiler/seed_group2/empty_accessor/result_default_of_other_type"))
        .parse()
        .expect("parse");
    let error = hir::lower(&ast).expect_err("refused").to_string();
    assert!(error.contains("SPL-PAT-001"), "{error}");
}

/// seed_jit_accessor_of_result_or_own_test_method_element_reads_as_option_2026-12-24:
/// direct `a.last().unwrap()` and `b.pop().unwrap()` on a struct declaring its own `unwrap`.
#[test]
fn direct_accessor_unwrap_calls_element_own_method() {
    let src = r#"
struct S:
    n: i64
    fn unwrap() -> i64:
        self.n + 100
fn main():
    var a: [S] = [S(n: 1)]
    var b: [S] = [S(n: 2)]
    print "{a.last().unwrap()} {b.pop().unwrap()}"
"#;
    let ast = Parser::new(src).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile");
    rt_capture_stdout_start();
    unsafe { jit.call_i64_void("main").expect("execute main") };
    let got = rt_capture_stdout_stop().trim_end().to_string();
    assert_eq!(got, "101 102");
}

/// seed_first_of_named_array_stops_before_optional_place_2026-12-24:
/// full `named_places.spl` fixture agrees with `named_places.txt` in both interpreter and JIT.
#[test]
fn named_array_accessor_in_optional_places_agrees_with_oracle() {
    let path = "compiler/array_accessor_absent/named_places";
    let expected = std::fs::read_to_string(format!(
        "{}/../../../test/fixtures/compiler/array_accessor_absent/named_places.txt",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("named_places.txt")
    .trim_end()
    .to_string();
    assert_eq!(interpreted(path), expected, "interpreter");
    assert_eq!(jit(path), expected, "JIT");
}

/// seed_jit_own_len_after_own_trim_gives_minus_one_2026-12-26:
/// user `Word.trim().len()` and `id(w).trim().len()` must not stamp `STRING` in Cranelift `vreg_types`.
#[test]
fn own_len_after_own_trim_returns_user_len_in_jit() {
    let path = "compiler/generic_interp/own_len";
    assert_eq!(interpreted(path), "100", "interpreter");
    assert_eq!(jit(path), "100", "JIT");
}

fn eval_str_jit(src: &str) -> String {
    let ast = Parser::new(src).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile");
    rt_capture_stdout_start();
    unsafe { jit.call_i64_void("main").expect("execute main") };
    rt_capture_stdout_stop().trim_end().to_string()
}

fn eval_str_interp(src: &str) -> Result<String, String> {
    let ast = Parser::new(src).parse().expect("parse");
    rt_capture_stdout_start();
    let res = evaluate_module(&ast.items);
    let out = rt_capture_stdout_stop().trim_end().to_string();
    res.map(|_| out).map_err(|e| e.to_string())
}

fn hir_has_empty_array_guard(src: &str, fn_name: &str) -> bool {
    let ast = Parser::new(src).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR");
    let f = hir_module.functions.iter().find(|f| f.name == fn_name).expect(fn_name);
    format!("{:?}", f.body).contains("on empty array")
}

/// Review findings 1 & 2: non-tail inner blocks, closure `return`, and sibling/shadowed
/// `local_types` must NOT falsely suppress the Decision 21 empty-array stop.
#[test]
fn non_tail_block_closure_return_and_shadowed_locals_keep_empty_array_guard() {
    // 1. Non-tail `if` block inside a `-> i64?` function.
    let non_tail_if = r#"
fn probe(xs: [i64]) -> i64?:
    if true:
        val v = xs.first()
        v
    None
fn main():
    val _ = probe([])
"#;
    assert!(hir_has_empty_array_guard(non_tail_if, "probe"), "non-tail if must keep guard");
    let err = eval_str_interp(non_tail_if).expect_err("non-tail if must stop on empty array");
    assert!(err.contains("first on empty array"), "{err}");

    // 2. `for` loop body inside a `-> i64?` function.
    let non_tail_for = r#"
fn probe(xs: [i64]) -> i64?:
    for i in 0..1:
        val v = xs.first()
        v
    None
fn main():
    val _ = probe([])
"#;
    assert!(hir_has_empty_array_guard(non_tail_for, "probe"), "for body must keep guard");
    let err = eval_str_interp(non_tail_for).expect_err("for body must stop on empty array");
    assert!(err.contains("first on empty array"), "{err}");

    // 3. Closure `return v` inside a `-> i64?` function.
    let closure_ret = r#"
fn probe(xs: [i64]) -> i64?:
    val v = xs.first()
    val f = fn():
        return v
    val _ = f()
    None
fn main():
    val _ = probe([])
"#;
    assert!(hir_has_empty_array_guard(closure_ret, "probe"), "closure return must keep guard");
    let err = eval_str_interp(closure_ret).expect_err("closure return must stop on empty array");
    assert!(err.contains("first on empty array"), "{err}");

    // 4. Sibling block `var q: i64?` must not leak into outer untyped `var q = 0; q = v`.
    let sibling_leak = r#"
fn probe(xs: [i64]) -> i64:
    var q = 0
    val v = xs.first()
    if false:
        var q: i64? = nil
        val _ = q
    q = v
    q
fn main():
    val _ = probe([])
"#;
    assert!(hir_has_empty_array_guard(sibling_leak, "probe"), "sibling local_types must not leak");
    let err = eval_str_interp(sibling_leak).expect_err("sibling leak must stop on empty array");
    assert!(err.contains("first on empty array"), "{err}");
}

/// Review finding 3: outer-scope `i64?` assignment, nested field chains, and parameter `[i64?]`
/// collections must agree between JIT and interpreter.
#[test]
fn outer_optional_local_nested_field_and_param_collection_agree_between_jit_and_interp() {
    let src = r#"
class Inner:
    opt: i64?
    me accept(x: i64?) -> text:
        if val n = x: "{n}" else: "none"
class Outer:
    inner: Inner
fn show(v: i64?) -> text:
    if val n = v: "{n}" else: "none"
fn outer_assign(xs: [i64]) -> text:
    var out: i64? = Some(9)
    if true:
        val v = xs.first()
        out = v
    show(out)
fn nested_field(xs: [i64]) -> text:
    var o = Outer(inner: Inner(opt: Some(9)))
    val v = xs.last()
    o.inner.opt = v
    show(o.inner.opt)
fn nested_method(xs: [i64]) -> text:
    var o = Outer(inner: Inner(opt: None))
    val v = xs.first()
    o.inner.accept(v)
fn param_collection(xs: [i64], out: [i64?]) -> text:
    var buf: [i64?] = out
    val v = xs.first()
    buf.push(v)
    show(buf[0])
fn main():
    var empty_out: [i64?] = []
    var filled_out: [i64?] = []
    print "{outer_assign([])} {outer_assign([3])} {nested_field([])} {nested_field([4])} {nested_method([])} {nested_method([5])} {param_collection([], empty_out)} {param_collection([6], filled_out)}"
"#;
    let expected = "none 3 none 4 none 5 none 6";
    assert_eq!(eval_str_interp(src).expect("interp"), expected, "interpreter");
    assert_eq!(eval_str_jit(src), expected, "JIT");
}

/// Review finding 4: user enum with own `fn unwrap()`, and `[W?]` containing `None` where `W`
/// declares its own `is_some()`.
#[test]
fn user_enum_own_unwrap_and_optional_element_array_is_some_agree() {
    let src = r#"
enum MyBox:
    Val(i64)
    Empty
    fn unwrap() -> i64:
        match self:
            case MyBox.Val(n): n + 200
            case MyBox.Empty: 999
struct W:
    n: i64
    fn is_some() -> bool:
        self.n == 7
fn main():
    var es: [MyBox] = [MyBox.Val(5)]
    var eb: [MyBox] = [MyBox.Empty]
    val opt_none: [W?] = [None]
    val opt_some: [W?] = [Some(W(n: 1))]
    print "{es.last().unwrap()} {eb.pop().unwrap()} {opt_none.last().is_some()} {opt_some.last().is_some()}"
"#;
    let expected = "205 999 false true";
    assert_eq!(eval_str_interp(src).expect("interp"), expected, "interpreter");
    assert_eq!(eval_str_jit(src), expected, "JIT");
}
