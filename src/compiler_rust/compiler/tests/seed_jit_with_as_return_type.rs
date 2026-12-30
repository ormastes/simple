use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

fn run_interpreter(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let wrapped = format!("{source}\nmain = main()\n");
    let module = Parser::new(&wrapped).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter") as i64
}

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn with_as_binding_uses_enter_return_type_in_interpreter_and_jit() {
    let source = r#"
class Guard:
    tag: i64

    fn __enter__() -> i64:
        return 7

    fn __exit__(exc: any):
        pass_dn

class TextGuard:
    tag: i64

    fn __enter__() -> text:
        return "ok"

    fn __exit__(exc: any):
        pass_dn

class SelfGuard:
    tag: i64

    fn __enter__() -> SelfGuard:
        return self

    fn __exit__(exc: any):
        pass_dn

fn main() -> i64:
    var out = 0
    with Guard(tag: 0) as value:
        val s1 = "in {value}"
        val s2 = "next {value + 1}"
        if s1 != "in 7":
            return 1
        if s2 != "next 8":
            return 2
        out = out + value
    with TextGuard(tag: 0) as label:
        if label != "ok":
            return 3
        val s3 = "label {label}"
        if s3 != "label ok":
            return 4
        out = out + 10
    with SelfGuard(tag: 5) as g:
        if g.tag != 5:
            return 5
        out = out + g.tag
    if out != 22:
        return 6
    return 0
"#;
    assert_eq!(run_interpreter(source), 0);
    assert_eq!(run_jit(source), 0);
}
