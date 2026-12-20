use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
fn has_typed(xs: [i64], target: i64) -> bool:
    xs.contains(target)

fn has_inline(target: i64) -> bool:
    [4611686018427387904, 4611686018427387905].contains(target)

fn main() -> i64:
    val tokens: [i64] = [
        1152921504606846976,
        2305843009213693952,
        4611686018427387903,
        4611686018427387904,
        4611686018427387905,
        -4611686018427387905
    ]
    if not tokens.contains(1152921504606846976):
        return 1
    if not tokens.contains(2305843009213693952):
        return 2
    if not tokens.contains(4611686018427387903):
        return 3
    if not tokens.contains(4611686018427387904):
        return 4
    if not tokens.contains(4611686018427387905):
        return 5
    if not tokens.contains(-4611686018427387905):
        return 6
    if tokens.contains(4611686018427387906):
        return 7
    if tokens.contains(0):
        return 8

    var acc: [i64] = []
    acc.push(4611686018427387904)
    if not acc.contains(4611686018427387904):
        return 9

    var d = {}
    d[4611686018427387904] = 99
    if not d.contains_key(4611686018427387904):
        return 10
    if d.get(4611686018427387904) != 99:
        return 11
    if not has_typed(tokens, 4611686018427387904):
        return 12
    if not has_inline(4611686018427387905):
        return 13
    if has_inline(4611686018427387906):
        return 14
    return 0
"#;

fn run_interpreter() -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{SOURCE}\nmain = main()\n");
    let module = Parser::new(&source).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter") as i64
}

fn run_jit() -> i64 {
    let ast = Parser::new(SOURCE).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn array_contains_and_dict_highword_i64_match_interpreter_and_jit() {
    let interpreted = run_interpreter();
    let jit = run_jit();
    assert_eq!(interpreted, 0, "interpreter failed at row {interpreted}");
    assert_eq!(jit, 0, "static Cranelift JIT failed at row {jit}");
}
