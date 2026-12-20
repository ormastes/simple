//! Exercise native Cranelift without interpreter fallback.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn execute(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn container_length_and_real_struct_field() {
    assert_eq!(
        execute(
            r#"
struct Span:
    length: i64

fn main() -> i64:
    val xs: [i64] = [11, 22, 33]
    val empty: [i64] = []
    val word = "héllo"
    val lookup = {"a": 1, "b": 2}
    val span = Span(length: 47)
    if xs.length != 3: return 1
    if empty.length != 0: return 2
    if word.length != 5: return 3
    if lookup.length != 2: return 4
    if span.length != 47: return 5
    return 0
"#,
        ),
        0
    );
}

#[test]
fn dictionary_receiver_is_evaluated_once() {
    let source = r#"
fn make() -> Dict<text, i64>:
    return {"a": 1}

fn main() -> i64:
    return make().length
"#;
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let main = mir.functions.iter().find(|f| f.name == "main").unwrap();
    let calls = |name: &str| {
        main.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == name))
            .count()
    };
    assert_eq!(calls("make"), 1);
    assert_eq!(calls("rt_dict_len"), 1);
}
