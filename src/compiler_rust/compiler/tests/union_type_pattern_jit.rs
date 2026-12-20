//! Regression for union_type_pattern_colon_form_misparsed_and_jit_drops_type_test_2026_12_12.
//! Call the Cranelift library directly so a lowering error cannot fall back.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn assert_jit(src: &str, expected: i64) {
    let ast = Parser::new(src).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    let value = unsafe { jit.call_i64_void("main").expect("execute main") };
    assert_eq!(value, expected);
}

#[test]
fn typed_arms_unwrap_the_selected_member() {
    assert_jit(
        r#"
fn process(x: i64 | str) -> i64:
    match x:
        case n: i64: return n * 2
        case s: str: return s.len()
    return -1
fn main() -> i64:
    return process(21) * 100 + process("abc")
"#,
        4203,
    );
}

#[test]
fn expression_arms_follow_type_and_not_position() {
    assert_jit(
        r#"
fn which(x: i64 | str) -> i64:
    val result = match x:
        case s: str => 7
        case n: i64 => 2
    return result
fn main() -> i64:
    return which(21) * 10 + which("abc")
"#,
        27,
    );
}

#[test]
fn is_checks_union_member_instead_of_loading_type_name() {
    assert_jit(
        r#"
fn is_int(x: i64 | str) -> i64:
    if x is i64: return 1
    return 0
fn main() -> i64:
    return is_int(3) * 10 + is_int("abc")
"#,
        10,
    );
}
