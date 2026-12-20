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


fn verdict(expected_y: i64) -> Vec<(usize, usize)> {
    use simple_runtime::value::bdd_sffi::{rt_bdd_clear_state, rt_bdd_snapshot_results};
    rt_bdd_clear_state();
    let source = r#"
struct P:
    x: i64
    y: i64

fn mk() -> P:
    P(x: 1, y: 2)

pub fn main() -> i64:
    describe "struct to_equal":
        it "compares by value":
            val a = mk()
            val b = mk()
            expect(a).to_equal(b)
        it "checks the second field":
            expect(mk()).to_equal(P(x: 1, y: EXPECTED_Y))
    return 0
"#;
    execute(&source.replace("EXPECTED_Y", &expected_y.to_string()));
    rt_bdd_snapshot_results()
}

#[test]
fn matcher_accepts_distinct_equal_structs() {
    assert_eq!(verdict(2), vec![(2, 0)]);
}

#[test]
fn matcher_rejects_a_different_second_field() {
    assert_eq!(verdict(3), vec![(2, 1)]);
}
