//! Borrowed text metadata must refer to the actual callback and its builtin helpers.
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn measure_borrow_word(declaration: &str) -> u16 {
    let source = format!("{declaration}\nfn measure(s: text) -> i64:\n    s.len()\n");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("lower HIR");
    let mir = mir::lower_to_mir_jit(&hir).expect("lower JIT MIR");
    mir.functions
        .iter()
        .find(|f| f.name == "measure")
        .expect("measure")
        .named_text_borrow_word
}

#[test]
fn either_shadowed_helper_disables_named_text_borrow() {
    assert_eq!(
        measure_borrow_word(""),
        mir::LambdaBoundaryFacts::arity_field(1) as u16 | 1
    );
    for helper in ["rt_closure_new_text_borrow", "rt_closure_borrows_text"] {
        let declaration = format!("fn {helper}(a: i64, b: i64, c: i64) -> i64:\n    0\n");
        assert_eq!(measure_borrow_word(&declaration), 0, "{helper}");
    }
}

#[test]
fn aliased_text_length_requires_unshadowed_helpers() {
    fn borrow_word(declaration: &str) -> u16 {
        let source = format!("{declaration}\nfn make_reader() -> fn(text) -> i64:\n    val f: fn(text) -> i64 = \\s:\n        val t = s\n        return t.len()\n    f\n");
        let ast = Parser::new(&source).parse().expect("parse");
        let hir = hir::lower(&ast).expect("lower HIR");
        let mir = mir::lower_to_mir_jit(&hir).expect("lower JIT MIR");
        let factory = mir.functions.iter().find(|f| f.name == "make_reader").expect("factory");
        assert_eq!(factory.lambda_boundary_facts.len(), 1);
        factory
            .lambda_boundary_facts
            .values()
            .next()
            .unwrap()
            .borrowed_text_word
    }

    assert_eq!(borrow_word(""), mir::LambdaBoundaryFacts::arity_field(1) as u16 | 1);
    for helper in [
        "len",
        "rt_len",
        "rt_string_char_count",
        "rt_closure_new_text_borrow",
        "rt_closure_borrows_text",
    ] {
        let declaration = format!("fn {helper}(s: text) -> i64:\n    0\n");
        assert_eq!(borrow_word(&declaration), 0, "{helper}");
    }
}
