use simple_compiler::interpreter::{
    clear_bdd_state, clear_interpreter_state, clear_module_cache, evaluate_module, get_test_results,
};
use simple_parser::Parser;

fn run(source: &str, expected: &[bool]) {
    clear_module_cache();
    clear_interpreter_state();
    clear_bdd_state();
    let module = Parser::new(source).parse().expect("parse");
    evaluate_module(&module.items).expect("evaluate");
    let cases = get_test_results();
    assert_eq!(
        cases.iter().map(|case| case.2).collect::<Vec<_>>(),
        expected,
        "{cases:?}"
    );
    assert!(cases.iter().all(|case| !case.3));
}

#[test]
fn local_specialization() {
    run(
        include_str!("../../../../test/03_system/feature/usage/block_blanket_dispatch_spec.spl"),
        &[true],
    );
}

#[test]
fn restores_sibling_dispatch() {
    run(
        include_str!("../../../../test/03_system/feature/usage/block_blanket_scope_spec.spl"),
        &[true, true],
    );
}

#[test]
fn failed_example_drops_its_blanket() {
    run(
        r#"trait FailedScope:
    fn failed_scope() -> str
@default
impl<T> FailedScope for T:
    fn failed_scope() -> str:
        "outside"
describe "failed scope":
    it "exits with a failure":
        @default
        impl<T> FailedScope for T:
            fn failed_scope() -> str:
                "inside"
        if "text".failed_scope() == "inside":
            val invalid = "text".nonexistent_method()
    it "does not see the previous implementation":
        assert("text".failed_scope() == "outside")
"#,
        &[false, true],
    );
}
