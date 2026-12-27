//! The fixture programs of `test/fixtures/compiler/seed_group2` in the
//! interpreter. The specs run the same files with a built binary, in both modes.
use simple_compiler::interpreter::evaluate_module;
use simple_parser::Parser;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

/// What the program prints, and its error text when it stops.
fn run(name: &str) -> (String, String) {
    let path = format!("{}/../../../test/fixtures/compiler/seed_group2/{name}.spl", env!("CARGO_MANIFEST_DIR"));
    let source = std::fs::read_to_string(&path).expect(&path);
    let ast = Parser::new(&source).parse().expect("parse");
    simple_compiler::interpreter::clear_module_cache();
    simple_compiler::interpreter::clear_interpreter_state();
    simple_compiler::interpreter::set_current_file(Some(std::path::PathBuf::from(&path)));
    rt_capture_stdout_start();
    let result = evaluate_module(&ast.items);
    let out = rt_capture_stdout_stop();
    simple_compiler::interpreter::set_current_file(None);
    (out.trim().to_string(), result.err().map(|e| e.to_string()).unwrap_or_default())
}

#[test]
fn a_direct_accessor_argument_into_a_plain_parameter_is_refused() {
    for (name, method) in [
        ("call", "pop"),
        ("empty", "last"),
        ("method", "first"),
        ("static", "last"),
        ("field", "last"),
        ("payload", "last"),
        ("named_method", "last"),
        ("named_static", "last"),
        ("alias", "last"),
    ] {
        let (out, error) = run(&format!("accessor_argument/refuse_{name}"));
        let text = format!("argument type mismatch at 0: optional 'i64?' value from `.{method}()` into non-optional parameter (declared 'i64')");
        assert!(out.is_empty() && error.contains(&text), "{name}: `{out}` `{error}`");
    }
}

#[test]
fn an_optional_or_type_parameter_and_an_unwrapped_value_are_accepted() {
    assert_eq!(run("accessor_argument/accept"), ("6 5 9\n3 9 7\n4\n4 2".to_string(), String::new()));
}

#[test]
fn integer_methods_on_call_results_and_large_u64_values() {
    let max = u64::MAX;
    let expected = format!("2 0 1\n5 16 7\n{max} {max} {max} {max}\n5 {max}");
    assert_eq!(run("int_methods"), (expected, String::new()));
}

#[test]
fn an_empty_array_stops_the_program() {
    for (name, method) in [("pop_i64", "pop"), ("pop_u8", "pop"), ("pop_annotated", "pop"), ("pop_field", "pop"), ("first_f64", "first"), ("last_closure", "last")] {
        let (out, error) = run(&format!("empty_accessor/stop_{name}"));
        assert!(out.is_empty() && error.contains(&format!("{method} on empty array")), "{name}: `{out}` `{error}`");
    }
}
