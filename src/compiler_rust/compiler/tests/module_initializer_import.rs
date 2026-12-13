//! Initializer calls run before the importing module has finished loading.
use simple_compiler::interpreter;
use simple_parser::Parser;
use std::fs;

fn evaluate_worker(worker: &str) -> i32 {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("provider.spl"), "pub fn answer() -> i64:\n    41\n").unwrap();
    fs::write(dir.path().join("worker.spl"), worker).unwrap();
    let source = "use worker.{value}\nfn main() -> i64:\n    value()\n";
    let entry = dir.path().join("main.spl");
    fs::write(&entry, source).unwrap();
    let module = Parser::new(source).parse().unwrap();
    interpreter::set_current_file(Some(entry));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.unwrap()
}

#[test]
fn local_initializer_helper_can_call_selected_provider() {
    let worker = "use provider.{answer}\nfn compute() -> i64:\n    answer() + 1\nval saved = compute()\npub fn value() -> i64:\n    saved\n";
    assert_eq!(evaluate_worker(worker), 42);
}

#[test]
fn initializer_uses_selected_alias_after_an_earlier_initializer() {
    let worker = r#"val earlier = 1
use provider.{answer as selected}
fn compute() -> i64:
    selected() + 2
val saved = compute()
pub fn value() -> i64:
    saved
"#;
    assert_eq!(evaluate_worker(worker), 43);
}
