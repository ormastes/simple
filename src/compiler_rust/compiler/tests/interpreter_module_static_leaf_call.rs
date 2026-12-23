//! `module.name()` must not run a static method of some class in that module.
//! Only the class with the module's own name (`use pkg.Foo; Foo.make()`) is
//! reached through the module.
//!
//! Bug: seed_module_qualified_call_runs_static_method_2026-12-23

use simple_compiler::interpreter;
use std::collections::HashSet;
use std::fs;

const SHAPES: &str = "pub struct Counter:\n    n: i64\n    static fn only() -> i64: 111\n    static fn both() -> i64: 1\n\npub fn both() -> i64: 2\n";
const FOO: &str = "pub struct Foo:\n    n: i64\n    static fn make() -> i64: 7\n\npub struct Bar:\n    n: i64\n    static fn make() -> i64: 8\n    static fn bar() -> i64: 9\n";

fn run(main: &str) -> Result<i32, String> {
    let dir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("shapes.spl"), SHAPES).unwrap();
    fs::write(pkg.join("Foo.spl"), FOO).unwrap();
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main_path.clone()));
    let ast =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    let result = interpreter::evaluate_module(&ast.items).map_err(|error| error.to_string());
    interpreter::set_current_file(None);
    result
}

fn refused(main: &str, name: &str) {
    let error = run(main).expect_err("the module has no such function");
    assert!(error.contains(name), "{error}");
}

#[test]
fn a_static_of_a_class_is_not_a_function_of_its_module() {
    refused("use pkg.shapes\nfn main() -> i64:\n    shapes.only()\n", "only");
    refused(
        "use pkg.shapes\nuse pkg.shapes.{Counter}\nfn main() -> i64:\n    shapes.only()\n",
        "only",
    );
    refused("use pkg.Foo\nfn main() -> i64:\n    Foo.bar()\n", "bar");
}

#[test]
fn the_function_and_the_qualified_static_still_run() {
    assert_eq!(run("use pkg.shapes\nfn main() -> i64:\n    shapes.both()\n"), Ok(2));
    assert_eq!(
        run("use pkg.shapes.{Counter}\nfn main() -> i64:\n    Counter.only()\n"),
        Ok(111)
    );
}

#[test]
fn a_self_named_module_reaches_its_class() {
    // Bar.make made this ambiguous, and so refused, before.
    assert_eq!(run("use pkg.Foo\nfn main() -> i64:\n    Foo.make()\n"), Ok(7));
    assert_eq!(run("use pkg.Foo as F\nfn main() -> i64:\n    F.make()\n"), Ok(7));
}
