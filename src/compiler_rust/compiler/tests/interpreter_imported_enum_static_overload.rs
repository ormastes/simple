//! `Opt__make(..)` where `Opt` is an enum imported from another module and
//! declares a generic static `make(v: T)` beside a concrete `make(v: i64)`.
//! Imported enum statics must be overload-tracked like imported class statics
//! so the call is scored with the enum's type parameters in scope.
//!
//! Bug: doc/08_tracking/bug/interpreter_generic_overload_candidate_never_scores_2026-11-30.md

use simple_compiler::interpreter;
use std::fs;
use tempfile::TempDir;

const OPT: &str = r#"enum Opt<T>:
    Some(T)
    Nope

    static fn make(v: T) -> i64:
        1
    static fn make(v: i64) -> i64:
        2
"#;

const BX: &str = r#"class Bx<T>:
    x: i64

    static fn make(v: T) -> i64:
        1
    static fn make(v: i64) -> i64:
        2
"#;

fn run(main: &str) -> Result<i32, String> {
    let dir: TempDir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("opt.spl"), OPT).unwrap();
    fs::write(pkg.join("bx.spl"), BX).unwrap();
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main_path.clone()));
    // Parse the entry alone: its `use` statements load `pkg.*` at run time
    // (the imported-module registration path), not through AST flattening.
    let ast = simple_parser::Parser::new(main).parse().unwrap();
    let result = interpreter::evaluate_module(&ast.items).map_err(|error| error.to_string());
    interpreter::set_current_file(None);
    result
}

#[test]
fn imported_enum_mangled_static_scores_generic_overload() {
    let main = r#"use pkg.opt.{Opt}

fn main() -> i64:
    if Opt__make(5) != 2:
        return 1
    if Opt__make("s") != 1:
        return 2
    0
"#;
    assert_eq!(run(main), Ok(0));
}

#[test]
fn imported_class_mangled_static_scores_generic_overload() {
    let main = r#"use pkg.bx.{Bx}

fn main() -> i64:
    if Bx__make(5) != 2:
        return 1
    if Bx__make("s") != 1:
        return 2
    0
"#;
    assert_eq!(run(main), Ok(0));
}

#[test]
fn imported_enum_variant_constructor_survives() {
    let main = r#"use pkg.opt.{Opt}

fn main() -> i64:
    val o = Opt.Some(3)
    match o:
        Opt.Some(n):
            n - 3
        Opt.Nope:
            1
"#;
    assert_eq!(run(main), Ok(0));
}
