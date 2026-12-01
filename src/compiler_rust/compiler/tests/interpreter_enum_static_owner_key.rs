//! Statics of an imported enum.
//!
//! 1. The dotted form `Opt.make(..)` must score every overload like the
//!    mangled `Opt__make(..)` does (it used to run the last-registered one).
//! 2. Two modules declaring an enum named `Opt` must not pool their statics
//!    under one `Opt__make`: each enum's statics are keyed by owner identity,
//!    as a class's are, and a call resolves through the caller's import.
//!
//! Bug: doc/08_tracking/bug/interpreter_generic_overload_candidate_never_scores_2026-11-30.md

use simple_compiler::interpreter;
use std::fs;
use tempfile::TempDir;

/// Generic `Opt<T>`: `make(v: T)` -> 1, `make(v: i64)` -> 2.
const GENERIC_OPT: &str = "enum Opt<T>:
    Some(T)
    Nope

    static fn make(v: T) -> i64:
        1
    static fn make(v: i64) -> i64:
        2

fn aval() -> i64:
    3
";

/// A foreign `Opt` with concrete overloads: `make(v: text)` -> 10, `make(v: i64)` -> 20.
const CONCRETE_OPT: &str = "enum Opt:
    Yes
    No

    static fn make(v: text) -> i64:
        10
    static fn make(v: i64) -> i64:
        20

fn bval() -> i64:
    7
";

fn run(main: &str) -> Result<i32, String> {
    let dir: TempDir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("a.spl"), GENERIC_OPT).unwrap();
    fs::write(pkg.join("b.spl"), CONCRETE_OPT).unwrap();
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main_path.clone()));
    // Parse the entry alone: its `use` statements load `pkg.*` at run time.
    let ast = simple_parser::Parser::new(main).parse().unwrap();
    let result = interpreter::evaluate_module(&ast.items).map_err(|error| error.to_string());
    interpreter::set_current_file(None);
    result
}

/// The checks every caller of the generic `Opt` runs: both spellings, both overloads.
const GENERIC_CHECKS: &str = r#"    if Opt.make(5) != 2:
        return 1
    if Opt.make("s") != 1:
        return 2
    if Opt__make(5) != 2:
        return 3
    if Opt__make("s") != 1:
        return 4
    0
"#;

#[test]
fn dotted_call_on_imported_enum_scores_overloads() {
    let main = format!("use pkg.a.{{Opt}}\n\nfn main() -> i64:\n{GENERIC_CHECKS}");
    assert_eq!(run(&main), Ok(0));
}

#[test]
fn same_named_enums_do_not_pool_statics_first_loaded_is_imported() {
    let main = format!("use pkg.a.{{Opt}}\nuse pkg.b.{{bval}}\n\nfn main() -> i64:\n    if bval() != 7:\n        return 9\n{GENERIC_CHECKS}");
    assert_eq!(run(&main), Ok(0));
}

#[test]
fn same_named_enums_do_not_pool_statics_second_loaded_is_imported() {
    let main = format!("use pkg.b.{{bval}}\nuse pkg.a.{{Opt}}\n\nfn main() -> i64:\n    if bval() != 7:\n        return 9\n{GENERIC_CHECKS}");
    assert_eq!(run(&main), Ok(0));
}

#[test]
fn concrete_enum_resolves_to_its_own_statics_when_loaded_second() {
    let main = r#"use pkg.a.{aval}
use pkg.b.{Opt}

fn main() -> i64:
    if aval() != 3:
        return 9
    if Opt.make("s") != 10:
        return 1
    if Opt.make(5) != 20:
        return 2
    if Opt__make("s") != 10:
        return 3
    if Opt__make(5) != 20:
        return 4
    0
"#;
    assert_eq!(run(main), Ok(0));
}

/// A module's `enum Color` and another's `class Color` share a name but not an
/// identity: the class keeps its bare name and resolves as it always did.
#[test]
fn enum_and_class_of_one_name_do_not_rename_each_other() {
    let dir: TempDir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(
        pkg.join("ce.spl"),
        "enum Color:\n    Red\n    Blue\n\n    static fn pick(v: i64) -> i64:\n        v + 1000\n\nfn eval() -> i64:\n    4\n",
    )
    .unwrap();
    fs::write(
        pkg.join("cc.spl"),
        "class Color:\n    x: i64\n\n    static fn pick(v: i64) -> i64:\n        v + 1\n\n    fn get() -> i64:\n        self.x\n",
    )
    .unwrap();
    let main = r#"use pkg.ce.{eval}
use pkg.cc.{Color}

fn main() -> i64:
    if eval() != 4:
        return 9
    if Color.pick(5) != 6:
        return 1
    if Color(x: 7).get() != 7:
        return 3
    0
"#;
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main_path.clone()));
    let ast = simple_parser::Parser::new(main).parse().unwrap();
    let result = interpreter::evaluate_module(&ast.items).map_err(|error| error.to_string());
    interpreter::set_current_file(None);
    assert_eq!(result, Ok(0));
}

/// The generic enum's overloaded statics come only from an `impl` block, and
/// it loads second: they are keyed by its owner identity and must still be
/// scored with the enum's type parameters, dotted and mangled.
#[test]
fn impl_only_generic_statics_of_second_loaded_enum_are_scored() {
    let dir: TempDir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(
        pkg.join("ia.spl"),
        "enum Opt:\n    Yes\n    No\n\n    static fn make(v: text) -> i64:\n        10\n    static fn make(v: i64) -> i64:\n        20\n\nfn ival() -> i64:\n    7\n",
    )
    .unwrap();
    fs::write(
        pkg.join("ib.spl"),
        "enum Opt<T>:\n    Some(T)\n    Nope\n\nimpl Opt:\n    static fn make(v: T) -> i64:\n        1\n    static fn make(v: i64) -> i64:\n        2\n",
    )
    .unwrap();
    let main = format!("use pkg.ia.{{ival}}\nuse pkg.ib.{{Opt}}\n\nfn main() -> i64:\n    if ival() != 7:\n        return 9\n{GENERIC_CHECKS}");
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, &main).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main_path.clone()));
    let ast = simple_parser::Parser::new(&main).parse().unwrap();
    let result = interpreter::evaluate_module(&ast.items).map_err(|error| error.to_string());
    interpreter::set_current_file(None);
    assert_eq!(result, Ok(0));
}
