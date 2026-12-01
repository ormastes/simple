//! `Box__make(..)` where two modules each declare `class Box` with a static
//! `make`. The second-loaded class is registered under its owner identity, so
//! no bare `Box__make` exists; the call must resolve to the class the CALLING
//! module imports, and a reference no scope can pick must say it is ambiguous
//! rather than "not found".
//!
//! Bug: doc/08_tracking/bug/interpreter_generic_overload_candidate_never_scores_2026-11-30.md
//! ("two modules that both declare `class Box` make `Box__make` unresolvable").

use simple_compiler::interpreter;
use std::collections::HashSet;
use std::fs;
use std::path::PathBuf;
use tempfile::TempDir;

const PA: &str = r#"class Box:
    x: i64

    static fn make(v: i64) -> Box:
        Box(x: v)

    fn get() -> i64:
        self.x
"#;

const PB: &str = r#"class Box:
    y: i64

    static fn make(v: i64) -> Box:
        Box(y: v + 100)

    fn get() -> i64:
        self.y
"#;

const PB_USER: &str = r#"use pkg.pb.{Box}

pub fn from_pb() -> i64:
    Box__make(2).get()
"#;

fn write_pkg(main: &str) -> (TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("pa.spl"), PA).unwrap();
    fs::write(pkg.join("pb.spl"), PB).unwrap();
    fs::write(pkg.join("pb_user.spl"), PB_USER).unwrap();
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main).unwrap();
    (dir, main_path)
}

fn run(main: &str) -> Result<i32, String> {
    let (_dir, main_path) = write_pkg(main);
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main_path.clone()));
    let ast =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    let result = interpreter::evaluate_module(&ast.items).map_err(|error| error.to_string());
    interpreter::set_current_file(None);
    result
}

#[test]
fn mangled_static_call_resolves_to_each_modules_own_class() {
    let main = r#"use pkg.pa.{Box}
use pkg.pb_user.{from_pb}

fn main() -> i64:
    if Box__make(1).get() != 1:
        return 1
    if from_pb() != 102:
        return 2
    0
"#;
    assert_eq!(run(main), Ok(0));
}

#[test]
fn mangled_static_call_resolves_when_pb_loads_first() {
    let main = r#"use pkg.pb_user.{from_pb}
use pkg.pa.{Box}

fn main() -> i64:
    if from_pb() != 102:
        return 1
    if Box__make(1).get() != 1:
        return 2
    0
"#;
    assert_eq!(run(main), Ok(0));
}

#[test]
fn mangled_static_call_without_import_is_reported_ambiguous() {
    let main = r#"use pkg.pa
use pkg.pb

fn main() -> i64:
    Box__make(1).get()
"#;
    let error = run(main).expect_err("no `Box` is in scope, the reference must be rejected");
    assert!(error.contains("ambiguous"), "expected an ambiguity error, got: {error}");
    assert!(!error.contains("not found"), "ambiguity must not read as not-found: {error}");
}
