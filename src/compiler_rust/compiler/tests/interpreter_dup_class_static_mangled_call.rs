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

fn write_pkg(main: &str, extra: &[(&str, &str)]) -> (TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("pa.spl"), PA).unwrap();
    fs::write(pkg.join("pb.spl"), PB).unwrap();
    fs::write(pkg.join("pb_user.spl"), PB_USER).unwrap();
    for (file, text) in extra {
        fs::write(pkg.join(file), text).unwrap();
    }
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main).unwrap();
    (dir, main_path)
}

fn run_with(main: &str, extra: &[(&str, &str)]) -> Result<i32, String> {
    let (_dir, main_path) = write_pkg(main, extra);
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

fn run(main: &str) -> Result<i32, String> {
    run_with(main, &[])
}

/// Item 4: `pa` loads first and keeps the bare `Box__make`; the entry imports
/// ONLY `pb`'s `Box`, so its import binding must win over the bare name.
#[test]
fn import_of_second_loaded_class_beats_first_loaded_bare_name() {
    let pa_user = "use pkg.pa.{Box}\n\npub fn from_pa() -> i64:\n    Box__make(1).get()\n";
    let main = r#"use pkg.pa_user.{from_pa}
use pkg.pb.{Box}

fn main() -> i64:
    if from_pa() != 1:
        return 1
    if Box__make(5).get() != 105:
        return 2
    0
"#;
    assert_eq!(run_with(main, &[("pa_user.spl", pa_user)]), Ok(0));
}

/// Item 3: a module that declares `Box` itself has no binding for it; its own
/// (second-loaded) class must answer, not the first one's bare name.
#[test]
fn caller_declaring_its_own_box_resolves_to_it() {
    let own = "class Box:\n    z: i64\n\n    static fn make(v: i64) -> Box:\n        Box(z: v + 200)\n\n    fn get() -> i64:\n        self.z\n\npub fn from_own() -> i64:\n    Box__make(3).get()\n";
    let main = r#"use pkg.pa.{Box}
use pkg.own.{from_own}

fn main() -> i64:
    if Box__make(1).get() != 1:
        return 1
    if from_own() != 203:
        return 2
    0
"#;
    assert_eq!(run_with(main, &[("own.spl", own)]), Ok(0));
}

/// Item 2: the class reaches the caller through a `export use m.*` facade.
#[test]
fn glob_facade_import_resolves_to_declaring_class() {
    let facade = "export use pkg.pb.*\n";
    let user = "use pkg.facade.{Box}\n\npub fn from_facade() -> i64:\n    Box__make(2).get()\n";
    let main = r#"use pkg.pa.{Box}
use pkg.facade_user.{from_facade}

fn main() -> i64:
    if Box__make(1).get() != 1:
        return 1
    if from_facade() != 102:
        return 2
    0
"#;
    assert_eq!(run_with(main, &[("facade.spl", facade), ("facade_user.spl", user)]), Ok(0));
}

/// Item 1: a class whose own name contains `__`. The first `__` split names
/// `In`, which no module declares; a later split must still resolve.
#[test]
fn class_name_containing_double_underscore_resolves() {
    let ia = "class In__Box:\n    x: i64\n\n    static fn make(v: i64) -> In__Box:\n        In__Box(x: v)\n\n    fn get() -> i64:\n        self.x\n";
    let ib = "class In__Box:\n    y: i64\n\n    static fn make(v: i64) -> In__Box:\n        In__Box(y: v + 100)\n\n    fn get() -> i64:\n        self.y\n";
    let user = "use pkg.ib.{In__Box}\n\npub fn from_ib() -> i64:\n    In__Box__make(2).get()\n";
    let main = r#"use pkg.ia.{In__Box}
use pkg.ib_user.{from_ib}

fn main() -> i64:
    if In__Box__make(1).get() != 1:
        return 1
    if from_ib() != 102:
        return 2
    0
"#;
    assert_eq!(run_with(main, &[("ia.spl", ia), ("ib.spl", ib), ("ib_user.spl", user)]), Ok(0));
}
