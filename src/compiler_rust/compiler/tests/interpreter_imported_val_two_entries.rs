//! Two entry files in one process: the second gets a module as it is after
//! loading, not the objects that the first one changed. The initializers of an
//! imported module run once for each entry.
//!
//! Bug: seed_interpreter_imported_val_evaluated_twice_2026-12-23

use simple_compiler::interpreter;
use simple_compiler::pipeline::module_loader::load_module_with_imports;
use std::collections::HashSet;
use std::fs;
use std::path::Path;
use tempfile::tempdir;

const MODULE: &str = r#"class Registry:
    count: i64

var made = 0

fn make() -> Registry:
    made = made + 1
    Registry(count: 0)

val registry = make()

pub fn add() -> i64:
    registry.count = registry.count + 1
    registry.count * 10 + made
"#;

const ENTRY: &str = "use regmod.{add}\n\nfn main() -> i64:\n    add()\n";

fn run(entry: &Path) -> i32 {
    let module = load_module_with_imports(entry, &mut HashSet::new()).expect("entry loads");
    interpreter::set_current_file(Some(entry.to_path_buf()));
    interpreter::evaluate_module(&module.items).expect("entry runs")
}

/// `in_dir` decides whether the module cache keeps the module between files.
fn two_entries(in_dir: &str) {
    let root = tempdir().expect("temporary directory");
    let dir = root.path().join(in_dir);
    fs::create_dir_all(&dir).expect("module directory");
    fs::write(dir.join("regmod.spl"), MODULE).expect("module");
    let (first, second) = (dir.join("first.spl"), dir.join("second.spl"));
    fs::write(&first, ENTRY).expect("first entry");
    fs::write(&second, ENTRY).expect("second entry");

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    assert_eq!(run(&first), 11, "first entry");
    interpreter::clear_module_cache_selective();
    assert_eq!(run(&second), 11, "second entry");
}

#[test]
fn a_module_of_the_program_starts_again() {
    two_entries("app");
}

#[test]
fn a_kept_library_module_starts_again() {
    two_entries("src/lib/common");
}
