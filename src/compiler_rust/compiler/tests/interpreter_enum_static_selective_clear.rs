//! Two same-named enums in stdlib-path modules (`.../src/lib/...`): their
//! owner state is kept across `clear_module_cache_selective`, so a second
//! entry run in the same process still reaches each enum's own statics on the
//! flattened lane. The runtime-import lane fails the same check on the base
//! release source too (second run: the cached `bval` resolves `Opt__make` from
//! `<entry>`); see the bug doc.
//!
//! Bug: doc/08_tracking/bug/interpreter_generic_overload_candidate_never_scores_2026-11-30.md

use simple_compiler::interpreter;
use std::collections::HashSet;
use std::fs;
use std::path::Path;

const FIRST_OPT: &str = "enum Opt:
    Yes
    No
    static fn make(v: i64) -> i64:
        1

fn aval() -> i64:
    3
";

const SECOND_OPT: &str = "enum Opt:
    Yes
    No
    static fn make(v: i64) -> i64:
        20

fn bval() -> i64:
    Opt__make(5) + Opt.make(5)
";

const MAIN: &str = "use pkg.a.{Opt}
use pkg.b.{bval}

fn main() -> i64:
    if bval() != 40:
        return 1
    if Opt.make(5) != 1:
        return 2
    if Opt__make(5) != 1:
        return 3
    0
";

fn run(main_path: &Path, flattened: bool) -> Result<i32, String> {
    interpreter::clear_interpreter_state();
    let items = if flattened {
        simple_compiler::pipeline::module_loader::load_module_with_imports(main_path, &mut HashSet::new())
            .map_err(|error| error.to_string())?
            .items
    } else {
        simple_parser::Parser::new(MAIN).parse().unwrap().items
    };
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let result = interpreter::evaluate_module(&items).map_err(|error| error.to_string());
    interpreter::set_current_file(None);
    result
}

fn twice_across_selective_clear(flattened: bool) -> (Result<i32, String>, Result<i32, String>) {
    let dir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("src").join("lib").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("a.spl"), FIRST_OPT).unwrap();
    fs::write(pkg.join("b.spl"), SECOND_OPT).unwrap();
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, MAIN).unwrap();
    interpreter::clear_module_cache();
    let first = run(&main_path, flattened);
    interpreter::clear_module_cache_selective();
    let second = run(&main_path, flattened);
    interpreter::clear_module_cache();
    (first, second)
}

#[test]
fn stdlib_enum_statics_survive_selective_clear_flattened() {
    assert_eq!(twice_across_selective_clear(true), (Ok(0), Ok(0)));
}
