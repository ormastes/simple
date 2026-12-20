//! A module's own class wins over a same-named class of a module it imports
//! other names from. Module `b` declares `class W: tagb` and does
//! `use a.{Maybe2}`; module `a` also declares a `class W` (different
//! fields). `W(..)` inside `b` must construct `b`'s W. The interpreter used
//! to construct `a`'s W ("class W has no field named tagb"). Todo row 899.

use std::collections::HashSet;

use simple_compiler::interpreter;
use simple_compiler::pipeline::module_loader::load_module_with_imports;

const A_SPL: &str = "class Maybe2:
    has: bool
    fn is_some() -> bool:
        self.has

class W:
    m: Maybe2?

fn a_w() -> W:
    W(m: Maybe2(has: false))

fn a_probe(w) -> bool:
    w.m.is_some()
";

const B_SPL: &str = "use a.{Maybe2}

class W:
    tagb: i64

fn b_make(n: i64) -> i64:
    val w = W(tagb: n)
    w.tagb

fn b_maybe() -> bool:
    Maybe2(has: true).is_some()
";

fn run_modules(files: &[(&str, &str)], main_src: &str) -> Result<i64, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    for (name, src) in files {
        std::fs::write(dir.path().join(name), src).expect("write module");
    }
    let main_path = dir.path().join("main.spl");
    std::fs::write(&main_path, main_src).expect("write main.spl");

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = load_module_with_imports(&main_path, &mut HashSet::new()).map_err(|e| format!("load: {e:?}"))?;
    interpreter::set_current_file(Some(main_path.clone()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.map(|v| v as i64).map_err(|e| format!("run: {e:?}"))
}

#[test]
fn imported_module_constructs_its_own_class_not_the_braced_import_sources() {
    let result = run_modules(
        &[("a.spl", A_SPL), ("b.spl", B_SPL)],
        "use b.{b_make, b_maybe}

fn main() -> i64:
    var bits = 0
    if b_make(7) == 7: bits = bits + 1
    if b_maybe(): bits = bits + 2
    bits
main = main()
",
    );
    assert_eq!(result, Ok(1 + 2));
}

#[test]
fn imported_module_own_class_wins_when_main_also_imports_the_other_w() {
    // `main` binds `a`'s W itself; `b`'s W(..) must still be `b`'s, and
    // `main`'s W(..) must still be `a`'s.
    let result = run_modules(
        &[("a.spl", A_SPL), ("b.spl", B_SPL)],
        "use a.{W, a_probe, Maybe2}
use b.{b_make}

fn main() -> i64:
    var bits = 0
    if b_make(5) == 5: bits = bits + 1
    if a_probe(W(m: Maybe2(has: false))): bits = bits + 2
    bits
main = main()
",
    );
    assert_eq!(result, Ok(1 + 2));
}
