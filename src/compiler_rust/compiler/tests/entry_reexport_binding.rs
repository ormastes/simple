//! A name that the ENTRY file only re-exports (`export use`, `pub use`,
//! `export .. from`) is visible to the entry file's own calls, as it is in an
//! imported module. Three co-compiled modules define `pick`; the right one is 2.
//! Bug: entry_file_reexported_name_not_visible_to_own_calls_2026-12-24

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};

const FILES: &[(&str, &str)] = &[
    (
        "one.spl",
        "pub fn pick(k: i64) -> i64:\n    1\n\npub fn one_only() -> i64:\n    0\n",
    ),
    (
        "two.spl",
        "pub fn pick(k: i64) -> i64:\n    2\n\npub fn two_only() -> i64:\n    0\n",
    ),
    (
        "three.spl",
        "pub fn pick(k: i64) -> i64:\n    3\n\npub fn three_only() -> i64:\n    0\n",
    ),
    ("facade.spl", "export use two.{pick}\n"),
    ("facade2.spl", "export use facade.{pick}\n"),
    ("globbed.spl", "export use two.*\n"),
];

/// Every module is loaded, and none of these lines imports `pick`.
const LOAD: &str = "use one.{one_only}\nuse two.{two_only}\nuse three.{three_only}\n";

/// Runs `answer` on the flattened entry file while its files still exist.
fn with_loaded(
    entry: &str,
    answer: impl FnOnce(&simple_parser::ast::Module) -> Result<i64, String>,
) -> Result<i64, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = dir.path().join("src");
    fs::create_dir_all(&src).unwrap();
    for (name, body) in FILES {
        fs::write(src.join(name), body).unwrap();
    }
    let main = src.join("main.spl");
    fs::write(&main, entry).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main, &mut HashSet::new())
        .expect("flatten");
    interpreter::set_current_file(Some(main.clone()));
    let result = answer(&module);
    interpreter::set_current_file(None);
    result
}

fn jit(entry: &str) -> Result<i64, String> {
    with_loaded(entry, |module| {
        let hir_module = hir::lower(module).map_err(|e| e.to_string())?;
        let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| e.to_string())?;
        let mut jit = JitCompiler::new_static().expect("JIT");
        jit.compile_module(&mir_module).map_err(|e| e.to_string())?;
        Ok(unsafe { jit.call_i64_void("main").expect("run") })
    })
}

fn interpreted(entry: &str) -> Result<i64, String> {
    with_loaded(entry, |module| {
        interpreter::evaluate_module(&module.items)
            .map(i64::from)
            .map_err(|e| e.to_string())
    })
}

/// A plain function, a method and a closure of the entry file call `name`.
fn entry(imports: &str, name: &str) -> String {
    format!(
        "{LOAD}{imports}\n\nstruct Box1:\n    k: i64\n\n    fn get() -> i64:\n        {name}(self.k)\n\n\
         fn plain() -> i64:\n    {name}(7)\n\n\
         fn main() -> i64:\n    val f = \\x: {name}(x)\n    plain() * 100 + Box1(k: 1).get() * 10 + f(1)\n"
    )
}

#[test]
fn entry_file_calls_the_name_it_reexports() {
    let mut wrong = Vec::new();
    for (imports, name) in [
        ("export use two.{pick}", "pick"),
        ("pub use two.{pick}", "pick"),
        ("export pick from two", "pick"),
        ("export use two.{pick as chosen}", "chosen"),
        ("export use facade.{pick}", "pick"),
        ("export use facade2.{pick}", "pick"),
        ("export use globbed.{pick}", "pick"),
        ("export use facade.*", "pick"),
        ("export use globbed.*", "pick"),
    ] {
        let source = entry(imports, name);
        for (engine, answer) in [("interpreter", interpreted(&source)), ("jit", jit(&source))] {
            if answer != Ok(222) {
                wrong.push(format!("{engine}: {imports}: {answer:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn entry_file_without_a_route_to_the_name_is_refused() {
    // The second one re-exports another name.
    for imports in ["", "export use one.{one_only as again}"] {
        let source = entry(imports, "pick");
        for (engine, answer) in [("interpreter", interpreted(&source)), ("jit", jit(&source))] {
            let error = answer.expect_err(engine);
            assert!(
                error.contains("ambiguous call to `pick`"),
                "{engine}: {imports}: {error}"
            );
        }
    }
}

#[test]
fn two_reexports_of_different_definitions_are_refused() {
    for imports in [
        "export use one.*\nexport use two.*",
        "export use one.{pick}\nexport use two.{pick}",
    ] {
        let source = entry(imports, "pick");
        for (engine, answer) in [("interpreter", interpreted(&source)), ("jit", jit(&source))] {
            let error = answer.expect_err(engine);
            assert!(
                error.contains("ambiguous call to `pick`"),
                "{engine}: {imports}: {error}"
            );
        }
    }
}

/// Both engines keep the plain `use`, whichever line comes first.
#[test]
fn plain_use_beats_a_reexport_of_the_same_name() {
    for imports in [
        "use two.{pick}\nexport use one.{pick}",
        "export use one.{pick}\nuse two.{pick}",
    ] {
        let source = entry(imports, "pick");
        assert_eq!(interpreted(&source), Ok(222), "interpreter: {imports}");
        assert_eq!(jit(&source), Ok(222), "jit: {imports}");
    }
}

/// Decision 31 (`seed_two_explicit_imports_of_one_name_last_wins_silently_2026-12-24`):
/// two explicit `use` lines naming different definitions of one function in the
/// entry file or in an imported module, or two `export use` lines in an imported
/// module, must be refused instead of letting the last one win silently.
fn load_entry_with_extra(extra: &[(&str, &str)], entry_src: &str) -> Result<(), String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = dir.path().join("src");
    fs::create_dir_all(&src).unwrap();
    for (name, body) in FILES.iter().chain(extra.iter()) {
        fs::write(src.join(name), body).unwrap();
    }
    let main = src.join("main.spl");
    fs::write(&main, entry_src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    simple_compiler::pipeline::module_loader::load_module_with_imports(&main, &mut HashSet::new())
        .map(|_| ())
        .map_err(|e| e.to_string())
}

#[test]
fn two_explicit_imports_of_different_functions_are_refused() {
    for imports in [
        "use one.{pick}\nuse two.{pick}",
        "use two.{pick}\nuse one.{pick}",
        "use one.{pick as chosen}\nuse two.{pick as chosen}",
        "use one.{pick}\nuse facade.{pick}",
    ] {
        let source = entry(imports, if imports.contains("chosen") { "chosen" } else { "pick" });
        let err = load_entry_with_extra(&[], &source).expect_err(imports);
        assert!(err.contains("ambiguous import of `"), "{imports}: {err}");
    }

    // Two explicit imports inside an imported helper module.
    let helper = "use one.{pick}\nuse two.{pick}\n\npub fn helper() -> i64:\n    pick(1)\n";
    let main = "use helper.{helper}\n\nfn main() -> i64:\n    helper()\n";
    let err = load_entry_with_extra(&[("helper.spl", helper)], main).expect_err("imported use conflict");
    assert!(err.contains("ambiguous import of `pick`"), "{err}");

    // Two explicit re-exports inside an imported facade module.
    let bad_facade = "export use one.{pick}\nexport use two.{pick}\n";
    for main_use in ["use bad_facade.{pick}", "use bad_facade.*"] {
        let main = format!("{main_use}\n\nfn main() -> i64:\n    pick(1)\n");
        let err = load_entry_with_extra(&[("bad_facade.spl", bad_facade)], &main).expect_err(main_use);
        assert!(err.contains("ambiguous import of `pick`"), "{main_use}: {err}");
    }
}

#[test]
fn diamond_reexport_and_distinct_aliases_stay_valid() {
    for imports in [
        "use two.{pick}\nuse facade.{pick}",
        "use facade.{pick}\nuse facade2.{pick}",
        "use two.{pick}\nuse two.{pick}",
        "use one.{pick as p1}\nuse two.{pick}",
    ] {
        let source = entry(imports, "pick");
        assert_eq!(interpreted(&source), Ok(222), "interpreter: {imports}");
        assert_eq!(jit(&source), Ok(222), "jit: {imports}");
    }
}
