//! A closure binds names in the module that WROTE it, whoever runs it: private
//! functions, imports and module variables, in the interpreter and the JIT.
//! Bug: seed_closure_runs_names_of_the_module_that_calls_it_2026-12-24

use std::collections::HashSet;
use std::fs;
use std::path::Path;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};

/// `lib`, `mid` and the entry file each have their own `_part`; `lib` and the
/// entry file import `pick` from different modules and each have a `_base`.
const FILES: &[(&str, &str)] = &[
    ("one.spl", "pub fn pick(k: i64) -> i64: 1\n"),
    ("two.spl", "pub fn pick(k: i64) -> i64: 2\n"),
    (
        "wlib.spl",
        r#"use one.{pick}
struct Holder:
    f: fn() -> i64
var _base: i64 = 900
fn _part(s: text) -> i64: 100 + s.len()
pub fn lib_all(s: text) -> i64: _part(s) + _base + pick(1)
pub fn apply(f: fn() -> i64) -> i64: f()
pub fn apply_to_own(f: fn(i64) -> i64) -> i64: f(_part("abc"))
pub fn apply_field(h: Holder) -> i64:
    val g = h.f
    g()
pub fn lib_maker() -> fn() -> i64:
    \: _part("ab") + _base + pick(1)
pub fn count_if(xs: [i64], f: fn(i64) -> bool) -> i64: xs.count(f)
pub fn take_if(xs: [i64], f: fn(i64) -> bool) -> i64: xs.take_while(f).len()
pub fn drop_if(xs: [i64], f: fn(i64) -> bool) -> i64: xs.drop_while(f).len()
pub fn sum_of(xs: [i64], f: fn(i64) -> i64) -> i64:
    var s = 0
    for x in xs.map(f): s = s + x
    s
"#,
    ),
    (
        "mid.spl",
        r#"use wlib.{apply}
fn _part(s: text) -> i64: 3000
pub fn through(f: fn() -> i64) -> i64: apply(f)
pub fn wrapped(f: fn() -> i64) -> i64: apply(\: f() + _part("x"))
"#,
    ),
];

const HEAD: &str = r#"use wlib.{lib_all, apply, apply_to_own, apply_field, lib_maker, count_if, take_if, drop_if, sum_of, Holder}
use mid.{through, wrapped}
use two.{pick}
var _base: i64 = 10
fn _part(t: text) -> i64: t.len()
fn maker() -> fn() -> i64: \: _part("abc") + _base + pick(1)

"#;

fn with_loaded(
    main_body: &str,
    answer: impl FnOnce(&simple_parser::ast::Module, &Path) -> Result<i64, String>,
) -> Result<i64, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = dir.path().join("src");
    fs::create_dir_all(&src).unwrap();
    for (name, body) in FILES {
        fs::write(src.join(name), body).unwrap();
    }
    let main = src.join("main.spl");
    fs::write(&main, format!("{HEAD}fn main() -> i64:\n{main_body}\n")).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main, &mut HashSet::new())
        .expect("flatten");
    interpreter::set_current_file(Some(main.clone()));
    let result = answer(&module, &main);
    interpreter::set_current_file(None);
    result
}

fn jit(main_body: &str) -> Result<i64, String> {
    with_loaded(main_body, |module, main| {
        let hir_module = hir::lower_with_context(module, main).map_err(|e| e.to_string())?;
        let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| e.to_string())?;
        let mut jit = JitCompiler::new_static().expect("JIT");
        jit.compile_module(&mir_module).map_err(|e| e.to_string())?;
        Ok(unsafe { jit.call_i64_void("main").expect("run") })
    })
}

fn interpreted(main_body: &str) -> Result<i64, String> {
    with_loaded(main_body, |module, _| {
        interpreter::evaluate_module(&module.items)
            .map(i64::from)
            .map_err(|e| e.to_string())
    })
}

#[test]
fn closure_binds_in_the_module_that_wrote_it() {
    let mut wrong = Vec::new();
    for (what, body, want) in [
        ("private function", r#"    apply(\: _part("ab"))"#, 2),
        ("import", r#"    apply(\: pick(1))"#, 2),
        ("module variable, read", r#"    apply(\: _base)"#, 10),
        ("returned from a function", r#"    apply(maker())"#, 15),
        ("written by the library, run here", "    val g = lib_maker()\n    g()", 1003),
        ("written by the library, run by a third module", "    through(lib_maker())", 1003),
        ("kept in a field", r#"    apply_field(Holder(f: \: _part("ab") + _base + pick(1)))"#, 14),
        ("through two modules", r#"    through(\: _part("ab") + _base + pick(1))"#, 14),
        ("run by a closure of a third module", r#"    wrapped(\: _part("ab") + _base)"#, 3012),
        ("nested", r#"    apply(\: through(\: _part("ab") + _base) + _part("abc"))"#, 15),
        ("function value", "    apply(\\: [1].map(\\x: _part(\"ab\") + x)[0])", 3),
        ("argument of the running module", r#"    apply_to_own(\x: x + _part("ab"))"#, 105),
        ("map", r#"    sum_of([1, 2], \x: x + _part("ab") + _base + pick(x))"#, 31),
        ("count", r#"    count_if([1, 2, 3], \x: x <= _part("ab"))"#, 2),
        ("take_while", r#"    take_if([1, 2, 3], \x: x <= _part("ab"))"#, 2),
        ("drop_while", r#"    drop_if([1, 2, 3], \x: x <= _part("ab"))"#, 1),
        ("the library is right afterwards", "    apply(\\: _part(\"ab\")) * 10000 + lib_all(\"ab\")", 21003),
    ] {
        let mut answers = vec![("interpreter", interpreted(body))];
        // The JIT has no `Array.count(f)`, `take_while` or `drop_while` and ends the process.
        if !["count", "take_while", "drop_while"].contains(&what) {
            answers.push(("jit", jit(body)));
        }
        for (engine, answer) in answers {
            if answer != Ok(want) {
                wrong.push(format!("{engine}: {what}: want {want}, got {answer:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// The write lands in the writer's variable and leaves the library's alone.
#[test]
fn closure_assigns_its_writers_module_variable() {
    let body = "    apply(\\:\n        _base = _base + 1\n        0)\n    _base * 10000 + lib_all(\"ab\")";
    assert_eq!(interpreted(body), Ok(111003), "interpreter");
    assert_eq!(jit(body), Ok(111003), "jit");
}
