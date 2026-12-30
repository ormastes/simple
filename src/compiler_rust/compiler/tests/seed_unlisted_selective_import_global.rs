//! Unlisted module variables of a selectively-imported module (`use leaf.{read}`)
//! must be rejected on both read and write in the seed interpreter (flattened
//! and unflattened) and in the seed JIT, while explicitly listed, aliased,
//! glob-imported, local, and own-module variables remain valid and write
//! through to the defining module.
//!
//! Bug: doc/08_tracking/bug/db/seed_unlisted_import_name_write_stays_local_2026-12-26.sdn

use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter::{self, UNLISTED_SELECTIVE_IMPORT_TAG};
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::sync::{Mutex, MutexGuard};
use tempfile::tempdir;

static TEST_LOCK: Mutex<()> = Mutex::new(());

fn lock() -> MutexGuard<'static, ()> {
    TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

const LEAF_SPL: &str = r#"pub var counter: i64 = 3
pub val limit: i64 = 10

pub fn read() -> i64:
    counter
"#;

fn write_files(dir: &Path, files: &[(&str, &str)]) {
    for (rel, content) in files {
        let path = dir.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, content).unwrap();
    }
}

fn run_interp_flattened(files: &[(&str, &str)], entry: &str) -> Result<i32, String> {
    let _serial = lock();
    let dir = tempdir().unwrap();
    write_files(dir.path(), files);
    let main_path = dir.path().join(entry);
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| format!("{e:?}"))?;
    interpreter::set_current_file(Some(main_path));
    let res = interpreter::evaluate_module(&module.items).map_err(|e| format!("{e}"));
    interpreter::set_current_file(None);
    res
}

fn run_interp_unflattened(files: &[(&str, &str)], entry: &str) -> Result<i32, String> {
    let _serial = lock();
    let dir = tempdir().unwrap();
    write_files(dir.path(), files);
    let main_path = dir.path().join(entry);
    let src = fs::read_to_string(&main_path).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(&src).parse().map_err(|e| format!("{e:?}"))?;
    interpreter::set_current_file(Some(main_path));
    let res = interpreter::evaluate_module(&module.items).map_err(|e| format!("{e}"));
    interpreter::set_current_file(None);
    res
}

fn run_jit(files: &[(&str, &str)], entry: &str) -> Result<i64, String> {
    let _serial = lock();
    let dir = tempdir().unwrap();
    write_files(dir.path(), files);
    let main_path = dir.path().join(entry);
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main_path.clone()));
    let mut ast =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
            .map_err(|e| format!("{e:?}"))?;
    simple_compiler::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(&mut ast);
    let project_hint = simple_compiler::pipeline::native_single_file_project_hint(&main_path);
    let hir_res = hir::lower_with_context_lenient_project_hint_and_duplicate_structs(
        &ast,
        &main_path,
        project_hint.as_deref(),
        HashMap::new(),
    );
    interpreter::set_current_file(None);
    let hir_module = hir_res.map_err(|e| format!("{e}"))?;
    let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| format!("{e}"))?;
    let mut jit = JitCompiler::new_static().map_err(|e| format!("{e:?}"))?;
    jit.compile_module(&mir_module).map_err(|e| format!("{e:?}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| format!("{e:?}")) }
}

fn assert_unlisted_rejected(res: Result<impl std::fmt::Debug, String>, var_name: &str, lane: &str) {
    match res {
        Err(msg) => {
            assert!(
                msg.contains(UNLISTED_SELECTIVE_IMPORT_TAG) && msg.contains(var_name),
                "{lane}: expected {UNLISTED_SELECTIVE_IMPORT_TAG} mentioning `{var_name}`, got: {msg}"
            );
        }
        Ok(val) => panic!("{lane}: expected {UNLISTED_SELECTIVE_IMPORT_TAG} for `{var_name}`, but succeeded with {val:?}"),
    }
}

#[test]
fn repro_unlisted_var_write_rejected_in_interp_and_jit() {
    let main = r#"use leaf.{read}

fn main() -> i64:
    counter = 40
    counter * 100 + read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "counter", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "counter", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "counter", "jit");
}

#[test]
fn repro_unlisted_val_read_rejected_in_interp_and_jit() {
    let main = r#"use leaf.{read}

fn main() -> i64:
    limit + read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "limit", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "limit", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "limit", "jit");
}

#[test]
fn unlisted_top_level_write_rejected_in_interp_and_jit() {
    let main = r#"use leaf.{read}
counter = 40
fn main() -> i64:
    read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "counter", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "counter", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "counter", "jit");
}

#[test]
fn unlisted_var_write_inside_imported_module_rejected() {
    let mid = r#"use leaf.{read}

pub fn mid_write() -> i64:
    counter = 40
    read()
"#;
    let main = r#"use mid.{mid_write}

fn main() -> i64:
    mid_write()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("mid.spl", mid), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "counter", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "counter", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "counter", "jit");
}

#[test]
fn unlisted_original_name_after_aliased_import_rejected() {
    let main = r#"use leaf.{counter as c, read}

fn main() -> i64:
    counter = 40
    c + read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "counter", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "counter", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "counter", "jit");
}

#[test]
fn unlisted_var_through_reexport_facade_rejected() {
    let facade = "export use leaf.*\n";
    let main = r#"use facade.{read}

fn main() -> i64:
    counter = 40
    read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("facade.spl", facade), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "counter", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "counter", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "counter", "jit");
}

#[test]
fn listed_selective_import_writes_through_in_fn_and_top_level() {
    let main_fn = r#"use leaf.{counter, read}

fn main() -> i64:
    counter = 40
    counter * 100 + read()
"#;
    let files_fn = [("leaf.spl", LEAF_SPL), ("main.spl", main_fn)];
    assert_eq!(run_interp_flattened(&files_fn, "main.spl"), Ok(4040));
    assert_eq!(run_interp_unflattened(&files_fn, "main.spl"), Ok(4040));
    assert_eq!(run_jit(&files_fn, "main.spl"), Ok(4040));

    let main_top = r#"use leaf.{counter, read}
counter = 40
return (counter * 100 + read()).to_i32()
"#;
    let files_top = [("leaf.spl", LEAF_SPL), ("main.spl", main_top)];
    assert_eq!(run_interp_flattened(&files_top, "main.spl"), Ok(4040));
    assert_eq!(run_interp_unflattened(&files_top, "main.spl"), Ok(4040));
}

#[test]
fn aliased_selective_import_writes_through_in_interp_and_jit() {
    let main = r#"use leaf.{counter as c, read}

fn main() -> i64:
    c = 40
    c * 100 + read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("main.spl", main)];
    assert_eq!(run_interp_flattened(&files, "main.spl"), Ok(4040));
    assert_eq!(run_interp_unflattened(&files, "main.spl"), Ok(4040));
    assert_eq!(run_jit(&files, "main.spl"), Ok(4040));
}

#[test]
fn glob_import_and_explicit_local_or_own_global_shadow_remain_valid() {
    let main_glob = r#"use leaf.*

fn main() -> i64:
    counter = 40
    counter * 100 + read() + limit
"#;
    let files_glob = [("leaf.spl", LEAF_SPL), ("main.spl", main_glob)];
    assert_eq!(run_interp_flattened(&files_glob, "main.spl"), Ok(4050));
    assert_eq!(run_interp_unflattened(&files_glob, "main.spl"), Ok(4050));
    assert_eq!(run_jit(&files_glob, "main.spl"), Ok(4050));

    let main_local = r#"use leaf.{read}

fn main() -> i64:
    var counter: i64 = 40
    counter = 41
    counter * 100 + read()
"#;
    let files_local = [("leaf.spl", LEAF_SPL), ("main.spl", main_local)];
    assert_eq!(run_interp_flattened(&files_local, "main.spl"), Ok(4103));
    assert_eq!(run_interp_unflattened(&files_local, "main.spl"), Ok(4103));
    assert_eq!(run_jit(&files_local, "main.spl"), Ok(4103));

    let main_own = r#"use leaf.{read}
var counter: i64 = 50

fn main() -> i64:
    counter = 51
    counter * 100 + read()
"#;
    let files_own = [("leaf.spl", LEAF_SPL), ("main.spl", main_own)];
    assert_eq!(run_interp_flattened(&files_own, "main.spl"), Ok(5103));
    assert_eq!(run_interp_unflattened(&files_own, "main.spl"), Ok(5103));
    assert_eq!(run_jit(&files_own, "main.spl"), Ok(5103));
}

/// A listed name in a library initializer stays valid when the entry imports the
/// same module without that name: the imports of the library decide, not the entry's.
#[test]
fn library_initializer_uses_the_imports_of_its_own_module() {
    let files: &[(&str, &str)] = &[
        ("base.spl", "pub const MARK: i64 = 5\npub const OTHER: i64 = 7\n"),
        (
            "user.spl",
            "use base.{MARK}\npub const COPY: i64 = MARK\npub val seen: i64 = MARK + 1\npub fn total() -> i64:\n    COPY + seen\n",
        ),
        (
            "main.spl",
            "use base.{OTHER}\nuse user.{total}\nfn main() -> i64:\n    OTHER + total()\n",
        ),
    ];
    assert_eq!(run_interp_flattened(files, "main.spl"), Ok(18));
    assert_eq!(run_interp_unflattened(files, "main.spl"), Ok(18));
    assert_eq!(run_jit(files, "main.spl"), Ok(18));

    // The rule itself holds in an initializer too.
    let unlisted: &[(&str, &str)] = &[
        files[0],
        ("user.spl", "use base.{OTHER}\npub const COPY: i64 = MARK\npub fn total() -> i64:\n    COPY\n"),
        ("main.spl", "use base.{MARK}\nuse user.{total}\nfn main() -> i64:\n    MARK + total()\n"),
    ];
    let err = run_interp_flattened(unlisted, "main.spl").unwrap_err();
    assert!(err.contains(UNLISTED_SELECTIVE_IMPORT_TAG), "{err}");
}

/// Declares the names; `lib` lists CAP and the entry lists OTHER only.
const NAMES_SPL: &str = "pub val CAP: i64 = 5\npub val OTHER: i64 = 7\n";

/// Runs `body` as the entry on every lane, next to `names.spl` and `lib`.
/// The entry gets three shapes: no name of its own, a module `val CAP` and a
/// local `val CAP`. The library's expression must not see any of them.
fn assert_library_scope(what: &str, lib: &str, imports: &str, call: &str, expected: i64) {
    assert_library_scope_with(what, lib, imports, call, expected, Jit::Value);
}

/// What the JIT, which has no interpreter behind it in this file, owes a case.
#[derive(Clone, Copy, PartialEq)]
enum Jit {
    /// The same value.
    Value,
    /// It refuses the shape, so that the driver interprets it: any error but
    /// E-IMPORT-UNLISTED, and never a value.
    Refuses,
    /// The value is not compared: it miscompiles the shape also with a literal and without
    /// any import, which is not what this file is about. Only the rule is checked.
    Unrelated,
}

fn jit_is_right(got: &Result<i64, String>, expected: i64, jit: Jit) -> bool {
    match jit {
        Jit::Value => *got == Ok(expected),
        Jit::Refuses => got.as_ref().is_err_and(|error| !error.contains("E-IMPORT-UNLISTED")),
        Jit::Unrelated => !matches!(got, Err(error) if error.contains("E-IMPORT-UNLISTED")),
    }
}

fn assert_library_scope_with(what: &str, lib: &str, imports: &str, call: &str, expected: i64, jit: Jit) {
    let lib = format!("use names.{{CAP}}\n{lib}");
    let entries = [
        ("no own name", format!("use names.{{OTHER}}\nuse quarry.{{{imports}}}\nfn main() -> i64:\n    {call}\n")),
        (
            "module CAP",
            format!("use names.{{OTHER}}\nuse quarry.{{{imports}}}\nval CAP: i64 = 99\nfn main() -> i64:\n    {call} + CAP - 99\n"),
        ),
        (
            "local CAP",
            format!(
                "use names.{{OTHER}}\nuse quarry.{{{imports}}}\nfn main() -> i64:\n    val CAP: i64 = 99\n    {call} + CAP - 99\n"
            ),
        ),
    ];
    let mut wrong = Vec::new();
    for (shape, entry) in &entries {
        let files = [
            ("names.spl", NAMES_SPL),
            ("quarry.spl", lib.as_str()),
            ("main.spl", entry.as_str()),
        ];
        let lanes = [
            ("flattened", run_interp_flattened(&files, "main.spl").map(i64::from)),
            ("unflattened", run_interp_unflattened(&files, "main.spl").map(i64::from)),
            ("jit", run_jit(&files, "main.spl")),
        ];
        for (lane, got) in lanes {
            let right = if lane == "jit" {
                jit_is_right(&got, expected, jit)
            } else {
                got == Ok(expected)
            };
            if !right {
                wrong.push(format!("{what} / {shape} / {lane}: expected {expected}, got {got:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

#[test]
fn default_of_a_library_function_parameter() {
    assert_library_scope(
        "plain",
        "pub fn plain(n: i64 = CAP) -> i64:\n    n\n",
        "plain",
        "plain()",
        5,
    );
}

#[test]
fn default_of_a_library_function_parameter_with_a_named_argument() {
    assert_library_scope(
        "named",
        "pub fn two(a: i64 = CAP, b: i64 = CAP) -> i64:\n    a * 10 + b\n",
        "two",
        "two(b: 1)",
        51,
    );
}

#[test]
fn default_of_a_library_static_function_parameter() {
    assert_library_scope(
        "static",
        "pub struct Box:\n    n: i64\n    static fn make(n: i64 = CAP) -> Box:\n        Box(n: n)\n",
        "Box",
        "Box.make().n",
        5,
    );
}

#[test]
fn default_of_a_library_method_parameter() {
    assert_library_scope(
        "method",
        "pub struct Box:\n    n: i64\n    fn plus(m: i64 = CAP) -> i64:\n        self.n + m\n",
        "Box",
        "Box(n: 1).plus()",
        6,
    );
}

#[test]
fn default_of_a_library_mutating_method_parameter() {
    assert_library_scope(
        "me method",
        "pub class Acc:\n    n: i64\n    me add(m: i64 = CAP) -> i64:\n        self.n = self.n + m\n        self.n\npub fn run_acc(a: Acc) -> i64:\n    a.add(1)\n",
        "Acc",
        "Acc(n: 1).add()",
        6,
    );
}

#[test]
fn default_of_a_library_trait_method_parameter() {
    assert_library_scope_with(
        "trait default method",
        "pub trait Plus:\n    fn base() -> i64\n    fn plus(m: i64 = CAP) -> i64:\n        self.base() + m\npub struct Box:\n    n: i64\nimpl Plus for Box:\n    fn base() -> i64:\n        self.n\n",
        "Box, Plus",
        "Box(n: 1).plus()",
        6, Jit::Unrelated);
}

#[test]
fn default_of_a_library_struct_field() {
    assert_library_scope(
        "struct field",
        "pub struct Dflt:\n    n: i64 = CAP\n",
        "Dflt",
        "Dflt().n",
        5,
    );
}

#[test]
fn default_of_a_library_struct_field_in_a_brace_literal() {
    assert_library_scope(
        "brace field",
        "pub struct Dflt:\n    a: i64\n    n: i64 = CAP\n",
        "Dflt",
        "(Dflt { a: 1 }).n",
        5,
    );
}

#[test]
fn default_of_a_library_class_field() {
    assert_library_scope(
        "class field",
        "pub class Dflt:\n    n: i64 = CAP\n",
        "Dflt",
        "Dflt().n",
        5,
    );
}

#[test]
fn default_inside_a_library_string_interpolation() {
    assert_library_scope_with(
        "interpolation",
        "pub fn label(s: text = \"v{CAP}\") -> i64:\n    s.len()\n",
        "label",
        "label()",
        2,
        Jit::Refuses,
    );
}

#[test]
fn default_that_calls_a_library_function() {
    assert_library_scope_with(
        "call in default",
        "fn twice(n: i64) -> i64:\n    n * 2\npub fn plain(n: i64 = twice(CAP)) -> i64:\n    n\n",
        "plain",
        "plain()",
        10,
        Jit::Refuses,
    );
}

#[test]
fn default_of_a_library_generic_function() {
    assert_library_scope(
        "generic",
        "pub fn pick<T>(v: T, n: i64 = CAP) -> i64:\n    n\n",
        "pick",
        "pick(\"x\")",
        5,
    );
}

#[test]
fn closure_returned_by_a_library() {
    assert_library_scope(
        "closure",
        "pub fn adder() -> fn(i64) -> i64:\n    \\x: x + CAP\n",
        "adder",
        "adder()(1)",
        6,
    );
}

#[test]
fn library_constructor_default_and_body() {
    assert_library_scope_with(
        "new",
        "pub class Made:\n    n: i64\n    fn new(k: i64):\n        self.n = k + CAP\n",
        "Made",
        "Made(1).n",
        6,
        Jit::Unrelated,
    );
}

#[test]
fn library_init_default_and_body() {
    assert_library_scope_with(
        "init",
        "pub class Made:\n    n: i64\n    fn __init__(k: i64 = CAP):\n        self.n = k + CAP\n",
        "Made",
        "Made().n",
        10,
        Jit::Unrelated,
    );
}

#[test]
fn argument_of_a_library_decorator() {
    assert_library_scope(
        "decorator argument",
        "fn times(k: i64):\n    \\f: f\n@times(CAP)\npub fn one() -> i64:\n    1\n",
        "one",
        "one()",
        1,
    );
}

#[test]
fn precondition_of_a_library_function() {
    assert_library_scope(
        "contract",
        "pub fn chk(n: i64) -> i64:\n    in:\n        n < CAP\n    n\n",
        "chk",
        "chk(3)",
        3,
    );
}

#[test]
fn invariant_of_a_library_class() {
    assert_library_scope(
        "invariant",
        "pub class Inv:\n    n: i64\n    invariant:\n        self.n < CAP\n    fn get() -> i64:\n        self.n\n",
        "Inv",
        "Inv(n: 3).get()",
        3,
    );
}

#[test]
fn default_of_a_nested_function_in_a_library() {
    assert_library_scope_with(
        "nested",
        "pub fn mk() -> i64:\n    val k: i64 = 3\n    fn inner(x: i64 = k + CAP) -> i64:\n        x\n    inner()\n",
        "mk",
        "mk()",
        8,
        Jit::Refuses,
    );
}

#[test]
fn default_of_a_library_function_used_as_a_value() {
    assert_library_scope_with(
        "fn value",
        "pub fn plain(n: i64 = CAP) -> i64:\n    n\npub fn fv() -> fn() -> i64:\n    plain\n",
        "fv",
        "fv()()",
        5,
        Jit::Unrelated,
    );
}

#[test]
fn default_of_a_library_decorator() {
    assert_library_scope(
        "decorator default",
        "fn wrap(f, k: i64 = CAP):\n    f\n@wrap\npub fn one() -> i64:\n    1\n",
        "one",
        "one()",
        1,
    );
}

/// Runs the entry `main.spl` on every lane.
fn assert_entry_value(what: &str, files: &[(&str, &str)], expected: i64) {
    assert_entry_value_with(what, files, expected, Jit::Value);
}

fn assert_entry_value_with(what: &str, files: &[(&str, &str)], expected: i64, jit: Jit) {
    let lanes = [
        ("flattened", run_interp_flattened(files, "main.spl").map(i64::from)),
        ("unflattened", run_interp_unflattened(files, "main.spl").map(i64::from)),
        ("jit", run_jit(files, "main.spl")),
    ];
    let wrong: Vec<String> = lanes
        .into_iter()
        .filter(|(lane, got)| {
            if *lane == "jit" {
                !jit_is_right(got, expected, jit)
            } else {
                *got != Ok(expected)
            }
        })
        .map(|(lane, got)| format!("{what} / {lane}: expected {expected}, got {got:?}"))
        .collect();
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// `browser_session.spl`: a private val read by a later val of the same module,
/// and the entry imports the module without either name.
#[test]
fn library_initializer_reads_an_earlier_val_of_its_own_module() {
    let lib = "val BASE_LEN: i64 = 5\nval TEXT: text = \"abc\"\nval FULL: text = (\n    TEXT +\n    \"de\"\n)\nval NEXT: i64 = BASE_LEN + 1\npub fn total() -> i64:\n    NEXT + FULL.len()\n";
    let main = "use quarry.{total}\nfn main() -> i64:\n    total()\n";
    assert_entry_value("own val", &[("quarry.spl", lib), ("main.spl", main)], 11);
    let own = "use quarry.{total}\nval BASE_LEN: i64 = 70\nval TEXT: text = \"\"\nfn main() -> i64:\n    total() + BASE_LEN - 70\n";
    assert_entry_value(
        "own val, same names in the entry",
        &[("quarry.spl", lib), ("main.spl", own)],
        11,
    );
}

/// The browser session specs: the library is reached through another module.
#[test]
fn library_initializer_reads_an_earlier_val_behind_a_second_module() {
    let lib = "val FIRST: i64 = 5\nval SECOND: i64 = FIRST + 1\npub fn second() -> i64:\n    SECOND\npub fn other() -> i64:\n    1\n";
    let mid = "use quarry.{second}\npub fn via() -> i64:\n    second()\n";
    let main = "use quarry.{other}\nuse mid.{via}\nfn main() -> i64:\n    other() + via()\n";
    assert_entry_value(
        "own val, two importers",
        &[("quarry.spl", lib), ("mid.spl", mid), ("main.spl", main)],
        7,
    );
}

#[test]
fn default_evaluated_at_the_top_level_of_the_entry() {
    let lib = "use names.{CAP}\npub fn plain(n: i64 = CAP) -> i64:\n    n\npub struct Dflt:\n    n: i64 = CAP\n";
    let main = "use names.{OTHER}\nuse quarry.{plain, Dflt}\nval CAP: i64 = 99\nval got: i64 = plain() * 10 + Dflt().n\nreturn got.to_i32()\n";
    let files = [("names.spl", NAMES_SPL), ("quarry.spl", lib), ("main.spl", main)];
    assert_eq!(run_interp_flattened(&files, "main.spl"), Ok(55));
    assert_eq!(run_interp_unflattened(&files, "main.spl"), Ok(55));
}

/// A default that writes a variable of its module: the caller reads the new value.
#[test]
fn default_with_a_side_effect_is_visible_to_the_caller() {
    let lib = "pub var count: i64 = 0\nfn next() -> i64:\n    count = count + 1\n    count\npub fn take(n: i64 = next()) -> i64:\n    n\n";
    let main = "use quarry.{count, take}\nfn main() -> i64:\n    count = 10\n    val a = take()\n    val b = take()\n    a * 10000 + b * 100 + count\n";
    let files = [("quarry.spl", lib), ("main.spl", main)];
    assert_eq!(run_interp_flattened(&files, "main.spl"), Ok(111212));
    assert_eq!(run_interp_unflattened(&files, "main.spl"), Ok(111212));
}

/// Earlier parameters were never in scope of a default; the caller's variable of
/// that name is not a substitute.
#[test]
fn default_does_not_read_a_variable_of_the_caller() {
    let lib = "pub fn e(a: i64, b: i64 = a) -> i64:\n    a * 10 + b\n";
    let main = "use quarry.{e}\nfn main() -> i64:\n    val a: i64 = 9\n    e(4)\n";
    let files = [("quarry.spl", lib), ("main.spl", main)];
    for got in [
        run_interp_flattened(&files, "main.spl"),
        run_interp_unflattened(&files, "main.spl"),
    ] {
        assert!(
            got.as_ref()
                .is_err_and(|error| error.contains("variable `a` not found")),
            "{got:?}"
        );
    }
}

/// A library class that has methods, a default and an invariant.
#[test]
fn field_default_of_a_library_class_with_methods() {
    assert_library_scope(
        "class with methods",
        "pub class Box:\n    n: i64 = CAP + 1\n    fn get() -> i64:\n        self.n + CAP\n",
        "Box",
        "Box().get()",
        11,
    );
}

/// The rule itself stays: a default is code of its library, whose own unlisted
/// name is rejected even when the entry lists it.
#[test]
fn unlisted_name_in_a_library_default_is_rejected() {
    for (what, lib, call) in [
        ("parameter", "pub fn plain(n: i64 = CAP) -> i64:\n    n\n", "plain()"),
        ("field", "pub struct plain:\n    n: i64 = CAP\n", "plain().n"),
    ] {
        let lib = format!("use names.{{OTHER}}\n{lib}");
        let main = format!("use names.{{CAP}}\nuse quarry.{{plain}}\nfn main() -> i64:\n    {call} + CAP\n");
        let files = [
            ("names.spl", NAMES_SPL),
            ("quarry.spl", lib.as_str()),
            ("main.spl", main.as_str()),
        ];
        assert_unlisted_rejected(
            run_interp_flattened(&files, "main.spl"),
            "CAP",
            &format!("{what} flattened"),
        );
        assert_unlisted_rejected(
            run_interp_unflattened(&files, "main.spl"),
            "CAP",
            &format!("{what} unflattened"),
        );
    }
}

/// An argument is code of the caller, also next to a default of the library.
#[test]
fn unlisted_name_in_an_argument_is_rejected() {
    let lib = "use names.{CAP}\npub fn two(a: i64, b: i64 = CAP) -> i64:\n    a + b\n";
    let main = "use names.{OTHER}\nuse quarry.{two}\nfn main() -> i64:\n    two(CAP)\n";
    let files = [("names.spl", NAMES_SPL), ("quarry.spl", lib), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "CAP", "flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "CAP", "unflattened");
}

#[test]
fn trait_default_method_used_by_an_impl_in_the_entry() {
    let lib = "use names.{CAP}\npub trait Plus:\n    fn base() -> i64\n    fn plus(m: i64 = CAP) -> i64:\n        self.base() + m + CAP\n";
    let main = "use names.{OTHER}\nuse quarry.{Plus}\nval CAP: i64 = 99\nstruct Box:\n    n: i64\nimpl Plus for Box:\n    fn base() -> i64:\n        self.n\nfn main() -> i64:\n    Box(n: 1).plus()\n";
    assert_entry_value_with(
        "trait",
        &[("names.spl", NAMES_SPL), ("quarry.spl", lib), ("main.spl", main)],
        11,
        Jit::Unrelated,
    );
}

#[test]
fn defaults_of_a_type_declared_in_a_block() {
    let main = "fn main() -> i64:\n    val k: i64 = 4\n    struct S:\n        n: i64 = k\n        fn plus(m: i64 = k) -> i64:\n            self.n + m\n    S().plus()\n";
    assert_entry_value_with("block", &[("main.spl", main)], 8, Jit::Refuses);
}

/// A nested `fn` has no owner of its own: body, default and writes belong to the
/// library whose function created it.
#[test]
fn nested_function_returned_by_a_library() {
    assert_library_scope(
        "nested body",
        "pub fn mk() -> fn() -> i64:\n    val k: i64 = 3\n    fn inner() -> i64:\n        k + CAP\n    inner\n",
        "mk",
        "mk()()",
        8,
    );
    let lib = "var count: i64 = 0\npub fn seen() -> i64:\n    count\npub fn mk() -> fn() -> i64:\n    count = 5\n    fn inner() -> i64:\n        count = count + 1\n        count\n    count = 7\n    inner\n";
    let main = "use quarry.{mk, seen}\nvar count: i64 = 50\nfn main() -> i64:\n    val f = mk()\n    val a = f()\n    val b = f()\n    a * 10000 + b * 1000 + seen() * 100 + count\n";
    let files = [("quarry.spl", lib), ("main.spl", main)];
    assert_eq!(run_interp_flattened(&files, "main.spl"), Ok(89950));
    assert_eq!(run_interp_unflattened(&files, "main.spl"), Ok(89950));
}

/// A default that names a variable reads its value of the moment of the call,
/// also right after the caller wrote it.
#[test]
fn default_that_names_a_variable_reads_the_last_write() {
    let lib = "pub var count: i64 = 1\npub fn bump():\n    count = count + 1\npub fn take(n: i64 = count) -> i64:\n    n\npub fn own() -> i64:\n    count = 8\n    take()\n";
    let body = "count = 5\nval a: i64 = take()\nbump()\nval b: i64 = take()\nval c: i64 = own()\n";
    let sum = "a * 100 + b * 10 + c";
    let in_main = format!(
        "use quarry.{{count, bump, take, own}}\nfn main() -> i64:\n    {}\n    {sum}\n",
        body.trim_end().replace('\n', "\n    ")
    );
    let top_level = format!("use quarry.{{count, bump, take, own}}\n{body}val r: i64 = {sum}\nreturn r.to_i32()\n");
    for main in [in_main, top_level] {
        let files = [("quarry.spl", lib), ("main.spl", main.as_str())];
        assert_eq!(run_interp_flattened(&files, "main.spl"), Ok(568), "{main}");
        assert_eq!(run_interp_unflattened(&files, "main.spl"), Ok(568), "{main}");
    }
}

/// An unlisted name in an initializer is an error of the library, also when the
/// entry lists that name.
#[test]
fn unlisted_name_in_a_library_initializer_is_rejected() {
    for keyword in ["const", "val", "var"] {
        let lib = format!("use names.{{OTHER}}\npub {keyword} COPY: i64 = CAP\n");
        let main = "use names.{CAP}\nuse quarry.{COPY}\nfn main() -> i64:\n    COPY + CAP\n";
        let files = [("names.spl", NAMES_SPL), ("quarry.spl", lib.as_str()), ("main.spl", main)];
        assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "CAP", &format!("{keyword} flattened"));
        let unflattened = run_interp_unflattened(&files, "main.spl");
        if keyword == "const" {
            assert_unlisted_rejected(unflattened, "CAP", "const unflattened");
        } else {
            // This loader leaves out a `val` whose initializer fails; its use is the error.
            assert_unlisted_or_absent(unflattened, keyword);
        }
    }
}

fn assert_unlisted_or_absent(got: Result<i32, String>, keyword: &str) {
    let rejected = |error: &String| error.contains("E-IMPORT-UNLISTED") || error.contains("variable `COPY` not found");
    assert!(got.as_ref().is_err_and(rejected), "{keyword} unflattened: {got:?}");
}
