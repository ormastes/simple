//! Enum statics keyed by owner module, on both interpreter lanes.
//!
//! 1. Flattened lane (`bin/simple run`: imports are spliced into one item list
//!    by `load_module_with_imports`): two modules declaring `enum Opt` must
//!    not pool their statics under one `Opt__make`.
//! 2. An `impl Opt:` placed before its `enum Opt` keys its statics like the
//!    enum's own, and a generic enum still scores them.
//! 3. A module's `class Opt` and another's `enum Opt`: `Opt__make` / `Opt.make`
//!    resolve to the type the caller imports, in either load order.
//!
//! Each case runs on the flattened lane and on the runtime-import lane (entry
//! parsed alone, imports loaded through `register_definitions`).
//!
//! Bug: doc/08_tracking/bug/interpreter_generic_overload_candidate_never_scores_2026-11-30.md

use simple_compiler::interpreter;
use std::collections::HashSet;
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
    static fn twice(v: i64) -> i64:
        Opt__make(v) * 2

fn bval() -> i64:
    7

/// Its own statics from inside the declaring module: 10 + 20 + 40.
fn b_self() -> i64:
    Opt__make(\"s\") + Opt.make(5) + Opt.twice(1)
";

/// A third module importing the concrete `Opt`: 10 + 20.
const IMPORTS_CONCRETE: &str = "use pkg.b.{Opt}

fn m_val() -> i64:
    Opt__make(\"s\") + Opt.make(5)
";

/// A third module importing the class `Opt`: 30 + 30.
const IMPORTS_CLASS: &str = "use pkg.k.{Opt}

fn n_val() -> i64:
    Opt__make(5) + Opt.make(5)
";

/// The generic `Opt<T>` with its statics in an `impl` written BEFORE the enum.
const IMPL_FIRST_GENERIC_OPT: &str = "impl Opt:
    static fn make(v: T) -> i64:
        1
    static fn make(v: i64) -> i64:
        2

enum Opt<T>:
    Some(T)
    Nope

fn dval() -> i64:
    5
";

/// The concrete `Opt` with its statics in an `impl` written BEFORE the enum.
const IMPL_FIRST_CONCRETE_OPT: &str = "impl Opt:
    static fn make(v: text) -> i64:
        10
    static fn make(v: i64) -> i64:
        20

enum Opt:
    Yes
    No

fn cval() -> i64:
    8
";

/// A class of the enum's name: `make(v: i64)` -> 30.
const CLASS_OPT: &str = "class Opt:
    x: i64

    static fn make(v: i64) -> i64:
        30

    fn get() -> i64:
        self.x

fn kval() -> i64:
    9
";

#[derive(Clone, Copy)]
enum Lane {
    Flattened,
    RuntimeImport,
}

fn run(lane: Lane, main: &str) -> Result<i32, String> {
    let dir: TempDir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    for (file, source) in [
        ("a.spl", GENERIC_OPT),
        ("b.spl", CONCRETE_OPT),
        ("c.spl", IMPL_FIRST_CONCRETE_OPT),
        ("d.spl", IMPL_FIRST_GENERIC_OPT),
        ("k.spl", CLASS_OPT),
        ("m.spl", IMPORTS_CONCRETE),
        ("n.spl", IMPORTS_CLASS),
    ] {
        fs::write(pkg.join(file), source).unwrap();
    }
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let items = match lane {
        Lane::Flattened => {
            simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
                .map_err(|error| error.to_string())?
                .items
        }
        Lane::RuntimeImport => simple_parser::Parser::new(main).parse().unwrap().items,
    };
    interpreter::set_current_file(Some(main_path.clone()));
    let result = interpreter::evaluate_module(&items).map_err(|error| error.to_string());
    interpreter::set_current_file(None);
    result
}

/// The checks every caller of a generic `Opt` runs: both spellings, both overloads.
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

/// The checks every caller of a concrete `Opt` runs.
const CONCRETE_CHECKS: &str = r#"    if Opt.make(5) != 20:
        return 1
    if Opt.make("s") != 10:
        return 2
    if Opt__make(5) != 20:
        return 3
    if Opt__make("s") != 10:
        return 4
    0
"#;

/// `main` importing `first` then `second` (each `pkg.<module>.{<name>}`); the
/// probe function `<probe>()` must answer `want` before `checks` run.
fn program(first: &str, second: &str, probe: &str, want: i64, checks: &str) -> String {
    format!("use pkg.{first}\nuse pkg.{second}\n\nfn main() -> i64:\n    if {probe}() != {want}:\n        return 9\n{checks}")
}

fn both_lanes(main: &str) {
    let flattened = run(Lane::Flattened, main);
    let runtime_import = run(Lane::RuntimeImport, main);
    assert_eq!((flattened, runtime_import), (Ok(0), Ok(0)), "(flattened, runtime-import)");
}

// Gap 1: same-named enums.

#[test]
fn generic_enum_loaded_first_is_imported() {
    both_lanes(&program("a.{Opt}", "b.{bval}", "bval", 7, GENERIC_CHECKS));
}

#[test]
fn generic_enum_loaded_second_is_imported() {
    both_lanes(&program("b.{bval}", "a.{Opt}", "bval", 7, GENERIC_CHECKS));
}

#[test]
fn concrete_enum_loaded_second_is_imported() {
    both_lanes(&program("a.{aval}", "b.{Opt}", "aval", 3, CONCRETE_CHECKS));
}

#[test]
fn concrete_enum_loaded_first_is_imported() {
    both_lanes(&program("b.{Opt}", "a.{aval}", "aval", 3, CONCRETE_CHECKS));
}

// Gap 2: `impl` before its enum.

#[test]
fn impl_before_generic_enum_scores_overloads() {
    both_lanes(&format!("use pkg.d.{{Opt}}\n\nfn main() -> i64:\n{GENERIC_CHECKS}"));
}

#[test]
fn impl_before_generic_enum_loaded_second_is_imported() {
    both_lanes(&program("b.{bval}", "d.{Opt}", "bval", 7, GENERIC_CHECKS));
}

#[test]
fn impl_before_concrete_enum_loaded_second_does_not_pool() {
    both_lanes(&program("a.{Opt}", "c.{cval}", "cval", 8, GENERIC_CHECKS));
}

#[test]
fn impl_before_concrete_enum_loaded_second_is_imported() {
    both_lanes(&program("a.{aval}", "c.{Opt}", "aval", 3, CONCRETE_CHECKS));
}

// Gap 3: a class and an enum of one name.

const CLASS_CHECKS: &str = r#"    if Opt__make(5) != 30:
        return 1
    if Opt.make(5) != 30:
        return 2
    if Opt(x: 4).get() != 4:
        return 3
    0
"#;

#[test]
fn enum_imported_class_loaded_second() {
    both_lanes(&program("b.{Opt}", "k.{kval}", "kval", 9, CONCRETE_CHECKS));
}

#[test]
fn enum_imported_class_loaded_first() {
    both_lanes(&program("k.{kval}", "b.{Opt}", "kval", 9, CONCRETE_CHECKS));
}

#[test]
fn class_imported_enum_loaded_second() {
    both_lanes(&program("k.{Opt}", "b.{bval}", "bval", 7, CLASS_CHECKS));
}

#[test]
fn class_imported_enum_loaded_first() {
    both_lanes(&program("b.{bval}", "k.{Opt}", "bval", 7, CLASS_CHECKS));
}

// Callers other than the entry module.

#[test]
fn second_loaded_enum_calls_its_own_statics() {
    both_lanes(&program("a.{Opt}", "b.{b_self}", "b_self", 70, GENERIC_CHECKS));
}

#[test]
fn third_module_imports_second_loaded_enum() {
    both_lanes(&program("a.{Opt}", "m.{m_val}", "m_val", 30, GENERIC_CHECKS));
}

#[test]
fn third_module_imports_class_loaded_after_enum() {
    both_lanes(&program("b.{Opt}", "n.{n_val}", "n_val", 60, CONCRETE_CHECKS));
}

// An enum the entry itself declares, beside another module's class `Opt`.

#[test]
fn entry_declared_enum_beside_imported_class_runs_its_own_static() {
    let main = "use pkg.k.{kval}

enum Opt:
    Yes
    No

    static fn make(v: i64) -> i64:
        1

fn main() -> i64:
    if kval() != 9:
        return 9
    if Opt__make(5) != 1:
        return 1
    if Opt.make(5) != 1:
        return 2
    0
";
    both_lanes(main);
}

// Variant access on an imported enum while another module's class shares its name.

#[test]
fn imported_enum_variant_beside_class_loaded_first() {
    let main = "use pkg.k.{kval}
use pkg.b.{Opt}

fn main() -> i64:
    if kval() != 9:
        return 9
    match Opt.Yes:
        Opt.Yes: 0
        Opt.No: 1
";
    both_lanes(main);
}

#[test]
fn imported_enum_payload_variant_beside_class_loaded_first() {
    let main = "use pkg.k.{kval}
use pkg.a.{Opt}

fn main() -> i64:
    if kval() != 9:
        return 9
    match Opt.Some(3):
        Opt.Some(v): v - 3
        Opt.Nope: 1
";
    both_lanes(main);
}

#[test]
fn unknown_variant_of_imported_enum_beside_class_names_the_enum() {
    let main = "use pkg.k.{kval}
use pkg.b.{Opt}

fn main() -> i64:
    if kval() != 9:
        return 9
    val v = Opt.Bogus
    0
";
    for lane in [Lane::Flattened, Lane::RuntimeImport] {
        let error = run(lane, main).expect_err("Opt.Bogus must not evaluate");
        assert!(error.contains("Bogus") && error.contains("enum Opt"), "{error}");
    }
}

#[test]
fn entry_enum_with_impl_dispatches_method_and_static() {
    let main = "use pkg.k.{kval}

enum Opt:
    Yes
    No

impl Opt:
    static fn make(v: i64) -> i64:
        v + 1
    fn rank() -> i64:
        7

fn via_fn() -> i64:
    Opt.make(1) + Opt.Yes.rank()

fn main() -> i64:
    if kval() != 9:
        return 9
    if Opt.make(5) != 6:
        return 1
    if Opt.Yes.rank() != 7:
        return 2
    if via_fn() != 9:
        return 3
    0
";
    both_lanes(main);
}
