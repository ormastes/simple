//! A class instance passed to an imported GENERIC fn binds its type parameter.
//!
//! An imported fn is registered more than once in `FUNCTION_OVERLOADS`, so a
//! bare call takes the Priority-4 overload probe. `provable_class_rejection`
//! (added for the wrong-owner overload fall-through) compared a parameter
//! spelled `T` as a class name, so `fn f<T>(value: T)` called with any class
//! instance failed "ambiguous call to `f`: argument of class `X` selects none
//! of the overloads" -- e.g. `transient_heap_promote_v1(lowered)` in
//! `module_lowering.spl`. A type parameter accepts any value, like an untyped
//! parameter; a wrong-owner class offered to concrete class parameters is
//! still a type error.
//! Regression of interpreter_wrong_owner_arg_overload_fallthrough_2026_11_27
//! (`5a2bdb4f376`, first seed: 20261129a).
use simple_compiler::interpreter;
use std::collections::HashSet;
use std::fs;
use tempfile::tempdir;

const GEN_LIB: &str = "pub class Ctr:\n    calls: i64\n\n    me fn tick() -> i64:\n        self.calls = self.calls + 1\n        self.calls\n\n\
pub fn promote<T>(value: T) -> bool:\n    true\n\n\
pub fn promote_mut<T>(mut value: T) -> bool:\n    true\n\n\
pub fn bump_generic<T>(mut value: T) -> bool:\n    value.n = value.n + 10\n    true\n\n\
pub fn take_pair<T>(value: T, n: i64) -> i64:\n    n\n\n\
pub fn gen_box<T>(v: Option<T>) -> i64:\n    5\n\n\
pub fn count_all<T>(xs: [T]) -> i64:\n    xs.len()\n\n\
pub class Other:\n    k: i64\n\n\
pub fn kind<T>(value: T) -> i64:\n    1\n\n\
pub fn kind(o: Other) -> i64:\n    2\n";

// Same-named class in two modules, concrete overloads only (no type parameter).
const QB: &str = "pub class Thing:\n    n: i64\n\npub fn show(n: i64) -> i64:\n    22\n\npub fn show(t: Thing) -> i64:\n    11\n";
const QC: &str = "pub class Thing:\n    n: i64\n";

fn run_program(main: &str) -> Result<i32, String> {
    let dir = tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("gen_lib.spl"), GEN_LIB).unwrap();
    fs::write(pkg.join("qb.spl"), QB).unwrap();
    fs::write(pkg.join("qc.spl"), QC).unwrap();
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.map_err(|e| format!("{e:?}"))
}

const BOX: &str = "class Box:\n    n: i64\n\n";

#[test]
fn imported_generic_fn_accepts_a_class_instance() {
    let main = format!(
        "use gen_lib.{{promote}}\n\n{BOX}fn main() -> i64:\n    val b = Box(n: 3)\n    if promote(b): return 7\n    0\n"
    );
    // Before the fix: "argument of class `Box` selects none of the overloads".
    assert_eq!(run_program(&main), Ok(7));
}

#[test]
fn imported_generic_fn_with_mut_param_accepts_a_class_instance() {
    let main = format!(
        "use gen_lib.{{promote_mut}}\n\n{BOX}fn main() -> i64:\n    val b = Box(n: 3)\n    if not promote_mut(b): return 0\n    b.n\n"
    );
    assert_eq!(run_program(&main), Ok(3));
}

#[test]
fn imported_generic_fn_evaluates_each_argument_once_in_order() {
    // The class argument is first, the side-effecting one second: both run
    // once, left to right, and the probe's values are what the body sees.
    let main = format!(
        "use gen_lib.{{Ctr, take_pair}}\n\n{BOX}fn main() -> i64:\n    val c = Ctr(calls: 0)\n    val got = take_pair(Box(n: c.tick()), c.tick())\n    c.calls * 100 + got\n"
    );
    assert_eq!(run_program(&main), Ok(202));
}

#[test]
fn generic_overload_beside_a_concrete_class_overload_accepts_other_classes() {
    // Only the rejection is pinned. Which body `kind(Box)` runs is the
    // pre-existing fall-through (the generic candidate never scores, so the
    // flat map's last registration runs) -- unchanged since 20261128f.
    let main = format!(
        "use gen_lib.{{Other, kind}}\n\n{BOX}fn main() -> i64:\n    val _a = kind(Box(n: 1))\n    kind(Other(k: 1))\n"
    );
    let result = run_program(&main);
    assert!(
        !matches!(&result, Err(e) if e.contains("selects none of the overloads")),
        "a type parameter must not reject a class argument: {result:?}"
    );
    assert_eq!(result, Ok(2));
}

#[test]
fn imported_generic_option_param_accepts_a_class_instance() {
    // `Option<T>` reaches the class compare as `Type::Generic { name: "Option" }`;
    // the type parameter inside it must still make the position non-provable.
    let main = format!(
        "use gen_lib.{{gen_box}}\n\n{BOX}fn main() -> i64:\n    gen_box(Box(n: 1))\n"
    );
    assert_eq!(run_program(&main), Ok(5));
}

#[test]
fn imported_generic_array_param_accepts_a_class_array() {
    let main = format!(
        "use gen_lib.{{count_all}}\n\n{BOX}fn main() -> i64:\n    val xs = [Box(n: 1), Box(n: 2)]\n    count_all(xs)\n"
    );
    assert_eq!(run_program(&main), Ok(2));
}

#[test]
fn imported_generic_fn_mut_param_writes_back_to_the_caller() {
    let main = format!(
        "use gen_lib.{{bump_generic}}\n\n{BOX}fn main() -> i64:\n    var b = Box(n: 3)\n    if not bump_generic(b): return 0\n    b.n\n"
    );
    assert_eq!(run_program(&main), Ok(13));
}

#[test]
fn wrong_owner_class_to_concrete_overloads_is_still_a_type_error() {
    let main = "use qc.{Thing}\nuse qb.{show}\n\nfn main() -> i64:\n    show(Thing(n: 1))\n";
    let result = run_program(main);
    assert!(
        matches!(&result, Err(e) if e.contains("selects none of the overloads")),
        "a wrong-owner class must still be rejected: {result:?}"
    );
}
