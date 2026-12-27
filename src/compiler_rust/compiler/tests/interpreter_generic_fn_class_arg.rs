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
pub fn kind(o: Other) -> i64:\n    2\n\n\
pub fn kind2(o: Other) -> i64:\n    2\n\n\
pub fn kind2<T>(value: T) -> i64:\n    1\n\n\
pub fn pick<T>(value: T) -> i64:\n    1\n\n\
pub fn pick(o: Other) -> i64:\n    2\n\n\
pub fn bump<T>(mut v: T) -> i64:\n    v.n = v.n + 10\n    1\n\n\
pub fn bump(o: Other) -> i64:\n    2\n";

// Two generics (`[T]` and bare `T`) and a generic beside an untyped
// definition, in both declaration orders.
const GLIB1: &str = "pub fn f<T>(xs: [T]) -> i64:\n    100\n\npub fn f<T>(v: T) -> i64:\n    200\n\n\
pub fn g(v) -> i64:\n    300\n\npub fn g<T>(v: T) -> i64:\n    400\n";
const GLIB2: &str = "pub fn f<T>(v: T) -> i64:\n    200\n\npub fn f<T>(xs: [T]) -> i64:\n    100\n\n\
pub fn g<T>(v: T) -> i64:\n    400\n\npub fn g(v) -> i64:\n    300\n";
// Non-generic overload set in the bound module, plus another module's
// same-named fn that is NOT imported.
const LA: &str = "pub fn f(a: i64) -> i64:\n    1\n\npub fn f(x) -> i64:\n    2\n";
const LB: &str = "pub fn f(s: text) -> i64:\n    3\n\npub fn other() -> i64:\n    0\n";
// A generic class with mangled-callable static methods, in an IMPORTED module.
const BLIB: &str = concat!(
    "pub class Thing:
    n: i64

pub class Box<T>:
    v: T

",
    "    static fn make(v: T) -> i64:
        1

",
    "    static fn make(t: Thing) -> i64:
        2

",
    "    static fn one(v: T) -> i64:
        7
",
);

// Same-named class in two modules, concrete overloads only (no type parameter).
const QB: &str = "pub class Thing:\n    n: i64\n\npub fn show(n: i64) -> i64:\n    22\n\npub fn show(t: Thing) -> i64:\n    11\n";
const QC: &str = "pub class Thing:\n    n: i64\n";
// `qb` again, with a GENERIC overload beside the class-typed one.
const QG: &str = "pub class Thing:\n    n: i64\n\npub fn show<T>(v: T) -> i64:\n    22\n\npub fn show(t: Thing) -> i64:\n    11\n";

fn run_program(main: &str) -> Result<i32, String> {
    // This suite exercises legacy seed overload scoring when top-level
    // overloads are explicitly opted into via SIMPLE_DUPLICATE_FUNCTION_CHECK=off.
    simple_compiler::impl_duplicate_check::with_duplicate_function_check_level("off", || {
        let dir = tempdir().unwrap();
        let pkg = dir.path().join("src").join("pkg");
        fs::create_dir_all(&pkg).unwrap();
        fs::write(pkg.join("gen_lib.spl"), GEN_LIB).unwrap();
        fs::write(pkg.join("qb.spl"), QB).unwrap();
        fs::write(pkg.join("qc.spl"), QC).unwrap();
        fs::write(pkg.join("qg.spl"), QG).unwrap();
        fs::write(pkg.join("glib1.spl"), GLIB1).unwrap();
        fs::write(pkg.join("glib2.spl"), GLIB2).unwrap();
        fs::write(pkg.join("la.spl"), LA).unwrap();
        fs::write(pkg.join("lb.spl"), LB).unwrap();
        fs::write(pkg.join("blib.spl"), BLIB).unwrap();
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
    })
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
    // A class the concrete overload does not accept runs the GENERIC body;
    // the class the concrete overload names runs the concrete body. Before
    // the fix the generic candidate never scored and `kind(Box)` ran the
    // concrete body (box=2).
    // Bug: interpreter_generic_overload_candidate_never_scores_2026-11-30.
    let main = format!(
        "use gen_lib.{{Other, kind}}\n\n{BOX}fn main() -> i64:\n    kind(Box(n: 1)) * 10 + kind(Other(k: 1))\n"
    );
    let result = run_program(&main);
    assert!(
        !matches!(&result, Err(e) if e.contains("selects none of the overloads")),
        "a type parameter must not reject a class argument: {result:?}"
    );
    assert_eq!(result, Ok(12));
}

#[test]
fn generic_overload_runs_for_an_unaccepted_class() {
    let main = format!("use gen_lib.{{Other, kind}}\n\n{BOX}fn main() -> i64:\n    kind(Box(n: 1))\n");
    assert_eq!(run_program(&main), Ok(1));
}

#[test]
fn concrete_overload_beats_the_generic_one_when_it_matches() {
    let main = format!("use gen_lib.{{Other, kind}}\n\n{BOX}fn main() -> i64:\n    kind(Other(k: 1))\n");
    assert_eq!(run_program(&main), Ok(2));
}

#[test]
fn overload_choice_does_not_depend_on_declaration_order() {
    // `kind2` declares the concrete overload FIRST: the import binding
    // resolves to the first declaration, and the arguments must still
    // choose among the whole set.
    let main = format!(
        "use gen_lib.{{Other, kind2}}\n\n{BOX}fn main() -> i64:\n    kind2(Box(n: 1)) * 10 + kind2(Other(k: 1))\n"
    );
    assert_eq!(run_program(&main), Ok(12));
}

#[test]
fn generic_overload_set_evaluates_each_argument_once() {
    let main = format!(
        "use gen_lib.{{Ctr, Other, kind}}\n\n{BOX}fn main() -> i64:\n    val c = Ctr(calls: 0)\n    val got = kind(Box(n: c.tick()))\n    c.calls * 100 + got\n"
    );
    assert_eq!(run_program(&main), Ok(101));
}

#[test]
fn wrong_owner_class_runs_the_generic_overload() {
    // `qg` declares `Thing`, `show<T>` and `show(t: Thing)`; the argument is
    // `qc`'s same-named `Thing`. Before the fix it ran qg's Thing body (11).
    let main = "use qc.{Thing}\nuse qg.{show}\n\nfn main() -> i64:\n    show(Thing(n: 1))\n";
    assert_eq!(run_program(main), Ok(22));
}

#[test]
fn right_owner_class_runs_the_concrete_overload_beside_a_generic_one() {
    let main = "use qg.{Thing, show}\n\nfn main() -> i64:\n    show(Thing(n: 1))\n";
    assert_eq!(run_program(main), Ok(11));
}

#[test]
fn own_concrete_overload_beats_an_imported_generic_one() {
    // The module's own `pick(b: Box)` fits Box exactly (2) and beats the
    // imported generic (0); the imported concrete `pick(o: Other)` still
    // wins for Other, which the own definition rejects.
    let main = format!(
        "use gen_lib.{{Other, pick}}\n\n{BOX}fn pick(b: Box) -> i64:\n    3\n\nfn main() -> i64:\n    pick(Box(n: 1)) * 10 + pick(Other(k: 1))\n"
    );
    assert_eq!(run_program(&main), Ok(32));
}

#[test]
fn own_untyped_definition_ties_an_imported_generic_and_keeps_winning() {
    // `fn pick(v)` and `fn pick<T>(value: T)` are the same signature (a
    // type-parameter position renders like an untyped one): the module's own
    // definition wins the tie instead of a new ambiguity error.
    let main = format!(
        "use gen_lib.{{Other, pick}}\n\n{BOX}fn pick(v) -> i64:\n    9\n\nfn main() -> i64:\n    pick(Box(n: 1))\n"
    );
    assert_eq!(run_program(&main), Ok(9));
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

#[test]
fn two_generic_overloads_choose_by_shape_in_both_declaration_orders() {
    // `[T]` keeps its array shape check: `f(5)` cannot run the `[T]` body,
    // and an array prefers `[T]` (array score) over bare `T`.
    for lib in ["glib1", "glib2"] {
        let main = format!("use {lib}.{{f}}\n\nfn main() -> i64:\n    f(5) * 1000 + f([1, 2])\n");
        assert_eq!(run_program(&main), Ok(200_100), "{lib}");
    }
}

#[test]
fn array_generic_parameter_rejects_a_non_array() {
    // Only the `[T]` overload of `f` is a candidate shape for an array; an
    // i64 goes to the bare `T` overload in either order.
    for lib in ["glib1", "glib2"] {
        let main = format!("use {lib}.{{f}}\n\nfn main() -> i64:\n    f(5)\n");
        assert_eq!(run_program(&main), Ok(200), "{lib}");
    }
}

#[test]
fn untyped_definition_beats_a_generic_one_in_both_declaration_orders() {
    // `g(v)` and `g<T>(v: T)` both score 0: the one with fewer type
    // parameters wins, independent of declaration order.
    for lib in ["glib1", "glib2"] {
        let main = format!("use {lib}.{{g}}\n\nfn main() -> i64:\n    g(5)\n");
        assert_eq!(run_program(&main), Ok(300), "{lib}");
    }
}

#[test]
fn import_binds_the_bound_modules_overload_set_for_non_generic_sets() {
    // `la` declares `f(a: i64)` and `f(x)`; `lb`'s `f(s: text)` is loaded but
    // NOT imported. `f("s")` runs la's `f(x)` (it used to fall through to the
    // process-wide set and run lb's text body, 3).
    let main = "use la.{f}\nuse lb.{other}\n\nfn main() -> i64:\n    f(\"s\") * 10 + f(7) + other()\n";
    assert_eq!(run_program(main), Ok(21));
}

#[test]
fn generic_overload_set_mut_param_writes_back_to_the_caller() {
    let main = format!(
        "use gen_lib.{{Other, bump}}\n\n{BOX}fn main() -> i64:\n    var b = Box(n: 3)\n    val r = bump(b)\n    b.n * 10 + r\n"
    );
    assert_eq!(run_program(&main), Ok(131));
}

// A generic class whose static methods are called by their mangled
// `Class__m` names. The mangled registration is a clone of the method, so
// its own `generic_params` lack the class's `T`; the call site resolves the
// class and puts its parameters in scope for the candidates it declares.
const GBOX: &str = concat!(
    "class Other:\n    k: i64\n\nclass Thing:\n    n: i64\n\nclass Gadget:\n    g: i64\n\n",
    "class Box<T>:\n    v: T\n\n",
    "    static fn make(v: T) -> i64:\n        1\n\n",
    "    static fn make(t: Thing) -> i64:\n        2\n\n",
    "    static fn only(t: Thing) -> i64:\n        3\n\n",
    "    static fn only(o: Other) -> i64:\n        4\n\n",
    "    static fn sz(xs: [T]) -> i64:\n        100\n\n",
    "    static fn sz(o: Other) -> i64:\n        200\n\n",
    "    static fn opt(v: Option<T>) -> i64:\n        5\n\n",
    "    static fn opt(o: Other) -> i64:\n        6\n\n",
    "    static fn one(v: T) -> i64:\n        7\n\n",
);

#[test]
fn mangled_static_method_sees_the_class_type_parameter() {
    // Before the fix: "ambiguous call to `Box__make`: argument of class
    // `Other` selects none of the overloads" (`T` compared as a class name).
    let main = format!(
        "{GBOX}fn main() -> i64:\n    Box__make(Other(k: 1)) * 100 + Box__make(Thing(n: 1)) * 10 + Box__make(5)\n"
    );
    assert_eq!(run_program(&main), Ok(121));
}

#[test]
fn mangled_static_method_class_param_keeps_the_outer_shape() {
    // `[T]` still needs an array and `Option<T>` an Option; the concrete
    // `Other` overload wins for an `Other`.
    let main = format!(
        "{GBOX}fn main() -> i64:\n    Box__sz([1, 2]) * 100 + Box__sz(Other(k: 1)) + Box__opt(Some(1)) * 10000 + Box__opt(Other(k: 1)) * 1000\n"
    );
    assert_eq!(run_program(&main), Ok(10_000 + 200 + 50_000 + 6_000));
}

#[test]
fn mangled_static_method_single_definition_takes_a_class_instance() {
    let main = format!("{GBOX}fn main() -> i64:\n    Box__one(Other(k: 1))\n");
    assert_eq!(run_program(&main), Ok(7));
}

#[test]
fn mangled_static_method_concrete_overloads_still_reject_a_wrong_class() {
    // No candidate mentions `T`: a class neither concrete overload accepts is
    // still a type error.
    let main = format!("{GBOX}fn main() -> i64:\n    Box__only(Gadget(g: 1))\n");
    let result = run_program(&main);
    assert!(
        matches!(&result, Err(e) if e.contains("selects none of the overloads")),
        "a class no overload declares must still be rejected: {result:?}"
    );
}

#[test]
fn mangled_static_untyped_beats_class_generic_in_both_declaration_orders() {
    // `pick(v)` and `pick(v: T)` both score 0; the class-level `T` counts as
    // a type parameter for the tie, so the untyped one wins in either order.
    for (first, second) in [("v", "v: T"), ("v: T", "v")] {
        let (a, b) = if first == "v" { (3, 4) } else { (4, 3) };
        let main = format!(
            "class Box<T>:\n    v: T\n\n    static fn pick({first}) -> i64:\n        {a}\n\n    static fn pick({second}) -> i64:\n        {b}\n\nfn main() -> i64:\n    Box__pick(5)\n"
        );
        assert_eq!(run_program(&main), Ok(3), "order: pick({first}) first");
    }
}

#[test]
fn mangled_static_method_of_a_generic_struct_sees_the_struct_type_parameter() {
    let main = "class Other:\n    k: i64\n\nclass Thing:\n    n: i64\n\n\
struct Pair<T>:\n    a: T\n\n    static fn of(v: T) -> i64:\n        1\n\n    static fn of(t: Thing) -> i64:\n        2\n\n\
fn main() -> i64:\n    Pair__of(Other(k: 1)) * 10 + Pair__of(Thing(n: 1))\n";
    assert_eq!(run_program(main), Ok(12));
}

#[test]
fn mangled_static_method_of_an_imported_generic_class_sees_its_type_parameter() {
    let main = "use blib.{Box, Thing}\n\nclass Other:\n    k: i64\n\nfn main() -> i64:\n    Box__make(Other(k: 1)) * 1000 + Box__make(Thing(n: 1)) * 100 + Box__make(5) * 10 + Box__one(Other(k: 1))\n";
    assert_eq!(run_program(main), Ok(1217));
}

#[test]
fn mangled_static_method_from_an_impl_block_sees_the_type_parameter() {
    let main = "class Other:\n    k: i64\n\nclass Thing:\n    n: i64\n\nclass Box<T>:\n    v: T\n\n\
impl Box<T>:\n    static fn make(v: T) -> i64:\n        1\n\n    static fn make(t: Thing) -> i64:\n        2\n\n\
fn main() -> i64:\n    Box__make(Other(k: 1)) * 10 + Box__make(Thing(n: 1))\n";
    assert_eq!(run_program(main), Ok(12));
}

#[test]
fn mangled_static_method_of_a_generic_enum_sees_the_enum_type_parameter() {
    // Enums are not in the `classes` table: `T` was compared as a class name
    // and `Opt__make(Other(..))` failed "selects none of the overloads".
    let main = "class Other:\n    k: i64\n\nclass Thing:\n    n: i64\n\n\
enum Opt<T>:\n    Has(T)\n    Nope\n\n    static fn make(v: T) -> i64:\n        1\n\n    static fn make(t: Thing) -> i64:\n        2\n\n\
fn main() -> i64:\n    Opt__make(Other(k: 1)) * 100 + Opt__make(Thing(n: 1)) * 10 + Opt__make(5)\n";
    assert_eq!(run_program(main), Ok(121));
}

#[test]
fn mangled_static_method_of_a_concrete_enum_still_rejects_a_wrong_class() {
    let main = "class Other:\n    k: i64\n\nclass Thing:\n    n: i64\n\nclass Gadget:\n    g: i64\n\n\
enum Kind:\n    A\n    B\n\n    static fn only(t: Thing) -> i64:\n        3\n\n    static fn only(o: Other) -> i64:\n        4\n\n\
fn main() -> i64:\n    Kind__only(Gadget(g: 1))\n";
    let result = run_program(main);
    assert!(
        matches!(&result, Err(e) if e.contains("selects none of the overloads")),
        "a class no overload declares must still be rejected: {result:?}"
    );
}
