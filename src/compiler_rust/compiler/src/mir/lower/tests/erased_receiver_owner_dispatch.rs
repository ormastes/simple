//! Untyped (tagged) values in compound assignment and erased-receiver method
//! dispatch, decided in MIR from HIR types.
//!
//! - doc/08_tracking/bug/compiled_compound_add_assign_untyped_rhs_tagged_2026-12-09.md
//! - doc/08_tracking/bug/erased_receiver_class_get_routed_to_rt_get_2026-12-09.md
//! - doc/08_tracking/bug/erased_receiver_trait_and_class_method_vtable_crash_2026-12-09.md

use super::super::lower_to_mir;
use crate::codegen::shared::struct_runtime_type_id;
use crate::hir::BinOp;
use crate::mir::function::{MirFunction, MirModule};
use crate::mir::{MirInst, VReg};

fn lower_lenient(src: &str) -> MirModule {
    // Lenient HIR lowering: an untyped parameter is the shape under test,
    // and the strict test lowering rejects it.
    let ast = simple_parser::Parser::new(src).parse().expect("parse");
    lower_to_mir(&crate::hir::lower_with_context_lenient(&ast, std::path::Path::new("erased.spl")).expect("hir"))
        .expect("lower")
}

fn function<'m>(mir: &'m MirModule, name: &str) -> &'m MirFunction {
    mir.functions
        .iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("function {name} must lower"))
}

fn instructions(func: &MirFunction) -> Vec<&MirInst> {
    func.blocks.iter().flat_map(|b| &b.instructions).collect()
}

/// `i op= k` with a numeric `i` and an untyped `k`: the tag-dispatched
/// `rt_any_*` result is TAGGED and must be decoded before it is stored into
/// the raw `i` (it was stored as is: `i += 7` gave 1 + 7 << 3).
#[test]
fn compound_assign_decodes_an_untyped_rhs_result() {
    const SRC: &str = r#"
fn add_assign(k) -> i64:
    var i = 1
    i += k
    i

fn sub_assign(k) -> i64:
    var i = 9
    i -= k
    i

fn mul_assign(k) -> i64:
    var i = 2
    i *= k
    i

fn div_assign(k) -> i64:
    var i = 16
    i /= k
    i

fn mod_assign(k) -> i64:
    var i = 17
    i %= k
    i

fn float_add_assign(k) -> f64:
    var x = 1.5
    x += k
    x

fn expanded(k) -> i64:
    var i = 1
    i = i + k
    i
"#;
    let mir = lower_lenient(SRC);
    let cases = [
        ("add_assign", "rt_any_add", false),
        ("sub_assign", "rt_any_sub", false),
        ("mul_assign", "rt_any_mul", false),
        ("div_assign", "rt_any_div", false),
        ("mod_assign", "rt_any_mod", false),
        ("float_add_assign", "rt_any_add", true),
        ("expanded", "rt_any_add", false),
    ];
    let mut failures = Vec::new();
    for (name, helper, float) in cases {
        let insts = instructions(function(&mir, name));
        let results: Vec<VReg> = insts
            .iter()
            .filter_map(|i| match i {
                MirInst::Call { dest: Some(d), target, .. } if target.name() == helper => Some(*d),
                _ => None,
            })
            .collect();
        let [result] = results.as_slice() else {
            failures.push(format!("{name}: expected one {helper} call, got {}", results.len()));
            continue;
        };
        let decoded = insts.iter().any(|i| match i {
            MirInst::UnboxInt { value, .. } => !float && value == result,
            MirInst::UnboxFloat { value, .. } => float && value == result,
            _ => false,
        });
        let stored_raw = insts
            .iter()
            .any(|i| matches!(i, MirInst::Store { value, .. } if value == result));
        if !decoded || stored_raw {
            failures.push(format!("{name}: {helper} result decoded={decoded} stored_tagged={stored_raw}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Shape of the erased-receiver dispatch in `func`: (owner ids tested, direct
/// owner calls, `rt_get` calls, vtable calls). An owner id is tested either as
/// the `rt_struct_check_type` argument or as a constant compared with the
/// `rt_struct_type_id` read.
fn dispatch_shape(func: &MirFunction) -> (Vec<i64>, Vec<String>, usize, usize) {
    let insts = instructions(func);
    let const_of = |reg: VReg| {
        insts.iter().find_map(|i| match i {
            MirInst::ConstInt { dest, value } if *dest == reg => Some(*value),
            _ => None,
        })
    };
    let reads: Vec<VReg> = insts
        .iter()
        .filter_map(|i| match i {
            MirInst::Call {
                dest: Some(dest), target, ..
            } if target.name() == "rt_struct_type_id" => Some(*dest),
            _ => None,
        })
        .collect();
    let mut tested = Vec::new();
    let mut direct = Vec::new();
    let mut rt_get = 0;
    let mut virtual_calls = 0;
    for inst in &insts {
        match inst {
            MirInst::Call { target, args, .. } if target.name() == "rt_struct_check_type" => {
                tested.push(const_of(args[1]).expect("tested id is a constant"));
            }
            MirInst::BinOp {
                op: BinOp::Eq, left, right, ..
            } if reads.contains(left) => {
                let id = const_of(*right).expect("compared id is a constant");
                if id != 0 {
                    tested.push(id);
                }
            }
            MirInst::Call { target, .. } if target.name() == "rt_get" => rt_get += 1,
            MirInst::MethodCallStatic { func_name, .. } => direct.push(func_name.clone()),
            MirInst::MethodCallVirtual { .. } => virtual_calls += 1,
            _ => {}
        }
    }
    assert!(reads.len() <= 1, "at most one type-id read per erased call in {}", func.name);
    assert!(
        !insts.iter().any(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_struct_check_type")),
        "no per-owner rt_struct_check_type call in {}",
        func.name
    );
    (tested, direct, rt_get, virtual_calls)
}

/// A class's own `get` reached through an untyped receiver is tested for
/// before the collection `rt_get` (a class argument is not specialized into
/// the callee, so `rt_get` answered nil for it).
#[test]
fn erased_get_tests_user_owners_before_rt_get() {
    const SRC: &str = r#"
class Bag:
    base: i64
    fn get(i: i64) -> i64:
        self.base + i

struct Shelf:
    base: i64
    fn get(i: i64) -> i64:
        self.base + i

class Pair:
    a: i64
    fn get(i: i64, j: i64) -> i64:
        self.a + i + j

class Maker:
    static fn get(i: i64) -> i64:
        i

fn ug(b, i: i64) -> i64:
    b.get(i)
"#;
    let mir = lower_lenient(SRC);
    let (mut tested, mut direct, rt_get, virtual_calls) = dispatch_shape(function(&mir, "ug"));
    tested.sort_unstable();
    direct.sort();
    let mut expected = vec![struct_runtime_type_id("Bag"), struct_runtime_type_id("Shelf")];
    expected.sort_unstable();
    assert_eq!(tested, expected, "instance `get` owners of arity 1 only (not Pair, not the static Maker.get)");
    assert_eq!(direct, vec!["Bag.get".to_string(), "Shelf.get".to_string()]);
    assert_eq!(rt_get, 1, "collections still reach rt_get");
    assert_eq!(virtual_calls, 0);
}

/// With no user owner the erased `get` stays one `rt_get`, without tests.
#[test]
fn erased_get_without_user_owner_is_a_single_rt_get() {
    const SRC: &str = r#"
class Box2:
    base: i64
    fn fetch(i: i64) -> i64:
        self.base + i

fn ug(b, i: i64):
    b.get(i)
"#;
    let mir = lower_lenient(SRC);
    let (tested, direct, rt_get, virtual_calls) = dispatch_shape(function(&mir, "ug"));
    assert!(tested.is_empty(), "no owner to test: {tested:?}");
    assert!(direct.is_empty(), "{direct:?}");
    assert_eq!((rt_get, virtual_calls), (1, 0));
}

/// A trait found by name for an untyped receiver: a class that declares the
/// method without implementing the trait has no vtable, so it is tested for
/// and called directly; the trait's implementer keeps the vtable call.
#[test]
fn erased_trait_call_tests_non_implementing_owners_first() {
    const SRC: &str = r#"
trait Getter:
    fn get(i: i64) -> i64

struct TG:
    base: i64

impl Getter for TG:
    fn get(i: i64) -> i64:
        self.base + i * 2

class Bag:
    base: i64
    fn get(i: i64) -> i64:
        self.base + i

fn ug(b, i: i64) -> i64:
    b.get(i)

fn tp(x: Getter) -> i64:
    x.get(3)
"#;
    let mir = lower_lenient(SRC);
    let (tested, direct, rt_get, virtual_calls) = dispatch_shape(function(&mir, "ug"));
    assert_eq!(tested, vec![struct_runtime_type_id("Bag")], "only the non-implementing owner is tested");
    assert_eq!(direct, vec!["Bag.get".to_string()]);
    assert_eq!((rt_get, virtual_calls), (0, 1), "TG keeps its vtable call");

    let (tested, direct, _, virtual_calls) = dispatch_shape(function(&mir, "tp"));
    assert!(tested.is_empty() && direct.is_empty(), "a trait-typed receiver is not erased");
    assert_eq!(virtual_calls, 1);
}

/// HIR types an erased call of a trait-declared method with the TRAIT's
/// return type, so a non-implementing owner whose method returns another
/// type cannot answer there: its result would be reinterpreted as the
/// trait's (`-> text` printed as an integer, `-> f64` as its bits). Only an
/// owner returning exactly the trait's type joins the chain.
#[test]
fn erased_trait_call_skips_owners_with_another_return_type() {
    const SRC: &str = r#"
trait Getter:
    fn get(i: i64) -> i64

class Impl:
    base: i64

impl Getter for Impl:
    fn get(i: i64) -> i64:
        self.base + i

class NonI:
    base: i64
    fn get(i: i64) -> i64:
        self.base * i

class NonT:
    name: text
    fn get(i: i64) -> text:
        "{self.name}{i}"

class NonF:
    n: f64
    fn get(i: i64) -> f64:
        self.n + 0.5

fn g(b, i):
    b.get(i)
"#;
    let mir = lower_lenient(SRC);
    let (tested, direct, rt_get, virtual_calls) = dispatch_shape(function(&mir, "g"));
    assert_eq!(tested, vec![struct_runtime_type_id("NonI")], "NonT/NonF return another type");
    assert_eq!(direct, vec!["NonI.get".to_string()]);
    assert_eq!((rt_get, virtual_calls), (0, 1));
}

/// The miss path is bounded: eight owners still cost one `rt_struct_type_id`
/// read and eight inline compares.
#[test]
fn erased_get_reads_the_type_id_once_for_many_owners() {
    let mut src = String::new();
    for k in 0..8 {
        src.push_str(&format!("class K{k}:\n    base: i64\n    fn get(i: i64) -> i64:\n        self.base + i\n\n"));
    }
    src.push_str("fn ug(b, i: i64) -> i64:\n    b.get(i)\n");
    let mir = lower_lenient(&src);
    let func = function(&mir, "ug");
    let reads = instructions(func)
        .iter()
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_struct_type_id"))
        .count();
    assert_eq!(reads, 1);
    let (tested, direct, rt_get, _) = dispatch_shape(func);
    assert_eq!((tested.len(), direct.len(), rt_get), (8, 8, 1));
}
