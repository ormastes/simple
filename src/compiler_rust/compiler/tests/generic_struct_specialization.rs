//! A plain call of a generic fn instantiates `T` per VALUE-struct argument type
//! (`name$__spec_N`); i64, text and class keep the single erased body. The
//! specialization has one entry copy of the struct parameter, and the caller
//! makes none (no double copy).
//!
//! Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::mir::{MirInst, MirModule};

const SOURCE: &str = r#"
struct Memo:
    length: i64

struct Other:
    n: i64
    m: i64

class Node:
    v: i64

fn pair<T>(x: T) -> [T]:
    [x, x]

class Holder<T>:
    var item: T

    me put(x: T):
        self.item = x

fn call_put(h: Holder<Memo>, a: Memo) -> i64:
    h.put(a)
    7

fn two_memos() -> i64:
    val a = Memo(length: 1)
    val p = pair(a)
    val q = pair(a)
    p.len() + q.len()

fn memo_and_other() -> i64:
    val a = Memo(length: 1)
    val o = Other(n: 1, m: 2)
    val p = pair(a)
    val q = pair(o)
    p.len() + q.len()

fn only_class() -> i64:
    val c = Node(v: 1)
    val p = pair(c)
    p.len()

fn only_scalars() -> i64:
    val p = pair(4)
    val t = pair("hi")
    p.len() + t.len()

fn drop_pair(m: Memo) -> i64:
    val r = pair(m)
    r.len()

fn keep_pair(m: Memo) -> i64:
    val r = pair(m)
    val f = \: r.len()
    f()

fn main():
    print two_memos()
"#;

fn lowered() -> MirModule {
    lower_to_mir(&parse_and_lower(SOURCE), None).expect("lower to MIR")
}

fn specs(module: &MirModule) -> Vec<String> {
    let mut names: Vec<String> =
        module.functions.iter().filter(|f| f.name.starts_with("pair$__spec_")).map(|f| f.name.clone()).collect();
    names.sort();
    names
}

fn copies_in(module: &MirModule, name: &str) -> usize {
    module
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("no MIR function {name}"))
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
        .count()
}

fn calls_to_spec(module: &MirModule, caller: &str) -> Vec<String> {
    let f = module.functions.iter().find(|f| f.name == caller).expect("caller");
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter_map(|i| match i {
            MirInst::Call { target, .. } => Some(target.name().to_string()),
            _ => None,
        })
        .filter(|n| n.starts_with("pair"))
        .collect()
}

#[test]
fn one_struct_type_called_twice_is_one_specialization_and_the_caller_does_not_copy() {
    let m = lowered();
    let calls = calls_to_spec(&m, "two_memos");
    assert_eq!(calls.len(), 2, "{calls:?}");
    assert!(calls.iter().all(|c| c.starts_with("pair$__spec_")), "{calls:?}");
    assert_eq!(calls[0], calls[1], "deduplicated per (fn, T): {calls:?}");
    assert_eq!(copies_in(&m, "two_memos"), 0, "the entry copy is the only copy");
    assert!(copies_in(&m, &calls[0]) >= 1, "the specialization copies on entry");
}

#[test]
fn two_struct_types_get_two_specializations() {
    let m = lowered();
    let calls = calls_to_spec(&m, "memo_and_other");
    assert_eq!(calls.len(), 2, "{calls:?}");
    assert_ne!(calls[0], calls[1], "{calls:?}");
    assert!(specs(&m).len() >= 2);
}

#[test]
fn class_and_scalar_arguments_keep_the_erased_body() {
    let m = lowered();
    // A class `T` was already specialized by the pre-existing local-override
    // path; its body stays erased and copies nothing (identity is shared).
    let class_calls = calls_to_spec(&m, "only_class");
    assert_eq!(class_calls.len(), 1, "{class_calls:?}");
    assert_eq!(copies_in(&m, "only_class"), 0);
    assert_eq!(copies_in(&m, &class_calls[0]), 0, "a class is never copied");
    assert_eq!(calls_to_spec(&m, "only_scalars"), vec!["pair".to_string(), "pair".to_string()]);
}

/// The caller's `val r = pair(m)` is
/// typed `[Memo]` and released exactly like the concrete twin's result: one
/// buffer free plus one per-element release loop. A result that escapes (stored
/// in a global) is not released.
#[test]
fn instantiated_generic_array_result_is_released_like_the_concrete_twin() {
    let m = lowered();
    let count = |func: &str| {
        let f = m.functions.iter().find(|f| f.name == func).expect(func);
        let frees = f
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_array_free"))
            .count();
        let loops = f.locals.iter().filter(|l| l.name == "__array_release_index").count();
        (frees, loops)
    };
    assert_eq!(count("drop_pair"), (1, 1));
    assert_eq!(count("keep_pair"), (0, 0));
}

/// A generic METHOD instantiated for a struct `T` is copied once too: the only
/// copy in `call_put` is its own `a: Memo` parameter entry copy (before the
/// instantiation the call site added one more for the argument).
#[test]
fn generic_method_argument_is_not_copied_at_the_call_site() {
    let m = lowered();
    assert_eq!(copies_in(&m, "call_put"), 1);
}
