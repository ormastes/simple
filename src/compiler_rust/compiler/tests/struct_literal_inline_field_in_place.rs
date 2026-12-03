//! A value-struct field initialised by an INLINE struct literal is built in
//! place: `Memo(.., inner: Inner(v: n))` stores the block the `Inner`
//! literal allocated instead of snapshotting it (site F,
//! `lower_struct_init_expr`). The snapshot copied a block nobody else could
//! reach and never freed the source: one leaked block per construction (the
//! 145 MB floor of every 2M-iteration probe in the bug record).
//!
//! Proof the copy is unobservable: the initialiser HIR node is a
//! `StructInit` of exactly the declared field type, and its register is the
//! `dest` of a `MirInst::StructInit` of that type, so the block is freshly
//! allocated and reachable only through that one register, which the outer
//! literal consumes.
//!
//! Every other initialiser (local, parameter, global, field, call result,
//! `if` expression) is a place or may alias one and keeps its site-F copy.
//!
//! SABOTAGE CHECK: skipping the copy for every initialiser fails the
//! `*_keeps_its_copy` tests; never skipping fails the `*_built_in_place` tests.
//!
//! Bug: doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md
//! ("Inline literal built in place" section).

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::mir::MirInst;

const SOURCE: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

struct Outer:
    m: Memo
    n: i64

struct Holder:
    inner: Inner

class CMemo:
    n: i64
    inner: Inner

class Cell:
    n: i64

struct WithCell:
    c: Cell
    n: i64

val G_INNER = Inner(v: 1)

fn mk_inner(n: i64) -> Inner:
    Inner(v: n)

# ---- built in place ---------------------------------------------------------

fn make(n: i64) -> Memo:
    Memo(content: "m", length: n, inner: Inner(v: n))

fn make_nested(n: i64) -> Outer:
    Outer(m: Memo(content: "m", length: n, inner: Inner(v: n)), n: n)

fn make_class(n: i64) -> CMemo:
    CMemo(n: n, inner: Inner(v: n))

fn make_bound(n: i64) -> i64:
    val m = Memo(content: "m", length: n, inner: Inner(v: n))
    m.inner.v

# ---- keeps the site-F copy ---------------------------------------------------

fn from_local(n: i64) -> Memo:
    val i = Inner(v: n)
    Memo(content: "m", length: n, inner: i)

fn from_param(i: Inner) -> Memo:
    Memo(content: "m", length: 1, inner: i)

fn from_global() -> Memo:
    Memo(content: "m", length: 1, inner: G_INNER)

fn from_field(h: Holder) -> Memo:
    Memo(content: "m", length: 1, inner: h.inner)

fn from_call(n: i64) -> Memo:
    Memo(content: "m", length: n, inner: mk_inner(n))

fn from_if(n: i64) -> Memo:
    Memo(content: "m", length: n, inner: if n > 0: Inner(v: 1) else: Inner(v: 2))

# ---- never copied (class field) ----------------------------------------------

fn class_field(n: i64) -> WithCell:
    WithCell(c: Cell(n: n), n: n)

# ---- todo-611 owned-field release must not pick the in-place block up --------

fn class_local_released(n: i64) -> i64:
    val c = CMemo(n: n, inner: Inner(v: n))
    c.n
"#;

fn func(name: &str) -> simple_compiler::mir::MirFunction {
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let mut funcs: Vec<_> = mir.functions.into_iter().filter(|f| f.name == name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {name}");
    funcs.pop().unwrap()
}

fn count(name: &str, pred: &dyn Fn(&MirInst) -> bool) -> usize {
    func(name)
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| pred(i))
        .count()
}

fn copies(name: &str) -> usize {
    count(name, &|i| matches!(i, MirInst::AggregateCopy { .. }))
}

fn literals(name: &str) -> usize {
    count(name, &|i| matches!(i, MirInst::StructInit { .. }))
}

/// Every `StructInit` whose `dest` is stored, as it is, in a field of another
/// `StructInit` of the same function.
fn literals_stored_raw(name: &str) -> usize {
    let f = func(name);
    let insts: Vec<&MirInst> = f.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let dests: Vec<_> = insts
        .iter()
        .filter_map(|i| match i {
            MirInst::StructInit { dest, .. } => Some(*dest),
            _ => None,
        })
        .collect();
    dests
        .iter()
        .filter(|d| {
            insts
                .iter()
                .any(|i| matches!(i, MirInst::StructInit { field_values, .. } if field_values.contains(d)))
        })
        .count()
}

// ---- POSITIVE -----------------------------------------------------------------

#[test]
fn inline_literal_field_is_built_in_place() {
    assert_eq!((literals("make"), copies("make")), (2, 0));
    assert_eq!(
        literals_stored_raw("make"),
        1,
        "Memo must hold the Inner literal's own block"
    );
}

#[test]
fn nested_inline_literals_are_each_built_in_place() {
    assert_eq!((literals("make_nested"), copies("make_nested")), (3, 0));
    assert_eq!(literals_stored_raw("make_nested"), 2);
}

#[test]
fn inline_literal_field_of_a_class_is_built_in_place() {
    assert_eq!((literals("make_class"), copies("make_class")), (2, 0));
    assert_eq!(literals_stored_raw("make_class"), 1);
}

#[test]
fn inline_literal_field_of_a_bound_literal_is_built_in_place() {
    assert_eq!((literals("make_bound"), copies("make_bound")), (2, 0));
}

// ---- NEGATIVE -----------------------------------------------------------------

#[test]
fn local_param_global_and_field_initialisers_keep_their_copy() {
    for name in ["from_local", "from_param", "from_global", "from_field"] {
        assert!(copies(name) >= 1, "{name}: a place initialiser must be snapshotted");
    }
    // The local's own literal is not stored raw in Memo.
    assert_eq!(literals_stored_raw("from_local"), 0);
}

#[test]
fn call_and_if_initialisers_keep_their_copy() {
    assert_eq!(copies("from_call"), 1, "a call result may alias a place");
    assert_eq!(copies("from_if"), 1, "an if expression is not an inline literal");
    assert_eq!(literals_stored_raw("from_if"), 0);
}

#[test]
fn class_field_literal_was_never_copied() {
    assert_eq!((literals("class_field"), copies("class_field")), (2, 0));
}

/// The todo-611 owned-field plan lists nested CLASS literals only
/// (`owned_literal_fields` / `class_ok`), so storing the value-struct block
/// raw must not make the block-end release free it: the object release is the
/// single `rt_free` of the class block.
#[test]
fn in_place_block_is_not_freed_by_the_owned_field_release() {
    let frees = count(
        "class_local_released",
        &|i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_free"),
    );
    assert!(
        frees <= 1,
        "only the class block itself may be released, got {frees} frees"
    );
}
