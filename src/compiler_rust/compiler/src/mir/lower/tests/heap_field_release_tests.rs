//! MIR-shape pins for todo 611 "Fix 5": the heap field values of a freed
//! instance, and static/method factory results
//! (bug doc/08_tracking/bug/seed_jit_class_instance_never_freed_2026-12-01.md).
//!
//! A literal-bound, never-lent object local frees the field values its own
//! literal created (scalar array literal: `rt_array_free`; fresh string:
//! `Drop`; nested class literal: `rt_free`) before its block. Every shape
//! where the value may be held elsewhere must free the block only.
//! `val p = T.make(..)` / `val p = q.twin()` release like a free-function
//! factory. The runtime effect is pinned by
//! test/01_unit/compiler_core/interpreter/jit_heap_field_object_release_spec.spl.

use crate::hir;
use crate::mir::lower::{lower_to_mir, lower_to_mir_jit};
use crate::mir::{CallTarget, MirInst, MirModule};
use crate::hir::TypeId;
use simple_parser::Parser;

const PRELUDE: &str = "class Pt:
    x: i64
    y: i64

    static fn make(i: i64) -> Pt:
        Pt(x: i, y: 1)

    static fn make_local(i: i64) -> Pt:
        var p = Pt(x: i, y: 0)
        p.y = p.x + 1
        p

    static fn via(i: i64) -> Pt:
        Pt.make(i)

    static fn cached(i: i64) -> Pt:
        g_last

    static fn registered(i: i64) -> Pt:
        val p = Pt(x: i, y: 3)
        g_kept.push(p)
        p

    static fn to_pt(i: i64) -> Pt:
        Pt(x: i, y: 1)

    fn sum() -> i64:
        self.x + self.y

    fn twin() -> Pt:
        Pt(x: self.x, y: self.y + 1)

    fn span() -> i64:
        val t = self.twin()
        t.x + t.y

    fn ident() -> Pt:
        self

    fn kept_twin() -> Pt:
        val t = Pt(x: self.x, y: 4)
        g_kept.push(t)
        t

    fn wrap() -> Outer:
        Outer(inner: self, n: 1)

    fn keep():
        g_kept.push(self)

    fn clone() -> Pt:
        Pt(x: self.x, y: self.y)

struct V:
    a: i64
    b: i64

class Bag:
    items: [i64]
    n: i64

class Named:
    name: text
    n: i64

class Outer:
    inner: Pt
    n: i64

class Deep:
    bag: Bag
    label: text
    n: i64

class HoldV:
    v: V
    n: i64

class Pts:
    all: [Pt]
    n: i64

trait Area:
    fn area() -> i64
    fn dup() -> Sq

class Sq:
    s: i64

impl Area for Sq:
    fn area() -> i64:
        self.s * self.s

    fn dup() -> Sq:
        Sq(s: self.s)

var g_kept: [Pt] = []
var g_last: Pt = Pt(x: 0, y: 0)
var g_items: [i64] = [0]
var g_name: text = \"none\"
var g_sq: [Sq] = []

fn keep_items(a: [i64]):
    g_items = a

fn keep_name(t: text):
    g_name = t

fn keep_sq(s: Sq):
    g_sq.push(s)

fn bag_n(b: Bag) -> i64:
    b.n

fn park_items(b: Bag) -> i64:
    g_items = b.items
    b.n

fn take(p: Pt) -> i64:
    p.x

";

fn lower(body: &str, jit: bool) -> MirModule {
    let source = format!("{PRELUDE}{body}");
    let mut parser = Parser::new(&source);
    let ast = parser.parse().expect("parse failed");
    let hir_module = hir::lower(&ast).expect("hir lower failed");
    if jit {
        lower_to_mir_jit(&hir_module)
    } else {
        lower_to_mir(&hir_module)
    }
    .expect("mir lower failed")
}

/// (block frees, array frees, string drops) in `function`.
fn counts_in(mir: &MirModule, function: &str) -> (usize, usize, usize) {
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} not found"));
    let insts = || f.blocks.iter().flat_map(|b| &b.instructions);
    let calls = |name: &str| {
        insts()
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name)))
            .count()
    };
    let drops = insts()
        .filter(|i| matches!(i, MirInst::Drop { ty, .. } if *ty == TypeId::STRING))
        .count();
    (calls("rt_free"), calls("rt_array_free"), drops)
}

/// `body` is the loop body of `fn f`, already indented by 8 spaces.
fn loop_fn(body: &str) -> String {
    format!("fn f(n: i64, xs: [i64], s: text) -> i64:\n    var i = 0\n    var acc = 0\n    var keep: [Pt] = []\n    while i < n:\n{body}        i = i + 1\n    acc + keep.len()\n")
}

fn jit(body: &str) -> (usize, usize, usize) {
    counts_in(&lower(&loop_fn(body), true), "f")
}

// ---- heap fields: released -------------------------------------------------

#[test]
fn array_field_is_freed_with_the_block() {
    assert_eq!(jit("        val b = Bag(items: [i, 2, 3], n: 1)\n        acc = acc + b.n + b.items[0] + b.items.len()\n"), (1, 1, 0));
}

#[test]
fn array_repeat_field_is_freed() {
    assert_eq!(jit("        val b = Bag(items: [0; 8], n: 1)\n        acc = acc + b.n + b.items[1]\n"), (1, 1, 0));
}

#[test]
fn fresh_string_field_is_dropped() {
    // The interpolation itself drops one intermediate piece; the owned
    // field adds exactly one more drop than the kept shape.
    let owned = jit("        val b = Named(name: \"n{i}\", n: 1)\n        acc = acc + b.n + b.name.len()\n");
    let kept = jit("        val b = Named(name: \"n{i}\", n: 1)\n        g_name = b.name\n        acc = acc + b.n\n");
    assert_eq!((owned.0, owned.1), (1, 0));
    assert_eq!((kept.0, kept.1), (1, 0));
    assert_eq!(owned.2, kept.2 + 1);
}

#[test]
fn nested_class_literal_is_freed() {
    assert_eq!(jit("        val o = Outer(inner: Pt(x: i, y: 1), n: 1)\n        acc = acc + o.n + o.inner.x\n"), (2, 0, 0));
}

#[test]
fn two_level_literal_frees_every_owned_value() {
    // Deep block, Bag block, Bag.items, Deep.label (plus the one drop of
    // the interpolation's own intermediate piece).
    assert_eq!(
        jit("        val d = Deep(bag: Bag(items: [i, 1], n: 2), label: \"d{i}\", n: 3)\n        acc = acc + d.n + d.bag.n + d.bag.items[1]\n"),
        (2, 1, 2)
    );
}

#[test]
fn scalar_element_store_keeps_the_field_owned() {
    assert_eq!(jit("        var b = Bag(items: [i, 2, 3], n: 1)\n        b.items[0] = 9\n        acc = acc + b.items[0]\n"), (1, 1, 0));
}

#[test]
fn scalar_field_store_keeps_other_fields_owned() {
    assert_eq!(jit("        var b = Bag(items: [i, 2, 3], n: 1)\n        b.n = 4\n        acc = acc + b.n\n"), (1, 1, 0));
}

#[test]
fn continue_edge_frees_the_field_too() {
    assert_eq!(
        jit("        val b = Bag(items: [i, 2, 3], n: 1)\n        if b.n > 3:\n            i = i + 1\n            continue\n        acc = acc + b.items[0]\n"),
        (2, 2, 0)
    );
}

// ---- heap fields: kept (block only) ----------------------------------------

#[test]
fn field_value_stored_to_a_global_is_kept() {
    assert_eq!(jit("        val b = Bag(items: [i, 2, 3], n: 1)\n        g_items = b.items\n        acc = acc + b.n\n"), (1, 0, 0));
}

#[test]
fn field_value_bound_to_a_local_is_kept() {
    let (blocks, arrays, _) = jit("        val b = Bag(items: [i, 2, 3], n: 1)\n        val a = b.items\n        acc = acc + b.n + a[0]\n");
    // `a` is a private copy with its own release; the field is not freed.
    assert_eq!(blocks, 1);
    assert!(arrays <= 1, "the field value itself must not be freed");
}

#[test]
fn field_value_passed_to_a_call_is_kept() {
    assert_eq!(jit("        val b = Bag(items: [i, 2, 3], n: 1)\n        acc = acc + b.n + xs.len()\n        keep_items(b.items)\n").1, 0);
}

#[test]
fn field_from_a_parameter_is_kept() {
    assert_eq!(jit("        val b = Bag(items: xs, n: 1)\n        acc = acc + b.n + b.items[0]\n"), (1, 0, 0));
}

#[test]
fn field_from_a_local_array_is_kept() {
    let (blocks, _, _) = jit("        val src = [i, 2, 3]\n        val b = Bag(items: src, n: 1)\n        acc = acc + b.n + b.items[0]\n");
    assert_eq!(blocks, 1);
    let mir = lower(&loop_fn("        val src = [i, 2, 3]\n        val b = Bag(items: src, n: 1)\n        acc = acc + b.n + b.items[0]\n"), true);
    assert!(counts_in(&mir, "f").1 <= 1, "at most the one release of `src` itself");
}

#[test]
fn string_literal_field_is_kept() {
    assert_eq!(jit("        val b = Named(name: \"const\", n: 1)\n        acc = acc + b.n + b.name.len()\n"), (1, 0, 0));
}

#[test]
fn string_parameter_field_is_kept() {
    assert_eq!(jit("        val b = Named(name: s, n: 1)\n        acc = acc + b.n + b.name.len()\n"), (1, 0, 0));
}

#[test]
fn interpolated_string_field_read_is_kept() {
    let kept = jit("        val b = Named(name: \"n{i}\", n: 1)\n        g_name = b.name\n        acc = acc + b.n\n");
    let passed = jit("        val b = Named(name: \"n{i}\", n: 1)\n        keep_name(b.name)\n        acc = acc + b.n\n");
    assert_eq!(kept, passed);
}

#[test]
fn nested_instance_stored_to_a_global_is_kept() {
    assert_eq!(jit("        val o = Outer(inner: Pt(x: i, y: 1), n: 1)\n        g_last = o.inner\n        acc = acc + o.n\n"), (1, 0, 0));
}

#[test]
fn nested_instance_used_as_receiver_is_kept() {
    assert_eq!(jit("        val o = Outer(inner: Pt(x: i, y: 1), n: 1)\n        acc = acc + o.n + o.inner.sum()\n"), (1, 0, 0));
}

#[test]
fn nested_instance_from_a_factory_is_kept() {
    assert_eq!(jit("        val o = Outer(inner: Pt.make(i), n: 1)\n        acc = acc + o.n + o.inner.x\n"), (1, 0, 0));
}

#[test]
fn lent_instance_keeps_a_field_only_its_callee_holds() {
    // Fix 6: `bag_n` reads a scalar field only, so the array is freed with
    // the block. `park_items` stores the field value: block only.
    assert_eq!(jit("        val b = Bag(items: [i, 2, 3], n: 1)\n        acc = acc + bag_n(b)\n"), (1, 1, 0));
    assert_eq!(jit("        val b = Bag(items: [i, 2, 3], n: 1)\n        acc = acc + park_items(b)\n"), (1, 0, 0));
}

#[test]
fn replaced_field_is_kept() {
    // The store itself frees the replaced literal buffer (the older
    // `field_release_structs` rule); the block end frees no array.
    assert_eq!(jit("        var b = Bag(items: [i, 2, 3], n: 1)\n        b.items = xs\n        acc = acc + b.items[0]\n").1, 1);
    assert_eq!(jit("        var b = Bag(items: [i, 2, 3], n: 1)\n        b.items = xs\n        b.items = xs\n        acc = acc + b.items[0]\n").1, 2);
}

#[test]
fn value_struct_field_is_not_freed() {
    // A value struct is copied into the field; only the block is released.
    assert_eq!(jit("        val h = HoldV(v: V(a: i, b: 1), n: 1)\n        acc = acc + h.n + h.v.a\n").0, 1);
}

#[test]
fn array_of_objects_field_is_kept() {
    assert_eq!(jit("        val ps = Pts(all: [Pt(x: i, y: 1)], n: 1)\n        acc = acc + ps.n\n"), (1, 0, 0));
}

#[test]
fn for_loop_over_a_field_keeps_it() {
    assert_eq!(jit("        val b = Bag(items: [i, 2, 3], n: 1)\n        for v in b.items:\n            acc = acc + v\n").1, 0);
}

#[test]
fn interpreter_lane_frees_nothing() {
    let mir = lower(&loop_fn("        val b = Bag(items: [i, 2, 3], n: 1)\n        acc = acc + b.n + b.items[0]\n"), false);
    assert_eq!(counts_in(&mir, "f"), (0, 0, 0));
}

// ---- static and method factories -------------------------------------------

#[test]
fn static_factory_result_is_released() {
    assert_eq!(jit("        val p = Pt.make(i)\n        acc = acc + p.x + p.y\n").0, 1);
}

#[test]
fn static_factory_returning_a_local_is_released() {
    assert_eq!(jit("        val p = Pt.make_local(i)\n        acc = acc + p.sum()\n").0, 1);
}

#[test]
fn static_factory_through_a_static_factory_is_released() {
    assert_eq!(jit("        val p = Pt.via(i)\n        acc = acc + p.x\n").0, 1);
}

#[test]
fn method_factory_result_is_released() {
    assert_eq!(jit("        val p = g_last.twin()\n        acc = acc + p.x + p.y\n").0, 1);
}

#[test]
fn method_factory_on_a_released_receiver_releases_both() {
    assert_eq!(jit("        val q = Pt(x: i, y: 1)\n        val p = q.twin()\n        acc = acc + p.x + p.y\n").0, 2);
}

#[test]
fn method_factory_on_self_is_released() {
    let mir = lower("fn main():\n    print g_last.span()\n", true);
    assert_eq!(counts_in(&mir, "Pt.span").0, 1);
}

#[test]
fn static_factory_temporary_is_released() {
    assert_eq!(jit("        acc = acc + Pt.make(i).x\n").0, 1);
    assert_eq!(jit("        acc = acc + take(Pt.make(i))\n").0, 1);
}

#[test]
fn caching_static_factory_is_kept() {
    assert_eq!(jit("        val p = Pt.cached(i)\n        acc = acc + p.x\n").0, 0);
}

#[test]
fn registering_static_factory_is_kept() {
    assert_eq!(jit("        val p = Pt.registered(i)\n        acc = acc + p.x\n").0, 0);
}

#[test]
fn method_returning_self_is_kept() {
    assert_eq!(jit("        val p = g_last.ident()\n        acc = acc + p.x\n").0, 0);
}

#[test]
fn method_factory_that_keeps_its_result_is_kept() {
    assert_eq!(jit("        val p = g_last.kept_twin()\n        acc = acc + p.x\n").0, 0);
}

#[test]
fn method_factory_result_holding_its_receiver_frees_one_block() {
    // `wrap` returns a fresh `Outer` holding `self`: the result block is
    // freed, the receiver (kept in an array) and the field are not.
    assert_eq!(jit("        val q = Pt(x: i, y: 1)\n        keep.push(q)\n        val o = q.wrap()\n        acc = acc + o.n + o.inner.y\n").0, 1);
}

#[test]
fn denied_method_names_are_not_factories() {
    // `clone` may bind to a builtin; `to_*` is a codegen conversion suffix.
    assert_eq!(jit("        val p = g_last.clone()\n        acc = acc + p.x\n").0, 0);
    assert_eq!(jit("        val p = Pt.to_pt(i)\n        acc = acc + p.x\n").0, 0);
}

#[test]
fn trait_impl_method_factory_follows_the_dispatch() {
    // A concrete `Sq` receiver binds `Sq.dup` statically: its fresh result
    // is released (the receiver, kept by `keep_sq`, is not). Through a
    // trait-typed receiver the call is virtual and nothing is released.
    assert_eq!(jit("        val s = Sq(s: i)\n        keep_sq(s)\n        val d = s.dup()\n        acc = acc + d.s\n").0, 1);
    let mir = lower("fn via(a: Area) -> i64:\n    val d = a.dup()\n    d.s\n", true);
    assert_eq!(counts_in(&mir, "via").0, 0);
}

#[test]
fn escaping_static_factory_result_is_kept() {
    assert_eq!(jit("        val p = Pt.make(i)\n        keep.push(p)\n        acc = acc + p.x\n").0, 0);
}

#[test]
fn field_value_is_read_through_field_get() {
    // The freed value is exactly what an ordinary field read yields: the
    // `rt_array_free` / `Drop` / nested `rt_free` operand comes from a
    // `FieldGet`, never from a copy or a hand-computed offset.
    let mir = lower(
        &loop_fn("        val d = Deep(bag: Bag(items: [i, 1], n: 2), label: \"d{i}\", n: 3)\n        acc = acc + d.n + d.bag.n + d.bag.items[1]\n"),
        true,
    );
    let f = mir.functions.iter().find(|f| f.name == "f").unwrap();
    let insts: Vec<&MirInst> = f.blocks.iter().flat_map(|b| &b.instructions).collect();
    let from_field_get = |reg: crate::mir::VReg| insts.iter().any(|i| matches!(i, MirInst::FieldGet { dest, .. } if *dest == reg));
    let array_frees: Vec<_> = insts
        .iter()
        .filter_map(|i| match i {
            MirInst::Call { target, args, .. } if target == &CallTarget::from_name("rt_array_free") => Some(args[0]),
            _ => None,
        })
        .collect();
    assert_eq!(array_frees.len(), 1);
    assert!(from_field_get(array_frees[0]));
    assert!(!insts
        .iter()
        .any(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_copy"))));
    // The block frees come last: the nested block after its array, the
    // outer block after everything it owns.
    let pos = |pred: &dyn Fn(&MirInst) -> bool| insts.iter().position(|i| pred(i)).unwrap();
    let last_free = insts
        .iter()
        .rposition(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_free")))
        .unwrap();
    let array_free = pos(&|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_free")));
    let first_free = pos(&|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_free")));
    assert!(array_free < first_free && first_free < last_free);
}

#[test]
fn captured_local_has_no_owned_field_plan() {
    // A local a lambda captures (whole, or through a field read) may be
    // read after the declaring list ends: no field value is ever freed,
    // whatever else the function does with it.
    for body in [
        "        val b = Bag(items: [i, 2, 3], n: 1)\n        val f = \\: b.items[0]\n        acc = acc + f() + b.n\n",
        "        val b = Bag(items: [i, 2, 3], n: 1)\n        val f = \\: b.n\n        acc = acc + f() + b.items[0]\n",
        "        val o = Outer(inner: Pt(x: i, y: 1), n: 1)\n        val f = \\: o.inner.x\n        acc = acc + f() + o.n\n",
    ] {
        let (blocks, arrays, _) = jit(body);
        assert_eq!((blocks, arrays), (0, 0), "captured local must free nothing: {body}");
    }
    let kept = jit("        val b = Named(name: \"n{i}\", n: 1)\n        g_name = b.name\n        acc = acc + b.n\n");
    let captured = jit("        val b = Named(name: \"n{i}\", n: 1)\n        val f = \\: b.name.len()\n        acc = acc + f() + b.n\n");
    assert_eq!(captured.0, 0);
    assert_eq!(captured.2, kept.2, "no string drop beyond the interpolation's own");
}

#[test]
fn empty_concat_field_is_treated_as_fresh() {
    // `s + ""` and `"" + s` count as fresh strings (`is_fresh_string_expr`),
    // so the field is dropped with its instance. This relies on string `+`
    // always allocating; the runtime side is pinned by
    // jit_heap_field_object_release_spec.spl.
    let shared = jit("        val b = Named(name: s, n: 1)\n        acc = acc + b.n + b.name.len()\n");
    let right = jit("        val b = Named(name: s + \"\", n: 1)\n        acc = acc + b.n + b.name.len()\n");
    let left = jit("        val b = Named(name: \"\" + s, n: 1)\n        acc = acc + b.n + b.name.len()\n");
    assert_eq!(shared.2, 0);
    assert_eq!(right.2, 1);
    assert_eq!(left.2, 1);
}
