//! MIR-shape pins for the S1 block-end release of struct/class locals
//! (`array_move.rs` `obj_init_ok`, bug
//! doc/08_tracking/bug/seed_jit_class_instance_never_freed_2026-12-01.md).
//!
//! On the JIT lane a local whose single `Let` stores a constructor literal
//! of its own struct/class type, and whose every other mention is a field
//! read or write, gets ONE `rt_free` per exit of its declaring list. Every
//! escape shape must emit none. The runtime effect (RSS, kept values) is
//! pinned by test/01_unit/compiler_core/interpreter/jit_block_object_release_spec.spl.

use crate::hir;
use crate::mir::lower::{lower_to_mir, lower_to_mir_jit};
use crate::mir::{CallTarget, MirInst, MirModule};
use simple_parser::Parser;

const PRELUDE: &str = "class Pt:
    x: i64
    y: i64

    fn sum() -> i64:
        self.x + self.y

    fn len() -> i64:
        self.x

    fn keep():
        g_kept.push(self)

    fn twice() -> i64:
        self.sum() * 2 + borrow_y(self)

    fn park():
        g_last = self

    fn ident() -> Pt:
        self

    fn hand():
        stash(self)

    fn scoped() -> i64:
        transient_scope_end() + self.x

    fn plus(o: Pt) -> i64:
        self.x + o.x

    fn attach():
        g_box.cell = self

    fn later() -> fn() -> i64:
        \\: self.x

    fn relay() -> i64:
        self.twice() + self.keep_count()

    fn keep_count() -> i64:
        self.keep()
        1

struct V:
    a: i64
    b: i64

    fn tot() -> i64:
        self.a + self.b

class Named:
    name: text
    n: i64

class Box2:
    cell: Pt
    tag: i64

trait Area:
    fn area() -> i64

class Sq:
    s: i64

impl Area for Sq:
    fn area() -> i64:
        self.s * self.s

var g_kept: [Pt] = []
var g_last: Pt = Pt(x: 0, y: 0)
var g_box: Box2 = Box2(cell: Pt(x: 0, y: 0), tag: 0)

fn take(p: Pt) -> i64:
    p.x

fn borrow_y(p: Pt) -> i64:
    p.y

fn stash(p: Pt):
    g_kept.push(p)

fn via_trait(a: Area) -> i64:
    a.area()

fn transient_scope_end() -> i64:
    0

fn take2(b: Box2, q: Pt) -> i64:
    g_box = b
    q.x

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

fn frees_in(mir: &MirModule, function: &str) -> usize {
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} not found"));
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_free")))
        .count()
}

/// `body` is the loop body of `fn f`, already indented by 8 spaces.
fn loop_fn(body: &str) -> String {
    format!("fn f(n: i64) -> i64:\n    var i = 0\n    var acc = 0\n    var keep: [Pt] = []\n    while i < n:\n{body}        i = i + 1\n    acc + keep.len()\n")
}

fn jit_frees(body: &str) -> usize {
    frees_in(&lower(&loop_fn(body), true), "f")
}

#[track_caller]
fn releases(body: &str) {
    assert_eq!(jit_frees(body), 1, "expected one block-end release");
}

#[track_caller]
fn keeps(body: &str) {
    assert_eq!(jit_frees(body), 0, "must not release");
}

// ---- positive --------------------------------------------------------------

#[test]
fn releases_field_reads() {
    releases("        val p = Pt(x: i, y: 1)\n        acc = acc + p.x + p.y\n");
}

#[test]
fn releases_field_write() {
    releases("        var p = Pt(x: i, y: 0)\n        p.y = 2\n        acc = acc + p.y\n");
}

#[test]
fn releases_text_field_read() {
    releases("        val q = Named(name: \"ab\", n: i)\n        acc = acc + q.name.len() + q.n\n");
}

#[test]
fn releases_trait_implementing_class() {
    releases("        val s = Sq(s: i)\n        acc = acc + s.s\n");
}

#[test]
fn releases_on_continue_edge_too() {
    // One release on the `continue` edge, one at the fall-through.
    assert_eq!(
        jit_frees("        val p = Pt(x: i, y: 1)\n        if p.x > 3:\n            i = i + 1\n            continue\n        acc = acc + p.y\n"),
        2
    );
}

#[test]
fn interpreter_lane_never_releases() {
    let src = loop_fn("        val p = Pt(x: i, y: 1)\n        acc = acc + p.x\n");
    assert_eq!(frees_in(&lower(&src, false), "f"), 0);
}

// ---- negative: every escape keeps the instance ------------------------------

#[test]
fn keeps_pushed_into_array() {
    keeps("        val p = Pt(x: i, y: 1)\n        keep.push(p)\n");
}

#[test]
fn keeps_stored_into_field() {
    keeps("        val p = Pt(x: i, y: 1)\n        var b = Box2(cell: Pt(x: 0, y: 0), tag: i)\n        b.cell = p\n        g_box = b\n");
}

#[test]
fn keeps_stored_into_global() {
    keeps("        val p = Pt(x: i, y: 1)\n        g_last = p\n");
}

#[test]
fn keeps_aliased() {
    keeps("        val p = Pt(x: i, y: 1)\n        val q = p\n        acc = acc + q.x\n");
}

#[test]
fn releases_argument_of_borrowing_function() {
    // Todo 611: `take` only reads `p.x` (object borrow summary).
    releases("        val p = Pt(x: i, y: 1)\n        acc = acc + take(p)\n");
}

#[test]
fn releases_receiver_of_borrowing_method() {
    // Todo 611: `Pt.sum` only reads fields of `self`.
    releases("        val p = Pt(x: i, y: 1)\n        acc = acc + p.sum()\n");
}

#[test]
fn keeps_user_len_method_receiver() {
    // `len` is an allowed array/string read; on a class it is user code
    // that can retain `self`.
    keeps("        val p = Pt(x: i, y: 1)\n        acc = acc + p.len()\n");
}

#[test]
fn keeps_self_registering_method() {
    keeps("        val p = Pt(x: i, y: 1)\n        p.keep()\n");
}

#[test]
fn keeps_captured_by_closure() {
    keeps("        val p = Pt(x: i, y: 1)\n        val g = \\k: k + p.x\n        acc = acc + g(1)\n");
}

#[test]
fn keeps_reassigned_var() {
    keeps("        var p = Pt(x: i, y: 1)\n        p = Pt(x: 0, y: 0)\n        acc = acc + p.x\n");
}

#[test]
fn keeps_returned_local() {
    let src = "fn mk(i: i64) -> Pt:\n    val p = Pt(x: i, y: 2)\n    p\n";
    assert_eq!(frees_in(&lower(src, true), "mk"), 0);
}

#[test]
fn keeps_explicitly_returned_local() {
    let src = "fn mk(i: i64) -> Pt:\n    val p = Pt(x: i, y: 2)\n    if i > 3:\n        return p\n    p\n";
    assert_eq!(frees_in(&lower(src, true), "mk"), 0);
}

#[test]
fn keeps_local_bound_to_call_result() {
    // Not a literal: the callee may have retained it.
    let src = "fn mk(i: i64) -> Pt:\n    val p = Pt(x: i, y: 2)\n    g_last = p\n    p\nfn f(n: i64) -> i64:\n    val p = mk(n)\n    p.x\n";
    assert_eq!(frees_in(&lower(src, true), "f"), 0);
}

#[test]
fn releases_only_the_container_when_the_inner_is_stored() {
    // `b` dies in the iteration and is released; `p` lives on in `b.cell`
    // (now unreachable, never freed): exactly one release, never two.
    releases("        val p = Pt(x: i, y: 1)\n        var b = Box2(cell: Pt(x: 0, y: 0), tag: i)\n        b.cell = p\n        acc = acc + b.tag\n");
}

#[test]
fn keeps_when_a_defer_reads_the_local() {
    // Any `defer` poisons the function's release analysis: the deferred body
    // runs after the block-end release point.
    let src =
        "fn f(n: i64) -> i64:\n    val p = Pt(x: n, y: 1)\n    defer:\n        g_last = Pt(x: p.x, y: 0)\n    p.y\n";
    assert_eq!(frees_in(&lower(src, true), "f"), 0);
}

#[test]
fn keeps_field_taken_by_reference() {
    keeps("        val p = Pt(x: i, y: 1)\n        val r = &p.x\n        acc = acc + p.y\n");
}

// ---- todo 611: receivers and arguments lent to a borrowing callee ----------

#[test]
fn releases_receiver_lent_on_through_methods_and_functions() {
    // `twice` passes `self` to `sum` (a method) and `borrow_y` (a function),
    // both of which only borrow it.
    releases("        val p = Pt(x: i, y: 1)\n        acc = acc + p.twice() + take(p) + p.x\n");
}

#[test]
fn releases_receiver_on_continue_edge_too() {
    assert_eq!(
        jit_frees("        val p = Pt(x: i, y: 1)\n        if p.sum() > 3:\n            i = i + 1\n            continue\n        acc = acc + p.sum()\n"),
        2
    );
}

#[test]
fn releases_value_struct_receiver() {
    releases("        val v = V(a: i, b: 1)\n        acc = acc + v.tot()\n");
}

#[test]
fn releases_trait_class_receiver_of_static_impl_method() {
    releases("        val s = Sq(s: i)\n        acc = acc + s.area()\n");
}

#[test]
fn keeps_receiver_of_method_storing_self_in_global() {
    keeps("        val p = Pt(x: i, y: 1)\n        p.park()\n        acc = acc + p.x\n");
}

#[test]
fn keeps_receiver_of_method_storing_self_in_field() {
    keeps("        val p = Pt(x: i, y: 1)\n        p.attach()\n        acc = acc + p.y\n");
}

#[test]
fn keeps_receiver_of_method_returning_self() {
    keeps("        val p = Pt(x: i, y: 1)\n        acc = acc + p.ident().x\n");
}

#[test]
fn keeps_receiver_of_method_passing_self_to_keeping_function() {
    keeps("        val p = Pt(x: i, y: 1)\n        p.hand()\n");
}

#[test]
fn keeps_receiver_of_method_capturing_self() {
    keeps("        val p = Pt(x: i, y: 1)\n        val g = p.later()\n        acc = acc + g()\n");
}

#[test]
fn keeps_receiver_when_a_transitive_callee_escapes() {
    // `relay` -> `keep_count` -> `keep` pushes `self` (fixpoint).
    keeps("        val p = Pt(x: i, y: 1)\n        acc = acc + p.relay()\n");
}

#[test]
fn keeps_argument_of_keeping_function() {
    keeps("        val p = Pt(x: i, y: 1)\n        stash(p)\n");
}

#[test]
fn keeps_argument_of_trait_typed_parameter() {
    keeps("        val s = Sq(s: i)\n        acc = acc + via_trait(s)\n");
}

#[test]
fn keeps_local_lent_as_method_argument() {
    // Only receivers and direct-call arguments are lends: `o` of `Pt.plus`
    // only borrows, but a method argument is not summarized. `p` (the
    // receiver) is released, `q` is not.
    assert_eq!(
        jit_frees("        val p = Pt(x: i, y: 1)\n        val q = Pt(x: 0, y: 0)\n        acc = acc + p.plus(q)\n"),
        1
    );
}

#[test]
fn releases_only_the_borrowed_argument_position() {
    // `take2` stores `b` into a global and only reads `q`.
    assert_eq!(
        jit_frees("        val b = Box2(cell: Pt(x: 0, y: 0), tag: i)\n        val q = Pt(x: i, y: 0)\n        acc = acc + take2(b, q)\n"),
        1
    );
}

#[test]
fn summary_marks_only_borrowing_parameters() {
    let src = format!("{PRELUDE}fn f(n: i64) -> i64:\n    n\n");
    let mut parser = Parser::new(&src);
    let ast = parser.parse().expect("parse failed");
    let hir_module = hir::lower(&ast).expect("hir lower failed");
    let registry = &hir_module.types;
    let summary = crate::mir::lower::object_borrow::compute_object_borrows(
        &hir_module.functions,
        registry,
        &|_| false,
        &|_, _, _| true,
    );
    let borrowed = |name: &str| {
        summary
            .get(name)
            .is_some_and(|p| p.first().is_some_and(Option::is_some))
    };
    for name in ["Pt.sum", "Pt.twice", "take", "borrow_y", "V.tot", "Sq.area"] {
        assert!(borrowed(name), "{name} only borrows its first parameter");
    }
    for name in [
        "Pt.keep",
        "Pt.park",
        "Pt.ident",
        "Pt.hand",
        "Pt.attach",
        "Pt.later",
        "Pt.relay",
        "Pt.keep_count",
        "stash",
        "via_trait",
        "Pt.len",
        "Pt.scoped",
    ] {
        assert!(!borrowed(name), "{name} lets its first parameter escape");
    }
}
