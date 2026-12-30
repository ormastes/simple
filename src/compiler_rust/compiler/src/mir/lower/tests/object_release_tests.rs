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

    fn adopt(o: Pt):
        g_last = o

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

fn mk(i: i64) -> Pt:
    Pt(x: i, y: 1)

fn mk_local(i: i64) -> Pt:
    var p = Pt(x: i, y: 0)
    p.y = p.sum() + take(p)
    p

fn mk_via(i: i64) -> Pt:
    mk(i)

fn mk_rec(n: i64) -> Pt:
    if n <= 0:
        return Pt(x: 0, y: 0)
    mk_rec(n - 1)

fn mk_branch(i: i64) -> Pt:
    if i > 3:
        return Pt(x: i, y: 2)
    Pt(x: 0, y: i)

fn mk_global(i: i64) -> Pt:
    val p = Pt(x: i, y: 0)
    g_last = p
    p

fn mk_array(i: i64) -> Pt:
    val p = Pt(x: i, y: 0)
    g_kept.push(p)
    p

fn mk_field(i: i64) -> Pt:
    val p = Pt(x: i, y: 0)
    g_box.cell = p
    p

fn mk_cached(i: i64) -> Pt:
    g_last

fn mk_registry(i: i64) -> Pt:
    if g_kept.len() > 0:
        return g_kept[0]
    val p = Pt(x: i, y: 0)
    g_kept.push(p)
    p

fn mk_alias(i: i64) -> Pt:
    val p = Pt(x: i, y: 0)
    val q = p
    q

fn mk_param(p: Pt) -> Pt:
    p

fn mk_stash(i: i64) -> Pt:
    val p = Pt(x: i, y: 0)
    stash(p)
    p

fn mk_keep_method(i: i64) -> Pt:
    val p = Pt(x: i, y: 0)
    p.keep()
    p

fn mk_adopted(i: i64) -> Pt:
    val p = Pt(x: i, y: 0)
    g_last.adopt(p)
    p

fn mk_closure(i: i64) -> Pt:
    val p = Pt(x: i, y: 0)
    val f = \\: p.x
    p

fn mk_rec_cached(n: i64) -> Pt:
    if n <= 0:
        return g_last
    mk_rec_cached(n - 1)

fn mk_from_keeper(i: i64) -> Pt:
    mk_global(i)

fn mk_area(i: i64) -> Area:
    Sq(s: i)

fn mk_v(i: i64) -> V:
    V(a: i, b: 1)

extern fn ext_pt(i: i64) -> Pt

fn mk_ext(i: i64) -> Pt:
    ext_pt(i)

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
    let src = "fn mk_unshared_local(i: i64) -> Pt:\n    val p = Pt(x: i, y: 2)\n    p\n";
    assert_eq!(frees_in(&lower(src, true), "mk_unshared_local"), 0);
}

#[test]
fn keeps_explicitly_returned_local() {
    let src = "fn mk_unshared_local(i: i64) -> Pt:\n    val p = Pt(x: i, y: 2)\n    if i > 3:\n        return p\n    p\n";
    assert_eq!(frees_in(&lower(src, true), "mk_unshared_local"), 0);
}

#[test]
fn keeps_local_bound_to_call_result() {
    // Not a literal: the callee may have retained it.
    let src = "fn mk_unshared_local(i: i64) -> Pt:\n    val p = Pt(x: i, y: 2)\n    g_last = p\n    p\nfn f(n: i64) -> i64:\n    val p = mk_unshared_local(n)\n    p.x\n";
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
fn releases_local_lent_as_method_argument() {
    // `o` of `Pt.plus` only borrows: both the receiver `p` and the method
    // argument `q` are released.
    assert_eq!(
        jit_frees("        val p = Pt(x: i, y: 1)\n        val q = Pt(x: 0, y: 0)\n        acc = acc + p.plus(q)\n"),
        2
    );
}

#[test]
fn releases_local_lent_as_its_own_method_argument() {
    releases("        val p = Pt(x: i, y: 1)\n        acc = acc + p.plus(p)\n");
}

#[test]
fn keeps_method_argument_the_method_stores() {
    // `Pt.adopt` stores its argument in a global.
    keeps("        val q = Pt(x: i, y: 0)\n        g_last.adopt(q)\n");
}

#[test]
fn keeps_method_argument_of_array_receiver() {
    keeps("        val q = Pt(x: i, y: 0)\n        keep.push(q)\n");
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
        &|_| true,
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

// ---- class factories (todo 611): `val p = mk(i)` ---------------------------

#[test]
fn releases_factory_literal_result() {
    releases("        val p = mk(i)\n        acc = acc + p.x + p.y\n");
}

#[test]
fn releases_factory_result_lent_on() {
    releases("        val p = mk(i)\n        acc = acc + p.sum() + take(p)\n");
}

#[test]
fn releases_factory_result_as_method_argument() {
    assert_eq!(
        jit_frees("        val p = Pt(x: i, y: 1)\n        val q = mk(i)\n        acc = acc + p.plus(q)\n"),
        2
    );
}

#[test]
fn releases_result_of_local_bound_factory() {
    releases("        val p = mk_local(i)\n        acc = acc + p.y\n");
}

#[test]
fn releases_result_of_forwarding_factory() {
    releases("        val p = mk_via(i)\n        acc = acc + p.x\n");
}

#[test]
fn releases_result_of_recursive_factory() {
    releases("        val p = mk_rec(i)\n        acc = acc + p.x\n");
}

#[test]
fn releases_result_of_branching_factory() {
    releases("        val p = mk_branch(i)\n        acc = acc + p.y\n");
}

#[test]
fn keeps_factory_result_that_escapes_in_the_caller() {
    keeps("        val p = mk(i)\n        keep.push(p)\n");
    keeps("        val p = mk(i)\n        stash(p)\n");
    keeps("        val p = mk(i)\n        g_last = p\n");
}

#[test]
fn keeps_result_of_escaping_factories() {
    for f in [
        "mk_global",
        "mk_array",
        "mk_field",
        "mk_cached",
        "mk_registry",
        "mk_alias",
        "mk_stash",
        "mk_keep_method",
        "mk_adopted",
        "mk_closure",
        "mk_rec_cached",
        "mk_from_keeper",
        "mk_ext",
    ] {
        assert_eq!(
            jit_frees(&format!("        val p = {f}(i)\n        acc = acc + p.x\n")),
            0,
            "{f} result must not be released"
        );
    }
    keeps("        val q = Pt(x: i, y: 0)\n        val p = mk_param(q)\n        acc = acc + p.x\n");
}

#[test]
fn keeps_trait_typed_factory_result() {
    keeps("        val a = mk_area(i)\n        acc = acc + a.area()\n");
}

#[test]
fn value_struct_factory_released_once() {
    // A value-struct result belongs to the returned-struct release only.
    assert_eq!(jit_frees("        val v = mk_v(i)\n        acc = acc + v.a\n"), 1);
}

#[test]
fn interpreter_lane_never_releases_factory_result() {
    let src = loop_fn("        val p = mk(i)\n        acc = acc + p.x\n");
    assert_eq!(frees_in(&lower(&src, false), "f"), 0);
}

#[test]
fn fresh_object_summary_admits_only_fresh_factories() {
    let src = format!("{PRELUDE}fn f(n: i64) -> i64:\n    n\n");
    let mut parser = Parser::new(&src);
    let ast = parser.parse().expect("parse failed");
    let hir_module = hir::lower(&ast).expect("hir lower failed");
    let registry = &hir_module.types;
    let borrows = crate::mir::lower::object_borrow::compute_object_borrows(
        &hir_module.functions,
        registry,
        &|_| false,
        &|_, _, _| true,
        &|_| true,
    );
    let fresh = crate::mir::lower::object_borrow::compute_fresh_objects(
        &hir_module.functions,
        registry,
        &|name| name == "ext_pt",
        &|_| true,
        &|name, pos, nargs, ty| crate::mir::lower::object_borrow::borrows(&borrows, name, pos, nargs, ty),
        &|_, _, _| true,
    );
    for name in ["mk", "mk_local", "mk_via", "mk_rec", "mk_branch"] {
        assert!(fresh.contains_key(name), "{name} returns a fresh instance");
    }
    for name in [
        "mk_global",
        "mk_array",
        "mk_field",
        "mk_cached",
        "mk_registry",
        "mk_alias",
        "mk_param",
        "mk_stash",
        "mk_keep_method",
        "mk_adopted",
        "mk_closure",
        "mk_rec_cached",
        "mk_from_keeper",
        "mk_area",
        "mk_ext",
        "ext_pt",
    ] {
        assert!(!fresh.contains_key(name), "{name} must not be summarized fresh");
    }
}

// ---- unbound temporaries (todo 611): `Pt(..).x`, `take(mk(i))` -------------
//
// A class literal or fresh-factory result consumed by a field read or a
// borrowing call, and bound nowhere, is freed right after that consumer
// (`object_borrow::compute_temp_object_releases`, confirmed at lowering).

#[test]
fn releases_temporary_field_read() {
    releases("        acc = acc + Pt(x: i, y: 1).x\n");
    releases("        acc = acc + mk(i).y\n");
}

#[test]
fn releases_temporary_borrowing_receiver() {
    releases("        acc = acc + Pt(x: i, y: 1).sum()\n");
    releases("        acc = acc + mk(i).twice()\n");
}

#[test]
fn releases_temporary_borrowed_argument() {
    releases("        acc = acc + take(Pt(x: i, y: 1))\n");
    releases("        acc = acc + take(mk(i))\n");
    releases("        acc = acc + g_last.plus(Pt(x: i, y: 1))\n");
}

#[test]
fn releases_temporary_receiver_and_argument() {
    assert_eq!(jit_frees("        acc = acc + Pt(x: i, y: 1).plus(mk(i))\n"), 2);
}

#[test]
fn releases_discarded_factory_call() {
    releases("        mk(i)\n        acc = acc + 1\n");
}

#[test]
fn releases_only_the_outer_temporary_of_a_field_chain() {
    // `mk(i)` is stored into the Box2 literal's field: only the Box2 block dies.
    releases("        acc = acc + Box2(cell: mk(i), tag: 0).cell.x\n");
}

#[test]
fn releases_temporary_read_in_interpolation() {
    releases("        val s = \"{Pt(x: i, y: 1).x}\"\n        acc = acc + s.len()\n");
}

#[test]
fn keeps_temporary_that_escapes() {
    for body in [
        "        acc = acc + 1\n        stash(Pt(x: i, y: 1))\n",
        "        keep.push(Pt(x: i, y: 1))\n",
        "        keep.push(mk(i))\n",
        "        g_last = Pt(x: i, y: 1)\n",
        "        g_last = mk(i)\n",
        "        g_box.cell = Pt(x: i, y: 1)\n",
        "        Pt(x: i, y: 1).keep()\n",
        "        Pt(x: i, y: 1).park()\n",
        "        g_last.adopt(Pt(x: i, y: 1))\n",
        "        acc = acc + Pt(x: i, y: 1).ident().sum()\n",
        "        acc = acc + mk(i).ident().x\n",
        "        acc = acc + mk_param(Pt(x: i, y: 1)).x\n",
        "        acc = acc + mk_global(i).x\n",
        "        acc = acc + mk_cached(i).x\n",
        "        acc = acc + via_trait(Sq(s: i))\n",
        "        acc = acc + Pt(x: i, y: 1).scoped()\n",
        "        val f = Pt(x: i, y: 1).later()\n        acc = acc + f()\n",
        "        val s = \"{Pt(x: i, y: 1)}\"\n        acc = acc + s.len()\n",
        "        acc = acc + take2(Box2(cell: Pt(x: i, y: 0), tag: 0), Pt(x: i, y: 1))\n",
    ] {
        let frees = jit_frees(body);
        // `take2` keeps its Box2 argument but borrows `q`: that one temporary dies.
        let want = usize::from(body.contains("take2"));
        assert_eq!(frees, want, "temporary must not be released:\n{body}");
    }
}

#[test]
fn keeps_returned_temporary() {
    let src = "fn g(i: i64) -> Pt:\n    Pt(x: i, y: 1)\n\nfn h(i: i64) -> Pt:\n    mk(i)\n";
    let mir = lower(src, true);
    assert_eq!(frees_in(&mir, "g"), 0);
    assert_eq!(frees_in(&mir, "h"), 0);
}

#[test]
fn keeps_tail_factory_call_value() {
    // The tail expression statement is the function's value, not discarded.
    let src = "fn g(i: i64) -> Pt:\n    val n = i + 1\n    mk(n)\n";
    assert_eq!(frees_in(&lower(src, true), "g"), 0);
}

#[test]
fn interpreter_lane_never_releases_temporaries() {
    let src = loop_fn("        acc = acc + Pt(x: i, y: 1).x + take(mk(i)) + mk(i).sum()\n");
    assert_eq!(frees_in(&lower(&src, false), "f"), 0);
}

// ---- module-init: a loop inside a global initializer ----------------------

#[test]
fn releases_object_local_in_module_init_loop() {
    let src = "val H = if true:\n    var s = 0\n    var k = 0\n    while k < 10:\n        val p = Pt(x: k, y: 1)\n        s = s + p.x\n        k = k + 1\n    s\nelse:\n    0\n\nfn main():\n    print H\n";
    let mir = lower(src, true);
    let init: usize = mir
        .functions
        .iter()
        .filter(|f| f.name.starts_with("__module_init") || f.name.starts_with("__dyninit_part_"))
        .map(|f| frees_in(&mir, &f.name))
        .sum();
    assert_eq!(init, 1, "the loop-local instance is released once per iteration");
}

#[test]
fn keeps_module_init_local_that_reaches_a_global() {
    let src = "val H = if true:\n    var k = 0\n    while k < 10:\n        val p = Pt(x: k, y: 1)\n        g_last = p\n        k = k + 1\n    k\nelse:\n    0\n\nfn main():\n    print H\n";
    let mir = lower(src, true);
    let init: usize = mir
        .functions
        .iter()
        .filter(|f| f.name.starts_with("__module_init") || f.name.starts_with("__dyninit_part_"))
        .map(|f| frees_in(&mir, &f.name))
        .sum();
    assert_eq!(init, 0, "an instance stored into a global is never released");
}

#[test]
fn keeps_module_init_array_local() {
    // Only object locals are admitted in module init; arrays keep the gate.
    let src = "val H = if true:\n    var s = 0\n    var k = 0\n    while k < 10:\n        val a = [k, 1]\n        s = s + a[0]\n        k = k + 1\n    s\nelse:\n    0\n\nfn main():\n    print H\n";
    let mir = lower(src, true);
    let frees: usize = mir
        .functions
        .iter()
        .filter(|f| f.name.starts_with("__module_init") || f.name.starts_with("__dyninit_part_"))
        .flat_map(|f| f.blocks.iter().flat_map(|b| &b.instructions))
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_free")))
        .count();
    assert_eq!(frees, 0);
}

// ---- todo 1149: ownership decided at creation ---------------------------------

/// Blocks reachable from the then-edge of a `Branch` on the
/// `rt_object_unscoped` answer (loaded from its `$obj_unscoped_*` companion),
/// stopping at that branch's join. Every released object block must be in it:
/// a transient scope ended between creation and release already freed the
/// block, so an unguarded `rt_free` is a double free.
fn guarded_blocks(f: &crate::mir::MirFunction) -> std::collections::HashSet<crate::mir::BlockId> {
    use crate::mir::Terminator;
    use std::collections::{HashMap, HashSet};
    let nparams = crate::codegen::shared::implicit_local_param_slots(f) + f.params.len();
    let companion = |l: usize| l >= nparams && f.locals[l - nparams].name.starts_with("$obj_unscoped_");
    let mut addr_local: HashMap<crate::mir::VReg, usize> = HashMap::new();
    let mut loaded: HashMap<crate::mir::VReg, usize> = HashMap::new();
    let mut eq_of: HashMap<crate::mir::VReg, crate::mir::VReg> = HashMap::new();
    for inst in f.blocks.iter().flat_map(|b| &b.instructions) {
        match inst {
            MirInst::LocalAddr { dest, local_index } => {
                addr_local.insert(*dest, *local_index);
            }
            MirInst::Load { dest, addr, .. } => {
                if let Some(&l) = addr_local.get(addr) {
                    loaded.insert(*dest, l);
                }
            }
            MirInst::BinOp { dest, left, .. } => {
                eq_of.insert(*dest, *left);
            }
            // The guard compares `rt_object_release_ok(token)`, not the token.
            MirInst::Call {
                dest: Some(dest),
                target,
                args,
            } if target.name() == "rt_object_release_ok" => {
                if let Some(&l) = args.first().and_then(|a| loaded.get(a)) {
                    loaded.insert(*dest, l);
                }
            }
            _ => {}
        }
    }
    let by_id: HashMap<_, _> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut out = HashSet::new();
    for b in &f.blocks {
        let Terminator::Branch {
            cond,
            then_block,
            else_block,
        } = &b.terminator
        else {
            continue;
        };
        let is_guard = eq_of
            .get(cond)
            .and_then(|v| loaded.get(v))
            .is_some_and(|&l| companion(l));
        if !is_guard {
            continue;
        }
        let mut stack = vec![*then_block];
        while let Some(id) = stack.pop() {
            if id == *else_block || !out.insert(id) {
                continue;
            }
            if let Some(blk) = by_id.get(&id) {
                match &blk.terminator {
                    Terminator::Jump(t) => stack.push(*t),
                    Terminator::Branch {
                        then_block, else_block, ..
                    } => {
                        stack.push(*then_block);
                        stack.push(*else_block);
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

#[track_caller]
fn assert_frees_guarded(mir: &MirModule, function: &str, want_frees: usize) {
    let f = mir.functions.iter().find(|f| f.name == function).expect("function");
    let queries = f
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_object_unscoped"))
        .count();
    // Two released locals: `keep` (a fresh `[Pt]` array literal) and the object.
    assert_eq!(
        queries, 2,
        "ownership asked once per released local, right after its Let:\n{:#?}",
        f.blocks
    );
    let guarded = guarded_blocks(f);
    let mut frees = 0;
    for b in &f.blocks {
        for i in &b.instructions {
            if matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_free")) {
                frees += 1;
                assert!(
                    guarded.contains(&b.id),
                    "rt_free in {:?} is not behind the unscoped guard",
                    b.id
                );
            }
        }
    }
    assert_eq!(frees, want_frees, "{:#?}", f.blocks);
}

#[test]
fn block_end_object_release_is_guarded_by_creation_ownership() {
    let src = loop_fn("        val p = Pt(x: i, y: 1)\n        acc = acc + p.x + p.y\n");
    assert_frees_guarded(&lower(&src, true), "f", 1);
}

#[test]
fn returned_struct_release_is_guarded_by_creation_ownership() {
    // Interpreter lane: the returned-struct release (b) of a fresh call.
    let src = loop_fn("        val v = mk_v(i)\n        acc = acc + v.a + v.b\n");
    assert_frees_guarded(&lower(&src, false), "f", 1);
}

#[test]
fn object_token_slots_follow_lambda_parameter_slots() {
    let body = loop_fn("        val p = Pt(x: i, y: 1)\n        val add = \\v: v + 1\n        acc = acc + p.x + add(i)\n");
    let module = lower(&body, true);
    let f = module.functions.iter().find(|f| f.name == "f").unwrap();
    let first_local = crate::codegen::shared::implicit_local_param_slots(f) + f.params.len();
    let tokens: Vec<_> = f.locals.iter().enumerate()
        .filter(|(_, slot)| slot.name.starts_with("$obj_unscoped_"))
        .map(|(i, _)| first_local + i)
        .collect();
    let params: Vec<_> = f.blocks.iter().flat_map(|b| &b.instructions)
        .filter_map(|inst| match inst {
            MirInst::ClosureCreate { lambda_params, .. } => Some(lambda_params),
            _ => None,
        })
        .flatten()
        .map(|p| p.local_index)
        .collect();
    assert!(!tokens.is_empty());
    let last_param = params.into_iter().max().expect("lambda parameter");
    assert!(tokens.into_iter().all(|slot| slot > last_param));
}

#[test]
fn wave6_p2_unparameterized_wrapper_err_gating_and_float_some_consistency() {
    use crate::hir::{HirExpr, HirExprKind, HirType, TypeId, TypeRegistry};
    use crate::mir::lower::lowering_core::{MirLowerer, WrappedConfirmProof};
    use crate::mir::lower::returned_struct_free::is_direct_float_some;

    let mut registry = TypeRegistry::new();
    let memo_ty = registry.register_named(
        "Memo".to_string(),
        HirType::Struct {
            name: "Memo".to_string(),
            fields: vec![("v".to_string(), TypeId::I64)],
            has_snapshot: false,
            generic_params: Vec::new(),
            is_generic_template: false,
            type_bindings: Default::default(),
        },
    );
    let opt_unparam = registry.register(HirType::Enum {
        name: "Option".to_string(),
        variants: vec![
            ("Some".to_string(), Some(vec![TypeId::ANY])),
            ("None".to_string(), None),
        ],
        generic_params: vec!["T".to_string()],
        is_generic_template: false,
        type_bindings: std::collections::HashMap::from([("T".to_string(), TypeId::ANY)]),
    });
    let res_unparam = registry.register(HirType::Enum {
        name: "Result".to_string(),
        variants: vec![
            ("Ok".to_string(), Some(vec![TypeId::ANY])),
            ("Err".to_string(), Some(vec![TypeId::ANY])),
        ],
        generic_params: vec!["T".to_string(), "E".to_string()],
        is_generic_template: false,
        type_bindings: std::collections::HashMap::from([
            ("T".to_string(), TypeId::ANY),
            ("E".to_string(), TypeId::ANY),
        ]),
    });
    let opt_i64 = registry.register(HirType::Enum {
        name: "Option".to_string(),
        variants: vec![
            ("Some".to_string(), Some(vec![TypeId::I64])),
            ("None".to_string(), None),
        ],
        generic_params: vec!["T".to_string()],
        is_generic_template: false,
        type_bindings: std::collections::HashMap::from([("T".to_string(), TypeId::I64)]),
    });
    let res_i64_text = registry.register(HirType::Enum {
        name: "Result".to_string(),
        variants: vec![
            ("Ok".to_string(), Some(vec![TypeId::I64])),
            ("Err".to_string(), Some(vec![TypeId::STRING])),
        ],
        generic_params: vec!["T".to_string(), "E".to_string()],
        is_generic_template: false,
        type_bindings: std::collections::HashMap::from([
            ("T".to_string(), TypeId::I64),
            ("E".to_string(), TypeId::STRING),
        ]),
    });
    let res_memo_i64 = registry.register(HirType::Enum {
        name: "Result".to_string(),
        variants: vec![
            ("Ok".to_string(), Some(vec![memo_ty])),
            ("Err".to_string(), Some(vec![TypeId::I64])),
        ],
        generic_params: vec!["T".to_string(), "E".to_string()],
        is_generic_template: false,
        type_bindings: std::collections::HashMap::from([
            ("T".to_string(), memo_ty),
            ("E".to_string(), TypeId::I64),
        ]),
    });
    let res_memo_text = registry.register(HirType::Enum {
        name: "Result".to_string(),
        variants: vec![
            ("Ok".to_string(), Some(vec![memo_ty])),
            ("Err".to_string(), Some(vec![TypeId::STRING])),
        ],
        generic_params: vec!["T".to_string(), "E".to_string()],
        is_generic_template: false,
        type_bindings: std::collections::HashMap::from([
            ("T".to_string(), memo_ty),
            ("E".to_string(), TypeId::STRING),
        ]),
    });

    let mut type_value_kinds = std::collections::HashMap::new();
    type_value_kinds.insert("Memo".to_string(), true);

    let mut lowerer = MirLowerer::new().with_type_registry(&registry);
    lowerer.type_value_kinds = type_value_kinds;

    assert!(lowerer.is_unparameterized_builtin_wrapper(opt_unparam, "Option"));
    assert!(lowerer.is_unparameterized_builtin_wrapper(res_unparam, "Result"));
    assert!(!lowerer.is_unparameterized_builtin_wrapper(opt_i64, "Option"));
    assert!(!lowerer.is_unparameterized_builtin_wrapper(res_i64_text, "Result"));
    assert!(!lowerer.is_unparameterized_builtin_wrapper(res_memo_i64, "Result"));
    assert!(!lowerer.is_unparameterized_builtin_wrapper(res_memo_text, "Result"));

    let ok_proof = WrappedConfirmProof::PolymorphicResult {
        payload: memo_ty,
        requires_err_gated: false,
    };
    let text_err_proof = WrappedConfirmProof::PolymorphicResultErr { scalar_err: false };
    let scalar_err_proof = WrappedConfirmProof::PolymorphicResultErr { scalar_err: true };

    let merged_text = lowerer
        .merge_wrapped_confirm_proof(ok_proof, text_err_proof)
        .expect("Ok + Err(text) merges");
    assert!(!lowerer.wrapped_proof_matches_slot(merged_text, res_memo_i64, true));
    assert!(lowerer.wrapped_proof_matches_slot(merged_text, res_memo_text, true));
    assert!(!lowerer.wrapped_proof_matches_slot(merged_text, res_i64_text, true));

    let merged_scalar = lowerer
        .merge_wrapped_confirm_proof(ok_proof, scalar_err_proof)
        .expect("Ok + Err(i64) merges");
    assert!(lowerer.wrapped_proof_matches_slot(merged_scalar, res_memo_i64, true));
    assert!(lowerer.wrapped_proof_matches_slot(merged_scalar, res_memo_text, true));

    for ctor_name in ["Some", "Option.Some", "Option::Some", "Option.some", "Option::some"] {
        let expr = HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(HirExpr {
                    kind: HirExprKind::Global(ctor_name.to_string()),
                    ty: TypeId::ANY,
                }),
                args: vec![HirExpr {
                    kind: HirExprKind::Float(1.5),
                    ty: TypeId::F64,
                }],
            },
            ty: TypeId::ANY,
        };
        assert!(is_direct_float_some(&expr), "{ctor_name} must match is_direct_float_some");
    }
}

#[test]
fn wave7_coalesce_if_val_match_and_helper_shadowing_parity() {
    let source = r#"
fn pos_coalesce(c: bool, n: i64) -> i64:
    val opt: Option<i64> = if c:
        Some((1 << 62) + n)
    else:
        None
    val qopt: i64? = if c:
        Some((1 << 62) + n + 1)
    else:
        nil
    (opt ?? 0) + (qopt ?? 0)

fn pos_if_val_and_match(c: bool, n: i64) -> i64:
    var opt: Option<i64> = if c:
        Some((1 << 62) + n)
    else:
        None
    var total: i64 = 0
    if val v = opt:
        opt = None
        total = total + (v - (1 << 62))
    match opt:
        case Some(v):
            total = total + v
        case None:
            total = total + 1
    total

fn neg_untyped_opt(n: i64) -> i64:
    val opt = Some((1 << 62) + n)
    (opt ?? 0) as i64
"#;
    let mir = lower(source, true);
    let count_releases = |mir_mod: &crate::mir::MirModule, name: &str| {
        mir_mod
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, MirInst::Call { target, .. } if target.name() == "rt_option_release_local"))
            .count()
    };
    assert!(count_releases(&mir, "pos_coalesce") >= 2);
    assert!(count_releases(&mir, "pos_if_val_and_match") >= 2);
    assert_eq!(count_releases(&mir, "neg_untyped_opt"), 0);

    for helper_shadow in [
        "fn rt_unwrap_or_self(v: any) -> any:\n    v\n",
        "fn rt_enum_payload(v: any) -> any:\n    v\n",
        "fn rt_enum_id(v: any) -> i64:\n    0\n",
        "fn rt_value_as_bool(v: any) -> bool:\n    false\n",
        "fn rt_value_as_u64(v: any) -> u64:\n    0u64\n",
        "fn rt_option_float_bits(v: any) -> i64:\n    0\n",
    ] {
        let shadowed = format!("{helper_shadow}\n{source}");
        let mir_shadowed = lower(&shadowed, true);
        assert_eq!(
            count_releases(&mir_shadowed, "pos_coalesce"),
            0,
            "shadowed helper must disable scalar_option_releases: {helper_shadow}"
        );
        assert_eq!(
            count_releases(&mir_shadowed, "pos_if_val_and_match"),
            0,
            "shadowed helper must disable scalar_option_releases: {helper_shadow}"
        );
    }
}

#[test]
fn wave8_wrapped_if_val_while_val_match_and_helper_shadowing() {
    let source = r#"
struct Inner:
    v: i64

struct Memo:
    a: i64
    b: i64
    inner: Inner

struct Holder:
    m: Memo

var G_MEMO: Memo = Memo(a: 1, b: 2, inner: Inner(v: 3))
var STASH_MEMO: [Memo] = []
var STASH_HOLDER: [Holder] = []

fn make_memo(n: i64) -> Memo:
    Memo(a: n, b: n + 1, inner: Inner(v: n + 2))

fn take_memo(m: Memo) -> i64:
    STASH_MEMO.push(m)
    m.a

fn pos_if_val_opt(c: bool, n: i64) -> i64:
    var opt: Option<Memo> = if c:
        Some(make_memo(n))
    else:
        None
    var total: i64 = 0
    if val m = opt:
        total = total + m.a + m.b + m.inner.v
    elif val Some(m2) = opt:
        total = total + m2.a
    total

fn pos_while_val_opt(n: i64) -> i64:
    var opt: Option<Memo> = Some(make_memo(n))
    var total: i64 = 0
    while val m = opt:
        total = total + m.a + m.b + m.inner.v
        if m.a > 0:
            opt = Some(make_memo(m.a - 1))
        else:
            opt = None
    total

fn pos_match_opt_and_res(c: bool, n: i64) -> i64:
    var opt: Option<Memo> = None
    opt = Some(make_memo(n))
    var total: i64 = 0
    match opt:
        case Some(m) if m.a > 0:
            total = total + m.a + m.b
        case Some(m):
            total = total + m.a
        case None:
            total = total + 1
    var res: Result<Memo, i64> = if c:
        Ok(make_memo(n))
    else:
        Err(7)
    res = if c:
        Ok(make_memo(n + 1))
    else:
        Err(9)
    total + match res:
        case Ok(m): m.a + m.b + m.inner.v
        case Err(e): e

fn neg_if_val_returns_p(n: i64) -> Memo:
    val opt: Option<Memo> = Some(make_memo(n))
    if val p = opt:
        return p
    G_MEMO

fn neg_if_val_stashes_array_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    if val p = opt:
        STASH_MEMO.push(p)
        return p.a
    0

fn neg_match_stashes_global_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(p):
            G_MEMO = p
            p.a
        case None:
            0

fn neg_match_stashes_struct_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(p):
            STASH_HOLDER.push(Holder(m: p))
            p.a
        case None:
            0

fn neg_if_val_captures_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    if val p = opt:
        val f = \: p.a + p.b
        return f()
    0

fn neg_match_aliases_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(p):
            val q = p
            q.a + q.b
        case None:
            0

fn neg_if_val_passes_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    if val p = opt:
        return take_memo(p)
    0

fn neg_if_var_mutates_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    if var p = opt:
        p = make_memo(n + 5)
        return p.a
    0

fn neg_match_non_scalar_field_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(p):
            val inn = p.inner
            inn.v
        case None:
            0

fn neg_if_val_reassigns_outer_before_read(n: i64) -> i64:
    var opt: Option<Memo> = Some(make_memo(n))
    if val p = opt:
        opt = None
        return p.a
    0
"#;
    let count_calls = |mir_mod: &crate::mir::MirModule, fn_name: &str, target_name: &str| {
        mir_mod
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, MirInst::Call { target, .. } if target.name() == target_name))
            .count()
    };

    for jit_lane in [true, false] {
        let mir = lower(source, jit_lane);
        for pos in ["pos_if_val_opt", "pos_while_val_opt", "pos_match_opt_and_res"] {
            assert!(
                count_calls(&mir, pos, "rt_enum_release_fresh") > 0,
                "{pos} must emit rt_enum_release_fresh (jit_lane={jit_lane})"
            );
            assert!(
                count_calls(&mir, pos, "rt_free") > 0,
                "{pos} must emit rt_free (jit_lane={jit_lane})"
            );
        }
        for neg in [
            "neg_if_val_returns_p",
            "neg_if_val_stashes_array_p",
            "neg_match_stashes_global_p",
            "neg_match_stashes_struct_p",
            "neg_if_val_captures_p",
            "neg_match_aliases_p",
            "neg_if_val_passes_p",
            "neg_if_var_mutates_p",
            "neg_match_non_scalar_field_p",
            "neg_if_val_reassigns_outer_before_read",
        ] {
            assert_eq!(
                count_calls(&mir, neg, "rt_enum_release_fresh"),
                0,
                "{neg} must emit 0 rt_enum_release_fresh (jit_lane={jit_lane})"
            );
            assert_eq!(
                count_calls(&mir, neg, "rt_free"),
                0,
                "{neg} must emit 0 rt_free (jit_lane={jit_lane})"
            );
        }
    }

    for helper_shadow in [
        "fn rt_enum_id(v: any) -> i64:\n    0\n",
        "fn rt_enum_payload(v: any) -> any:\n    v\n",
        "fn rt_unwrap_or_self(v: any) -> any:\n    v\n",
        "fn rt_enum_release_fresh(v: any) -> i64:\n    0\n",
    ] {
        let shadowed = format!("{helper_shadow}\n{source}");
        for jit_lane in [true, false] {
            let mir_shadowed = lower(&shadowed, jit_lane);
            for pos in ["pos_if_val_opt", "pos_while_val_opt", "pos_match_opt_and_res"] {
                assert_eq!(
                    count_calls(&mir_shadowed, pos, "rt_enum_release_fresh"),
                    0,
                    "shadowed helper must disable wrapped release for {pos} (jit_lane={jit_lane}): {helper_shadow}"
                );
                assert_eq!(
                    count_calls(&mir_shadowed, pos, "rt_free"),
                    0,
                    "shadowed helper must disable wrapped rt_free for {pos} (jit_lane={jit_lane}): {helper_shadow}"
                );
            }
        }
    }
}
