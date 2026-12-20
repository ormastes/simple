//! MIR-shape pins for todo 611 "Fix 6": the field values of a factory-built
//! instance that is lent to its own methods and to borrowing functions
//! (bug doc/08_tracking/bug/seed_jit_class_instance_never_freed_2026-12-01.md).
//!
//! `var e = Eng.create(..)`, `e.clear(i)` (a `me` method), `e.sum()`: the
//! block and the two buffers the factory created are freed at block end.
//! Every shape where a reachable body may hold or replace a field value
//! frees the block only. The runtime effect is pinned by
//! test/01_unit/compiler_core/interpreter/jit_engine_shape_object_release_spec.spl.

use crate::hir;
use crate::hir::TypeId;
use crate::mir::lower::{lower_to_mir, lower_to_mir_jit};
use crate::mir::{CallTarget, MirInst, MirModule};
use simple_parser::Parser;

const PRELUDE: &str = "class Eng:
    buf: [i64]
    aux: [i64]
    w: i64

    static fn create(w: i64) -> Eng:
        Eng(buf: [0; 8], aux: [0; 8], w: w)

    static fn via() -> Eng:
        Eng.create(4)

    static fn create_cleared(w: i64) -> Eng:
        var e = Eng(buf: [0; 8], aux: [0; 8], w: w)
        e.clear(7)
        e

    static fn create_parked(w: i64) -> Eng:
        val e = Eng(buf: [0; 8], aux: [0; 8], w: w)
        g_items = e.buf
        e

    static fn create_then_park(w: i64) -> Eng:
        var e = Eng(buf: [0; 8], aux: [0; 8], w: w)
        e.park()
        e

    static fn create_shared(w: i64) -> Eng:
        Eng(buf: g_items, aux: [0; 8], w: w)

    static fn create_from(xs: [i64]) -> Eng:
        Eng(buf: xs, aux: [0; 8], w: 1)

    static fn create_mixed(w: i64) -> Eng:
        if w > 0:
            return Eng(buf: [0; 8], aux: g_items, w: w)
        Eng(buf: [0; 8], aux: [0; 8], w: w)

    static fn cached() -> Eng:
        g_eng

    me clear(c: i64):
        self.buf[0] = c

    me draw(c: i64):
        self.clear(c)
        self.aux[1] = c

    me set_w(c: i64):
        self.w = c

    fn sum() -> i64:
        self.buf[0] + self.aux[1] + self.w + self.buf.len()

    me park():
        g_items = self.buf

    me park_through():
        self.park()

    fn buffer() -> [i64]:
        self.buf

    me push_out():
        g_rows.push(self.buf)

    me grow():
        self.buf.push(1)

    me replace():
        self.buf = g_items

    me reset():
        self.buf = []

    me take_from(o: Eng):
        self.buf = o.buf

    fn each() -> i64:
        var t = 0
        for x in self.buf:
            t = t + x
        t

    me rec(n: i64):
        if n > 0:
            self.rec(n - 1)
        self.buf[0] = n

    me rec_park(n: i64):
        if n > 0:
            self.rec_park(n - 1)
        g_items = self.aux

    fn hand_out():
        sink(self.buf)

    fn park_alias():
        g_items = g_alias

    me keep_self():
        g_engs.push(self)

struct VEng:
    buf: [i64]
    w: i64

    me set_w(c: i64):
        self.w = c

fn total(e: Eng) -> i64:
    e.buf[0] + e.w

fn total_via(e: Eng) -> i64:
    total(e) + e.sum()

fn sink(a: [i64]):
    g_items = a

fn park_fn(e: Eng) -> i64:
    g_items = e.aux
    e.w

fn mut_fn(mut e: Eng) -> i64:
    e.w

var g_items: [i64] = [0]
var g_alias: [i64] = [0]
var g_rows: [[i64]] = []
var g_eng: Eng = Eng(buf: [1], aux: [2], w: 3)
var g_engs: [Eng] = []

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

/// (block frees, array frees) in `function`.
fn counts_in(mir: &MirModule, function: &str) -> (usize, usize) {
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} not found"));
    let calls = |name: &str| {
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name)))
            .count()
    };
    (calls("rt_free"), calls("rt_array_free"))
}

/// `body` is the loop body of `fn f`, already indented by 8 spaces.
fn loop_fn(body: &str) -> String {
    format!("fn f(n: i64, xs: [i64]) -> i64:\n    var i = 0\n    var acc = 0\n    while i < n:\n{body}        i = i + 1\n    acc\n")
}

fn jit(body: &str) -> (usize, usize) {
    counts_in(&lower(&loop_fn(body), true), "f")
}

const BOTH: (usize, usize) = (1, 2);
const BLOCK_ONLY: (usize, usize) = (1, 0);

// ---- released ---------------------------------------------------------------

#[test]
fn engine_shape_frees_block_and_both_buffers() {
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.clear(i)\n        acc = acc + e.sum()\n"),
        BOTH
    );
}

#[test]
fn me_receiver_alone_releases_the_block() {
    // S-a: a `me` method borrows a class receiver.
    assert_eq!(
        jit("        var e = Eng(buf: xs, aux: xs, w: 1)\n        e.set_w(i)\n        acc = acc + e.w\n"),
        BLOCK_ONLY
    );
}

#[test]
fn never_lent_factory_result_frees_its_buffers() {
    assert_eq!(
        jit("        val e = Eng.create(4)\n        acc = acc + e.buf[0] + e.aux.len()\n"),
        BOTH
    );
}

#[test]
fn lent_to_a_borrowing_function() {
    assert_eq!(
        jit("        val e = Eng.create(4)\n        acc = acc + total(e)\n"),
        BOTH
    );
    assert_eq!(
        jit("        val e = Eng.create(4)\n        acc = acc + total_via(e)\n"),
        BOTH
    );
}

#[test]
fn lent_literal_frees_its_buffers() {
    assert_eq!(
        jit("        var e = Eng(buf: [0; 8], aux: [i, 2], w: 1)\n        e.draw(i)\n        acc = acc + total(e)\n"),
        BOTH
    );
}

#[test]
fn factory_through_factory_and_method_through_method() {
    assert_eq!(
        jit("        var e = Eng.via()\n        e.draw(i)\n        acc = acc + e.sum()\n"),
        BOTH
    );
}

#[test]
fn factory_returning_a_cleared_local() {
    assert_eq!(
        jit("        val e = Eng.create_cleared(4)\n        acc = acc + e.sum()\n"),
        BOTH
    );
}

#[test]
fn recursive_me_method_keeps_the_fields() {
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.rec(3)\n        acc = acc + e.w\n"),
        BOTH
    );
}

#[test]
fn order_is_buffers_then_block() {
    let mir = lower(
        &loop_fn("        var e = Eng.create(4)\n        e.clear(i)\n        acc = acc + e.sum()\n"),
        true,
    );
    let f = mir.functions.iter().find(|f| f.name == "f").unwrap();
    let names: Vec<&str> = f
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter_map(|i| match i {
            MirInst::Call { target, .. } if target.name() == "rt_free" || target.name() == "rt_array_free" => {
                Some(target.name())
            }
            _ => None,
        })
        .collect();
    assert_eq!(names, vec!["rt_array_free", "rt_array_free", "rt_free"]);
}

#[test]
fn factory_body_frees_nothing() {
    let mir = lower(
        &loop_fn("        val e = Eng.create_cleared(4)\n        acc = acc + e.sum()\n"),
        true,
    );
    assert_eq!(counts_in(&mir, "Eng.create_cleared"), (0, 0));
    assert_eq!(counts_in(&mir, "Eng.clear"), (0, 0));
}

// ---- one field kept ----------------------------------------------------------

#[test]
fn me_method_storing_a_field_keeps_that_field() {
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.park()\n        acc = acc + e.w\n"),
        (1, 1)
    );
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.park_through()\n        acc = acc + e.w\n"),
        (1, 1)
    );
}

#[test]
fn method_returning_a_field_keeps_that_field() {
    assert_eq!(
        jit("        val e = Eng.create(4)\n        g_items = e.buffer()\n        acc = acc + e.w\n"),
        (1, 1)
    );
}

#[test]
fn method_pushing_growing_or_iterating_a_field_keeps_it() {
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.push_out()\n        acc = acc + e.w\n"),
        (1, 1)
    );
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.grow()\n        acc = acc + e.w\n"),
        (1, 1)
    );
    assert_eq!(
        jit("        val e = Eng.create(4)\n        acc = acc + e.each()\n"),
        (1, 1)
    );
}

#[test]
fn method_replacing_a_field_keeps_it() {
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.replace()\n        acc = acc + e.w\n"),
        (1, 1)
    );
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.reset()\n        acc = acc + e.w\n"),
        (1, 1)
    );
}

#[test]
fn field_moved_between_instances_is_kept_on_both() {
    let got = jit("        var a = Eng.create(4)\n        var b = Eng.create(5)\n        a.take_from(b)\n        acc = acc + a.w + b.w\n");
    // Two blocks, and only the two `aux` buffers.
    assert_eq!(got, (2, 2));
}

#[test]
fn method_passing_a_field_to_a_call_keeps_it() {
    // The shape of a `shutdown()` that hands its buffer to a release call.
    assert_eq!(
        jit("        val e = Eng.create(4)\n        e.hand_out()\n        acc = acc + e.w\n"),
        (1, 1)
    );
}

#[test]
fn borrowing_function_storing_a_field_keeps_it() {
    assert_eq!(
        jit("        val e = Eng.create(4)\n        acc = acc + park_fn(e)\n"),
        (1, 1)
    );
}

#[test]
fn recursive_method_storing_a_field_keeps_it() {
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.rec_park(2)\n        acc = acc + e.w\n"),
        (1, 1)
    );
}

#[test]
fn caller_holding_a_field_keeps_it() {
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.clear(i)\n        g_items = e.buf\n        acc = acc + e.w\n"),
        (1, 1)
    );
}

#[test]
fn factory_parking_or_sharing_a_field_keeps_it() {
    assert_eq!(
        jit("        val e = Eng.create_parked(4)\n        acc = acc + e.w\n"),
        (1, 1)
    );
    assert_eq!(
        jit("        val e = Eng.create_then_park(4)\n        acc = acc + e.w\n"),
        (1, 1)
    );
    assert_eq!(
        jit("        val e = Eng.create_shared(4)\n        acc = acc + e.w\n"),
        (1, 1)
    );
    assert_eq!(
        jit("        val e = Eng.create_from(xs)\n        acc = acc + e.w\n"),
        (1, 1)
    );
    // One leaf shares `aux`: only `buf` is owned by every result.
    assert_eq!(
        jit("        val e = Eng.create_mixed(i)\n        acc = acc + e.w\n"),
        (1, 1)
    );
}

// ---- nothing of the instance freed --------------------------------------------

#[test]
fn cached_instance_is_kept() {
    assert_eq!(
        jit("        var e = Eng.cached()\n        e.clear(i)\n        acc = acc + e.w\n"),
        (0, 0)
    );
}

#[test]
fn method_keeping_self_is_an_escape() {
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.keep_self()\n        acc = acc + e.w\n"),
        (0, 0)
    );
}

#[test]
fn me_receiver_on_a_value_struct_is_still_an_escape() {
    // S-a admits a mutable `self` for class handles only.
    assert_eq!(
        jit("        var v = VEng(buf: xs, w: 1)\n        v.set_w(i)\n        acc = acc + v.w\n"),
        (0, 0)
    );
}

#[test]
fn mut_parameter_is_still_an_escape() {
    assert_eq!(
        jit("        var e = Eng.create(4)\n        acc = acc + mut_fn(e)\n"),
        (0, 0)
    );
}

#[test]
fn stored_instance_is_kept() {
    assert_eq!(
        jit("        var e = Eng.create(4)\n        e.clear(i)\n        g_engs.push(e)\n"),
        (0, 0)
    );
}

#[test]
fn interpreter_lane_frees_nothing() {
    let mir = lower(
        &loop_fn("        var e = Eng.create(4)\n        e.clear(i)\n        acc = acc + e.sum()\n"),
        false,
    );
    assert_eq!(counts_in(&mir, "f"), (0, 0));
}

// ---- bare receiver-field reads ------------------------------------------------

/// The HIR of `PRELUDE` + `body` with `Eng.park_alias` rewritten to read the
/// field bare: `g_items = buf`. The strict frontend used here rejects a bare
/// field read (`UnknownVariable`), while the lenient one the JIT lane uses
/// leaves it as a `Global` named after the field, so the node is put in by
/// hand.
fn hir_with_bare_field_read(body: &str) -> hir::HirModule {
    let source = format!("{PRELUDE}{body}");
    let mut parser = Parser::new(&source);
    let ast = parser.parse().expect("parse failed");
    let mut module = hir::lower(&ast).expect("hir lower failed");
    let func = module
        .functions
        .iter_mut()
        .find(|f| f.name == "Eng.park_alias")
        .expect("Eng.park_alias");
    let mut rewritten = 0;
    for stmt in &mut func.body {
        if let hir::HirStmt::Assign { value, .. } = stmt {
            if matches!(&value.kind, hir::HirExprKind::Global(name) if name == "g_alias") {
                value.kind = hir::HirExprKind::Global("buf".to_string());
                rewritten += 1;
            }
        }
    }
    assert_eq!(rewritten, 1, "the alias read was not found");
    module
}

fn dirty_fields_of_park_alias(module: &hir::HirModule) -> Vec<usize> {
    let func = module.functions.iter().find(|f| f.name == "Eng.park_alias").unwrap();
    let gates = crate::mir::lower::object_borrow::OwnedFieldGates {
        registry: &module.types,
        class_ok: &|_| true,
    };
    let uses = crate::mir::lower::object_borrow::param_field_uses(func, 0, func.params[0].ty, &gates);
    assert!(!uses.whole);
    let mut removed: Vec<usize> = uses.removed.into_iter().collect();
    removed.sort();
    removed
}

const PARK_ALIAS: &str = "        val e = Eng.create(4)\n        e.park_alias()\n        acc = acc + e.w\n";

#[test]
fn bare_field_read_marks_the_field_dirty() {
    // Control: storing an unrelated global holds no field.
    let source = format!("{PRELUDE}{}", loop_fn(PARK_ALIAS));
    let mut parser = Parser::new(&source);
    let plain = hir::lower(&parser.parse().expect("parse failed")).expect("hir lower failed");
    assert_eq!(dirty_fields_of_park_alias(&plain), Vec::<usize>::new());
    // `g_items = buf`: field 0 (`buf`) is held, `aux` is not.
    let bare = hir_with_bare_field_read(&loop_fn(PARK_ALIAS));
    assert_eq!(dirty_fields_of_park_alias(&bare), vec![0]);
}

#[test]
fn bare_field_read_keeps_that_field_in_the_caller() {
    assert_eq!(jit(PARK_ALIAS), BOTH);
    let bare = hir_with_bare_field_read(&loop_fn(PARK_ALIAS));
    let mir = lower_to_mir_jit(&bare).expect("mir lower failed");
    assert_eq!(counts_in(&mir, "f"), (1, 1));
}
