//! A loop over structs, or a `val m = xs[i]`, with a call in it copies only
//! when the called body, or a body that one calls, may write an element or the
//! list. A call that cannot is as cheap as no call.
//! Bug: doc/08_tracking/bug/db/seed_loop_copies_list_across_harmless_call_2026-12-31.sdn

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
struct In:
    v: i64

struct R:
    n: i64
    i: In

trait Poker:
    me poke_it(h: H) -> i64

class TP with Poker:
    k: i64

    me poke_it(h: H) -> i64:
        h.rs[0].n = 9
        0

class H:
    rs: [R]
    r: R
    n: i64
    names: [i64]
    f: fn(i64) -> i64

    me bump() -> i64:
        self.n = self.n + 1
        self.n

    me bump_twice():
        self.bump()
        self.n = self.n + 1

    me count_down(k: i64) -> i64:
        if k == 0:
            return self.n
        self.names.push(k)
        self.count_down(k - 1)

    fn total() -> i64:
        var t = 0
        for r in self.rs:
            t = t + r.n + r.i.v
        t

    me one(r: R):
        self.n = self.n + r.n

    me all():
        for r in self.rs:
            self.one(r)

    me poke(i: i64, v: i64):
        self.rs[i].n = v

    me poke_deep(k: i64):
        if k == 0:
            self.poke(0, 9)
        else:
            self.poke_other(k - 1)

    me poke_other(k: i64):
        self.poke_deep(k)

    me poke_inner():
        self.rs[0].i.v = 9

    me grow():
        self.rs.push(self.rs[0])

    me replace():
        self.rs = []

    me store():
        self.rs[0] = R(n: 9, i: In(v: 9))

    me call_field() -> i64:
        val g = self.f
        g(1)

    fn give() -> [R]:
        self.rs

fn inc(x: i64) -> i64:
    x + 1

fn poke_free(h: H):
    h.poke(0, 9)

fn count_free(h: H) -> i64:
    h.n = h.n + 1
    h.n

fn poke_any(h):
    h.poke(0, 9)

fn mk() -> H:
    H(rs: [R(n: 1, i: In(v: 1)), R(n: 2, i: In(v: 2)), R(n: 3, i: In(v: 3))], r: R(n: 4, i: In(v: 4)), n: 0, names: [], f: \x: x)

var shared: [i64] = [1]

fn poke_shared(x: i64) -> i64:
    shared[0] = 9
    x

fn cheap_search(xs: [R], h: H, k: i64) -> i64:
    for x in xs:
        if x.n == k:
            return h.bump()
    0

fn cheap_field_list(h: H) -> i64:
    var t = 0
    for m in h.rs:
        h.bump_twice()
        t = t + m.n
    t

fn cheap_let(xs: [R], h: H) -> i64:
    var t = 0
    for i in 0..xs.len():
        val m = xs[i]
        t = t + h.bump() + m.n
    t

fn cheap_let_field(h: H) -> i64:
    val m = h.r
    h.bump_twice()
    m.n

fn cheap_recursion(h: H) -> i64:
    var t = 0
    for m in h.rs:
        t = t + h.count_down(2) + m.n
    t

fn cheap_reader(h: H) -> i64:
    var t = 0
    for m in h.rs:
        t = t + h.total() + m.n
    t

fn cheap_free(h: H, xs: [R]) -> i64:
    var t = 0
    for m in xs:
        t = t + count_free(h) + m.n
    t

fn cheap_map(h: H, ns: [i64]) -> i64:
    var t = 0
    for m in h.rs:
        val y = ns.map(inc)
        t = t + y[0] + m.n
    t

fn copy_later(h: H) -> i64:
    var t = 0
    var i = 0
    for m in h.rs:
        if i == 0:
            h.poke(2, 9)
        t = t * 10 + m.n
        i = i + 1
    t

fn copy_deep(h: H) -> i64:
    var t = 0
    for m in h.rs:
        h.poke_deep(3)
        t = t * 10 + m.n
    t

fn copy_inner(h: H) -> i64:
    var t = 0
    for m in h.rs:
        h.poke_inner()
        t = t * 10 + m.i.v
    t

fn copy_grow(h: H) -> i64:
    var t = 0
    for m in h.rs:
        h.grow()
        t = t * 10 + m.n
    t

fn copy_replace(h: H) -> i64:
    var t = 0
    for m in h.rs:
        h.replace()
        t = t * 10 + m.n
    t

fn copy_store(h: H) -> i64:
    var t = 0
    for m in h.rs:
        h.store()
        t = t * 10 + m.n
    t

fn copy_free(h: H) -> i64:
    var t = 0
    for m in h.rs:
        poke_free(h)
        t = t * 10 + m.n
    t

fn copy_any(h: H) -> i64:
    var t = 0
    for m in h.rs:
        poke_any(h)
        t = t * 10 + m.n
    t

fn copy_trait(h: H, p: Poker) -> i64:
    var t = 0
    for m in h.rs:
        p.poke_it(h)
        t = t * 10 + m.n
    t

fn copy_function_value(h: H) -> i64:
    var t = 0
    for m in h.rs:
        h.call_field()
        t = t * 10 + m.n
    t

fn copy_handed_out(h: H) -> i64:
    var t = 0
    for m in h.rs:
        val q = h.give()
        q[0].n = 9
        t = t * 10 + m.n
    t

fn copy_let(h: H) -> i64:
    val m = h.rs[0]
    h.poke_deep(2)
    m.n

fn copy_map_writer(ns: [i64]) -> i64:
    val y = ns.map(poke_shared)
    ns[0] * 10 + y[0]

fn copy_map_value(ns: [i64], g: fn(i64) -> i64) -> i64:
    val y = ns.map(g)
    ns[0] * 10 + y[0]

fn mapped() -> i64:
    if copy_map_writer(shared) != 11: return 1
    shared = [1]
    if copy_map_value(shared, poke_shared) != 11: return 2
    0

fn main() -> i64:
    if cheap_search(mk().rs, mk(), 2) != 1: return 1
    if cheap_field_list(mk()) != 6: return 2
    if cheap_let(mk().rs, mk()) != 12: return 3
    if cheap_let_field(mk()) != 4: return 4
    if cheap_recursion(mk()) != 6: return 5
    if cheap_reader(mk()) != 42: return 6
    if cheap_free(mk(), mk().rs) != 12: return 7
    if cheap_map(mk(), [1]) != 12: return 9
    val v = mk()
    v.all()
    if v.n != 6: return 8

    if copy_later(mk()) != 123: return 11
    if copy_deep(mk()) != 123: return 12
    if copy_inner(mk()) != 123: return 13
    if copy_grow(mk()) != 123: return 14
    if copy_replace(mk()) != 123: return 15
    if copy_store(mk()) != 123: return 16
    if copy_free(mk()) != 123: return 17
    if copy_any(mk()) != 123: return 18
    if copy_trait(mk(), TP(k: 0)) != 123: return 19
    val h = mk()
    h.f = \x: h.total()
    if copy_function_value(h) != 123: return 20
    if copy_handed_out(mk()) != 123: return 21
    if copy_let(mk()) != 1: return 22
    0
"#;

const CHEAP: &[&str] = &[
    "cheap_search",
    "cheap_field_list",
    "cheap_let",
    "cheap_let_field",
    "cheap_recursion",
    "cheap_reader",
    "cheap_free",
    "cheap_map",
    "H.all",
];

const COPYING_LOOPS: &[&str] = &[
    "copy_later",
    "copy_deep",
    "copy_inner",
    "copy_grow",
    "copy_replace",
    "copy_store",
    "copy_free",
    "copy_any",
    "copy_trait",
    "copy_function_value",
    "copy_handed_out",
];

/// The list parameter may be the global that the mapped function writes.
const COPYING_PARAMETERS: &[&str] = &["copy_map_writer", "copy_map_value"];

fn lower_hir(source: &str) -> hir::HirModule {
    let ast = Parser::new(source).parse().expect("parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    lowerer.lower_module(&ast).expect("HIR")
}

/// (list copies, struct copies) the function makes.
fn copies(m: &mir::MirModule, name: &str) -> (usize, usize) {
    let f = m
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("missing MIR function {name}"));
    let count = |pred: &dyn Fn(&mir::MirInst) -> bool| {
        f.blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|i| pred(i))
            .count()
    };
    (
        count(&|i| matches!(i, mir::MirInst::Call { target, .. } if target.name() == "rt_array_copy")),
        count(&|i| matches!(i, mir::MirInst::AggregateCopy { .. })),
    )
}

#[test]
fn a_call_that_writes_no_element_costs_no_copy() {
    let hir = lower_hir(SOURCE);
    for (lane, m) in [
        ("aot", mir::lower_to_mir(&hir).expect("AOT MIR")),
        ("jit", mir::lower_to_mir_jit(&hir).expect("JIT MIR")),
    ] {
        let copying: Vec<_> = CHEAP.iter().filter(|name| copies(&m, name) != (0, 0)).collect();
        assert!(copying.is_empty(), "{lane}: {copying:?} copy without need");
    }
}

#[test]
fn a_call_that_may_write_an_element_keeps_the_copy() {
    let m = mir::lower_to_mir_jit(&lower_hir(SOURCE)).expect("JIT MIR");
    for name in COPYING_LOOPS {
        assert!(copies(&m, name).0 > 0, "{name} must copy the list at loop entry");
    }
    for name in COPYING_PARAMETERS {
        assert!(copies(&m, name).0 > 0, "{name} must copy its list parameter");
    }
    assert!(copies(&m, "copy_let").1 > 0, "copy_let must copy the element");
}

#[test]
fn values_match_the_interpreter() {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{SOURCE}\nmain = main()\n");
    let ast = Parser::new(&source).parse().expect("parse for interpreter");
    let expected = interpreter::evaluate_module(&ast.items).expect("run interpreter");
    assert_eq!(expected, 0, "interpreter failed at case {expected}");

    let m = mir::lower_to_mir_jit(&lower_hir(SOURCE)).expect("JIT MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&m).expect("compile MIR");
    let got = unsafe { jit.call_i64_void("main").expect("run JIT main") };
    assert_eq!(got, 0, "JIT failed at case {got}");
    // `evaluate_module` alone lets these two share the global; `simple run` gives 11 like the JIT.
    let mapped = unsafe { jit.call_i64_void("mapped").expect("run JIT mapped") };
    assert_eq!(mapped, 0, "JIT failed at mapped case {mapped}");
}
