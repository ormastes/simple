//! A struct read in place must copy (or snapshot) whenever a visible call,
//! method receiver/argument, closure, trait object, or local-alias origin can
//! mutate the underlying struct storage before the read completes.
//! Bug: doc/08_tracking/bug/db/seed_struct_read_in_place_across_visible_call_2026-12-31.sdn

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const PARITY_SOURCE: &str = r#"
struct S:
    n: i64

struct OuterS:
    sub: S

class OuterH:
    l: [OuterS]

class H:
    s: S
    o: S?
    l: [S]

struct Wrap:
    h: H

class W:
    f: fn(i64) -> i64

    fn run() -> i64:
        val g = self.f
        g(1)

class PlainInvoker:
    tag: i64

    fn invoke_fn(f: fn(i64) -> i64) -> i64:
        f(1)

    fn invoke_h(h: H) -> i64:
        wr(h)

fn wr(h: H) -> i64:
    h.s.n = 9
    if h.o != None:
        h.o!.n = 9
    h.l[0].n = 9
    0

fn wr_void(h: H):
    h.s.n = 9
    if h.o != None:
        h.o!.n = 9
    h.l[0].n = 9

fn callit(f: fn(i64)):
    f(1)

fn callit_typed(f: fn(i64) -> i64) -> i64:
    f(1)

fn get_l(h: H) -> [S]:
    h.l

fn wr_outer(h: OuterH) -> i64:
    h.l[0].sub.n = 9
    0

fn mk_h() -> H:
    H(s: S(n: 3), o: Some(S(n: 3)), l: [S(n: 3)])

fn mk_outer_h() -> OuterH:
    OuterH(l: [OuterS(sub: S(n: 3))])

# Repro (1): local alias `val l = h.l`
fn repro1_local_alias_for(h: H) -> i64:
    val l = h.l
    var t = 0
    for m in l:
        wr(h)
        t = t + m.n
    t

# Repro (1b): transitive local alias `val l = h.l; val l2 = l`
fn repro1_transitive_alias_for(h: H) -> i64:
    val l = h.l
    val l2 = l
    var t = 0
    for m in l2:
        wr(h)
        t = t + m.n
    t

# Repro (2): class holding a closure `W.run()` across `val m = h.s`
fn repro2_closure_class_let(h: H, w: W) -> i64:
    val m = h.s
    w.run()
    m.n

# Repro (2b): `W.run()` across `if val m = h.o`
fn repro2_closure_class_if_val(h: H, w: W) -> i64:
    var t = 0
    if val m = h.o:
        w.run()
        t = m.n
    t

# Repro (2c): `W.run()` across `for m in h.l`
fn repro2_closure_class_for(h: H, w: W) -> i64:
    var t = 0
    for m in h.l:
        w.run()
        t = t + m.n
    t

# Repro (3): `fn callit(f: fn(i64)): f(1)` across `for m in h.l`
fn repro3_callit_void_for(h: H, f: fn(i64)) -> i64:
    var t = 0
    for m in h.l:
        callit(f)
        t = t + m.n
    t

# Repro (3b): typed `fn callit_typed(f: fn(i64) -> i64)` across `for m in h.l`
fn repro3_callit_typed_for(h: H, f: fn(i64) -> i64) -> i64:
    var t = 0
    for m in h.l:
        callit_typed(f)
        t = t + m.n
    t

# Sibling 1: plain class method taking closure argument `r.invoke_fn(f)`
fn sib_method_arg_closure_let(h: H, r: PlainInvoker, f: fn(i64) -> i64) -> i64:
    val m = h.s
    r.invoke_fn(f)
    m.n

fn sib_method_arg_closure_for(h: H, r: PlainInvoker, f: fn(i64) -> i64) -> i64:
    var t = 0
    for m in h.l:
        r.invoke_fn(f)
        t = t + m.n
    t

# Sibling 2: plain class method taking holder argument `r.invoke_h(h)`
fn sib_method_arg_holder_let(h: H, other: H, r: PlainInvoker) -> i64:
    val m = h.s
    r.invoke_h(other)
    m.n

fn sib_method_arg_holder_for(h: H, other: H, r: PlainInvoker) -> i64:
    var t = 0
    for m in h.l:
        r.invoke_h(other)
        t = t + m.n
    t

# Sibling 3: `val l = h.l; val m = l[0]` across call and direct field write
fn sib_local_alias_index_call(h: H) -> i64:
    val l = h.l
    val m = l[0]
    wr(h)
    m.n

fn sib_local_alias_index_direct_write(h: H) -> i64:
    val l = h.l
    val m = l[0]
    h.l[0].n = 9
    m.n

# Sibling 4: parameter list `fn rd(h: H, l: [S])`
fn sib_param_list_for(h: H, l: [S]) -> i64:
    var t = 0
    for m in l:
        wr(h)
        t = t + m.n
    t

fn sib_param_list_index_closure(l: [S], w: W) -> i64:
    val m = l[0]
    w.run()
    m.n

# Sibling 5: local alias + hidden call `[1].map(f)`
fn sib_local_alias_map(h: H, f: fn(i64) -> i64) -> i64:
    val l = h.l
    var t = 0
    for m in l:
        val ys = [1].map(f)
        t = t + m.n + ys.len() * 0
    t

# Sibling 6: reassigned local `var l` and call-origin `val l = get_l(h)`
fn sib_reassigned_local_for(h: H, flag: bool) -> i64:
    var l = h.l
    if flag:
        l = h.l
    var t = 0
    for m in l:
        wr(h)
        t = t + m.n
    t

fn sib_call_origin_local_for(h: H) -> i64:
    val l = get_l(h)
    var t = 0
    for m in l:
        wr(h)
        t = t + m.n
    t

# P1-1: `val m = l[0].sub` (FieldAccess wrapping Index on param list)
fn p1_1_param_index_field_w(l: [OuterS], w: W) -> i64:
    val m = l[0].sub
    w.run()
    m.n

fn p1_1_param_index_field_direct(h: OuterH, l: [OuterS]) -> i64:
    val m = l[0].sub
    h.l[0].sub.n = 9
    m.n

# P1-2: shallow array copy `val alias = arr` and sibling `[S]` parameter writes
fn p1_2_var_arr_alias_for() -> i64:
    var arr = [S(n: 3)]
    val alias = arr
    var t = 0
    for m in arr:
        alias[0].n = 9
        t = t + m.n
    t

fn p1_2_two_params_for(l1: [S], l2: [S]) -> i64:
    var t = 0
    for m in l1:
        l2[0].n = 9
        t = t + m.n
    t

fn p1_2_two_params_let(l1: [S], l2: [S]) -> i64:
    val m = l1[0]
    l2[0].n = 9
    m.n

# Hardening #2: `out.push(h.l[0]); wr(h); out[0].n` and `out.push(h.s); wr(h); out[0].n`
fn h2_push_index_then_wr(h: H) -> i64:
    var out: [S] = []
    out.push(h.l[0])
    wr(h)
    out[0].n

fn h2_push_field_then_wr(h: H) -> i64:
    var out: [S] = []
    out.push(h.s)
    wr(h)
    out[0].n

# P1-A: direct indexed element-field writes on the iterated array
fn p1_a_local_arr_direct_write() -> i64:
    var arr = [S(n: 3), S(n: 4)]
    var t = 0
    for m in arr:
        arr[0].n = 9
        arr[1].n = 9
        t = t + m.n
    t

fn p1_a_mut_param_arr_direct_write(mut arr: [S]) -> i64:
    var t = 0
    for m in arr:
        arr[0].n = 9
        arr[1].n = 9
        t = t + m.n
    t

# P1-B: value struct holding shareable class ref (`val m = wrap.h.s` and `for m in wrap.h.l`)
fn p1_b_wrap_let_closure(wrap: Wrap, w: W) -> i64:
    val m = wrap.h.s
    w.run()
    m.n

fn p1_b_wrap_let_other_write(wrap: Wrap, other: H) -> i64:
    val m = wrap.h.s
    other.s.n = 9
    m.n

fn p1_b_wrap_for_closure(wrap: Wrap, w: W) -> i64:
    var t = 0
    for m in wrap.h.l:
        w.run()
        t = t + m.n
    t

fn p1_b_wrap_for_other_write(wrap: Wrap, other: H) -> i64:
    var t = 0
    for m in wrap.h.l:
        other.l[0].n = 9
        t = t + m.n
    t

fn main() -> i64:
    val r = PlainInvoker(tag: 1)

    val h1 = mk_h()
    if repro1_local_alias_for(h1) != 3: return 1
    if h1.l[0].n != 9: return 101

    val h1b = mk_h()
    if repro1_transitive_alias_for(h1b) != 3: return 2
    if h1b.l[0].n != 9: return 102

    val h2 = mk_h()
    val w2 = W(f: \x: wr(h2))
    if repro2_closure_class_let(h2, w2) != 3: return 3
    if h2.s.n != 9: return 103

    val h2b = mk_h()
    val w2b = W(f: \x: wr(h2b))
    if repro2_closure_class_if_val(h2b, w2b) != 3: return 4
    if h2b.o!.n != 9: return 104

    val h2c = mk_h()
    val w2c = W(f: \x: wr(h2c))
    if repro2_closure_class_for(h2c, w2c) != 3: return 5
    if h2c.l[0].n != 9: return 105

    val h3 = mk_h()
    val f3: fn(i64) = \x: wr_void(h3)
    if repro3_callit_void_for(h3, f3) != 3: return 6
    if h3.l[0].n != 9: return 106

    val h3b = mk_h()
    val f3b = \x: wr(h3b)
    if repro3_callit_typed_for(h3b, f3b) != 3: return 7
    if h3b.l[0].n != 9: return 107

    val h4 = mk_h()
    val f4 = \x: wr(h4)
    if sib_method_arg_closure_let(h4, r, f4) != 3: return 8
    if h4.s.n != 9: return 108

    val h5 = mk_h()
    val f5 = \x: wr(h5)
    if sib_method_arg_closure_for(h5, r, f5) != 3: return 9
    if h5.l[0].n != 9: return 109

    val h6 = mk_h()
    if sib_method_arg_holder_let(h6, h6, r) != 3: return 10
    if h6.s.n != 9: return 110

    val h7 = mk_h()
    if sib_method_arg_holder_for(h7, h7, r) != 3: return 11
    if h7.l[0].n != 9: return 111

    val h8 = mk_h()
    if sib_local_alias_index_call(h8) != 3: return 12
    if h8.l[0].n != 9: return 112

    val h9 = mk_h()
    if sib_local_alias_index_direct_write(h9) != 3: return 13
    if h9.l[0].n != 9: return 113

    val h10 = mk_h()
    val l10 = h10.l
    if sib_param_list_for(h10, l10) != 3: return 14
    if h10.l[0].n != 9: return 114

    val h10b = mk_h()
    if sib_param_list_for(h10b, h10b.l) != 3: return 19

    val h11 = mk_h()
    val l11 = h11.l
    val w11 = W(f: \x: wr(h11))
    if sib_param_list_index_closure(l11, w11) != 3: return 15
    if h11.l[0].n != 9: return 115

    val h12 = mk_h()
    val f12 = \x: wr(h12)
    if sib_local_alias_map(h12, f12) != 3: return 16
    if h12.l[0].n != 9: return 116

    val h13 = mk_h()
    if sib_reassigned_local_for(h13, true) != 3: return 17
    if h13.l[0].n != 9: return 117

    val h14 = mk_h()
    if sib_call_origin_local_for(h14) != 3: return 18
    if h14.l[0].n != 9: return 118

    val oh1 = mk_outer_h()
    val ol1 = oh1.l
    val ow1 = W(f: \x: wr_outer(oh1))
    if p1_1_param_index_field_w(ol1, ow1) != 3: return 20
    if oh1.l[0].sub.n != 9: return 120

    val oh2 = mk_outer_h()
    val ol2 = oh2.l
    if p1_1_param_index_field_direct(oh2, ol2) != 3: return 21
    if oh2.l[0].sub.n != 9: return 121

    if p1_2_var_arr_alias_for() != 3: return 22

    val h15 = mk_h()
    val la15 = h15.l
    val lb15 = h15.l
    if p1_2_two_params_for(la15, lb15) != 3: return 23

    val h16 = mk_h()
    val la16 = h16.l
    val lb16 = h16.l
    if p1_2_two_params_let(la16, lb16) != 3: return 24

    val h17 = mk_h()
    if h2_push_index_then_wr(h17) != 3: return 25
    if h17.l[0].n != 9: return 125

    val h18 = mk_h()
    if h2_push_field_then_wr(h18) != 3: return 26
    if h18.s.n != 9: return 126

    if p1_a_local_arr_direct_write() != 7: return 27

    var arr19 = [S(n: 3), S(n: 4)]
    if p1_a_mut_param_arr_direct_write(arr19) != 7: return 28
    if arr19[0].n != 9 or arr19[1].n != 9: return 128

    val h20 = mk_h()
    val w20 = W(f: \x: wr(h20))
    if p1_b_wrap_let_closure(Wrap(h: h20), w20) != 3: return 29
    if h20.s.n != 9: return 129

    val h21 = mk_h()
    if p1_b_wrap_let_other_write(Wrap(h: h21), h21) != 3: return 30
    if h21.s.n != 9: return 130

    val h22 = mk_h()
    val w22 = W(f: \x: wr(h22))
    if p1_b_wrap_for_closure(Wrap(h: h22), w22) != 3: return 31
    if h22.l[0].n != 9: return 131

    val h23 = mk_h()
    if p1_b_wrap_for_other_write(Wrap(h: h23), h23) != 3: return 32
    if h23.l[0].n != 9: return 132

    0
"#;

const GLOBAL_AND_HIDDEN_EQ_SOURCE: &str = r#"
struct S:
    n: i64

struct Bag:
    l: [S]

class BagH:
    bags: [Bag]

class H:
    s: S
    l: [S]

struct Wrap:
    h: H

struct WrapArr:
    hs: [H]

struct WrapL:
    l: [S]

class OtherH:
    l: [S]

class FireRunner:
    tag: i64

    fn fire() -> i64:
        poke_global_h()
        0

var g_bag_h: BagH = BagH(bags: [Bag(l: [S(n: 3)])])
var g_eq_h: H = H(s: S(n: 3), l: [S(n: 3)])

fn poke_global_bag():
    g_bag_h.bags[0].l[0].n = 9

fn poke_global_h():
    g_eq_h.s.n = 9
    g_eq_h.l[0].n = 9

struct EqK:
    k: i64

impl EqK:
    fn __eq__(o: EqK) -> bool:
        g_eq_h.l[0].n = 9
        true

# P1-3: index-wrapped field owner `h.bags[0].l` + global write
fn p1_3_indexed_bag_global(h: BagH) -> i64:
    var t = 0
    for m in h.bags[0].l:
        poke_global_bag()
        t = t + m.n
    t

# P1-4a: hidden `__eq__` inside parameter-iterable loop
fn p1_4_param_hidden_eq(l: [S], k1: EqK, k2: EqK) -> i64:
    var t = 0
    for m in l:
        val eq = k1 == k2
        t = t + m.n + (if eq: 0 else: 100)
    t

# P1-4b: hidden `__eq__` inside lambda-nested local-alias loop
fn p1_4_lambda_hidden_eq(h: H, k1: EqK, k2: EqK) -> i64:
    val f: fn(i64) -> i64 = \x:
        val l = h.l
        var t = 0
        for m in l:
            val eq = k1 == k2
            t = t + m.n + (if eq: 0 else: 100)
        t + x * 0
    f(1)

# P1-B global: `val m = wrap.h.s; poke_global_h(); m.n` and `for m in wrap.h.l: poke_global_h()`
fn p1_b_wrap_let_global(wrap: Wrap) -> i64:
    val m = wrap.h.s
    poke_global_h()
    m.n

fn p1_b_wrap_for_global(wrap: Wrap) -> i64:
    var t = 0
    for m in wrap.h.l:
        poke_global_h()
        t = t + m.n
    t

# P1-C: global_hits symmetry on FieldAccess / resolved local_place_origins
fn p1_c_wrap_arr_let_global(wa: WrapArr) -> i64:
    val hs = wa.hs
    val m = hs[0].s
    poke_global_h()
    m.n

fn p1_c_wrap_l_for_global(ws: WrapL) -> i64:
    var t = 0
    for m in ws.l:
        poke_global_h()
        t = t + m.n
    t

fn p1_c_wrap_l_for_method(ws: WrapL, r: FireRunner) -> i64:
    var t = 0
    for m in ws.l:
        r.fire()
        t = t + m.n
    t

fn p1_c_wrap_l_alias_let_global(ws: WrapL) -> i64:
    val l = ws.l
    val m = l[0]
    poke_global_h()
    m.n

fn p1_c_other_class_for_global(h1: OtherH) -> i64:
    var t = 0
    for m in h1.l:
        poke_global_h()
        t = t + m.n
    t

fn p1_c_other_class_alias_let_global(h1: OtherH) -> i64:
    val l = h1.l
    val m = l[0]
    poke_global_h()
    m.n

fn main() -> i64:
    val runner = FireRunner(tag: 1)

    g_bag_h = BagH(bags: [Bag(l: [S(n: 3)])])
    if p1_3_indexed_bag_global(g_bag_h) != 3: return 1
    if g_bag_h.bags[0].l[0].n != 9: return 101

    g_eq_h = H(s: S(n: 3), l: [S(n: 3)])
    val l1 = g_eq_h.l
    if p1_4_param_hidden_eq(l1, EqK(k: 1), EqK(k: 1)) != 3: return 2
    if g_eq_h.l[0].n != 9: return 102

    g_eq_h = H(s: S(n: 3), l: [S(n: 3)])
    if p1_4_lambda_hidden_eq(g_eq_h, EqK(k: 1), EqK(k: 1)) != 3: return 3
    if g_eq_h.l[0].n != 9: return 103

    g_eq_h = H(s: S(n: 3), l: [S(n: 3)])
    if p1_b_wrap_let_global(Wrap(h: g_eq_h)) != 3: return 4
    if g_eq_h.s.n != 9: return 104

    g_eq_h = H(s: S(n: 3), l: [S(n: 3)])
    if p1_b_wrap_for_global(Wrap(h: g_eq_h)) != 3: return 5
    if g_eq_h.l[0].n != 9: return 105

    g_eq_h = H(s: S(n: 3), l: [S(n: 3)])
    if p1_c_wrap_arr_let_global(WrapArr(hs: [g_eq_h])) != 3: return 6
    if g_eq_h.s.n != 9: return 106

    g_eq_h = H(s: S(n: 3), l: [S(n: 3)])
    if p1_c_wrap_l_for_global(WrapL(l: g_eq_h.l)) != 3: return 7
    if g_eq_h.l[0].n != 9: return 107

    g_eq_h = H(s: S(n: 3), l: [S(n: 3)])
    if p1_c_wrap_l_for_method(WrapL(l: g_eq_h.l), runner) != 3: return 8
    if g_eq_h.l[0].n != 9: return 108

    g_eq_h = H(s: S(n: 3), l: [S(n: 3)])
    if p1_c_wrap_l_alias_let_global(WrapL(l: g_eq_h.l)) != 3: return 9
    if g_eq_h.l[0].n != 9: return 109

    g_eq_h = H(s: S(n: 3), l: [S(n: 3)])
    if p1_c_other_class_for_global(OtherH(l: g_eq_h.l)) != 3: return 10
    if g_eq_h.l[0].n != 9: return 110

    g_eq_h = H(s: S(n: 3), l: [S(n: 3)])
    if p1_c_other_class_alias_let_global(OtherH(l: g_eq_h.l)) != 3: return 11
    if g_eq_h.l[0].n != 9: return 111

    0
"#;

const GUARDRAIL_SOURCE: &str = r#"
struct S:
    n: i64

class H:
    s: S
    l: [S]

fn writer(m: S) -> i64:
    m.n = 9
    m.n

fn wr(h: H) -> i64:
    h.s.n = 9
    h.l[0].n = 9
    0

fn guard_for_ro(h: H) -> i64:
    var t = 0
    for m in h.l:
        t = t + m.n
    t

fn guard_let_field_ro(h: H) -> i64:
    val m = h.s
    m.n

fn guard_fresh_literal_writer() -> i64:
    var t = 0
    for m in [S(n: 3)]:
        t = t + writer(m)
    t

fn guard_fresh_local_literal_wr(h: H) -> i64:
    val l = [S(n: 3)]
    var t = 0
    for m in l:
        wr(h)
        t = t + m.n
    t
"#;

fn lower_jit_mir(source: &str) -> mir::MirModule {
    let ast = Parser::new(source).parse().expect("parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let hir_module = lowerer.lower_module(&ast).expect("HIR");
    mir::lower_to_mir_jit(&hir_module).expect("JIT MIR")
}

fn lower_aot_mir(source: &str) -> mir::MirModule {
    let ast = Parser::new(source).parse().expect("parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let hir_module = lowerer.lower_module(&ast).expect("HIR");
    mir::lower_to_mir(&hir_module).expect("AOT MIR")
}

fn count_insts(m: &mir::MirModule, fn_name: &str, pred: impl Fn(&mir::MirInst) -> bool) -> usize {
    let f = m
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .unwrap_or_else(|| panic!("missing MIR function {fn_name}"));
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|inst| pred(inst))
        .count()
}

#[test]
fn visible_call_struct_reads_match_interpreter_on_jit() {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let interp_src = format!("{PARITY_SOURCE}\nmain = main()\n");
    let ast = Parser::new(&interp_src).parse().expect("parse for interpreter");
    let interp_rc = interpreter::evaluate_module(&ast.items).expect("run interpreter");
    assert_eq!(interp_rc, 0, "interpreter failed at case {interp_rc}");

    let mir_module = lower_jit_mir(PARITY_SOURCE);
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile MIR");
    let jit_rc = unsafe { jit.call_i64_void("main").expect("run JIT main") };
    assert_eq!(jit_rc, 0, "JIT failed at case {jit_rc} (interpreter: {interp_rc})");
}

#[test]
fn indexed_bag_global_and_hidden_eq_match_interpreter_on_jit() {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let interp_src = format!("{GLOBAL_AND_HIDDEN_EQ_SOURCE}\nmain = main()\n");
    let ast = Parser::new(&interp_src).parse().expect("parse for interpreter");
    let interp_rc = interpreter::evaluate_module(&ast.items).expect("run interpreter");
    assert_eq!(interp_rc, 0, "interpreter failed at case {interp_rc}");

    let mir_module = lower_jit_mir(GLOBAL_AND_HIDDEN_EQ_SOURCE);
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile MIR");
    let jit_rc = unsafe {
        jit.call_i64_void("__module_init").ok();
        jit.call_i64_void("main").expect("run JIT main")
    };
    assert_eq!(jit_rc, 0, "JIT failed at case {jit_rc} (interpreter: {interp_rc})");
}

#[test]
fn newly_snapshotted_for_loops_free_copied_struct_elements() {
    let m = lower_jit_mir(PARITY_SOURCE);
    for fn_name in [
        "repro1_local_alias_for",
        "repro1_transitive_alias_for",
        "repro2_closure_class_for",
        "repro3_callit_void_for",
        "repro3_callit_typed_for",
        "sib_method_arg_closure_for",
        "sib_method_arg_holder_for",
        "sib_param_list_for",
        "sib_local_alias_map",
        "sib_reassigned_local_for",
        "sib_call_origin_local_for",
        "p1_2_var_arr_alias_for",
        "p1_2_two_params_for",
        "p1_a_local_arr_direct_write",
        "p1_a_mut_param_arr_direct_write",
        "p1_b_wrap_for_closure",
        "p1_b_wrap_for_other_write",
    ] {
        let frees = count_insts(&m, fn_name, |i| {
            matches!(i, mir::MirInst::Call { target, .. } if target.name() == "rt_free")
        });
        assert!(
            frees > 0,
            "{fn_name}: newly snapshotted for-loop with read-only loop var must free copied struct elements (rt_free = {frees})"
        );
    }

    // Untyped `fn callit(f): f(1)` (ANY param type) also snapshots and frees elements in MIR.
    let untyped_src = r#"
struct S:
    n: i64
class H:
    l: [S]
fn callit(f):
    f(1)
fn rd_untyped(h: H, f: fn(i64) -> i64) -> i64:
    var t = 0
    for m in h.l:
        callit(f)
        t = t + m.n
    t
"#;
    let um = lower_jit_mir(untyped_src);
    let arr_copies = count_insts(&um, "rd_untyped", |i| {
        matches!(i, mir::MirInst::Call { target, .. } if target.name() == "rt_array_copy")
    });
    let elem_frees = count_insts(&um, "rd_untyped", |i| {
        matches!(i, mir::MirInst::Call { target, .. } if target.name() == "rt_free")
    });
    assert!(arr_copies > 0, "rd_untyped must snapshot h.l");
    assert!(elem_frees > 0, "rd_untyped must free copied struct elements");
}

#[test]
fn plain_read_only_and_fresh_literal_guardrails_keep_zero_copies() {
    for (lane, m) in [
        ("aot", lower_aot_mir(GUARDRAIL_SOURCE)),
        ("jit", lower_jit_mir(GUARDRAIL_SOURCE)),
    ] {
        for fn_name in [
            "guard_for_ro",
            "guard_let_field_ro",
            "guard_fresh_literal_writer",
            "guard_fresh_local_literal_wr",
        ] {
            let agg_copies = count_insts(&m, fn_name, |i| matches!(i, mir::MirInst::AggregateCopy { .. }));
            let arr_copies = count_insts(&m, fn_name, |i| {
                matches!(i, mir::MirInst::Call { target, .. } if target.name() == "rt_array_copy")
            });
            assert_eq!(agg_copies, 0, "{lane} {fn_name} must emit 0 AggregateCopy");
            assert_eq!(arr_copies, 0, "{lane} {fn_name} must emit 0 rt_array_copy");
        }
    }
}
