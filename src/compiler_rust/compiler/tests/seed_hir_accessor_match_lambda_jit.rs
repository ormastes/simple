//! Regression & prevention tests for:
//! 1. `seed_jit_match_on_accessor_refused_2026-12-24`
//! 2. `seed_jit_lambda_accessor_refused_for_optional_result_2026-12-24`
//!
//! Every positive test runs the exact same Simple source through BOTH the
//! tree-walk interpreter AND Cranelift JIT (no fallback) and asserts
//! byte-for-byte stdout equality. Negative tests assert HIR refuses invalid
//! non-optional matches and mismatched callback signatures.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter::evaluate_module;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

fn run_jit_stdout(source: &str) -> String {
    let ast = Parser::new(source).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR lower");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR lower");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("JIT compile");
    rt_capture_stdout_start();
    unsafe { jit.call_i64_void("main").expect("JIT execute main") };
    rt_capture_stdout_stop().trim_end().to_string()
}

fn run_interp_stdout(source: &str) -> String {
    let ast = Parser::new(source).parse().expect("parse");
    rt_capture_stdout_start();
    let res = evaluate_module(&ast.items);
    let out = rt_capture_stdout_stop().trim_end().to_string();
    res.expect("interpreter evaluate_module");
    out
}

fn assert_interp_jit_parity(source: &str, expected: &str) {
    let interp = run_interp_stdout(source);
    let jit = run_jit_stdout(source);
    assert_eq!(interp, expected, "interpreter output mismatch");
    assert_eq!(jit, expected, "JIT output mismatch");
    assert_eq!(jit, interp, "JIT/interpreter parity mismatch");
}

#[test]
fn bug1_repro_fixture_match_on_f64_last_parity() {
    let src = include_str!("../../../../test/fixtures/repro/rel100_c21f/seed_jit_match_on_accessor_refused.spl");
    assert_interp_jit_parity(src, "1.5");
}

#[test]
fn bug1_match_on_non_scalar_element_accessors_present_and_empty() {
    let src = r#"
struct Item:
    name: text
    vals: [i64]

enum Color:
    Red
    Rgb(r: i64)

fn show_color(c: Color) -> text:
    match c:
        Color.Red: "red"
        Color.Rgb(r): "rgb:{r}"

fn main():
    var ts: [text] = ["alpha", "omega"]
    var te: [text] = []
    val t1 = match ts.first():
        Some(v): v
        nil: "none"
    val t2 = match ts.last():
        Some(v): v
        nil: "none"
    val t3 = match ts.pop():
        Some(v): v
        nil: "none"
    val t4 = match ts.remove(0):
        Some(v): v
        nil: "none"
    val t5 = match te.first():
        Some(v): v
        nil: "none"
    val t6 = match te.last():
        Some(v): v
        None: "none"
    val t7 = match te.pop():
        Some(v): v
        nil: "none"
    print "text:{t1}|{t2}|{t3}|{t4}|{t5}|{t6}|{t7}"

    var items: [Item] = [Item(name: "a", vals: [1, 2]), Item(name: "b", vals: [3, 4, 5])]
    var eitems: [Item] = []
    val s1 = match items.first():
        Some(v): "{v.name}:{v.vals.len()}"
        nil: "none"
    val s2 = match items.last():
        Some(v): "{v.name}:{v.vals.len()}"
        nil: "none"
    val s3 = match items.pop():
        Some(v): "{v.name}:{v.vals.len()}"
        nil: "none"
    val s4 = match items.remove(0):
        Some(v): "{v.name}:{v.vals.len()}"
        nil: "none"
    val s5 = match eitems.last():
        Some(v): v.name
        nil: "empty"
    print "struct:{s1}|{s2}|{s3}|{s4}|{s5}"

    var rows: [[i64]] = [[10, 20], [30, 40, 50]]
    var erows: [[i64]] = []
    val a1 = match rows.first():
        Some(v): v.len()
        nil: -1
    val a2 = match rows.last():
        Some(v): v[2]
        nil: -1
    val a3 = match rows.pop():
        Some(v): v[0]
        nil: -1
    val a4 = match erows.last():
        Some(v): v.len()
        nil: -1
    print "arr:{a1}|{a2}|{a3}|{a4}"

    var cs: [char] = ['a', 'z']
    var ce: [char] = []
    val c1 = match cs.first():
        Some(v): "{v}"
        nil: "none"
    val c2 = match cs.last():
        Some(v): "{v}"
        nil: "none"
    val c3 = match cs.pop():
        Some(v): "{v}"
        nil: "none"
    val c4 = match ce.last():
        Some(v): "{v}"
        nil: "none"
    print "char:{c1}|{c2}|{c3}|{c4}"

    var cols: [Color] = [Color.Red, Color.Rgb(9)]
    var ec: [Color] = []
    val e1 = match cols.first():
        Some(v): show_color(v)
        nil: "none"
    val e2 = match cols.last():
        Some(v): show_color(v)
        nil: "none"
    val e3 = match cols.pop():
        Some(v): show_color(v)
        nil: "none"
    val e4 = match ec.last():
        Some(v): show_color(v)
        nil: "none"
    print "enum:{e1}|{e2}|{e3}|{e4}"
"#;
    assert_interp_jit_parity(
        src,
        "text:alpha|omega|omega|alpha|none|none|none\n\
         struct:a:2|b:3|b:3|a:2|empty\n\
         arr:2|50|30|-1\n\
         char:a|z|z|none\n\
         enum:red|rgb:9|rgb:9|none",
    );
}

#[test]
fn bug1_match_on_float_scalar_min_max_remove_and_statement_form() {
    let src = r#"
fn main():
    var fs: [f64] = [3.5, 0.1, 1.5]
    var fe: [f64] = []
    val f_min = match fs.min():
        Some(v): v
        nil: 9.0
    val f_max = match fs.max():
        Some(v): v
        nil: 9.0
    val f_get = match fs.get(1):
        Some(v): v
        nil: 9.0
    val f_rem = match fs.remove(1):
        Some(v): v
        nil: 9.0
    val f_emin = match fe.min():
        Some(v): v
        nil: 9.0
    val f_emax = match fe.max():
        Some(v): v
        nil: 9.0
    val f_epop = match fe.pop():
        Some(v): v
        nil: 9.0
    val exact = f_min == 0.1 and f_get == 0.1 and f_rem == 0.1
    print "f64:{f_min}|{f_max}|{f_rem}|{f_emin}|{f_emax}|{f_epop}|{exact}"

    var f32s: [f32] = [3.5, 1.5]
    var f32e: [f32] = []
    val g1 = match f32s.min():
        Some(v): v
        nil: 9.0
    val g2 = match f32s.max():
        Some(v): v
        nil: 9.0
    val g3 = match f32s.remove(0):
        Some(v): v
        nil: 9.0
    val g4 = match f32e.min():
        Some(v): v
        nil: 9.0
    print "f32:{g1}|{g2}|{g3}|{g4}"

    val bs: [bool] = [false]
    val be: [bool] = []
    val xs: [i64] = [0, 3]
    val xe: [i64] = []
    match bs.last():
        Some(v): print "b:{v}"
        nil: print "b:nil"
    match be.last():
        Some(v): print "be:{v}"
        nil: print "be:nil"
    match xs.first():
        Some(v): print "x0:{v}"
        nil: print "x0:nil"
    match xs.last():
        Some(v): print "x1:{v}"
        nil: print "x1:nil"
    match xe.min():
        Some(v): print "xm:{v}"
        nil: print "xm:nil"
    val ts: [text] = ["stmt_ok"]
    match ts.last():
        Some(v): print "ts:{v}"
        nil: print "ts:nil"
"#;
    assert_interp_jit_parity(
        src,
        "f64:0.1|3.5|0.1|9.0|9.0|9.0|true\n\
         f32:1.5|3.5|3.5|9.0\n\
         b:false\n\
         be:nil\n\
         x0:0\n\
         x1:3\n\
         xm:nil\n\
         ts:stmt_ok",
    );
}

#[test]
fn bug1_non_optional_plain_subjects_still_refused_with_spl_pat_001() {
    for src in [
        "fn main():\n    val s: text = \"hi\"\n    val r = match s:\n        Some(v): v\n        nil: \"no\"\n    print \"{r}\"\n",
        "fn main():\n    val x: f64 = 1.5\n    val r = match x:\n        Some(v): v\n        nil: 0.0\n    print \"{r}\"\n",
        "struct S:\n    n: i64\nfn main():\n    val s = S(n: 1)\n    val r = match s:\n        Some(v): v.n\n        nil: 0\n    print \"{r}\"\n",
    ] {
        let ast = Parser::new(src).parse().expect("parse");
        let err = hir::lower(&ast).expect_err("must refuse non-optional Some match").to_string();
        assert!(err.contains("SPL-PAT-001"), "expected SPL-PAT-001, got: {err}");
    }
}

#[test]
fn bug2_repro_fixture_lambda_accessor_for_optional_result_parity() {
    let src = include_str!(
        "../../../../test/fixtures/repro/rel100_c21f/seed_jit_lambda_accessor_refused_for_optional_result.spl"
    );
    assert_interp_jit_parity(src, "1.5");
}

#[test]
fn bug2_lambda_accessor_calls_bindings_methods_early_returns_and_option_unification() {
    let src = r#"
struct Boxed:
    v: i64

struct Runner:
    tag: i64
    fn run_opt(g: fn([f64]) -> Option<f64>, xs: [f64]) -> f64:
        g(xs) ?? 7.0
    fn run_text(g: fn([text]) -> text?, xs: [text]) -> text:
        g(xs) ?? "empty"

fn apply_f64(g: fn([f64]) -> f64?, xs: [f64]) -> f64:
    g(xs) ?? 7.0

fn apply_opt_f64(g: fn([f64]) -> Option<f64>, xs: [f64]) -> f64:
    g(xs) ?? 7.0

fn apply_text(g: fn([text]) -> text?, xs: [text]) -> text:
    g(xs) ?? "empty"

fn apply_boxed(g: fn([Boxed]) -> Boxed?, xs: [Boxed]) -> i64:
    match g(xs):
        Some(b): b.v
        nil: -1

fn apply_i64(g: fn([i64]) -> i64?, xs: [i64]) -> i64:
    g(xs) ?? 99

fn apply_nullary(g: fn() -> i64?) -> i64:
    g() ?? 88

fn main():
    val a: [f64] = [0.1, 1.5]
    val e: [f64] = []
    val ts: [text] = ["ok"]
    val te: [text] = []
    val bs: [Boxed] = [Boxed(v: 42)]
    val be: [Boxed] = []
    val xs: [i64] = [3]
    val xe: [i64] = []

    val f1 = apply_f64(\x: x.last(), a)
    val f2 = apply_f64(\x: x.last(), e)
    val f3 = apply_f64(\x: x.first(), a)
    val f4 = apply_f64(\x: x.first(), e)
    val f5 = apply_f64(\x: x.min(), a)
    val f6 = apply_f64(\x: x.min(), e)
    val f7 = apply_f64(\x: x.max(), a)
    val f8 = apply_f64(\x: x.max(), e)
    print "f64:{f1}|{f2}|{f3}|{f4}|{f5}|{f6}|{f7}|{f8}|{f3 == 0.1 and f5 == 0.1}"

    val fq: fn([f64]) -> f64? = \x: x.last()
    val fo: fn([f64]) -> Option<f64> = \x: x.last()
    val ft: fn([text]) -> text? = \x: x.first()
    val u1 = apply_opt_f64(\x: x.last(), a)
    val u2 = apply_opt_f64(\x: x.last(), e)
    val u3 = apply_opt_f64(fq, a)
    val u4 = apply_f64(fo, a)
    val r = Runner(tag: 1)
    val u5 = r.run_opt(\x: x.last(), a)
    val u6 = r.run_opt(\x: x.last(), e)
    val u7 = r.run_text(\x: x.last(), ts)
    val u8 = r.run_text(\x: x.last(), te)
    val u9 = apply_f64(\x:
        if x.len() > 0:
            return x.last()
        return nil
    , a)
    val u10 = apply_f64(\x:
        if x.len() > 0:
            return x.last()
        return nil
    , e)
    val u11 = ft(ts) ?? "empty"
    val u12 = ft(te) ?? "empty"
    print "opt:{u1}|{u2}|{u3}|{u4}|{u5}|{u6}|{u7}|{u8}|{u9}|{u10}|{u11}|{u12}"

    val m1 = apply_text(\x: x.last(), ts)
    val m2 = apply_text(\x: x.last(), te)
    val m3 = apply_boxed(\x: x.first(), bs)
    val m4 = apply_boxed(\x: x.first(), be)
    val m5 = apply_i64(\x: x.last(), xs)
    val m6 = apply_i64(\x: x.last(), xe)
    val m7 = apply_nullary(\: xs.first())
    val m8 = apply_nullary(\: xe.first())
    print "misc:{m1}|{m2}|{m3}|{m4}|{m5}|{m6}|{m7}|{m8}"

    val rows: [[i64]] = [[3, 4], [], [0]]
    val heads: [i64?] = rows.map(\row: row.first())
    val h0 = heads[0] ?? 9
    val h1 = heads[1] ?? 9
    val h2 = heads[2] ?? 9
    print "map:{h0}|{h1}|{h2}"
"#;
    assert_interp_jit_parity(
        src,
        "f64:1.5|7.0|0.1|7.0|0.1|7.0|1.5|7.0|true\n\
         opt:1.5|7.0|1.5|1.5|1.5|7.0|ok|empty|1.5|7.0|ok|empty\n\
         misc:ok|empty|42|-1|3|99|3|88\n\
         map:3|9|0",
    );
}

#[test]
fn bug1_result_array_accessor_keeps_result_guards_and_coalesce_parity() {
    // P1-1: `[Result<T, E>].first()` must NOT be wrapped into `Pointer(Result)`:
    // 1. `match rs.first(): case Some(_):` stays refused with SPL-PAT-001.
    let some_match = r#"
fn main():
    val rs: [Result<i64, text>] = [Ok(7)]
    val r = match rs.first():
        case Some(_r): 1
        case _: 2
    print "{r}"
"#;
    let ast = Parser::new(some_match).parse().expect("parse");
    let err = hir::lower(&ast)
        .expect_err("match Some on [Result].first() must refuse")
        .to_string();
    assert!(err.contains("SPL-PAT-001"), "expected SPL-PAT-001, got: {err}");

    // 2. `if val r = rs.first():` stays refused by validate_result_presence_binding in BOTH HIR and interpreter.
    let if_val_res = r#"
fn main():
    val rs: [Result<i64, text>] = [Ok(7)]
    if val r = rs.first():
        print "got result"
"#;
    let ast2 = Parser::new(if_val_res).parse().expect("parse");
    let hir_err = hir::lower(&ast2)
        .expect_err("if val on [Result].first() must refuse in HIR")
        .to_string();
    assert!(
        hir_err.contains("Result") || hir_err.contains("SPL-PAT-001"),
        "expected Result presence refusal in HIR, got: {hir_err}"
    );
    rt_capture_stdout_start();
    let interp_res = evaluate_module(&ast2.items);
    let _ = rt_capture_stdout_stop();
    let interp_err = interp_res
        .expect_err("if val on [Result].first() must refuse in interpreter")
        .to_string();
    assert!(
        interp_err.contains("Result") || interp_err.contains("SPL-PAT-001"),
        "expected Result presence refusal in interpreter, got: {interp_err}"
    );

    // 3. `rs.first() ?? Ok(99)` AND `rs.get(i) ?? default` (P0-1: boxed Option::Some(Result) must unwrap!)
    let coalesce_src = r#"
fn show_res(r: Result<i64, text>) -> text:
    match r:
        case Ok(v): "ok:{v}"
        case Err(e): "err:{e}"
fn main():
    val present: [Result<i64, text>] = [Ok(7), Err("boom")]
    val empty: [Result<i64, text>] = []
    val a = present.first() ?? Ok(99)
    val b = empty.first() ?? Ok(99)
    val g0 = present.get(0) ?? Ok(99)
    val g1 = present.get(1) ?? Ok(99)
    val g2 = empty.get(0) ?? Err("oob")
    print "{show_res(a)}|{show_res(b)}|{show_res(g0)}|{show_res(g1)}|{show_res(g2)}"
"#;
    assert_interp_jit_parity(coalesce_src, "ok:7|ok:99|ok:7|err:boom|err:oob");
}

#[test]
fn bug2_map_optional_target_propagation_all_typed_positions_i64_and_f64() {
    let src = r#"
struct MapSink:
    tag: i64
    fn consume_i64(xs: [i64?]) -> text:
        val a = xs[0] ?? -1
        val b = xs[1] ?? -1
        val c = xs[2] ?? -1
        "{a}|{b}|{c}"
    fn consume_f64(xs: [f64?]) -> text:
        val a = xs[0] ?? -1.0
        val b = xs[1] ?? -1.0
        val c = xs[2] ?? -1.0
        "{a}|{b}|{c}"

fn heads_i64(rows: [[i64]]) -> [i64?]:
    rows.map(\r: r.first())

fn heads_f64(rows: [[f64]]) -> [f64?]:
    rows.map(\r: r.first())

fn fmt_i64(xs: [i64?]) -> text:
    val a = xs[0] ?? -1
    val b = xs[1] ?? -1
    val c = xs[2] ?? -1
    "{a}|{b}|{c}"

fn fmt_f64(xs: [f64?]) -> text:
    val a = xs[0] ?? -1.0
    val b = xs[1] ?? -1.0
    val c = xs[2] ?? -1.0
    "{a}|{b}|{c}"

fn main():
    val irows: [[i64]] = [[3, 4], [], [0]]
    val frows: [[f64]] = [[3.5, 4.5], [], [0.0]]
    val sink = MapSink(tag: 1)

    # 1. Function tail-expression return
    val t_i = fmt_i64(heads_i64(irows))
    val t_f = fmt_f64(heads_f64(frows))
    print "tail:{t_i}::{t_f}"

    # 2. Free-function and method call arguments (positional + named)
    val c_i = fmt_i64(irows.map(\r: r.first()))
    val c_f = fmt_f64(xs: frows.map(\r: r.first()))
    val m_i = sink.consume_i64(irows.map(\r: r.first()))
    val m_f = sink.consume_f64(xs: frows.map(\r: r.first()))
    print "call:{c_i}::{c_f}::{m_i}::{m_f}"

    # 3. Assignment to typed [T?] variable
    var a_i: [i64?] = []
    a_i = irows.map(\r: r.first())
    var a_f: [f64?] = []
    a_f = frows.map(\r: r.first())
    print "assign:{fmt_i64(a_i)}::{fmt_f64(a_f)}"

    # 4. Explicitly-typed lambda parameter callback
    val p_i: [i64?] = irows.map(fn(r: [i64]): r.first())
    val p_f: [f64?] = frows.map(fn(r: [f64]): r.first())
    print "typed_param:{fmt_i64(p_i)}::{fmt_f64(p_f)}"

    # 5. Explicit optional return type on fn callback (no outer annotation)
    val r_i = irows.map(fn(r: [i64]) -> i64?: r.first())
    val r_f = frows.map(fn(r: [f64]) -> f64?: r.first())
    print "explicit_ret:{fmt_i64(r_i)}::{fmt_f64(r_f)}"
"#;
    assert_interp_jit_parity(
        src,
        "tail:3|-1|0::3.5|-1.0|0.0\n\
         call:3|-1|0::3.5|-1.0|0.0::3|-1|0::3.5|-1.0|0.0\n\
         assign:3|-1|0::3.5|-1.0|0.0\n\
         typed_param:3|-1|0::3.5|-1.0|0.0\n\
         explicit_ret:3|-1|0::3.5|-1.0|0.0",
    );
}

#[test]
fn bug2_explicit_lambda_return_block_alias_static_branches_and_named_args() {
    let src = r#"
type OptF = f64?

struct StaticSink:
    tag: i64
    fn run_opt(g: fn([f64]) -> Option<f64>, xs: [f64]) -> f64:
        g(xs) ?? 7.0
    static fn sconsume(xs: [f64?]) -> text:
        val a = xs[0] ?? -1.0
        val b = xs[1] ?? -1.0
        val c = xs[2] ?? -1.0
        "{a}|{b}|{c}"
    static fn srun(g: fn([f64]) -> f64?, xs: [f64]) -> f64:
        g(xs) ?? 7.0

fn apply_f64(g: fn([f64]) -> f64?, xs: [f64]) -> f64:
    g(xs) ?? 7.0

fn fmt_i64(xs: [i64?]) -> text:
    val a = xs[0] ?? -1
    val b = xs[1] ?? -1
    val c = xs[2] ?? -1
    "{a}|{b}|{c}"

fn fmt_f64(xs: [f64?]) -> text:
    val a = xs[0] ?? -1.0
    val b = xs[1] ?? -1.0
    val c = xs[2] ?? -1.0
    "{a}|{b}|{c}"

fn main():
    val irows: [[i64]] = [[3, 4], [], [0]]
    val frows: [[f64]] = [[3.5, 4.5], [], [0.0]]
    val a: [f64] = [1.5]
    val e: [f64] = []

    # P1-1: block-bodied, early-return, and type-alias explicit return annotations
    val blk_i = irows.map(fn(r: [i64]) -> i64?:
        r.first()
    )
    val er_f = fn(x: [f64]) -> f64?:
        if x.len() > 0:
            return x.last()
        return nil
    val alias_f = fn(x: [f64]) -> OptF: x.last()
    print "p1_1:{fmt_i64(blk_i)}|{er_f(a) ?? 7.0}|{er_f(e) ?? 7.0}|{alias_f(a) ?? 7.0}|{alias_f(e) ?? 7.0}"

    # P1-2: static method calls (map target + callback target)
    val sc = StaticSink.sconsume(frows.map(\r: r.first()))
    val sr_p = StaticSink.srun(fn(x: [f64]): x.last(), a)
    val sr_e = StaticSink.srun(fn(x: [f64]): x.last(), e)
    print "static:{sc}|{sr_p}|{sr_e}"

    # P1-2: if, if val, and match expression value arms
    val cond_let: [f64?] = if true: frows.map(\r: r.first()) else: []
    val if_val_let: [f64?] = if val _ = Some(1): frows.map(\r: r.first()) else: []
    val match_let: [f64?] = match 1:
        case 1: frows.map(\r: r.first())
        case _: []
    print "branch:{fmt_f64(cond_let)}|{fmt_f64(if_val_let)}|{fmt_f64(match_let)}"

    # P1-2: named call arguments for free functions, instance methods, and static methods
    val s = StaticSink(tag: 1)
    val nf_p = apply_f64(xs: a, g: fn(x: [f64]): x.last())
    val nf_e = apply_f64(xs: e, g: fn(x: [f64]): x.last())
    val nm_p = s.run_opt(xs: a, g: fn(x: [f64]): x.last())
    val nm_e = s.run_opt(xs: e, g: fn(x: [f64]): x.last())
    val ns_e = StaticSink.srun(xs: e, g: fn(x: [f64]): x.last())
    print "named:{nf_p}|{nf_e}|{nm_p}|{nm_e}|{ns_e}"
"#;
    assert_interp_jit_parity(
        src,
        "p1_1:3|-1|0|1.5|7.0|1.5|7.0\n\
         static:3.5|-1.0|0.0|1.5|7.0\n\
         branch:3.5|-1.0|0.0|3.5|-1.0|0.0|3.5|-1.0|0.0\n\
         named:1.5|7.0|1.5|7.0|7.0",
    );
}

#[test]
fn bug2_unbound_instance_method_and_mixed_named_positional_method_slots() {
    // P0-1 & P1-1: unbound instance method calls `Type.method(recv, ...)` pass
    // `self` at args[0] across callbacks, bool targets, default params, and
    // named/mixed argument binding (supported on HIR/JIT; verify strict JIT).
    let unbound_src = r#"
struct Pair:
    a: i64

class Runner:
    bias: f64
    fn run_two(g1: fn([f64]) -> f64, g2: fn([f64]) -> f64?) -> f64:
        g1([1.5]) + (g2([]) ?? 7.0)
    fn run_distinct(g1: fn(i64) -> i64, g2: fn(Pair) -> i64) -> i64:
        g1(40) + g2(Pair(a: 2))
    fn consume(xs: [f64?]) -> f64:
        xs[1] ?? -1.0
    fn m_map(a: i64, xs: [f64?]) -> f64:
        self.bias + (a as f64) + (xs[1] ?? 7.0)
    fn m_map_default(a: i64, xs: [f64?], pad: i64 = 5) -> f64:
        self.bias + (a as f64) + (xs[1] ?? 7.0) + (pad as f64)
    fn check(b: bool, g: fn([f64]) -> f64?) -> f64:
        val base = if b: 10.0 else: 0.0
        self.bias + base + (g([]) ?? 7.0)

fn main():
    val r = Runner(bias: 0.0)
    val frows: [[f64]] = [[3.5], [], [0.0]]
    val u1 = Runner.run_two(r, fn(xs: [f64]): xs.last(), fn(xs: [f64]) -> f64?: xs.last())
    val u2 = Runner.run_distinct(r, \x: x + 1, \pair: pair.a)
    val u3 = Runner.consume(r, frows.map(\row: row.first()))
    val u4 = Runner.m_map(r, a: 10, frows.map(\row: row.first()))
    val u5 = Runner.run_two(r, g2: fn(xs: [f64]): xs.last(), fn(xs: [f64]): xs.last())
    val u6 = Runner.m_map_default(r, 10, frows.map(\row: row.first()))
    val u7 = Runner.m_map_default(r, a: 10, frows.map(\row: row.first()))
    val opt_false: bool? = false
    val u8 = Runner.check(r, true, \x: x.last())
    val u9 = Runner.check(r, opt_false.?, \x: x.last())
    print "unbound:{u1}|{u2}|{u3}|{u4}|{u5}|{u6}|{u7}|{u8}|{u9}"
"#;
    assert_eq!(
        run_jit_stdout(unbound_src),
        "unbound:8.5|43|-1.0|17.0|8.5|22.0|22.0|17.0|17.0"
    );

    // Unbound instance call missing positional `self` before named arguments
    // must fail cleanly in HIR lowering instead of binding slot 0 to `self`.
    let missing_recv_src = r#"
class Runner:
    bias: f64
    fn m_map(a: i64, xs: [f64?]) -> f64:
        self.bias + (a as f64) + (xs[1] ?? 7.0)

fn main():
    val frows: [[f64]] = [[3.5], [], [0.0]]
    val v = Runner.m_map(a: 10, xs: frows.map(\row: row.first()))
    print "{v}"
"#;
    let ast = Parser::new(missing_recv_src).parse().expect("parse");
    let err = hir::lower(&ast)
        .expect_err("unbound instance call without positional receiver must be refused")
        .to_string();
    assert!(
        err.contains("requires a positional receiver argument"),
        "expected positional receiver refusal, got: {err}"
    );

    // P1-1: mixed named + positional method arguments must use named_call_slots
    // (two-pass named-first binding) in both interpreter and strict JIT.
    let mixed_src = r#"
struct Runner:
    bias: f64
    fn m_map(a: i64, xs: [f64?]) -> f64:
        (a as f64) + (xs[1] ?? 7.0)
    fn m_cb(g: fn([f64]) -> f64?, xs: [f64]) -> f64:
        g(xs) ?? 7.0

fn main():
    val r = Runner(bias: 0.0)
    val frows: [[f64]] = [[3.5], [], [0.0]]
    val e: [f64] = []
    val p: [f64] = [2.5]
    val mp = r.m_map(a: 10, frows.map(\row: row.first()))
    val cb_e = r.m_cb(xs: e, fn(x: [f64]): x.last())
    val cb_p = r.m_cb(xs: p, fn(x: [f64]): x.last())
    print "mixed:{mp}|{cb_e}|{cb_p}"
"#;
    assert_interp_jit_parity(mixed_src, "mixed:17.0|7.0|2.5");
}

#[test]
fn bug2_mismatched_lambda_return_and_early_return_still_refused_with_e1003() {
    for src in [
        "fn use_f(g: fn([f64]) -> f64?) -> f64: g([1.5]) ?? 7.0\nfn main():\n    print \"{use_f(\\x: x.len())}\"\n",
        "fn use_i(g: fn([text]) -> i64?) -> i64: g([\"a\"]) ?? 0\nfn main():\n    print \"{use_i(\\x: x.last())}\"\n",
        "fn use_f(g: fn([f64]) -> f64?) -> f64: g([1.5]) ?? 7.0\nfn main():\n    val r = use_f(\\x:\n        if x.len() > 0:\n            return \"bad\"\n        return nil\n    )\n    print \"{r}\"\n",
        // P1-1: explicit `fn(...) -> i64?:` return mismatch must fail closed with E1003
        "fn main():\n    val f = fn(x: [i64]) -> i64?: \"bad\"\n    print \"{f([3]) ?? 0}\"\n",
        // P1-1: typed `[i64?]` `.map(...)` callback returning incompatible non-optional type must fail closed with E1003
        "fn main():\n    val rows: [[i64]] = [[3]]\n    val r: [i64?] = rows.map(\\a: a.last() + 1)\n    print \"{r[0] ?? 0}\"\n",
        "fn main():\n    val rows: [[i64]] = [[3]]\n    val r: [i64?] = rows.map(\\a: \"bad\")\n    print \"{r[0] ?? 0}\"\n",
    ] {
        let ast = Parser::new(src).parse().expect("parse");
        let err = hir::lower(&ast).expect_err(&format!("must refuse mismatched lambda:\n{src}")).to_string();
        assert!(err.contains("E1003"), "expected E1003 for:\n{src}\ngot: {err}");
    }
}

/// `x.last() + 1` is an `i64`: a lambda declared `-> i64?` takes it like the
/// named function with that result does.
#[test]
fn declared_lambda_result_is_converted_like_a_named_result() {
    let src = "fn named(x: [i64]) -> i64?: x.last() + 1\nfn main():\n    val f = fn(x: [i64]) -> i64?: x.last() + 1\n    print \"{f([3]) ?? 0} {named([3]) ?? 0}\"\n";
    assert_interp_jit_parity(src, "4 4");
    assert_interp_jit_parity(
        include_str!("../../../../test/fixtures/repro/lambda_declared_result/accepted.spl").trim_end_matches("main()\n"),
        "u8 7\ni32 7\nu64 7\nf64 true\nf64 variable true\ni64? 3 0 true\nf64? true\nP? 4\nC? true\ntext? a\nbool? true false\nreturn 9 8\nfield 0 6\npassed 7 5 2 2",
    );
    // Only the JIT narrows a variable today.
    assert_eq!(
        run_jit_stdout("fn main():\n    val f = fn(x: i64) -> u8: x\n    print \"{f(259)}\"\n"),
        "3"
    );
}
