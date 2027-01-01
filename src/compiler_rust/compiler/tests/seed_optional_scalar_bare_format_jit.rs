//! Wave 5F-60: Rust seed optional-scalar bare-format parity across interpreter
//! and Cranelift JIT (owner decision 2026-12-05).
//!
//! Covers:
//! 1. `seed_jit_optional_scalar_text_shows_some_2026-12-24`: declared optional
//!    scalars (`val q: i64? = a.last()`, `val o: i64? = 3`, every integer width,
//!    `f32?`, `f64?`, `bool?` including `false`) render bare in `"{x}"` and
//!    `print x`, while `"{x:?}"` renders `Option::Some(v)` / `Option::None`.
//! 2. `seed_jit_static_optional_parameter_text_2026-12-24`: static method,
//!    instance method, trait method, free function, and type-alias `T?`
//!    parameters render bare in `"{x}"` and `print x` in both engines.
//! 3. `seed_jit_prints_optional_scalar_wrong_2026-12-23`: `print a` and
//!    `print "{a}"` match and render bare for locals, struct fields, function
//!    results (`-> i64?`, `-> bool?`, `-> f64?`), and `dict.get(...)`.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

fn run_interpreter(src: &str) -> String {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(src).parse().expect("parse (interpreter)");
    rt_capture_stdout_start();
    let res = interpreter::evaluate_module(&module.items);
    let out = rt_capture_stdout_stop();
    res.expect("interpreter run");
    out
}

fn run_jit(src: &str) -> String {
    let ast = Parser::new(src).parse().expect("parse (JIT)");
    let hir_module = hir::lower(&ast).expect("HIR lower");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR lower");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR compile");
    rt_capture_stdout_start();
    let rc = unsafe { jit.call_i64_void("main").expect("main executes") };
    let out = rt_capture_stdout_stop();
    assert_eq!(rc, 0, "JIT main returned {rc}; stdout={out:?}");
    out
}

fn assert_both_engines(src: &str, expected: &str) {
    let interp = run_interpreter(src);
    assert_eq!(interp.trim(), expected, "interpreter mismatch");
    let jit = run_jit(src);
    assert_eq!(jit.trim(), expected, "JIT mismatch");
}

#[test]
fn bug1_declared_optional_scalars_render_bare_in_text_and_print() {
    assert_both_engines(
        r#"
fn main() -> i64:
    val a: [i64] = [3]
    val e: [i64] = []
    val q: i64? = a.last()
    val o: i64? = 3
    val qn: i64? = e.last()
    print "{q} {o} {qn}"

    val v_i8: i8? = 3i8
    val v_i16: i16? = -16i16
    val v_i32: i32? = -32i32
    val v_i64: i64? = 4611686018427387904
    val v_u8: u8? = 200u8
    val v_u16: u16? = 500u16
    val v_u32: u32? = 70000u32
    val v_u64: u64? = 18446744073709551615u64
    val v_f32: f32? = 0.1f32
    val v_f64: f64? = 2.5
    val v_f64_p: f64? = 0.1
    val v_bf: bool? = false
    val v_bt: bool? = true
    val v_nil: i64? = nil
    val v_none: i64? = None
    val v_some: i64? = Some(9)
    val v_f_none: f64? = None
    val v_f32_none: f32? = None
    val v_b_none: bool? = None

    print "{v_i8} {v_i16} {v_i32} {v_i64}"
    print "{v_u8} {v_u16} {v_u32} {v_u64}"
    print "{v_f32} {v_f64} {v_f64_p} {v_bf} {v_bt}"
    print "{v_nil} {v_none} {v_some} {v_f_none} {v_f32_none} {v_b_none}"
    print v_i32
    print v_u64
    print v_f32
    print v_f64
    print v_bf
    print v_nil
    print v_none
    print v_some
    print "dbg {o:?} {v_bf:?} {v_f64:?} {v_nil:?} {v_none:?}"
    0
"#,
        "\
3 3 nil
3 -16 -32 4611686018427387904
200 500 70000 18446744073709551615
0.1 2.5 0.1 false true
nil nil 9 nil nil nil
-32
18446744073709551615
0.1
2.5
false
nil
nil
9
dbg Option::Some(3) Option::Some(false) Option::Some(2.5) Option::None Option::None",
    );
}

#[test]
fn bug2_static_instance_trait_free_and_alias_optional_parameters_render_bare() {
    assert_both_engines(
        r#"
type OptI64 = i64?
type Count = i64

trait ShowOpt:
    fn show_opt(x: i64?) -> text

struct S:
    k: i64
    static fn pick(x: i64?) -> text: "{x}"
    static fn pick_bool(x: bool?) -> text: "{x}"
    static fn pick_f64(x: f64?) -> text: "{x}"
    fn at(x: i64?) -> text: "{x}"
    fn at_alias(x: OptI64) -> text: "{x}"
    fn at_inner_alias(x: Count?) -> text: "{x}"

impl ShowOpt for S:
    fn show_opt(x: i64?) -> text: "{x}"

fn free_opt(x: i64?) -> text: "{x}"
fn free_opt_dbg(x: i64?) -> text: "{x:?}"
fn via_trait(r: ShowOpt, x: i64?) -> text: r.show_opt(x)

fn ret_i64(flag: bool) -> i64?:
    if flag: 3 else: nil

fn ret_bool(flag: bool) -> bool?:
    if flag: false else: nil

fn ret_f64(flag: bool) -> f64?:
    if flag: 2.5 else: nil

fn main() -> i64:
    val p: i64? = 3
    val n: i64? = nil
    val m: i64? = None
    val w: i64? = Some(3)
    val bf: bool? = false
    val f: f64? = 2.5
    val s = S(k: 1)

    print "{S.pick(p)} {s.at(p)} {free_opt(p)} {s.show_opt(p)} {via_trait(s, p)}"
    print "{S.pick(n)} {s.at(n)} {free_opt(n)} {S.pick(m)} {s.at(w)}"
    print "{s.at_alias(p)} {s.at_inner_alias(p)} {S.pick_bool(bf)} {S.pick_f64(f)}"
    print "{ret_i64(true)} {ret_i64(false)} {ret_bool(true)} {ret_bool(false)} {ret_f64(true)} {ret_f64(false)}"
    print "{free_opt_dbg(p)} {free_opt_dbg(n)}"
    0
"#,
        "\
3 3 3 3 3
nil nil nil nil 3
3 3 false 2.5
3 nil false nil 2.5 nil
Option::Some(3) Option::None",
    );
}

#[test]
fn bug3_print_and_interpolation_match_bare_for_all_optional_scalar_slots() {
    assert_both_engines(
        r#"
struct Slots:
    count: i64?
    ready: bool?

fn found(n: i64) -> i64?:
    if n > 0: n
    else: nil

fn main() -> i64:
    val a: i64? = 3
    print a
    print "{a}"
    val z: i64? = 0
    print z
    print "{z}"
    val no: bool? = false
    print no
    print "{no}"
    val u: u8? = 7u8
    print u
    print "{u}"
    val big: i64? = 4611686018427387904
    print big
    print "{big}"
    val f: f64? = 2.5
    print f
    print "{f}"
    val s = Slots(count: 4, ready: true)
    print s.count
    print "{s.count}"
    print s.ready
    print "{s.ready}"
    print found(5)
    print "{found(5)}"
    print found(0)
    print "{found(0)}"
    val ages = {"ann": 30}
    print ages.get("ann")
    val ann = ages.get("ann")
    print "{ann}"
    0
"#,
        "\
3
3
0
0
false
false
7
7
4611686018427387904
4611686018427387904
2.5
2.5
4
4
true
true
5
5
nil
nil
30
30",
    );
}

#[test]
fn non_regression_explicit_option_generic_and_erased_any_keep_contract() {
    assert_both_engines(
        r#"
fn show_any(x: any) -> text: "{x}"
fn show_any_opt(x: any?) -> text: "{x}"
fn relay(x: any) -> any: x

fn main() -> i64:
    val o_f64: Option<f64> = Some(1.5)
    val opt_none: Option<f64> = None
    val s_f64: f64? = Some(3.5)
    val t_f64: f64? = 0.1
    val n_f64: f64? = nil
    val parsed = "12".parse_int()
    val parsed_none = "zz".parse_int()

    print "opt_gen={o_f64}|{opt_none}"
    print "any_opt={show_any_opt(s_f64)}|{show_any_opt(t_f64)}|{show_any_opt(n_f64)}"
    print "erased={show_any(parsed)}|{show_any(parsed_none)}"
    print "relay={relay(parsed)}|{relay(parsed_none)}"
    print "bare_parsed={parsed}|{parsed_none}"
    0
"#,
        "\
opt_gen=Option::Some(1.5)|Option::None
any_opt=Option::Some(3.5)|0.1|nil
erased=Option::Some(12)|Option::None
relay=Option::Some(12)|Option::None
bare_parsed=12|nil",
    );
}
