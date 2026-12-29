//! Regression tests for 3 P2 Rust seed interpreter bugs on release/1.0.0:
//! 1. `seed_interp_int_assigned_to_float_variable_stays_int_2026-12-23`
//! 2. `seed_interp_guarded_optional_store_2026-12-24`
//! 3. `seed_interp_captured_optional_is_some_false_after_loop_2026-12-23`

use simple_compiler::interpreter;
use simple_parser::Parser;

fn run_i64(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(source).parse().expect("source must parse");
    interpreter::evaluate_module(&module.items).expect("source must run") as i64
}

fn run_err(source: &str) -> String {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(source).parse().expect("source must parse");
    interpreter::evaluate_module(&module.items)
        .expect_err("source must error")
        .to_string()
}

#[test]
fn bug1_int_assigned_to_f64_and_optional_f64_widens_to_float() {
    let bits = run_i64(
        "var gy: f64 = 1.0
var gopt: f64? = nil

fn param_f64(y: f64) -> f64:
    y = 3
    y / 2

fn param_opt_f64(o: f64?) -> f64:
    o = 5
    (o ?? 1.0) / 2

fn main() -> i64:
    var bits = 0
    var y: f64 = 1.0
    y = 3
    if \"{y / 2}\" == \"1.5\": bits = bits + 1

    var o: f64? = nil
    o = 5
    if \"{(o ?? 1.0) / 2}\" == \"2.5\": bits = bits + 2

    var opt_gen: Option<f64> = nil
    opt_gen = 7
    if \"{(opt_gen ?? 1.0) / 2}\" == \"3.5\": bits = bits + 4

    var f32v: f32 = 1.0f32
    f32v = 3
    if \"{f32v / 2}\" == \"1.5\": bits = bits + 8

    var of32: f32? = nil
    of32 = 5
    if \"{(of32 ?? 1.0f32) / 2}\" == \"2.5\": bits = bits + 16

    var susp: f64 = 1.0
    susp ~= 3
    if \"{susp / 2}\" == \"1.5\": bits = bits + 32

    var osusp: f64? = nil
    osusp ~= 5
    if \"{(osusp ?? 1.0) / 2}\" == \"2.5\": bits = bits + 64

    var cap_y: mut f64 = 1.0
    cap_y = 3
    if \"{cap_y / 2}\" == \"1.5\": bits = bits + 128

    gy = 3
    gopt = 5
    if \"{gy / 2}\" == \"1.5\" and \"{(gopt ?? 1.0) / 2}\" == \"2.5\": bits = bits + 256

    if \"{param_f64(1.0)}\" == \"1.5\" and \"{param_opt_f64(nil)}\" == \"2.5\": bits = bits + 512

    var cy: f64 = 1.0
    var co: f64? = nil
    val clos = \\():
        cy = 3
        co = 5
        \"{cy / 2} {(co ?? 1.0) / 2}\"
    if clos() == \"1.5 2.5\": bits = bits + 1024

    var noinit: f64
    noinit = 3
    if \"{noinit / 2}\" == \"1.5\": bits = bits + 2048

    return bits
main = main()
",
    );
    assert_eq!(bits, 4095);
}

#[test]
fn bug2_guarded_optional_stored_into_plain_array_and_push_opens_payload() {
    let bits = run_i64(
        "class Holder:
    xs: [i64]

var gys: [i64] = [5]

fn assign(o: i64?) -> i64:
    var n: i64 = 0
    if o.?: n = o
    n + 1

fn element(o: i64?) -> i64:
    if o.is_none(): return 0
    val xs: [i64] = [o]
    var ys: [i64] = [5]
    ys.push(o)
    ys[0] = o
    xs[0] + ys[0] + ys[1]

fn make_list(o: i64?) -> [i64]:
    if o.is_none(): return []
    [o]

fn take_list(xs: [i64]) -> i64:
    xs[0]

fn check_extras(o: i64?, fo: f64?, to: text?, bo: u8?) -> i64:
    if o.is_none() or fo.is_none() or to.is_none() or bo.is_none():
        return 0
    var bits = 0
    val xs: [i64] = [o]
    var ys: [i64] = [5]
    ys.push(o)
    if \"{xs[0]} {ys[1]}\" == \"3 3\": bits = bits + 1

    ys.insert(0, o)
    ys.set(1, o)
    ys.extend([o])
    ys += [o]
    if ys[0] == 3 and ys[1] == 3 and ys[3] == 3 and ys[4] == 3: bits = bits + 2

    val rep: [i64] = [o; 2]
    if rep[0] == 3 and rep[1] == 3: bits = bits + 4

    val fxs: [f64] = [fo]
    var fys: [f64] = [1.0]
    fys.push(fo)
    fys[0] = fo
    if \"{fxs[0]} {fys[0]} {fys[1]}\" == \"3.5 3.5 3.5\": bits = bits + 8

    val txs: [text] = [to]
    var tys: [text] = [\"a\"]
    tys.push(to)
    if \"{txs[0]} {tys[1]}\" == \"hi hi\": bits = bits + 16

    val bxs: [u8] = [bo]
    var bys: [u8] = [1u8]
    bys.push(bo)
    if bxs[0] == 7u8 and bys[1] == 7u8: bits = bits + 32

    var h = Holder(xs: [o])
    h.xs.push(o)
    gys.push(o)
    if h.xs[0] == 3 and h.xs[1] == 3 and gys[1] == 3: bits = bits + 64

    val ret = make_list(o)
    if ret[0] == 3 and take_list([o]) == 3: bits = bits + 128

    return bits

fn main() -> i64:
    val flat: i64? = 3
    var bits = 0
    if \"{assign(Some(3))} {assign(flat)} {assign(nil)}\" == \"4 4 1\": bits = bits + 256
    if \"{element(Some(3))} {element(flat)} {element(nil)}\" == \"9 9 0\": bits = bits + 512
    bits = bits + check_extras(Some(3), Some(3.5), Some(\"hi\"), Some(7u8))
    return bits
main = main()
",
    );
    assert_eq!(bits, 1023);
}

#[test]
fn bug2_erased_any_some_int_still_rejected_for_f64_array() {
    let err = run_err(
        "fn push_any(x: any):
    var ys: [f64] = [1.0]
    ys.push(x)

fn main() -> i64:
    push_any(Some(3))
    0
main = main()
",
    );
    assert!(
        err.contains("only a float can be stored into a [f64] array"),
        "expected float-array rejection, got: {err}"
    );
}

#[test]
fn bug3_captured_optional_is_some_and_is_none_in_closures() {
    let bits = run_i64(
        "class Maybe:
    has: bool
    fn is_some() -> bool:
        self.has
    fn is_none() -> bool:
        not self.has

fn main() -> i64:
    var bits = 0
    val r: Maybe? = Maybe(has: false)
    val f = \\: r.is_some()
    val g = \\: r.is_none()
    if f(): bits = bits + 1
    if not g(): bits = bits + 2

    val nested = \\:
        val inner = \\: r.is_some()
        inner()
    if nested(): bits = bits + 4

    val shadowed = \\r: r.is_some()
    if not shadowed(Maybe(has: false)): bits = bits + 8

    val e: Maybe? = nil
    val fe = \\: e.is_some()
    val ge = \\: e.is_none()
    if not fe(): bits = bits + 16
    if ge(): bits = bits + 32

    var i = 0
    while i < 3:
        val tmp: Maybe? = nil
        if tmp.is_none():
            bits = bits + 0
        i = i + 1
    val after_loop = \\: r.is_some()
    if after_loop(): bits = bits + 64

    return bits
main = main()
",
    );
    assert_eq!(bits, 127);
}
