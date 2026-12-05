//! On a receiver statically typed `T?` / `Option<T>`, `.is_some()` /
//! `.is_none()` test PRESENCE; they never dispatch to a user class method or
//! top-level fn of that name. A non-optional receiver keeps calling the user
//! method. Fable decision 2026-12-05 Q1; the seed JIT follows the same rule
//! (PR #14501, `receiver_is_source_optional`). The interpreter used to call
//! the class method on a bare present object, so the answer depended on how
//! the value arrived (field/local/param vs a `-> C?` return).

use simple_compiler::interpreter;
use simple_parser::Parser;

const PRELUDE: &str = "class Maybe:
    has: bool
    fn is_some() -> bool:
        self.has
    fn is_none() -> bool:
        not self.has

class W:
    m: Maybe?
    fn chk() -> bool:
        self.m.is_some()

class K:
    n: i64
    fn is_some() -> i64:
        42

fn take(p: Maybe?) -> bool:
    p.is_some()

fn take_none(p: Maybe?) -> bool:
    p.is_none()

fn is_some(x: i64?) -> bool:
    false

fn is_none(x: i64?) -> bool:
    true

struct SH:
    m: Maybe?

class A:
    w: W

class OH:
    m: Option<Maybe>

class H:
    v: i64
    fn meth(p: Maybe?) -> bool:
        p.is_some()
    me mme(p: Maybe?) -> bool:
        p.is_some()
    static fn st(p: Maybe?) -> bool:
        p.is_some()

fn take_o(p: Option<Maybe>) -> bool:
    p.is_some()

fn g<T>(x: T?) -> bool:
    x.is_some()

fn gn<T>(x: T?) -> bool:
    x.is_none()
";

fn run(body: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{PRELUDE}\nfn main() -> i64:\n{body}\nmain = main()\n");
    let module = Parser::new(&source).parse().expect("source must parse");
    interpreter::evaluate_module(&module.items).expect("source must run") as i64
}

#[test]
fn optional_field_receiver_tests_presence() {
    let bits = run("    val w = W(m: Maybe(has: false))
    var bits = 0
    if w.chk(): bits = bits + 1
    if w.m.is_some(): bits = bits + 2
    if not w.m.is_none(): bits = bits + 4
    val wn = W(m: nil)
    if not wn.chk(): bits = bits + 8
    if wn.m.is_none(): bits = bits + 16
    return bits");
    assert_eq!(bits, 1 + 2 + 4 + 8 + 16);
}

#[test]
fn optional_local_receiver_tests_presence() {
    let bits = run("    val q: Maybe? = Maybe(has: false)
    var bits = 0
    if q.is_some(): bits = bits + 1
    if not q.is_none(): bits = bits + 2
    if q != nil:
        if q.is_some(): bits = bits + 4
    val e: Maybe? = nil
    if not e.is_some(): bits = bits + 8
    if e.is_none(): bits = bits + 16
    return bits");
    assert_eq!(bits, 1 + 2 + 4 + 8 + 16);
}

#[test]
fn optional_param_receiver_tests_presence() {
    let bits = run("    var bits = 0
    if take(Maybe(has: false)): bits = bits + 1
    if not take(nil): bits = bits + 2
    if not take_none(Maybe(has: false)): bits = bits + 4
    if take_none(nil): bits = bits + 8
    return bits");
    assert_eq!(bits, 1 + 2 + 4 + 8);
}

#[test]
fn generic_optional_param_ignores_user_top_level_fn() {
    let bits = run("    val t: text? = \"x\"
    val n: text? = nil
    var bits = 0
    if g(t): bits = bits + 1
    if not gn(t): bits = bits + 2
    if not g(n): bits = bits + 4
    if gn(n): bits = bits + 8
    return bits");
    assert_eq!(bits, 1 + 2 + 4 + 8);
}

#[test]
fn optional_receiver_with_non_bool_user_method_tests_presence() {
    let bits = run("    val k: K? = K(n: 1)
    var bits = 0
    if k.is_some() == true: bits = bits + 1
    val plain = K(n: 1)
    if plain.is_some() == 42: bits = bits + 2
    return bits");
    assert_eq!(bits, 1 + 2);
}

#[test]
fn non_optional_receiver_still_calls_user_method() {
    let bits = run("    val c: Maybe = Maybe(has: false)
    val u = Maybe(has: false)
    val q: Maybe? = Maybe(has: false)
    var bits = 0
    if not c.is_some(): bits = bits + 1
    if c.is_none(): bits = bits + 2
    if not u.is_some(): bits = bits + 4
    if val y = q:
        if not y.is_some(): bits = bits + 8
    if not q.unwrap().is_some(): bits = bits + 16
    return bits");
    assert_eq!(bits, 1 + 2 + 4 + 8 + 16);
}

#[test]
fn every_param_binding_route_and_option_spelling_tests_presence() {
    let bits = run("    var h = H(v: 1)
    var bits = 0
    if h.meth(Maybe(has: false)): bits = bits + 1
    if h.mme(Maybe(has: false)): bits = bits + 2
    if H.st(Maybe(has: false)): bits = bits + 4
    if take(p: Maybe(has: false)): bits = bits + 8
    val fv = take
    if fv(Maybe(has: false)): bits = bits + 16
    val ol: Option<Maybe> = Maybe(has: false)
    if ol.is_some(): bits = bits + 32
    if take_o(Maybe(has: false)): bits = bits + 64
    val oh = OH(m: Maybe(has: false))
    if oh.m.is_some(): bits = bits + 128
    val sh = SH(m: Maybe(has: false))
    if sh.m.is_some(): bits = bits + 256
    val a = A(w: W(m: Maybe(has: false)))
    if a.w.m.is_some(): bits = bits + 512
    return bits");
    assert_eq!(bits, 1023);
}

#[test]
fn same_name_rebinding_restores_the_declared_optional_mark() {
    let bits = run("    val q: Maybe? = Maybe(has: false)
    var bits = 0
    for q in [Maybe(has: false)]:
        if not q.is_some(): bits = bits + 1
    if q.is_some(): bits = bits + 2
    if val q = q:
        if not q.is_some(): bits = bits + 4
    if q.is_some(): bits = bits + 8
    return bits");
    assert_eq!(bits, 1 + 2 + 4 + 8);
}
