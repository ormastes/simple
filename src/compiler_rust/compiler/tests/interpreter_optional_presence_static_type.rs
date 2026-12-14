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

struct SMaybe:
    has: bool
    fn is_some() -> bool:
        self.has
    fn is_none() -> bool:
        not self.has

struct SW:
    m: SMaybe?

fn s_return(q: SMaybe?) -> bool:
    return q.is_some()

fn s_tail(q: SMaybe?) -> bool:
    q.is_some()

struct SP:
    c: Maybe
    n: i64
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

/// The declared-mark table keeps a cleared slot across loop iterations
/// (todo 896): an inner block's `val q: Maybe?` must never leave its mark on
/// the outer, non-optional `q`, on any iteration, and a block re-entered
/// every iteration must re-mark its own `T?` binding each time. A lambda
/// capturing a `T?` local keeps presence.
#[test]
fn loop_reentered_block_optional_mark_never_leaks_to_outer_binding() {
    let bits = run("    var bits = 0
    val q = Maybe(has: false)
    var i = 0
    while i < 3:
        if i >= 0:
            val q: Maybe? = Maybe(has: false)
            if q.is_some(): bits = bits + 1
        if not q.is_some(): bits = bits + 10
        val z: Maybe? = nil
        if z.is_none(): bits = bits + 100
        i = i + 1
    if not q.is_some(): bits = bits + 1000
    val r: Maybe? = Maybe(has: false)
    val f = \\: r.is_some()
    if f(): bits = bits + 10000
    return bits");
    assert_eq!(bits, 3 + 30 + 300 + 1000 + 10000);
}

#[test]
fn struct_value_object_optional_presence_on_self_update_return_tail_and_field_path() {
    let bits = run("    val q: SMaybe? = SMaybe(has: false)
    val qn: SMaybe? = nil
    val w = SW(m: SMaybe(has: false))
    val wn = SW(m: nil)
    val plain = SMaybe(has: false)
    var bits = 0
    val r_some = q.is_some()
    if r_some: bits = bits + 1
    val r_none = q.is_none()
    if not r_none: bits = bits + 2
    if s_return(q): bits = bits + 4
    if s_tail(q): bits = bits + 8
    val tail_block = if true:
        q.is_some()
    else:
        false
    if tail_block: bits = bits + 16
    val fw = w.m.is_some()
    if fw: bits = bits + 32
    val fwn = wn.m.is_none()
    if fwn: bits = bits + 64
    val r_nil_some = qn.is_some()
    if not r_nil_some: bits = bits + 128
    val r_nil_none = qn.is_none()
    if r_nil_none: bits = bits + 256
    val r_plain = plain.is_some()
    if not r_plain: bits = bits + 512
    return bits");
    assert_eq!(bits, 1023);
}

#[test]
fn noinit_var_optional_declaration_records_presence() {
    let bits = run("    var q: Maybe?
    q = Maybe(has: false)
    var qn: Maybe?
    qn = nil
    var qs: SMaybe?
    qs = SMaybe(has: false)
    var bits = 0
    if q.is_some(): bits = bits + 1
    if not q.is_none(): bits = bits + 2
    if not qn.is_some(): bits = bits + 4
    if qn.is_none(): bits = bits + 8
    val rs = qs.is_some()
    if rs: bits = bits + 16
    val clos = \\():
        var cq: Maybe?
        cq = Maybe(has: false)
        cq.is_some()
    if clos(): bits = bits + 32
    return bits");
    assert_eq!(bits, 63);
}

#[test]
fn capability_wrapped_optional_type_tests_presence() {
    let bits = run("    val qm: mut Maybe? = Maybe(has: false)
    val qi: iso Maybe? = Maybe(has: false)
    var bits = 0
    if qm.is_some(): bits = bits + 1
    if not qm.is_none(): bits = bits + 2
    if qi.is_some(): bits = bits + 4
    if not qi.is_none(): bits = bits + 8
    return bits");
    assert_eq!(bits, 15);
}

/// A destructuring `val`/`var` rebinds every name it binds with no declared
/// mark of its own, so a stale `T?` mark from an earlier `val q: Maybe?` must
/// not survive it: `q` is a plain `Maybe` and calls the user method (false).
#[test]
fn destructuring_rebind_clears_the_declared_optional_mark() {
    let bits = run("    var bits = 0
    val q: Maybe? = Maybe(has: false)
    val (q, r) = (Maybe(has: false), 1)
    if not q.is_some(): bits = bits + 1
    val p: Maybe? = Maybe(has: false)
    var (p, s) = (Maybe(has: false), 1)
    if not p.is_some(): bits = bits + 2
    if p.is_none(): bits = bits + 4
    val a: Maybe? = Maybe(has: false)
    val [a, b] = [Maybe(has: false), Maybe(has: false)]
    if not a.is_some(): bits = bits + 8
    val t: Maybe? = Maybe(has: false)
    val (t, u): (Maybe, i64) = (Maybe(has: false), 1)
    if not t.is_some(): bits = bits + 16
    val c: Maybe? = Maybe(has: false)
    val SP{c, n} = SP(c: Maybe(has: false), n: 1)
    if not c.is_some(): bits = bits + 32
    return bits");
    assert_eq!(bits, 1 + 2 + 4 + 8 + 16 + 32);
}

#[test]
fn module_level_destructuring_rebind_clears_the_declared_optional_mark() {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!(
        "{PRELUDE}
val q: Maybe? = Maybe(has: false)
val (q, z) = (Maybe(has: false), 1)
val stale = q.is_some()
fn main() -> i64:
    if stale: return 1
    0
main = main()
"
    );
    let module = Parser::new(&source).parse().expect("source must parse");
    assert_eq!(interpreter::evaluate_module(&module.items).expect("source must run"), 0);
}

/// The object's own class decides whether a field is declared optional, not
/// the class of the same name the EXECUTING module sees. Module `a` declares
/// `class W: m: Maybe2?`; `main` declares its own `class W: m: Maybe2` and
/// passes that W into `a`'s untyped `a_probe`, so `w.m` is a plain `Maybe2`
/// and `.is_some()` must call the user method (false). `a`'s own W keeps
/// presence (true).
#[test]
fn field_optionality_follows_the_objects_class_not_the_executing_module() {
    use std::collections::HashSet;
    use simple_compiler::pipeline::module_loader::load_module_with_imports;

    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(
        dir.path().join("a.spl"),
        "class Maybe2:
    has: bool
    fn is_some() -> bool:
        self.has

class W:
    m: Maybe2?

fn a_w() -> W:
    W(m: Maybe2(has: false))

fn a_probe(w) -> bool:
    w.m.is_some()
",
    )
    .expect("write a.spl");
    let main_path = dir.path().join("main.spl");
    std::fs::write(
        &main_path,
        "use a.{a_w, a_probe, Maybe2}

class W:
    m: Maybe2

fn main() -> i64:
    var bits = 0
    if not a_probe(W(m: Maybe2(has: false))): bits = bits + 1
    if a_probe(a_w()): bits = bits + 2
    bits
main = main()
",
    )
    .expect("write main.spl");

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = load_module_with_imports(&main_path, &mut HashSet::new()).expect("modules load");
    interpreter::set_current_file(Some(main_path.clone()));
    let bits = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    assert_eq!(bits.expect("source must run"), 1 + 2);
}

/// todo 899: a module that declares its own `class W` and imports ONLY
/// `Maybe2` from module `a` (which also declares a different `class W`) must
/// construct ITS OWN `W(..)`, never `a`'s. The class visible in the caller's
/// module scope (own declarations + explicit imports) beats a global by-name
/// pick.
#[test]
fn same_name_class_constructs_the_callers_own_not_an_unimported_modules() {
    use std::collections::HashSet;
    use simple_compiler::pipeline::module_loader::load_module_with_imports;

    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(
        dir.path().join("a.spl"),
        "class Maybe2:
    has: bool
    fn is_some() -> bool:
        self.has

class W:
    taga: i64

fn a_w() -> W:
    W(taga: 7)
",
    )
    .expect("write a.spl");
    let main_path = dir.path().join("main.spl");
    std::fs::write(
        &main_path,
        "use a.{a_w, Maybe2}

class W:
    tagb: i64

fn main() -> i64:
    val m = Maybe2(has: true)
    val w = W(tagb: 2)
    val aw = a_w()
    var bits = 0
    if w.tagb == 2: bits = bits + 1
    if aw.taga == 7: bits = bits + 2
    if m.is_some(): bits = bits + 4
    bits
main = main()
",
    )
    .expect("write main.spl");

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = load_module_with_imports(&main_path, &mut HashSet::new()).expect("modules load");
    interpreter::set_current_file(Some(main_path.clone()));
    let bits = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    assert_eq!(bits.expect("source must run"), 1 + 2 + 4);
}

/// Run `main_src` as the entry module with sibling modules `a.spl` / `b.spl`
/// loaded through the module loader; returns the value of `main`.
fn run_with_modules(a_src: &str, b_src: &str, main_src: &str) -> i32 {
    use simple_compiler::pipeline::module_loader::load_module_with_imports;
    use std::collections::HashSet;

    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(dir.path().join("a.spl"), a_src).expect("write a.spl");
    std::fs::write(dir.path().join("b.spl"), b_src).expect("write b.spl");
    let main_path = dir.path().join("main.spl");
    std::fs::write(&main_path, main_src).expect("write main.spl");
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = load_module_with_imports(&main_path, &mut HashSet::new()).expect("modules load");
    interpreter::set_current_file(Some(main_path.clone()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.expect("source must run")
}

const SAME_NAME_MAIN: &str = "use a.{a_w}
use b.{make_b}

fn main() -> i64:
    val aw = a_w()
    val bw = make_b()
    val bc = bw.copy_plus()
    var bits = 0
    if aw.taga == 7: bits = bits + 1
    if bw.tagb == 5: bits = bits + 2
    if bc.tagb == 6: bits = bits + 4
    bits
main = main()
";

/// todo 925: a METHOD of module b's `W` calling `W(..)` (reached from main via
/// an instance) constructs b's own `W`, not module a's same-named `W`.
#[test]
fn method_of_second_modules_class_constructs_its_own_same_name_class() {
    let bits = run_with_modules(
        "class W:\n    taga: i64\n\nfn a_w() -> W:\n    W(taga: 7)\n",
        "class W:\n    tagb: i64\n    fn copy_plus() -> W:\n        W(tagb: self.tagb + 1)\n\nfn make_b() -> W:\n    W(tagb: 5)\n",
        SAME_NAME_MAIN,
    );
    assert_eq!(bits, 1 + 2 + 4);
}

/// Prevention: the same shape with `struct` instead of `class`.
#[test]
fn method_of_second_modules_struct_constructs_its_own_same_name_struct() {
    let bits = run_with_modules(
        "struct W:\n    taga: i64\n\nfn a_w() -> W:\n    W(taga: 7)\n",
        "struct W:\n    tagb: i64\n    fn copy_plus() -> W:\n        W(tagb: self.tagb + 1)\n\nfn make_b() -> W:\n    W(tagb: 5)\n",
        SAME_NAME_MAIN,
    );
    assert_eq!(bits, 1 + 2 + 4);
}

/// todo 925: `receiver_declared_optional` must resolve the receiver's owner
/// class through `resolve_class_for_instance`, not the flat `classes` slot
/// where another module's colliding `W` may have won (optional vs non-optional).
#[test]
fn colliding_class_field_optional_presence_uses_instance_class_def() {
    let bits = run_with_modules(
        "class Maybe2:
    has: bool
    fn is_some() -> bool:
        self.has

class W:
    opt_m: Maybe2?

fn make_a() -> W:
    W(opt_m: Maybe2(has: false))
",
        "use a.{Maybe2}

class W:
    req_m: Maybe2

fn make_b() -> W:
    W(req_m: Maybe2(has: false))
",
        "use a.{make_a}
use b.{make_b}

fn main() -> i64:
    val aw = make_a()
    val bw = make_b()
    var bits = 0
    if aw.opt_m.is_some(): bits = bits + 1
    if not bw.req_m.is_some(): bits = bits + 2
    bits
main = main()
",
    );
    assert_eq!(bits, 1 + 2);
}

/// todo 925: lazy-module case for row 899 — `b` lazily imports `Maybe2` from `a`
/// (which also declares `W`), and `main` lazily imports `make_b` from `b`;
/// each module's `W(..)` and `b`'s method `W(..)` construct their own `W`.
#[test]
fn lazy_imported_modules_construct_their_own_same_name_class() {
    let bits = run_with_modules(
        "class Maybe2:
    has: bool
    fn is_some() -> bool:
        self.has

class W:
    taga: i64

fn a_w() -> W:
    W(taga: 7)
",
        "use lazy a.{Maybe2}

class W:
    tagb: i64
    fn copy_plus() -> W:
        W(tagb: self.tagb + 1)

fn make_b() -> W:
    W(tagb: 5)

fn b_maybe() -> bool:
    Maybe2(has: true).is_some()
",
        "use a.{a_w}
use lazy b.{make_b, b_maybe}

fn main() -> i64:
    val aw = a_w()
    val maybe_ok = b_maybe()
    val bw = make_b()
    val bc = bw.copy_plus()
    var bits = 0
    if aw.taga == 7: bits = bits + 1
    if maybe_ok: bits = bits + 2
    if bw.tagb == 5: bits = bits + 4
    if bc.tagb == 6: bits = bits + 8
    bits
main = main()
",
    );
    assert_eq!(bits, 1 + 2 + 4 + 8);
}
