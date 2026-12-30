//! Regression and coverage tests for
//! `seed_jit_scalar_for_class_parameter_crashes_2026-12-30`.
//!
//! A primitive scalar (`i64`, `f64`, `bool`, `char`, `u8`, etc.) bound to a
//! declared class/struct slot (free function arg, instance/trait/static method
//! arg, struct/class field initializer, typed `val`/`var` binding, or optional
//! class/struct slot) must fail at HIR lowering with `error[E1003]` and
//! `E-SCALAR-FOR-CLASS-ARG` naming the slot and target type, never silently
//! reaching Cranelift JIT to dereference the raw scalar as a pointer.

use simple_compiler::hir::{self, LOWERING_TYPE_ERROR_TAG, SCALAR_FOR_STRUCT_SLOT_MARKER};
use simple_parser::Parser;

fn lower(src: &str) -> Result<(), String> {
    let ast = Parser::new(src).parse().map_err(|e| format!("parse: {e}"))?;
    hir::lower(&ast).map(|_| ()).map_err(|e| format!("{e}"))
}

fn assert_rejected(case: &str, src: &str, expected_slot: &str, expected_type: &str) {
    match lower(src) {
        Ok(()) => panic!("{case}: scalar into class/struct slot must fail lowering"),
        Err(e) => {
            assert!(
                e.contains(LOWERING_TYPE_ERROR_TAG),
                "{case}: expected {LOWERING_TYPE_ERROR_TAG}, got: {e}"
            );
            assert!(
                e.contains(SCALAR_FOR_STRUCT_SLOT_MARKER),
                "{case}: expected {SCALAR_FOR_STRUCT_SLOT_MARKER}, got: {e}"
            );
            assert!(
                e.contains(expected_slot),
                "{case}: expected slot `{expected_slot}`, got: {e}"
            );
            assert!(
                e.contains(expected_type),
                "{case}: expected type `{expected_type}`, got: {e}"
            );
        }
    }
}

fn assert_accepted(case: &str, src: &str) {
    if let Err(e) = lower(src) {
        panic!("{case}: expected lowering to succeed, got: {e}");
    }
}

#[test]
fn scalar_for_class_and_struct_slots_are_rejected() {
    assert_rejected(
        "repro free fn i64 -> class",
        "class Exact:\n    nm: i64\n\nfn shown(e: Exact) -> i64:\n    e.nm\n\nfn main() -> i64:\n    val plain: i64 = 5\n    shown(plain)\n",
        "argument 1",
        "Exact",
    );
    assert_rejected(
        "free fn f64 literal -> struct",
        "struct Point:\n    x: f64\n\nfn get_x(p: Point) -> f64:\n    p.x\n\nfn main() -> i64:\n    val _ = get_x(1.5)\n    0\n",
        "argument 1",
        "Point",
    );
    assert_rejected(
        "free fn bool -> optional class",
        "class Exact:\n    nm: i64\n\nfn maybe(e: Exact?) -> i64:\n    0\n\nfn main() -> i64:\n    maybe(true)\n",
        "argument 1",
        "Exact",
    );
    assert_rejected(
        "instance method scalar -> class",
        "class Exact:\n    nm: i64\n\nclass Consumer:\n    base: i64\n    fn take(e: Exact) -> i64:\n        self.base + e.nm\n\nfn main() -> i64:\n    val c = Consumer(base: 1)\n    c.take(42)\n",
        "argument 1",
        "Exact",
    );
    assert_rejected(
        "static method scalar -> struct",
        "struct Point:\n    x: i64\n\nclass Ops:\n    static fn read_x(p: Point) -> i64:\n        p.x\n\nfn main() -> i64:\n    Ops.read_x(9)\n",
        "argument 1",
        "Point",
    );
    assert_rejected(
        "struct/class field initializer scalar -> class",
        "class Inner:\n    n: i64\n\nclass Outer:\n    inner: Inner\n\nfn main() -> i64:\n    val o = Outer(inner: 5)\n    o.inner.n\n",
        "field `Outer.inner`",
        "Inner",
    );
    assert_rejected(
        "typed val binding scalar -> class",
        "class Exact:\n    nm: i64\n\nfn main() -> i64:\n    val e: Exact = 5\n    e.nm\n",
        "binding `e`",
        "Exact",
    );
    assert_rejected(
        "Option<Class> free fn arg",
        "class Exact:\n    nm: i64\n\nfn f(e: Option<Exact>) -> i64:\n    if val x = e:\n        return x.nm\n    0\n\nfn main() -> i64:\n    f(5)\n",
        "argument 1",
        "Exact",
    );
    assert_rejected(
        "Option<Class> typed val binding",
        "class Exact:\n    nm: i64\n\nfn main() -> i64:\n    val e: Option<Exact> = 5\n    0\n",
        "binding `e`",
        "Exact",
    );
    assert_rejected(
        "Option<Class> field initializer",
        "class Exact:\n    nm: i64\n\nclass Outer:\n    e: Option<Exact>\n\nfn main() -> i64:\n    val o = Outer(e: 5)\n    0\n",
        "field `Outer.e`",
        "Exact",
    );
    assert_rejected(
        "named arg on instance method",
        "class Exact:\n    nm: i64\n\nclass Holder:\n    fn show(e: Exact) -> i64:\n        e.nm\n\nfn main() -> i64:\n    val h = Holder()\n    h.show(e: 5)\n",
        "argument 1",
        "Exact",
    );
    assert_rejected(
        "named arg on static method",
        "struct Point:\n    x: i64\n\nclass Ops:\n    static fn read_x(p: Point) -> i64:\n        p.x\n\nfn main() -> i64:\n    Ops.read_x(p: 9)\n",
        "argument 1",
        "Point",
    );
    assert_rejected(
        "named arg on trait method",
        "class Exact:\n    nm: i64\n\ntrait Sink:\n    fn take(e: Exact) -> i64\n\nclass Impl:\n    base: i64\n\nimpl Sink for Impl:\n    fn take(e: Exact) -> i64:\n        self.base + e.nm\n\nfn run_sink(s: dyn Sink) -> i64:\n    s.take(e: 5)\n\nfn main() -> i64:\n    val c: dyn Sink = Impl(base: 1)\n    run_sink(c)\n",
        "argument 1",
        "Exact",
    );
    assert_rejected(
        "reassignment to typed class var",
        "class Exact:\n    nm: i64\n\nfn main() -> i64:\n    var e: Exact = Exact(nm: 1)\n    e = 5\n    e.nm\n",
        "the assignment target",
        "Exact",
    );
    assert_rejected(
        "reassignment to typed class field",
        "class Exact:\n    nm: i64\n\nclass Boxed:\n    e: Exact\n\nfn main() -> i64:\n    var b = Boxed(e: Exact(nm: 1))\n    b.e = 5\n    b.e.nm\n",
        "the assignment target",
        "Exact",
    );
}

#[test]
fn valid_class_struct_optional_generic_any_and_extern_calls_still_compile() {
    assert_accepted(
        "valid class, struct, nil optional, generic T, and any",
        r#"
class Exact:
    nm: i64

struct Pair:
    a: i64
    b: i64

fn shown(e: Exact) -> i64:
    e.nm

fn maybe(e: Exact?) -> i64:
    0

fn pair_sum(p: Pair) -> i64:
    p.a + p.b

fn id<T>(x: T) -> T:
    x

fn take_any(x: any) -> i64:
    1

fn main() -> i64:
    val e = Exact(nm: 5)
    val p = Pair(a: 2, b: 3)
    shown(e) + maybe(nil) + maybe(Some(e)) + pair_sum(p) + id(4) + take_any(5)
"#,
    );
    assert_accepted(
        "extern fn with struct parameter skipped",
        r#"
struct Handle:
    raw: i64

extern fn c_use_handle(h: Handle) -> i64

fn main() -> i64:
    c_use_handle(0)
"#,
    );
}

#[test]
fn erased_runtime_payload_accessors_are_accepted_while_genuine_scalars_stay_rejected() {
    assert_accepted(
        "rt_enum_payload direct and via unannotated local into struct slot",
        r#"
struct Inner:
    n: i64

extern fn rt_enum_payload<T>(value: T) -> i64

fn unpack(kind: i64) -> Inner:
    val payload = rt_enum_payload(kind)
    val inner: Inner = payload
    inner
"#,
    );
    assert_accepted(
        "rt_tuple_get direct into struct binding and typed call arg",
        r#"
struct LocalId:
    id: i64

extern fn rt_tuple_get(tuple: i64, index: i64) -> i64

fn use_local(l: LocalId) -> i64:
    l.id

fn unpack(payload: i64) -> i64:
    val dest: LocalId = rt_tuple_get(payload, 0)
    use_local(dest) + use_local(rt_tuple_get(payload, 1))
"#,
    );
    assert_accepted(
        "thin SFFI wrappers around rt_enum_payload and rt_tuple_get",
        r#"
struct LocalId:
    id: i64

extern fn rt_enum_payload<T>(value: T) -> i64
extern fn rt_tuple_get(tuple: i64, index: i64) -> i64

fn _sffi_enum_payload<T>(value: T) -> i64:
    unsafe:
        rt_enum_payload(value)

fn _sffi_tuple_get_i64(tuple: i64, index: i64) -> i64:
    unsafe:
        rt_tuple_get(tuple, index)

fn take_local(l: LocalId) -> i64:
    l.id

fn unpack(kind: i64) -> i64:
    val payload = _sffi_enum_payload<i64>(kind)
    val local: LocalId = payload
    val dest: LocalId = _sffi_tuple_get_i64(payload, 0)
    local.id + dest.id + take_local(_sffi_tuple_get_i64(payload, 1))
"#,
    );
    assert_rejected(
        "literal 0 into single-field struct LocalId binding still rejected",
        "struct LocalId:\n    id: i64\n\nfn main() -> i64:\n    var x: LocalId = 0\n    x.id\n",
        "binding `x`",
        "LocalId",
    );
    assert_rejected(
        "arithmetic on rt_enum_payload result is genuine scalar and rejected",
        "struct Inner:\n    n: i64\n\nextern fn rt_enum_payload<T>(value: T) -> i64\n\nfn bad(kind: i64) -> i64:\n    val x = rt_enum_payload(kind) + 1\n    val inner: Inner = x\n    inner.n\n",
        "binding `inner`",
        "Inner",
    );
    assert_rejected(
        "erased payload local reassigned to literal scalar is rejected",
        "struct Inner:\n    n: i64\n\nextern fn rt_enum_payload<T>(value: T) -> i64\n\nfn bad(kind: i64) -> i64:\n    var payload = rt_enum_payload(kind)\n    payload = 5\n    val inner: Inner = payload\n    inner.n\n",
        "binding `inner`",
        "Inner",
    );
    assert_rejected(
        "compound assign with rt_enum_payload produces scalar and is rejected",
        "struct Inner:\n    n: i64\n\nextern fn rt_enum_payload<T>(value: T) -> i64\n\nfn bad(kind: i64) -> i64:\n    var x = 1\n    x += rt_enum_payload(kind)\n    val inner: Inner = x\n    inner.n\n",
        "binding `inner`",
        "Inner",
    );
    assert_rejected(
        "ordinary i64 helper function result into struct param still rejected",
        "struct Ctx:\n    handle: i64\n    alive: bool\n\nfn make_handle() -> i64:\n    1\n\nfn take_ctx(c: Ctx) -> i64:\n    c.handle\n\nfn main() -> i64:\n    val h = make_handle()\n    take_ctx(h)\n",
        "argument 1",
        "Ctx",
    );
    assert_rejected(
        "plain i64 parameter into struct binding still rejected",
        "struct Inner:\n    n: i64\n\nfn bad(raw: i64) -> i64:\n    val inner: Inner = raw\n    inner.n\n",
        "binding `inner`",
        "Inner",
    );
}
