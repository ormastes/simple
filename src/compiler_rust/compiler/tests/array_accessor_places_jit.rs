//! Decision 21 in the JIT: a tested `val x = a.pop()` used as a plain `T`, and
//! the refusal of `f(a.pop())` into a plain parameter (amendment 1).
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

/// `use_of_o` reads `o`, the tested value 11, as a plain `i64`.
fn tested_use(use_of_o: &str) -> i64 {
    run_jit(&format!(
        "class Holder:\n    v: i64\nstruct Slot:\n    v: i64\nenum Shape:\n    Dot(v: i64)\n    Bare\nfn id(n: i64) -> i64:\n    n\nfn main() -> i64:\n    var xs: [i64] = [11]\n    val o = xs.pop()\n    val present = o != nil\n    if not present: return 1\n{use_of_o}\n"
    ))
}

fn refusal(body: &str) -> String {
    let source = format!(
        "enum Shape:\n    Dot(v: i64)\n    Bare\nclass Sink:\n    n: i64\n    fn take(x: i64) -> i64:\n        x\n    static fn put(x: i64) -> i64:\n        x\nclass Stack:\n    n: i64\n    me pop() -> i64:\n        self.n\nfn take(x: i64) -> i64:\n    x\nfn keep(x: i64?) -> i64:\n    x ?? 9\nfn any_of<T>(x: T) -> i64:\n    1\nfn main() -> i64:\n    var xs: [i64] = [4]\n{body}\n"
    );
    let ast = Parser::new(&source).parse().expect("parse");
    match hir::lower(&ast) {
        Ok(_) => "accepted".to_string(),
        Err(error) => error.to_string(),
    }
}

macro_rules! tested_use_is_plain {
    ($($name:ident: $use_of_o:expr;)*) => {$(
        #[test]
        fn $name() {
            assert_eq!(tested_use($use_of_o), 11);
        }
    )*};
}

tested_use_is_plain! {
    tested_binding_in_a_class_field: "    val h = Holder(v: o)\n    h.v";
    tested_binding_in_a_struct_field: "    val h = Slot(v: o)\n    h.v";
    tested_binding_as_an_argument: "    id(o)";
    tested_binding_in_an_array_literal: "    val ys: [i64] = [o]\n    ys[0]";
    tested_binding_pushed: "    var ys: [i64] = []\n    ys.push(o)\n    ys[0]";
    tested_binding_as_an_index: "    var ys: [i64] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]\n    ys[o]";
    tested_binding_assigned: "    var n = 0\n    n = o\n    n";
    tested_binding_assigned_to_a_field: "    var h = Holder(v: 0)\n    h.v = o\n    h.v";
    tested_binding_returned: "    return o";
    tested_binding_in_an_enum_payload: "    match Shape.Dot(o):\n        case Shape.Dot(v): v\n        case Shape.Bare: 2";
    tested_binding_in_a_sum: "    o + 0";
}

#[test]
fn a_direct_argument_into_a_plain_parameter_is_refused() {
    for (body, callee, method) in [
        ("    take(xs.pop())", "take", "pop"),
        ("    take(xs.first())", "take", "first"),
        ("    take(xs.last())", "take", "last"),
        ("    val s = Sink(n: 1)\n    s.take(xs.last())", "Sink.take", "last"),
        ("    Sink.put(xs.last())", "Sink.put", "last"),
        ("    val e = Shape.Dot(xs.last())\n    0", "Shape.Dot", "last"),
    ] {
        let error = refusal(body);
        let expected = format!(
            "call '{callee}': argument type mismatch at 0: optional 'i64?' value from `.{method}()` into non-optional parameter (declared 'i64')"
        );
        assert!(error.contains(&expected), "{body}: {error}");
    }
}

#[test]
fn an_optional_generic_or_checked_argument_is_accepted() {
    for body in [
        "    keep(xs.pop())",
        "    any_of(xs.pop())",
        "    take(xs.pop().unwrap())",
        "    take(xs.pop() ?? 9)",
        "    val p = xs.last()\n    take(p)",
        "    var s = Stack(n: 3)\n    take(s.pop())",
        "    take(xs.remove(0))",
    ] {
        assert_eq!(refusal(body), "accepted", "{body}");
    }
}

/// `T(k: 1).m(xs.last())` with `m(x: i64?)`, for every kind of method. The
/// name row of a method drops the `?`, so the refusal has to ask the optional row.
#[test]
fn a_direct_argument_into_an_optional_method_parameter_is_accepted() {
    const DECLS: &str = "trait Reader:\n    fn read(x: i64?) -> i64\nstruct Slot:\n    k: i64\n    fn or_nine(x: i64?) -> i64: x ?? 9\n    fn plus(x: i64?, y: i64 = 2) -> i64: (x ?? 9) + y\n    static fn pick(x: i64?) -> i64: x ?? 9\nimpl Reader for Slot:\n    fn read(x: i64?) -> i64: x ?? 9\nclass Holder:\n    k: i64\n    fn or_nine(x: i64?) -> i64: x ?? 9\nfn through(r: Reader, xs: [i64]) -> i64:\n    r.read(xs.last())\n";
    for (call, want) in [
        ("Slot(k: 1).or_nine(xs.last())", 6),
        ("Slot(k: 1).or_nine(x: xs.first())", 4),
        ("Slot(k: 1).or_nine(xs.pop())", 6),
        ("Slot(k: 1).plus(xs.last())", 8),
        ("Slot.pick(xs.last())", 6),
        ("Holder(k: 1).or_nine(xs.last())", 6),
        ("Slot(k: 1).read(xs.last())", 6),
        ("through(Slot(k: 1), xs)", 6),
    ] {
        assert_eq!(run_jit(&format!("{DECLS}fn main() -> i64:\n    var xs: [i64] = [4, 6]\n    {call}\n")), want, "{call}");
    }
}
