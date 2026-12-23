//! Decision 21 in the JIT: a tested `val x = a.pop()` used as a plain `T`, and
//! the refusal of `f(a.pop())` into a plain parameter (amendment 1).
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn run_jit(source: &str) -> i64 {
    run_jit_function(source, "main")
}

/// `main` returns a C `int`; a wider result needs a function of another name.
fn run_jit_function(source: &str, name: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile");
    unsafe { jit.call_i64_void(name).expect("execute") }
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

/// The value in a `T?` place, not only that the program is accepted: 9 for an
/// empty array (the JIT gave 3, the nil word), 3 for a present 3.
#[test]
fn a_direct_accessor_in_an_optional_place_keeps_its_absence() {
    const DECLS: &str = "struct Slot:\n    v: i64?\n    fn or_nine(x: i64?) -> i64: x ?? 9\n    static fn pick(x: i64?) -> i64: x ?? 9\nenum Shape:\n    Dot(v: i64?)\n    Bare\nfn keep(x: i64?) -> i64: x ?? 9\nfn either<A>(x: A?, d: A) -> A: x ?? d\nfn tail(a: [i64]) -> i64?:\n    a.last()\n";
    for expr in [
        "keep(xs.last())",
        "keep(x: xs.first())",
        "keep(xs.pop())",
        "either(xs.last(), 9)",
        "Slot(v: 1).or_nine(xs.last())",
        "Slot(v: 1).or_nine(x: xs.last())",
        "Slot.pick(xs.last())",
        "tail(xs) ?? 9",
        "Slot(v: xs.last()).v ?? 9",
        "if xs.last().is_none(): 9 else: 3",
    ] {
        for (array, want) in [("[3]", 3), ("[]", 9)] {
            let source = format!("{DECLS}fn main() -> i64:\n    var xs: [i64] = {array}\n    {expr}\n");
            assert_eq!(run_jit(&source), want, "{expr} of {array}");
        }
    }
}

#[test]
fn a_method_on_an_optional_field_reads_the_payload() {
    let source = "class Counter:\n    n: i64\n    fn value() -> i64: self.n\nclass Holder:\n    c: Counter?\nfn find(k: i64) -> Counter?:\n    if k > 0: return Some(Counter(n: k))\n    None\nfn main() -> i64:\n    val h = Holder(c: find(8))\n    if h.c != None: return h.c.value()\n    0\n";
    assert_eq!(run_jit(source), 8);
}

/// The slot word itself is the `T?`: 3, false and a wide word stay present.
#[test]
fn an_optional_accessor_of_every_integer_type_keeps_its_value() {
    for (element, array, default, want) in [
        ("i64", "[3]", "9", 3),
        ("i64", "[0]", "9", 0),
        ("i64", "[1152921504606846979]", "9", 1152921504606846979),
        ("i64", "[-1152921504606846979]", "9", -1152921504606846979),
        ("i64", "[-9223372036854775807]", "9", -9223372036854775807),
        ("u8", "[3u8]", "9u8", 3),
        ("i32", "[3i32]", "9i32", 3),
        ("u64", "[9223372036854775809u64]", "9u64", -9223372036854775807),
        ("i64", "[]", "9", 9),
        ("u8", "[]", "9u8", 9),
    ] {
        let source = format!(
            "fn through(x: {element}?) -> {element}?: x\nfn probe() -> i64:\n    val xs: [{element}] = {array}\n    val p = xs.last()\n    val present = p != nil\n    val q: {element}? = xs.last()\n    val a = (p ?? {default}) as i64\n    val b = (q ?? {default}) as i64\n    val c = (through(xs.last()) ?? {default}) as i64\n    if a != b or b != c or present != (xs.len() > 0): return 77\n    a\n"
        );
        assert_eq!(run_jit_function(&source, "probe"), want, "[{element}] {array}");
    }
    for (array, want) in [("[true]", 1), ("[false]", 0), ("[]", 9)] {
        let source = format!(
            "fn code(x: bool?) -> i64:\n    if x == nil: return 9\n    if x ?? true: return 1\n    0\nfn main() -> i64:\n    val xs: [bool] = {array}\n    code(xs.last())\n"
        );
        assert_eq!(run_jit(&source), want, "[bool] {array}");
    }
}

/// Every call form and place of the fixture, for one element type at a time:
/// a list with one value gives 3 everywhere, an empty list 9.
#[test]
fn an_accessor_in_an_optional_place_tells_absent_from_three_for_every_type() {
    let fixture = include_str!("../../../../test/fixtures/compiler/seed_group2/accessor_argument/accept_types.spl");
    let (declarations, _) = fixture.split_once("fn main():").expect("main");
    let mut wrong = Vec::new();
    for (name, element, value) in [
        ("I", "i64", "3"),
        ("B", "bool", "true"),
        ("T", "text", "\"abc\""),
        ("F", "f64", "3.0"),
        ("P", "Point", "Point(k: 3)"),
    ] {
        for (list, expected) in [(value, 333333333333_i64), ("", 999999999999)] {
            for function in ["calls", "places"] {
                let source = format!(
                    "{declarations}fn probe() -> i64:\n    val a: [{element}] = [{list}]\n    {function}{name}(a)\n"
                );
                let got = run_jit_function(&source, "probe");
                if got != expected {
                    wrong.push(format!("{function} for [{list}] of {element}: {got}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// An accessor in an arm of an expression, under a condition with a method call.
#[test]
fn an_accessor_in_an_arm_of_an_optional_place_keeps_its_absence() {
    let mut wrong = Vec::new();
    for (element, three, nine) in [("i64", "3", "9"), ("u8", "3u8", "9u8"), ("f64", "3.0", "9.0")] {
        for arms in [
            "if a.len() < 9: a.last() else: nil",
            "if a.len() < 9: a.last() else: THREE",
            "if a.len() > 9: nil else: a.first()",
            "if a.len() > 9: THREE else: a.first()",
            "if a.len() > 9: nil elif a.len() > 8: THREE else: a.first()",
            "if val k = some(1): a.last() else: nil",
            "match a.len():\n        case 7: nil\n        case _: a.last()",
            "match a.len():\n        case 7: THREE\n        case _: a.last()",
        ] {
            let arms = arms.replace("THREE", three);
            for (list, want) in [(three, 3), ("", 9)] {
                let decls = format!(
                    "struct Slot:\n    v: {element}?\nfn some(n: i64) -> i64?:\n    if n > 0: return n\n    nil\nfn tail(a: [{element}]) -> {element}?:\n    {arms}\nfn early(a: [{element}]) -> {element}?:\n    return {arms}\n"
                );
                for value in [
                    format!("    val v: {element}? = {arms}\n    v"),
                    "    tail(a)".to_string(),
                    "    early(a)".to_string(),
                ] {
                    let source = format!(
                        "{decls}fn probe(a: [{element}]) -> {element}?:\n{value}\nfn main() -> i64:\n    val a: [{element}] = [{list}]\n    (probe(a) ?? {nine}) as i64\n"
                    );
                    let got = run_jit(&source);
                    if got != want {
                        wrong.push(format!("[{list}] of {element}, {arms:?}, {value:?}: {got}"));
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Every way to read a present float: 0.1 has low mantissa bits, which a wrong
/// decoder loses. `expect` still loses them, so it is only near:
/// seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27.
#[test]
fn a_float_accessor_is_read_exactly_in_every_form() {
    let mut wrong = Vec::new();
    for element in ["f64", "f32"] {
        for body in [
            "    val p = a.last()\n    if p.is_none(): return 9.0\n    p",
            "    val p = a.last()\n    if p.is_none(): return 9.0\n    p.unwrap()",
            "    val p: T? = a.last()\n    if p.is_none(): return 9.0\n    p.unwrap()",
            "    val p = a.last()\n    p.unwrap_or(9.0)",
            "    val p = a.last()\n    p ?? 9.0",
            "    val p = a.last()\n    match p:\n        case Some(v): v\n        case None: 9.0",
            "    if val v = a.last(): v else: 9.0",
            "    a.last().unwrap()",
            "    a.last().unwrap_or(9.0)",
            "    a.last() ?? 9.0",
            "    val p = a.last()\n    if p == nil: return 9.0\n    val l: [T] = [p, 2.5]\n    l[0]",
        ] {
            let body = body.replace('T', element);
            let source = format!(
                "fn read(a: [{element}]) -> {element}:\n{body}\nfn main() -> i64:\n    val a: [{element}] = [2.5, 0.1]\n    if read(a) == a[1]: 1 else: 0\n"
            );
            if run_jit(&source) != 1 {
                wrong.push(source);
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
    let near = "fn main() -> i64:\n    val a: [f64] = [0.1]\n    val e = a.last().expect(\"no value\")\n    if e > 0.0999 and e < 0.1001: 1 else: 0\n";
    assert_eq!(run_jit(near), 1);
}

/// `[3].last().unwrap_or(9)` gave 9: the plain word 3 was taken for nil.
#[test]
fn a_default_after_an_accessor_is_used_for_an_empty_list_only() {
    let mut wrong = Vec::new();
    for (element, three, nine) in [("i64", "3", "9"), ("u8", "3u8", "9u8"), ("u8", "3u8", "9"), ("i32", "3i32", "9i32"), ("f64", "3.0", "9.0")] {
        for method in ["last", "first", "pop"] {
            for (list, want) in [(three, 3), ("", 9)] {
                let source = format!(
                    "fn main() -> i64:\n    var a: [{element}] = [{list}]\n    a.{method}().unwrap_or({nine}) as i64\n"
                );
                let got = run_jit(&source);
                if got != want {
                    wrong.push(format!("[{list}] of {element}, {method}, {nine}: {got}"));
                }
            }
        }
    }
    let code = "fn code(x: bool) -> i64:\n    if x: 1 else: 0\n";
    // `false` as the default of an absent `bool?` reads as true, for a variable too:
    // seed_jit_bool_optional_unwrap_or_false_is_true_2026-12-24.
    for (list, default, want) in [("", "true", 1), ("false", "true", 0), ("true", "false", 1)] {
        let source = format!("{code}fn main() -> i64:\n    val a: [bool] = [{list}]\n    code(a.last().unwrap_or({default}))\n");
        let got = run_jit(&source);
        if got != want {
            wrong.push(format!("[{list}] of bool, {default}: {got}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// `x.?` lowers to "the payload or nil", which a bool slot must not refuse as a
/// join with a nil arm; an i64 slot must.
#[test]
fn a_presence_test_is_accepted_in_a_bool_slot_only() {
    let source = |callee: &str| {
        format!("fn ask(b: bool) -> i64:\n    if b: 1 else: 2\nfn add(n: i64) -> i64:\n    n\nfn some(n: i64) -> i64?:\n    if n > 0: return n\n    nil\nfn main() -> i64:\n    val x = some(4)\n    {callee}\n")
    };
    assert_eq!(run_jit(&source("ask(x.?) * 10 + ask(some(0).?)")), 12);
    let ast = Parser::new(&source("add(x.?)")).parse().expect("parse");
    let error = hir::lower(&ast).err().expect("refused").to_string();
    assert!(error.contains("one arm of its value is `nil`"), "{error}");
}
