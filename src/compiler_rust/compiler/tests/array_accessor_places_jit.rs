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

/// Every shape of an argument for a `T?` parameter against every kind of callee.
/// `s.at(if c: nil else: 3)` was refused, because the name row of a method drops
/// the `?`; an accessor in an arm gave 3 for an empty list.
#[test]
fn every_argument_shape_fits_an_optional_parameter_of_every_callee() {
    // Type, a value, another value, how a result is read.
    let types = [
        ("i64", "3", "9", ""),
        ("bool", "false", "true", ""),
        ("f64", "3.5", "9.5", ""),
        ("text", "\"v\"", "\"d\"", ""),
        ("P", "P(k: 3)", "P(k: 9)", ".k"),
    ];
    // Argument (`n` is 0, `e` empty, `a` holds the value, `o` absent, `p` present), present?
    let shapes = [
        ("V", true),
        ("nil", false),
        ("e.last()", false),
        ("a.last()", true),
        ("o", false),
        ("p", true),
        ("if n == 0: nil else: V", false),
        ("if n == 1: nil else: V", true),
        ("if n == 0: e.last() else: V", false),
        ("if n == 1: V else: e.last()", false),
        ("if n == 0: a.last() else: nil", true),
        ("if n == 0: e.last() else: nil", false),
        ("match n:\n        case 0: nil\n        case _: V", false),
        ("match n:\n        case 1: nil\n        case _: V", true),
        ("match n:\n        case 0: e.last()\n        case _: V", false),
        ("o ?? V", true),
        ("e.last() ?? V", true),
        ("p.?", true),
        ("o.?", false),
    ];
    let calls = [
        "keep(@)",
        "keep(x: @)",
        "either(@, D)R",
        "later(@)",
        "later(x: @)",
        "later_any(@, D)R",
        "S.st(@, D)R",
        "s.sel(@, D)R",
        "G<TY>(d: D).pick(@)R",
        "S.pick(@)",
        "S.pick(x: @)",
        "s.at(@)",
        "s.at(x: @)",
        "s.two(1.5, @)",
        "s.two(y: 1.5, x: @)",
        "c.at(@)",
        "c.at(x: @)",
        "s.read(@)",
        "s.read(x: @)",
        "r.read(@)",
        "r.read(x: @)",
        "g(@)",
        "keep(SF(v: @).v)",
        "keep(CF(v: @).v)",
    ];
    let mut wrong = Vec::new();
    for (ty, value, other, read) in types {
        let result = if ty == "P" { "i64" } else { ty };
        let body = format!("(x ?? {other}){read}");
        for (shape, present) in shapes {
            // `.?` in a value place is defined for a bool here; `[].last() ?? false`
            // is seed_jit_empty_bool_accessor_coalesce_is_true_2026-12-24.
            if (shape.ends_with(".?") && ty != "bool") || (shape == "e.last() ?? V" && ty == "bool") {
                continue;
            }
            let want = format!("{}{read}", if present { value } else { other });
            let mut source = format!(
                "struct P:\n    k: i64\ntrait Rd:\n    fn read(x: {ty}?) -> {result}\nstruct S:\n    k: i64\n    fn at(x: {ty}?) -> {result}: {body}\n    fn two(y: f64, x: {ty}?) -> {result}: {body}\n    static fn pick(x: {ty}?) -> {result}: {body}\n    fn sel<A>(x: A?, d: A) -> A: x ?? d\n    static fn st<A>(x: A?, d: A) -> A: x ?? d\nclass G<A>:\n    d: A\n    fn pick(x: A?) -> A: x ?? self.d\nimpl Rd for S:\n    fn read(x: {ty}?) -> {result}: {body}\nclass C:\n    k: i64\n    fn at(x: {ty}?) -> {result}: {body}\nstruct SF:\n    v: {ty}?\nclass CF:\n    v: {ty}?\nfn keep(x: {ty}?) -> {result}: {body}\nfn either<A>(x: A?, d: A) -> A: x ?? d\nfn run(r: Rd, n: i64) -> i64:\n    val e: [{ty}] = []\n    val a: [{ty}] = [{value}]\n    val o: {ty}? = nil\n    val p: {ty}? = {value}\n    val s = S(k: 1)\n    val c = C(k: 1)\n    val g: fn({ty}?) -> {result} = \\x: {body}\n    val want: {result} = {want}\n    var bad = 0\n"
            );
            for (i, call) in calls.iter().enumerate() {
                let call = call.replace("D)", &format!("{other})")).replace(")R", &format!("){read}")).replace("TY", ty);
                let call = call.replace('@', &shape.replace('V', value));
                // The result of a generic method into a typed local is a tagged word:
                // seed_jit_generic_method_result_not_unboxed_2026-12-24.
                let erased = call.starts_with("s.sel") || call.starts_with("G<");
                // seed_jit_record_field_of_erased_result_falls_back_2026-12-24.
                if ty == "P" && (erased || call.starts_with("S.st")) {
                    continue;
                }
                let (declared, test) = match erased {
                    true => (String::new(), format!("\"{{out{i}}}\" != \"{{want}}\"")),
                    false => (format!(": {result}"), format!("out{i} != want")),
                };
                source += &format!("    val out{i}{declared} = {call}\n    if {test}: bad = bad + {}\n", 1u64 << i);
            }
            source += "    bad\nfn table() -> i64: run(S(k: 1), 0)\nfn later_any<A>(x: A?, d: A) -> A: x ?? d\n";
            source += &format!("fn later(x: {ty}?) -> {result}: {body}\n");
            let ast = Parser::new(&source).parse().expect("parse");
            if let Err(error) = hir::lower(&ast) {
                wrong.push(format!("{ty}, {shape}: {error}"));
                continue;
            }
            let bad = run_jit_function(&source, "table");
            for (i, call) in calls.iter().enumerate() {
                if bad >> i & 1 == 1 {
                    wrong.push(format!("{ty}, {shape}: {call}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{} wrong: {wrong:#?}", wrong.len());
}

/// A join with a nil arm into a plain slot: a static, named or trait object call
/// took it, and a plain `bool` got true for a present false.
#[test]
fn a_join_with_a_nil_arm_is_refused_for_a_plain_parameter_of_every_callee() {
    let mut taken = Vec::new();
    for (ty, value) in [("i64", "3"), ("bool", "false"), ("f64", "3.5")] {
        for arm in ["if n == 0: V else: nil", "if n == 0: nil else: V", "if n == 0: a.last() else: nil"] {
            for call in [
                "keep(@)", "keep(x: @)", "S.pick(@)", "S.pick(x: @)", "s.at(@)", "s.at(x: @)", "s.two(1.5, @)", "s.two(x: @, y: 1.5)",
                "s.read(@)", "s.read(x: @)", "r.read(@)", "r.read(x: @)", "later(@)", "later(x: @)", "SF(v: @).v",
            ] {
                let call = call.replace('@', &arm.replace('V', value));
                let source = format!(
                    "trait Rd:\n    fn read(x: {ty}) -> {ty}\nstruct S:\n    k: i64\n    fn at(x: {ty}) -> {ty}: x\n    fn two(y: f64, x: {ty}) -> {ty}: x\n    static fn pick(x: {ty}) -> {ty}: x\nimpl Rd for S:\n    fn read(x: {ty}) -> {ty}: x\nstruct SF:\n    v: {ty}\nfn keep(x: {ty}) -> {ty}: x\nfn run(r: Rd, n: i64) -> {ty}:\n    val a: [{ty}] = [{value}]\n    val s = S(k: 1)\n    {call}\nfn later(x: {ty}) -> {ty}: x\n"
                );
                let ast = Parser::new(&source).parse().expect("parse");
                match hir::lower(&ast) {
                    Err(error) if error.to_string().contains("one arm of its value is `nil`") => {}
                    other => taken.push(format!("{ty}, {call}: {:?}", other.err().map(|e| e.to_string()))),
                }
            }
        }
    }
    assert!(taken.is_empty(), "{} not refused: {taken:#?}", taken.len());
}

/// Every way to read a `T?` parameter, in its three spellings, from an accessor.
#[test]
fn every_reader_of_an_optional_parameter_takes_an_accessor() {
    let mut wrong = Vec::new();
    for (ty, value, other) in [("i64", "3", "9"), ("bool", "false", "true"), ("f64", "3.5", "9.5"), ("text", "\"v\"", "\"d\"")] {
        for spelling in [format!("{ty}?"), format!("Option<{ty}>"), "Al?".to_string()] {
            let mut readers = vec![
                (format!("if val v = x: v else: {other}"), true),
                (format!("match x:\n        case Some(v): v\n        case None: {other}"), true),
                (format!("x.unwrap_or({other})"), true),
            ];
            // Left out, wrong before too: `unwrap`, `expect` of a bool
            // (seed_jit_bool_optional_unwrap_false_is_true_2026-12-24) and `map` of
            // anything but an integer (seed_jit_optional_map_of_present_value_2026-12-24).
            if ty == "bool" {
                readers.push((format!("if x != nil: x else: {other}"), true));
            } else {
                readers.push(("x.unwrap()".to_string(), false));
                readers.push(("x.expect(\"m\")".to_string(), false));
                readers.push((format!("if x.is_some(): x.unwrap() else: {other}"), true));
            }
            if ty == "i64" {
                readers.push((format!("x.map(\\y: y) ?? {other}"), true));
            }
            for (reader, takes_absent) in readers {
                let calls = [
                    ("keep(a.last())", value, true),
                    ("S.pick(if n == 0: a.last() else: nil)", value, true),
                    ("s.at(if n == 0: a.last() else: nil)", value, true),
                    // seed_jit_accessor_into_option_method_parameter_2026-12-24
                    ("s.at(a.last())", value, !spelling.starts_with("Option")),
                    ("keep(e.last())", other, takes_absent),
                    ("s.at(e.last())", other, takes_absent),
                    ("S.pick(e.last())", other, takes_absent),
                ];
                let method = reader.replace('\n', "\n    ");
                let mut source = format!(
                    "type Al = {ty}\nstruct S:\n    k: i64\n    fn at(x: {spelling}) -> {ty}:\n        {method}\n    static fn pick(x: {spelling}) -> {ty}:\n        {method}\nfn keep(x: {spelling}) -> {ty}:\n    {reader}\nfn table() -> i64:\n    val n = 0\n    val s = S(k: 1)\n    val a: [{ty}] = [{value}]\n    val e: [{ty}] = []\n    var bad = 0\n"
                );
                for (i, (call, want, _)) in calls.iter().enumerate().filter(|(_, c)| c.2) {
                    source += &format!("    if {call} != {want}: bad = bad + {}\n", 1u64 << i);
                }
                source += "    bad\n";
                let bad = run_jit_function(&source, "table");
                for (i, (call, ..)) in calls.iter().enumerate() {
                    if bad >> i & 1 == 1 {
                        wrong.push(format!("{spelling} of {ty}, {reader}: {call}"));
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{} wrong: {wrong:#?}", wrong.len());
}

/// An empty list's accessor in an `Option<T>` place was a `None` object, which
/// `x != nil` took for present.
#[test]
fn every_presence_test_of_an_optional_parameter_agrees_for_an_accessor() {
    let mut wrong = Vec::new();
    for (ty, value) in [("i64", "3"), ("bool", "false"), ("f64", "3.5"), ("text", "\"v\"")] {
        for spelling in [format!("{ty}?"), format!("Option<{ty}>")] {
            for test in ["x != nil", "not (x == nil)", "x != None", "x.is_some()", "not x.is_none()"] {
                let mut source = format!(
                    "fn there(x: {spelling}) -> i64:\n    if {test}: 1 else: 0\nfn table() -> i64:\n    val a: [{ty}] = [{value}]\n    val e: [{ty}] = []\n    val n = 0\n    val p: {spelling} = a.last()\n    val q: {spelling} = e.last()\n    var bad = 0\n"
                );
                let calls = [
                    ("there(a.last())", 1),
                    ("there(e.last())", 0),
                    ("there(if n == 0: a.last() else: nil)", 1),
                    ("there(if n == 0: e.last() else: nil)", 0),
                    ("there(p)", 1),
                    ("there(q)", 0),
                ];
                for (i, (call, want)) in calls.iter().enumerate() {
                    source += &format!("    if {call} != {want}: bad = bad + {}\n", 1u64 << i);
                }
                source += "    bad\n";
                let bad = run_jit_function(&source, "table");
                for (i, (call, _)) in calls.iter().enumerate() {
                    if bad >> i & 1 == 1 {
                        wrong.push(format!("{spelling}, {test}: {call}"));
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{} wrong: {wrong:#?}", wrong.len());
}

/// The default of an absent `bool?` came as a raw word and was read as an integer:
/// `false` gave true as an argument, `true` gave false as a result.
#[test]
fn a_bool_default_of_an_absent_optional_is_itself() {
    let source = "fn none() -> bool?: nil\nfn ask(b: bool) -> i64: if b: 1 else: 0\nfn or(x: bool?, d: bool) -> bool: x.unwrap_or(d)\nfn yes(x: bool?) -> bool: x.unwrap_or(true)\nfn no(x: bool?) -> bool: x.unwrap_or(false)\nfn probe() -> i64:\n    val p = none()\n    val q: bool? = false\n    val w: bool? = true\n    val r = p.unwrap_or(false)\n    var s = ask(p.unwrap_or(false)) + 2 * ask(r) + 4 * ask(no(p)) + 8 * ask(or(p, false))\n    s = s + 16 * ask(q.unwrap_or(true)) + 32 * ask(or(q, true)) + 64 * ask(yes(q))\n    s = s + 128 * ask(not p.unwrap_or(true)) + 256 * ask(not yes(p)) + 512 * ask(not or(p, true)) + 1024 * ask(not no(w))\n    if p.unwrap_or(false): s = s + 2048\n    s\n";
    assert_eq!(run_jit_function(source, "probe"), 0);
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

/// Element type, a value, a default: small, zero, and the edges of the word.
const EDGES: [(&str, &str, &str); 19] = [
    ("i64", "3", "9"),
    ("i64", "0", "9"),
    ("i64", "-5", "9"),
    ("i64", "1152921504606846976", "9"),
    ("i64", "-1152921504606846977", "9"),
    ("i64", "9223372036854775807", "9"),
    ("u64", "3u64", "9u64"),
    ("u64", "1152921504606846976u64", "9u64"),
    ("u64", "9223372036854775808u64", "9u64"),
    ("u64", "18446744073709551615u64", "9u64"),
    ("u8", "255u8", "9u8"),
    ("i32", "-3i32", "9i32"),
    ("bool", "true", "false"),
    ("bool", "false", "true"),
    ("f64", "3.5", "9.5"),
    ("f64", "0.1", "9.5"),
    ("f64", "-0.0", "9.5"),
    ("f64", "big()", "9.5"),
    ("f64", "(big() - big())", "9.5"),
];

/// `if c: 3 else: nil` for an `any` or a type parameter arrives as 3 or nil. It
/// came as an `Option`: `x == 3` was false and `idg(..) + 1` was garbage.
#[test]
fn a_join_with_a_nil_arm_reaches_an_erased_parameter_as_the_bare_value() {
    let shapes = [
        ("", "if n == 0: V else: nil"),
        ("", "if n == 1: nil else: V"),
        ("", "if n == 1: nil elif n == 2: V else: V"),
        ("", "match n:\n        case 0: V\n        case _: nil"),
        ("", "if n == 0: V else: o"),
        ("    val m = if n == 0: V else: nil\n", "m"),
        ("    val l = if n == 0: V else: nil\n    val m = l\n", "m"),
    ];
    let calls = [
        "anyp(@)", "show(@)", "S(k: 1).sel(@)", "S(k: 1).an(@)", "S.st(@)", "G<T>(d: 1).put(@)", "g(@)",
        "show(idg(@))", "show(anyi(@))", "\"{@}\"", "\"{idg(@)}\"", "show(tail(n))", "show(early(n))",
    ];
    let mut wrong = Vec::new();
    for (ty, value, _) in EDGES {
        for (setup, shape) in shapes {
            let mut source = "fn big() -> f64: 1.0e308 * 10.0\nfn anyp(x: any) -> text: \"{x}\"\nfn show<A>(x: A) -> text: \"{x}\"\nfn idg<A>(x: A) -> A: x\nfn anyi(x: any) -> any: x\nstruct S:\n    k: i64\n    fn sel<A>(x: A) -> text: \"{x}\"\n    fn an(x: any) -> text: \"{x}\"\n    static fn st<A>(x: A) -> text: \"{x}\"\nclass G<A>:\n    d: i64\n    fn put(x: A) -> text: \"{x}\"\nfn tail(n: i64) -> any:\n    if n == 0: V else: nil\nfn early(n: i64) -> any:\n    val m = if n == 0: V else: nil\n    return m\nfn run(n: i64) -> i64:\n    val o: T? = nil\n    val g = \\x: \"{x}\"\n    val want = \"{V}\"\n    var bad = 0\n".to_string();
            source += setup;
            for (i, call) in calls.iter().enumerate() {
                // A text takes an expression of one line.
                if call.starts_with('"') && shape.contains('\n') {
                    continue;
                }
                let call = call.replace('@', shape);
                source += &format!("    val out{i} = {call}\n    if out{i} != want: bad = bad + {}\n", 1 << i);
            }
            source += "    bad\nfn table() -> i64: run(0)\n";
            let source = source.replace("<T>", &format!("<{ty}>")).replace("T?", &format!("{ty}?")).replace('V', value);
            let bad = run_jit_function(&source, "table");
            for (i, call) in calls.iter().enumerate() {
                if bad >> i & 1 == 1 {
                    wrong.push(format!("{ty} {value}, {setup}{shape}: {call}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{} wrong: {wrong:#?}", wrong.len());
    let sum = "fn show(x: any) -> text: \"{x}\"\nfn opt() -> i64?: 3\nfn is3(x: any) -> bool: x == 3\nfn idg<A>(x: A) -> A: x\nfn main() -> i64:\n    val c = true\n    if not is3(if c: 3 else: nil): return 1\n    if is3(if c: nil else: 3): return 2\n    val o: i64? = 3\n    if show(if c: 3 else: o) != \"3\": return 5\n    if show(if c: opt() else: 3) != \"Option::Some(3)\": return 6\n    idg(if c: 3 else: nil) + 1\n";
    assert_eq!(run_jit(sum), 4);
}

/// A `u64` of 2^63 or more read back as a negative number.
#[test]
fn an_accessor_keeps_a_value_at_the_edge_of_its_word() {
    let reads = [
        "{p ?? D}",
        "{p.expect(\"m\")}",
        "{p.unwrap()}",
        "{p.unwrap_or(D)}",
        "{through(p) ?? D}",
        "{l[0] ?? D}",
        "{bound(p)}",
    ];
    let mut wrong = Vec::new();
    for (ty, value, default) in EDGES {
        for method in ["first", "last", "pop"] {
            for bind in [
                format!("    val p: {ty}? = a.{method}()\n"),
                format!("    val p = a.{method}()\n"),
                format!("    var p: {ty}? = nil\n    p = a.{method}()\n"),
                format!("    val p: {ty}? = if a.len() > 0: a.{method}() else: nil\n"),
            ] {
                // seed_jit_bool_optional_unwrap_false_is_true_2026-12-24.
                let skip = |read: &str| value == "false" && (read.contains("unwrap()") || read.contains("expect("));
                let mut source = format!(
                    "fn big() -> f64: 1.0e308 * 10.0\nfn through(x: {ty}?) -> {ty}?: x\nfn bound(x: {ty}?) -> text:\n    if val v = x: \"{{v}}\" else: \"none\"\nfn table() -> i64:\n    var a: [{ty}] = [{value}]\n{bind}    val l: [{ty}?] = [p]\n    val want = \"{{{value}}}\"\n    var bad = 0\n"
                );
                for (i, read) in reads.iter().enumerate().filter(|(_, read)| !skip(read)) {
                    let read = read.replace('D', default);
                    source += &format!("    val out{i} = \"{read}\"\n    if out{i} != want: bad = bad + {}\n", 1 << i);
                }
                source += "    bad\n";
                let bad = run_jit_function(&source, "table");
                for (i, read) in reads.iter().enumerate() {
                    if bad >> i & 1 == 1 {
                        wrong.push(format!("{ty} {value}, {bind}: {read}"));
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{} wrong: {wrong:#?}", wrong.len());
}

/// `pop` on a float list shortens it by one each time and stops at the start.
#[test]
fn a_float_pop_shortens_the_list_and_ends_absent() {
    let source = "fn main() -> i64:\n    var a: [f64] = [1.5, 2.5]\n    val x = a.pop()\n    val y = a.pop()\n    val z = a.pop()\n    if (x ?? 9.0) != 2.5 or (y ?? 9.0) != 1.5: return 1\n    if z.is_some() or a.len() != 0: return 2\n    a.push(7.5)\n    if (a.last() ?? 9.0) != 7.5 or a.len() != 1: return 3\n    0\n";
    assert_eq!(run_jit(source), 0);
}

const SCALARS: [(&str, &str, &str); 10] = [
    ("i8", "3i8", "4i8"),
    ("i16", "3i16", "4i16"),
    ("i32", "3i32", "4i32"),
    ("i64", "4611686018427387904", "4"),
    ("u8", "200u8", "4u8"),
    ("u16", "3u16", "4u16"),
    ("u32", "3u32", "4u32"),
    ("u64", "18446744073709551615u64", "4u64"),
    ("f32", "1.5f32", "4.0f32"),
    ("f64", "0.1", "4.0"),
];

/// Decision 34, rule 0 (ii): behind a presence guard the value goes into every
/// plain place as itself, from an `Option::Some` and from a flat word.
#[test]
fn a_guarded_optional_is_opened_for_every_plain_place() {
    let places = [
        "keep(o)",
        "S(k: 1).m(o)",
        "S.p(o)",
        "F(v: o).v",
        "set_field(o)",
        "bound(o)",
        "later(o)",
        "listed(o)",
        "pushed(o)",
        "stored(o)",
    ];
    for (ty, value, other) in SCALARS {
        let mut source = format!(
            "struct S:\n    k: i64\n    fn m(x: {ty}) -> {ty}: x\n    static fn p(x: {ty}) -> {ty}: x\nstruct F:\n    v: {ty}\nfn keep(x: {ty}) -> {ty}: x\nfn some(x: {ty}) -> {ty}?: Some(x)\nfn flat(x: {ty}) -> {ty}?: x\n"
        );
        for (name, body) in [
            ("set_field", "    var f = F(v: OTHER)\n    f.v = o\n    f.v"),
            ("bound", "    val n: TY = o\n    n"),
            ("later", "    var n: TY = OTHER\n    n = o\n    n"),
            ("listed", "    val a: [TY] = [o]\n    a[0]"),
            ("pushed", "    var a: [TY] = [OTHER]\n    a.push(o)\n    a[1]"),
            ("stored", "    var a: [TY] = [OTHER]\n    a[0] = o\n    a[0]"),
        ] {
            let body = body.replace("TY", ty).replace("OTHER", other);
            source += &format!("fn {name}(o: {ty}?) -> {ty}:\n    if o.is_none(): return {other}\n{body}\n");
        }
        source += &format!("fn count(o: {ty}?) -> i64:\n    if o.is_none(): return 1000\n    val want: {ty} = {value}\n    var bad = 0\n");
        for (bit, place) in places.iter().enumerate() {
            source += &format!("    if {place} != want: bad = bad + {}\n", 1 << bit);
        }
        source += &format!("    bad\nfn probe() -> i64: count(some({value})) + 10000 * count(flat({value})) + 100000000 * count(nil)\n");
        assert_eq!(run_jit_function(&source, "probe"), 100_000_000_000, "{ty}");
    }
}

/// Decision 25, addition: `Result<T?, E> ?? d` is a `T`; an absent payload
/// takes `d`.
#[test]
fn the_default_of_a_result_opens_an_optional_payload() {
    for (ty, value, other) in SCALARS {
        let source = format!(
            "fn some(x: {ty}) -> {ty}?: Some(x)\nfn ok(o: {ty}?) -> Result<{ty}?, text>: Ok(o)\nfn err() -> Result<{ty}?, text>: Err(\"e\")\nfn probe() -> i64:\n    val want: {ty} = {value}\n    val d: {ty} = {other}\n    val a = ok(some(want)) ?? d\n    val b = ok(want) ?? d\n    val c = ok(nil) ?? d\n    val e = err() ?? d\n    var bad = 0\n    if a != want: bad = bad + 1\n    if b != want: bad = bad + 2\n    if c != d: bad = bad + 4\n    if e != d: bad = bad + 8\n    bad\n"
        );
        assert_eq!(run_jit_function(&source, "probe"), 0, "{ty}");
    }
}

/// seed_jit_accessor_into_option_method_parameter_2026-12-24:
/// `Option<T>` method parameters receive array accessors as optionals just like `T?`.
#[test]
fn accessor_into_option_generic_method_parameter_preserves_value() {
    let source = r#"
struct S:
    k: i64
    fn at(x: Option<i64>) -> i64: x.unwrap_or(9)
    static fn pick(x: Option<i64>) -> i64: x.unwrap_or(9)
fn free_opt(x: Option<i64>) -> i64: x.unwrap_or(9)
fn main() -> i64:
    val a: [i64] = [3]
    val e: [i64] = []
    S(k: 1).at(a.last()) * 100000 + S.pick(a.last()) * 10000 + free_opt(a.last()) * 1000
        + S(k: 1).at(e.last()) * 100 + S.pick(e.last()) * 10 + free_opt(e.last())
"#;
    assert_eq!(run_jit(source), 333999);
}

/// seed_jit_guarded_optional_field_or_wider_place_2026-12-24:
/// guarded optional fields and narrower `i32?` into `i64` places open the payload.
#[test]
fn guarded_optional_field_and_wider_scalar_place_open_payload() {
    let source = r#"
class Q:
    v: i64?
    w: i32?
    fn a() -> i64:
        if self.v == nil: return 0
        val n: i64 = self.v
        n + 1
    fn g() -> i64:
        if self.v.is_some(): return take(self.v)
        0
fn take(n: i64) -> i64: n + 1
fn wide(o: i32?) -> i64:
    if o.is_none(): return 0
    take(o)
fn wideb(o: i32?) -> i64:
    if o.is_none(): return 0
    val n: i64 = o
    n + 1
fn main() -> i64:
    Q(v: Some(3), w: None).a() * 1000
        + Q(v: Some(3), w: None).g() * 100
        + wide(Some(3i32)) * 10
        + wideb(Some(3i32))
"#;
    assert_eq!(run_jit(source), 4444);
}

/// seed_jit_float_accessor_default_leaks_box_2026-12-24:
/// `first`/`last`/`pop` on `[f64]` with `??`, `.unwrap()`, `.unwrap_or()`,
/// `.expect()`, and `if val` preserve exact IEEE-754 precision (including `0.1`,
/// `-0.0`, `3.0`) on present values, return the default on empty arrays, and
/// keep `[f64?].pop().unwrap()` single-unwrapped to `f64?`.
#[test]
fn f64_array_accessor_coalesce_unwrap_and_optional_elem_preserve_values() {
    let source = r#"
fn probe() -> i64:
    var a: [f64] = [0.1, 3.0]
    val e: [f64] = []
    var b: [f64] = [0.1, 3.0]
    var c: [f64] = [0.1, 3.0]
    var d: [f64] = [0.1, 3.0]
    var opt_arr: [f64?] = [Some(0.1), Some(3.0)]
    var bad = 0
    if (a.first() ?? 9.0) != 0.1: bad = bad + 1
    if (a.last() ?? 9.0) != 3.0: bad = bad + 2
    if (e.first() ?? 9.0) != 9.0: bad = bad + 4
    if (e.last() ?? 9.0) != 9.0: bad = bad + 8
    if (b.pop() ?? 9.0) != 3.0: bad = bad + 16
    if (b.pop() ?? 9.0) != 0.1: bad = bad + 32
    if (b.pop() ?? 9.0) != 9.0: bad = bad + 64
    if c.first().unwrap() != 0.1: bad = bad + 128
    if c.last().unwrap() != 3.0: bad = bad + 256
    if c.pop().unwrap() != 3.0: bad = bad + 512
    if c.pop().unwrap() != 0.1: bad = bad + 1024
    if d.pop().expect("x") != 3.0: bad = bad + 2048
    if d.pop().unwrap_or(9.0) != 0.1: bad = bad + 4096
    if d.pop().unwrap_or(9.0) != 9.0: bad = bad + 8192
    val popped_last: f64? = opt_arr.pop().unwrap()
    val popped_first: f64? = opt_arr.pop().unwrap()
    if not popped_last.is_some() or (popped_last ?? 9.0) != 3.0: bad = bad + 16384
    if not popped_first.is_some() or (popped_first ?? 9.0) != 0.1: bad = bad + 32768
    bad
"#;
    assert_eq!(run_jit_function(source, "probe"), 0);
}

/// seed_jit_accepts_accessor_argument_other_int_type_2026-12-23:
/// Decision 21 amendment 1: `f(bytes.pop())` with `bytes: [u8]` into `i64` (or
/// any other plain type, or a type alias of a plain type) must be refused at
/// HIR lowering, while aliases of optional types remain accepted.
#[test]
fn accessor_argument_other_int_type_and_type_alias_are_refused() {
    for (label, source, want_fragment) in [
        (
            "u8_pop_into_i64",
            "fn take(n: i64) -> i64:\n    n + 1\nfn main() -> i64:\n    var bytes: [u8] = [5]\n    take(bytes.pop())\n",
            "optional 'i64?' value from `.pop()` into non-optional parameter (declared 'i64')",
        ),
        (
            "u8_first_into_i64",
            "fn take(n: i64) -> i64:\n    n + 1\nfn main() -> i64:\n    val bytes: [u8] = [5]\n    take(bytes.first())\n",
            "optional 'i64?' value from `.first()` into non-optional parameter (declared 'i64')",
        ),
        (
            "u8_last_into_i64",
            "fn take(n: i64) -> i64:\n    n + 1\nfn main() -> i64:\n    val bytes: [u8] = [5]\n    take(bytes.last())\n",
            "optional 'i64?' value from `.last()` into non-optional parameter (declared 'i64')",
        ),
        (
            "alias_of_i64_same_elem",
            "type Count = i64\nfn take(n: Count) -> i64:\n    n + 1\nfn main() -> i64:\n    var xs: [i64] = [5]\n    take(xs.pop())\n",
            "optional 'i64?' value from `.pop()` into non-optional parameter (declared 'i64')",
        ),
        (
            "alias_of_i64_other_elem",
            "type Count = i64\nfn take(n: Count) -> i64:\n    n + 1\nfn main() -> i64:\n    var bytes: [u8] = [5]\n    take(bytes.pop())\n",
            "optional 'i64?' value from `.pop()` into non-optional parameter (declared 'i64')",
        ),
        (
            "forward_alias_of_i64",
            "type Count = i64\nfn main() -> i64:\n    var bytes: [u8] = [5]\n    later(bytes.last())\nfn later(n: Count) -> i64:\n    n + 1\n",
            "optional 'i64?' value from `.last()` into non-optional parameter (declared 'i64')",
        ),
        (
            "method_alias_of_i64",
            "type Count = i64\nstruct Sink:\n    k: i64\n    fn take(n: Count) -> i64:\n        n + 1\nfn main() -> i64:\n    var bytes: [u8] = [5]\n    Sink(k: 0).take(bytes.pop())\n",
            "optional 'i64?' value from `.pop()` into non-optional parameter (declared 'i64')",
        ),
        (
            "u8_pop_into_f64",
            "fn take_f(x: f64) -> f64:\n    x + 1.0\nfn main() -> i64:\n    var bytes: [u8] = [5]\n    take_f(bytes.pop()) as i64\n",
            "optional 'f64?' value from `.pop()` into non-optional parameter (declared 'f64')",
        ),
        (
            "f64_pop_into_f32",
            "fn take_f32(x: f32) -> f32:\n    x\nfn main() -> i64:\n    var fs: [f64] = [2.5]\n    take_f32(fs.pop()) as i64\n",
            "optional 'f32?' value from `.pop()` into non-optional parameter (declared 'f32')",
        ),
        (
            "alias_of_f64_u8_pop",
            "type Real = f64\nfn take_r(x: Real) -> f64:\n    x + 1.0\nfn main() -> i64:\n    var bytes: [u8] = [5]\n    take_r(bytes.pop()) as i64\n",
            "optional 'f64?' value from `.pop()` into non-optional parameter (declared 'f64')",
        ),
    ] {
        let ast = Parser::new(source).parse().expect(label);
        let err = hir::lower(&ast)
            .err()
            .unwrap_or_else(|| panic!("{label}: expected compile error, got Ok"))
            .to_string();
        assert!(err.contains(want_fragment), "{label}: got {err}");
    }

    let opt_alias_source = r#"
type MaybeCount = i64?
fn accept(n: MaybeCount) -> i64:
    n ?? 9
fn main() -> i64:
    var full: [i64] = [5]
    var empty: [i64] = []
    accept(full.pop()) * 10 + accept(empty.pop())
"#;
    assert_eq!(run_jit(opt_alias_source), 59);

    let unwrapped_source = r#"
type Count = i64
fn take(n: Count) -> i64:
    n + 1
fn main() -> i64:
    var bytes: [u8] = [5u8]
    val a = take(bytes.pop().unwrap() as i64)
    val b = take((bytes.pop() ?? 2u8) as i64)
    a * 10 + b
"#;
    assert_eq!(run_jit(unwrapped_source), 63);

    let opt_float_cross_source = r#"
type MaybeReal = f64?
fn take_opt_f(x: f64?) -> f64:
    x ?? 9.5
fn take_opt_alias(x: MaybeReal) -> f64:
    x ?? 9.5
fn take_opt_f32(x: f32?) -> f32:
    x ?? 9.5f32
fn main() -> i64:
    var full_u8: [u8] = [5u8]
    var empty_u8: [u8] = []
    var full_u8_b: [u8] = [7u8]
    var empty_u8_b: [u8] = []
    var full_f64: [f64] = [3.5]
    var empty_f64: [f64] = []
    var bad: i64 = 0
    if take_opt_f(full_u8.pop()) != 5.0: bad = bad + 1
    if take_opt_f(empty_u8.pop()) != 9.5: bad = bad + 2
    if take_opt_alias(full_u8_b.pop()) != 7.0: bad = bad + 4
    if take_opt_alias(empty_u8_b.pop()) != 9.5: bad = bad + 8
    if take_opt_f32(full_f64.pop()) != 3.5f32: bad = bad + 16
    if take_opt_f32(empty_f64.pop()) != 9.5f32: bad = bad + 32
    bad
"#;
    assert_eq!(run_jit(opt_float_cross_source), 0);
}

/// seed_compiled_kernel_launch_does_nothing_2026-12-23:
/// `kernel<<<grid: g, block: b>>>(args)` must lower to `gpu_launch_emulated`
/// and execute every work-item in JIT, and refuse missing launcher / bad dims.
#[test]
fn kernel_launch_executes_emulated_work_items_in_jit() {
    let source = r#"
var _acc: i64 = 0
var _exec_gx: i64 = 0
var _exec_lx: i64 = 0
fn gpu_launch_emulated(grid: (i64, i64, i64), block: (i64, i64, i64), kernel: fn()) -> i64:
    val (gx, gy, gz) = grid
    val (bx, by, bz) = block
    var count: i64 = 0
    var cx: i64 = 0
    while cx < gx * gy * gz:
        _exec_gx = cx
        var tx: i64 = 0
        while tx < bx * by * bz:
            _exec_lx = tx
            kernel()
            count = count + 1
            tx = tx + 1
        cx = cx + 1
    count
fn mark(out: [i64], tag: i64):
    _acc = _acc + out[0] + tag + _exec_gx * 10 + _exec_lx
fn main() -> i64:
    val out: [i64] = [100]
    val n1 = mark<<<grid: 1, block: 2>>>(out, 7)
    val n2 = mark<<<grid: (2, 1, 1), block: (2, 1, 1)>>>(out, 1)
    n1 * 10000 + n2 * 1000 + _acc
"#;
    // First launch: 2 items: (100+7+0) + (100+7+1) = 215
    // Second launch: 4 items: (100+1+0)+(100+1+1)+(100+1+10)+(100+1+11) = 426
    // Total _acc = 641; n1 = 2, n2 = 4 -> 24641
    assert_eq!(run_jit(source), 24641);

    let missing_launcher = r#"
fn mark(tag: i64):
    pass_dn
fn main() -> i64:
    mark<<<grid: 1, block: 2>>>(7)
    0
"#;
    let ast = Parser::new(missing_launcher).parse().expect("parse missing launcher");
    let err = hir::lower(&ast).expect_err("must reject launch without gpu_launch_emulated").to_string();
    assert!(err.contains("gpu_launch_emulated"), "unexpected error: {err}");

    let bad_grid = r#"
fn gpu_launch_emulated(grid: (i64, i64, i64), block: (i64, i64, i64), kernel: fn()) -> i64:
    0
fn mark():
    pass_dn
fn main() -> i64:
    mark<<<grid: "bad", block: 2>>>()
    0
"#;
    let ast = Parser::new(bad_grid).parse().expect("parse bad grid");
    let err = hir::lower(&ast).expect_err("must reject non-int/non-3tuple grid").to_string();
    assert!(err.contains("grid must be an int or a 3-tuple of ints"), "unexpected error: {err}");

    for (label, slot_expr, want) in [
        ("neg_shared", "shared: -1", "shared slot must be a non-negative int byte count"),
        ("neg_stream", "stream: -1", "stream slot must be a non-negative int handle or CudaStream"),
    ] {
        let src = format!(
            "fn gpu_launch_emulated(grid: (i64, i64, i64), block: (i64, i64, i64), kernel: fn()) -> i64:\n    0\nfn mark():\n    pass_dn\nfn main() -> i64:\n    mark<<<grid: 1, block: 2, {slot_expr}>>>()\n    0\n"
        );
        let ast = Parser::new(&src).parse().expect(label);
        let err = hir::lower(&ast).expect_err(label).to_string();
        assert!(err.contains(want), "{label}: unexpected error: {err}");
    }
}
