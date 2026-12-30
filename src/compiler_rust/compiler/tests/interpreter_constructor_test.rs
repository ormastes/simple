use simple_compiler::interpreter::evaluate_module;
use simple_parser::Parser;

fn parse_and_eval(source: &str) -> Result<i32, Box<dyn std::error::Error>> {
    let mut parser = Parser::new(source);
    let module = parser.parse()?;
    Ok(evaluate_module(&module.items)?)
}

#[test]
fn static_new_returns_implicit_object_expression() {
    let source = r#"
class SymbolId:
    id: i64
    name: text

    static fn new(id: i64, name: text) -> SymbolId:
        SymbolId(id: id, name: name)

val sym = SymbolId.new(7, "route")
main = if sym.id == 7: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}

#[test]
fn named_field_literal_does_not_bind_unrelated_new_parameter() {
    let source = r#"
class Thing:
    value: i64

    static fn new(other: i64) -> Thing:
        Thing(value: other + 1)

val thing = Thing(value: 7)
main = if thing.value == 7: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}

#[test]
fn named_field_literal_never_calls_matching_static_new() {
    let source = r#"
class Token:
    value: i64

    static fn new(value: i64) -> Token:
        Token(value: value + 100)

val implicit = Token(value: 7)
val explicit = Token.new(7)
main = if implicit.value == 7 and explicit.value == 107: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}

#[test]
fn mixed_field_literal_never_calls_matching_static_new() {
    let source = r#"
class Pair:
    left: i64
    right: i64

    static fn new(left: i64, right: i64) -> Pair:
        Pair(left: left + 100, right: right + 100)

val pair = Pair(3, right: 4)
main = if pair.left == 3 and pair.right == 4: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}

#[test]
fn named_literal_validates_fields_instead_of_matching_static_new() {
    let source = r#"
class Thing:
    value: i64

    static fn new(other: i64) -> Thing:
        Thing(value: other)

val thing = Thing(other: 7)
main = 0
"#;

    let error = parse_and_eval(source).expect_err("unknown named fields must fail construction");
    assert!(
        error.to_string().contains("has no field named `other`"),
        "unexpected error: {error}"
    );
}

#[test]
fn impl_registers_every_static_method() {
    let source = r#"
struct Config:
    young_size: i64
    old_size: i64

impl Config:
    static fn default() -> Config:
        Config(young_size: 1, old_size: 4)

    static fn with_heap_size(size: i64) -> Config:
        Config(young_size: size / 5, old_size: size * 4 / 5)

val config = Config.with_heap_size(20 * 1024)
val defaults = Config.default()
main = if config.young_size == 4 * 1024 and config.old_size == 16 * 1024 and defaults.old_size == 4: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}

#[test]
fn map_and_dict_new_return_empty_builtin_dicts() {
    let source = r#"
val map_value: Dict<text, i64> = Map.new()
val dict_value: Dict<text, i64> = Dict.new()
main = if map_value.keys().len() == 0 and dict_value.keys().len() == 0: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}

// Bug: seed_constructor_static_method_no_literal_coercion_2026-07-20.
// An integer literal bound to a float-declared static-method / constructor
// parameter must widen to the declared float type, like a plain function call.
#[test]
fn static_method_widens_int_literal_to_f64_param() {
    let source = r#"
struct Half:
    v: f64

    static fn of(x: f64) -> Half:
        Half(v: x / 2.0)

val h = Half.of(3)
main = if h.v == 1.5: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}

#[test]
fn static_method_widens_int_literal_to_f32_param() {
    let source = r#"
struct Wrap32:
    v: f32

    static fn new(x: f32) -> Wrap32:
        Wrap32(v: x)

val w = Wrap32.new(4)
main = if w.v == 4.0f32: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}

#[test]
fn plain_function_widens_int_literal_to_f64_param() {
    let source = r#"
fn half(x: f64) -> f64:
    x / 2.0

main = if half(3) == 1.5: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}

// Bug seed_overload_score_option_bytes_misleading_unknown_static_2026-07-20:
// an Option-wrapped array (what `rt_file_read_bytes` returns) must score as the
// array it wraps, so a bytes overload is chosen over a same-arity i64 overload.
#[test]
fn static_overload_scoring_sees_through_option_wrapped_array() {
    let source = r#"
class Out:
    tag: i64

    static fn make(name: text, n: i64) -> Out:
        Out(tag: 1)

    static fn make(name: text, bytes: [u8]) -> Out:
        Out(tag: 2)

val o = Out.make("x", Some([1, 2, 3]))
main = if o.tag == 2: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}

// When the method NAME exists but no overload accepts the arguments, the
// diagnostic must say so instead of claiming the method is unknown.
#[test]
fn static_call_with_no_matching_overload_reports_overload_mismatch() {
    let source = r#"
class Out:
    tag: i64

    static fn make(name: text, n: i64) -> Out:
        Out(tag: 1)

    static fn make(name: text, flag: bool) -> Out:
        Out(tag: 2)

val o = Out.make(3, "y")
main = 0
"#;

    let err = parse_and_eval(source).expect_err("no overload should match").to_string();
    assert!(err.contains("no overload of Out.make matches argument types"), "got: {err}");
    assert!(!err.contains("unknown static method"), "got: {err}");
}

#[test]
fn static_call_with_missing_method_still_reports_unknown_static_method() {
    let source = r#"
class Out:
    tag: i64

    static fn make(n: i64) -> Out:
        Out(tag: n)

val o = Out.nothere(3)
main = 0
"#;

    let err = parse_and_eval(source).expect_err("missing method").to_string();
    assert!(err.contains("unknown static method nothere on class Out"), "got: {err}");
}

// Bug: doc/08_tracking/bug/interp_static_new_named_args_bound_by_position_2026-12-22.md
#[test]
fn static_new_and_make_preserve_named_argument_binding() {
    let source = r#"
struct P:
    a: i64
    static fn new(a: i64 = 0, b: i64 = 0, c: i64 = 0) -> P:
        P(a: a * 100 + b * 10 + c)
    static fn make(a: i64 = 0, b: i64 = 0, c: i64 = 0) -> P:
        P(a: a * 100 + b * 10 + c)

var eval_count = 0
fn bump(v: i64) -> i64:
    eval_count = eval_count + 1
    v

val r1 = P.new(a: 1, c: 5).a
val r2 = P.new(c: 5, a: 1).a
val r3 = P.new(c: 5, b: 2, a: 1).a
val r4 = P.new(1, c: 5).a
val r5 = P.make(a: 1, c: 5).a
val r6 = P.new(c: bump(5), a: bump(1)).a
val r7 = P::new(a: 1, c: 5).a
val r8 = P::make(c: 5, a: 1).a

main = if r1 == 105 and r2 == 105 and r3 == 125 and r4 == 105 and r5 == 105 and r6 == 105 and r7 == 105 and r8 == 105 and eval_count == 2: 0 else: 1
"#;

    assert_eq!(parse_and_eval(source).unwrap(), 0);
}
