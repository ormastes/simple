use simple_compiler::{hir, interpreter::evaluate_module};
use simple_parser::Parser;

const ENUM_DECLARATION: &str = r#"
enum Arity:
    Four(first: i64, second: i64, third: i64, fourth: i64)
"#;

fn evaluate(source: &str) -> Result<i32, String> {
    let ast = Parser::new(source).parse().map_err(|error| error.to_string())?;
    evaluate_module(&ast.items).map_err(|error| error.to_string())
}

fn lower(source: &str) -> Result<hir::HirModule, String> {
    let ast = Parser::new(source).parse().map_err(|error| error.to_string())?;
    hir::lower(&ast).map_err(|error| error.to_string())
}

fn interpreter_construction(arguments: &str) -> String {
    format!(
        r#"{ENUM_DECLARATION}
fn main() -> i64:
    val value = Arity.Four({arguments})
    match value:
        case Arity.Four(a, b, c, d): return a + b + c + d
        case _: return 0
"#
    )
}

fn hir_construction(arguments: &str) -> String {
    format!(
        r#"{ENUM_DECLARATION}
fn construct() -> Arity:
    Arity.Four({arguments})
main = 0
"#
    )
}

fn block_local_constructor_call(arguments: &str) -> String {
    format!(
        r#"
fn main() -> i64:
    enum BlockArity:
        V(value: i64)
    val constructors = [BlockArity.V]
    val value = constructors[0]({arguments})
    match value:
        case BlockArity.V(payload): return payload
        case _: return -1
"#
    )
}

fn assert_arity_error(error: String, expected: usize, actual: usize) {
    assert!(error.contains("payload arity mismatch"), "unexpected error: {error}");
    assert!(
        error.contains(&format!("expected {expected}, got {actual}")),
        "error must report declared and actual payload counts: {error}"
    );
}

#[test]
fn interpreter_constructs_declared_enum_variant_arity() {
    assert_eq!(evaluate(&interpreter_construction("1, 2, 3, 4")), Ok(10));
}

#[test]
fn interpreter_rejects_extra_enum_variant_payload() {
    let error = evaluate(&interpreter_construction("1, 2, 3, 4, 5")).expect_err("five payloads must be rejected");
    assert_arity_error(error, 4, 5);
}

#[test]
fn interpreter_rejects_missing_enum_variant_payload() {
    let error = evaluate(&interpreter_construction("1, 2, 3")).expect_err("three payloads must be rejected");
    assert_arity_error(error, 4, 3);
}

#[test]
fn interpreter_rejects_builtin_enum_variant_extra_payloads() {
    for (constructor, expected, actual) in [
        ("Option.Some(1, 2)", 1, 2),
        ("Option.None(1)", 0, 1),
        ("Result.Ok(1, 2)", 1, 2),
        ("Result.Err(1, 2)", 1, 2),
    ] {
        let source = format!("fn main() -> i64:\n    val value = {constructor}\n    return 0\n");
        let error = evaluate(&source).expect_err("extra built-in enum payloads must be rejected");
        assert_arity_error(error, expected, actual);
    }
}

#[test]
fn interpreter_constructs_builtin_enum_variants_with_declared_arity() {
    let source = r#"
fn main() -> i64:
    val some = Option.Some(7)
    val none = Option.None()
    val ok = Result.Ok(9)
    val err = Result.Err(11)
    if some.is_some() and none.is_none() and ok.is_ok() and err.is_err():
        if some.unwrap() == 7 and ok.unwrap() == 9 and err.unwrap_err() == 11:
            return 0
    return 1
"#;
    assert_eq!(evaluate(source), Ok(0));
}

#[test]
fn interpreter_constructs_block_local_constructor_value_declared_arity() {
    assert_eq!(evaluate(&block_local_constructor_call("7")), Ok(7));
}

#[test]
fn interpreter_rejects_block_local_constructor_value_extra_payload() {
    let error = evaluate(&block_local_constructor_call("1, 2"))
        .expect_err("two payloads through a block-local constructor value must be rejected");
    assert_arity_error(error, 1, 2);
}

#[test]
fn hir_constructs_declared_enum_variant_arity() {
    lower(&hir_construction("1, 2, 3, 4")).expect("four payloads must lower");
}

#[test]
fn hir_rejects_extra_enum_variant_payload() {
    let error = lower(&hir_construction("1, 2, 3, 4, 5")).expect_err("five payloads must be rejected");
    assert_arity_error(error, 4, 5);
}

#[test]
fn hir_rejects_missing_enum_variant_payload() {
    let error = lower(&hir_construction("1, 2, 3")).expect_err("three payloads must be rejected");
    assert_arity_error(error, 4, 3);
}

#[test]
fn hir_rejects_original_method_call_extra_payload() {
    let source = r#"
enum HirExprKind:
    MethodCall(receiver: Any, method: text, args: [Any], resolution: Any)
fn construct() -> HirExprKind:
    HirExprKind.MethodCall(1, "m", [], 0, 99)
main = 0
"#;
    let error = lower(source).expect_err("original five-payload MethodCall must be rejected");
    assert_arity_error(error, 4, 5);
}

#[test]
fn interpreter_binds_named_payloads_by_field_name() {
    let source = |arguments: &str| {
        format!(
            "{ENUM_DECLARATION}\nfn main() -> i64:\n    match Arity.Four({arguments}):\n        case Arity.Four(a, b, c, d): return a * 1000 + b * 100 + c * 10 + d\n        case _: return 0\n"
        )
    };
    let named = "fourth: 4, second: 2, first: 1, third: 3";
    assert_eq!(evaluate(&source(named)), Ok(1234));
    // Positional arguments fill the fields that no name takes.
    assert_eq!(evaluate(&source("1, 2, fourth: 4, 3")), Ok(1234));
    let error = evaluate(&source("first: 1, second: 2, third: 3, other: 4")).expect_err("unknown field");
    assert!(error.contains("unknown argument 'other'"), "unexpected error: {error}");
    let error = evaluate(&source("first: 1, second: 2, third: 3, third: 4")).expect_err("field given twice");
    assert!(error.contains("'third' is given twice"), "unexpected error: {error}");
}

#[test]
fn hir_binds_named_payloads_by_field_name() {
    let module = lower(&hir_construction("fourth: 4, second: 2, first: 1, third: 3")).expect("named payloads lower");
    let construct = module.functions.iter().find(|f| f.name == "construct").expect("construct");
    let body = format!("{:?}", construct.body);
    let at = |n: i64| body.find(&format!("Integer({n})")).unwrap_or_else(|| panic!("no payload {n}: {body}"));
    assert!(at(1) < at(2) && at(2) < at(3) && at(3) < at(4), "fields are out of order: {body}");
    let error = lower(&hir_construction("first: 1, second: 2, third: 3, other: 4")).expect_err("unknown field");
    assert!(error.contains("unknown parameter `other`"), "unexpected error: {error}");
}
