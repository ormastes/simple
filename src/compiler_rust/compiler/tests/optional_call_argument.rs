use simple_compiler::hir;
use simple_parser::Parser;

fn lower(body: &str, slot: &str) -> Result<(), String> {
    let source = format!(
        r#"
struct Item:
    id: i64
enum Span:
    Range(start: Item?, finish: Item?)
    Empty
fn consume(item: {slot}) -> i64:
    7
fn probe(span: Span) -> i64:
    match span:
        case Span.Range(start, finish):
            {body}
        case _: return 0
"#
    );
    let ast = Parser::new(&source).parse().expect("parse");
    hir::lower(&ast).map(|_| ()).map_err(|e| e.to_string())
}

#[test]
fn unguarded_payload_is_rejected_at_required_parameter() {
    for body in ["return consume(start)", "return consume(item: finish)"] {
        let err = lower(body, "Item").expect_err("must reject an absent Item");
        assert!(
            err.contains("E1003") && err.contains("Item?") && err.contains("consume"),
            "{err}"
        );
    }
}

#[test]
fn optional_slot_and_guarded_payload_are_accepted() {
    lower("return consume(start)", "Item?").unwrap();
    lower(
        "if start != nil:\n                return consume(start)\n            return 0",
        "Item",
    )
    .unwrap();
    lower("return consume(finish.unwrap())", "Item").unwrap();
}

#[test]
fn guarding_one_binding_does_not_prove_the_other_present() {
    let err = lower(
        "if start != nil:\n                return consume(finish)\n            return 0",
        "Item",
    )
    .expect_err("finish may still be absent");
    assert!(err.contains("E-OPTION-ARG"), "{err}");
}

#[test]
fn named_guard_and_optional_slot_keep_valid_bindings() {
    lower(
        "if finish != nil:\n                return consume(item: finish)\n            return 0",
        "Item",
    )
    .unwrap();
    lower("return consume(item: finish)", "Item?").unwrap();
}

#[test]
fn required_slot_reports_the_parameter_and_argument_type() {
    let err = lower("return consume(finish)", "Item").expect_err("missing presence proof");
    assert!(err.contains("E1003") && err.contains("E-OPTION-ARG"), "{err}");
    assert!(
        err.contains("argument 1 of `consume` expected `Item`, found `Item?`"),
        "{err}"
    );
}

#[test]
fn reordered_arguments_check_the_required_enum_slot() {
    let source = r#"
enum Color:
    Red
    Blue
enum Paint:
    Colors(first: Color?, second: Color?)
fn choose(primary: Color, fallback: Color?) -> i64:
    1
fn draw(paint: Paint) -> i64:
    match paint:
        case Paint.Colors(a, b): return choose(fallback: b, primary: a)
        case _: return 0
"#;
    let ast = Parser::new(source).parse().expect("parse");
    let err = hir::lower(&ast).expect_err("primary needs a Color").to_string();
    assert!(
        err.contains("argument 1 of `choose` expected `Color`, found `Color?`"),
        "{err}"
    );
}

/// Lower `source` as if its functions were spliced in from an imported module
/// (`module_loader::tag_node_function_owners` tags each one with its owner).
/// A flatten-owned callee declared after its caller has no HIR function type
/// yet, so its slots come from the declared parameter type-name row.
fn lower_flattened(source: &str) -> Result<(), String> {
    let mut ast = Parser::new(source).parse().expect("parse");
    for item in &mut ast.items {
        if let simple_parser::ast::Node::Function(f) = item {
            f.attributes.push(simple_parser::ast::Attribute {
                span: f.span,
                name: "__simple_flatten_module_owner__=dep/m.spl".to_string(),
                value: None,
                args: None,
                named_args: None,
            });
        }
    }
    hir::lower(&ast).map(|_| ()).map_err(|e| e.to_string())
}

// doc/08_tracking/bug/seed_option_arg_false_positive_on_optional_param_2026-12-15.md
#[test]
fn forward_flattened_optional_slot_accepts_optional_binding() {
    lower_flattened(
        r#"
struct ReadV1:
    id: i64
fn caller(
    root: text, prior_read: ReadV1?
) -> i64:
    publish_read_base(
        root, 1, prior_read)
fn publish_read_base(
    root: text, n: i64, prior_read: ReadV1?
) -> i64:
    n
"#,
    )
    .unwrap();
}

#[test]
fn forward_flattened_required_slot_still_rejects_optional_binding() {
    let err = lower_flattened(
        r#"
struct ReadV1:
    id: i64
fn caller(prior_read: ReadV1?) -> i64:
    take(prior_read)
fn take(read: ReadV1) -> i64:
    read.id
"#,
    )
    .expect_err("an unguarded ReadV1? must not reach a ReadV1 slot");
    assert!(
        err.contains("argument 1 of `take` expected `ReadV1`, found `ReadV1?`"),
        "{err}"
    );
}
