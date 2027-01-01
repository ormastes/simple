//! Tests for decorator helper methods on FunctionDef
//! Tests @property_test, @snapshot_test, and @test decorators

use simple_parser::{Expr, Module, Node, Parser};

/// Helper to parse code and extract the first function
fn parse_and_get_function(input: &str) -> simple_parser::ast::FunctionDef {
    let mut parser = Parser::new(input);
    let result: Result<Module, _> = parser.parse();
    assert!(result.is_ok(), "Parse failed: {:?}", result.err());

    let module = result.unwrap();
    assert!(module.items.len() >= 1, "Expected at least one item");

    if let Node::Function(func) = &module.items[0] {
        func.clone()
    } else {
        panic!("Expected function");
    }
}

/// Helper to parse code and get all functions
fn parse_and_get_all_functions(input: &str) -> Vec<simple_parser::ast::FunctionDef> {
    let mut parser = Parser::new(input);
    let result: Result<Module, _> = parser.parse();
    assert!(result.is_ok(), "Parse failed: {:?}", result.err());

    let module = result.unwrap();
    module
        .items
        .iter()
        .filter_map(|item| {
            if let Node::Function(func) = item {
                Some(func.clone())
            } else {
                None
            }
        })
        .collect()
}

/// Helper to check if decorator with name exists
fn has_decorator_named(func: &simple_parser::ast::FunctionDef, name: &str) -> bool {
    func.decorators
        .iter()
        .any(|d| matches!(&d.name, Expr::Identifier(n) if n == name))
}

/// Helper to check if argument with name exists
fn has_arg_named(args: &[simple_parser::ast::Argument], name: &str) -> bool {
    args.iter().any(|arg| arg.name.as_ref().map_or(false, |n| n == name))
}

#[test]
fn test_property_test_decorator() {
    let input = r#"
@property_test
fn test_sort(arr: [i64]):
    let sorted = sort(arr)
    expect(sorted).to_be_sorted()
"#;

    let func = parse_and_get_function(input);
    assert!(func.is_property_test(), "Should be property test");
    assert!(func.is_test(), "Should be a test");
    assert!(!func.is_snapshot_test(), "Should not be snapshot test");
}

#[test]
fn test_property_test_with_params() {
    let input = r#"
@property_test(iterations: 1000, seed: 42)
fn test_commutative(a: i64, b: i64):
    expect(add(a, b)).to_equal(add(b, a))
"#;

    let func = parse_and_get_function(input);
    assert!(func.is_property_test());

    let config = func.property_test_config();
    assert!(config.is_some(), "Should have config parameters");

    let args = config.unwrap();
    assert_eq!(args.len(), 2);
    assert!(has_arg_named(&args, "iterations"));
    assert!(has_arg_named(&args, "seed"));
}

#[test]
fn test_snapshot_test_decorator() {
    let input = r#"
@snapshot_test
fn test_render_output():
    let result = render_template("user", data)
    expect_snapshot(result)
"#;

    let func = parse_and_get_function(input);
    assert!(func.is_snapshot_test(), "Should be snapshot test");
    assert!(func.is_test(), "Should be a test");
    assert!(!func.is_property_test(), "Should not be property test");
}

#[test]
fn test_snapshot_test_with_format() {
    let input = r#"
@snapshot_test(format: "json", name: "api_response")
fn test_api_output():
    let response = api.get_user(42)
    expect_snapshot(response)
"#;

    let func = parse_and_get_function(input);
    assert!(func.is_snapshot_test());

    let config = func.snapshot_test_config();
    assert!(config.is_some(), "Should have config parameters");

    let args = config.unwrap();
    assert_eq!(args.len(), 2);
    assert!(has_arg_named(&args, "format"));
    assert!(has_arg_named(&args, "name"));
}

#[test]
fn test_regular_test_decorator() {
    let input = r#"
@test
fn test_addition():
    expect(add(2, 2)).to_equal(4)
"#;

    let func = parse_and_get_function(input);
    assert!(func.is_test(), "Should be a test");
    assert!(!func.is_property_test(), "Should not be property test");
    assert!(!func.is_snapshot_test(), "Should not be snapshot test");
}

#[test]
fn test_multiple_decorators() {
    // `@slow` is a known test-metadata attribute (`KNOWN_ATTRIBUTE_NAMES` in
    // `parser_impl/attributes.rs`), so it lands in `func.attributes` rather
    // than `func.decorators`, just like `@io` lands in `func.effects`.
    let with_attr = r#"
@property_test(iterations: 500)
@slow
fn test_expensive_property(x: i64):
    expect(expensive_computation(x)).to_be_positive()
"#;

    let func = parse_and_get_function(with_attr);
    assert!(func.is_property_test());
    assert_eq!(func.decorators.len(), 1);
    assert!(
        has_decorator_named(&func, "property_test"),
        "Should have @property_test decorator"
    );
    assert!(
        func.attributes.iter().any(|a| a.name == "slow"),
        "Should classify @slow as an attribute"
    );

    // Two non-attribute, non-effect decorators both land in `func.decorators`.
    let two_decorators = r#"
@property_test(iterations: 500)
@custom_tag
fn test_tagged_property(x: i64):
    expect(expensive_computation(x)).to_be_positive()
"#;

    let tagged = parse_and_get_function(two_decorators);
    assert!(tagged.is_property_test());
    assert_eq!(tagged.decorators.len(), 2);
    assert!(
        has_decorator_named(&tagged, "property_test"),
        "Should have @property_test decorator"
    );
    assert!(
        has_decorator_named(&tagged, "custom_tag"),
        "Should have @custom_tag decorator"
    );
}

#[test]
fn test_no_test_decorator() {
    let input = r#"
fn regular_function(x: i64) -> i64:
    return x * 2
"#;

    let func = parse_and_get_function(input);
    assert!(!func.is_test(), "Should not be a test");
    assert!(!func.is_property_test(), "Should not be property test");
    assert!(!func.is_snapshot_test(), "Should not be snapshot test");
    assert!(func.property_test_config().is_none());
    assert!(func.snapshot_test_config().is_none());
}

#[test]
fn test_property_test_no_params() {
    let input = r#"
@property_test
fn test_idempotent(x: String):
    expect(normalize(normalize(x))).to_equal(normalize(x))
"#;

    let func = parse_and_get_function(input);
    assert!(func.is_property_test());
    assert!(func.property_test_config().is_none(), "Should have no config params");
}

#[test]
fn test_snapshot_test_multiple_formats() {
    let input = r#"
@snapshot_test(format: "yaml")
fn test_config_yaml():
    expect_snapshot(config)

@snapshot_test(format: "json")
fn test_config_json():
    expect_snapshot(config)

@snapshot_test(format: "text")
fn test_config_text():
    expect_snapshot(config)
"#;

    let funcs = parse_and_get_all_functions(input);
    assert_eq!(funcs.len(), 3);

    // All should be snapshot tests
    for func in &funcs {
        assert!(func.is_snapshot_test());
        assert!(func.is_test());
    }
}

#[test]
fn test_combined_with_effects() {
    let input = r#"
@property_test
@io
fn test_with_io(path: String):
    let content = read_file(path)
    expect(content.len()).to_be_positive()
"#;

    let func = parse_and_get_function(input);
    assert!(func.is_property_test(), "Should be property test");
    assert!(func.has_io(), "Should have @io effect");
    assert_eq!(func.decorators.len(), 1); // Only @property_test (not @io)
    assert_eq!(func.effects.len(), 1); // @io is an effect
}
