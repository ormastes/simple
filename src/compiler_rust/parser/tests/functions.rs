use simple_parser::ast::{Expr, Node, Type};
use simple_parser::Parser;

fn parse(src: &str) -> Vec<Node> {
    let mut parser = Parser::new(src);
    let module = parser.parse().expect("parse ok");
    module.items
}

fn parse_ok(src: &str) {
    let mut parser = Parser::new(src);
    parser.parse().expect("should parse");
}

#[test]
fn shared_keyword_parameter_and_read_keep_source_case() {
    let items = parse("fn identity(shared: i64) -> i64:\n    return shared\n");
    let Node::Function(function) = &items[0] else {
        panic!("expected function");
    };
    assert_eq!(function.params[0].name, "shared");
    let Node::Return(ret) = &function.body.statements[0] else {
        panic!("expected return");
    };
    assert_eq!(ret.value, Some(Expr::Identifier("shared".to_string())));
}

// Function definitions
#[test]
fn parse_function_definition() {
    let items = parse("fn add(a, b):\n    return a + b");
    if let Node::Function(f) = &items[0] {
        assert_eq!(f.name, "add");
        assert_eq!(f.params.len(), 2);
    } else {
        panic!("expected function");
    }
}

#[test]
fn parse_function_with_return_type() {
    let items = parse("fn add(a: i64, b: i64) -> i64:\n    return a + b");
    if let Node::Function(f) = &items[0] {
        assert!(f.return_type.is_some());
    } else {
        panic!("expected function");
    }
}

#[test]
fn parse_function_with_body() {
    parse_ok("fn fib(n):\n    if n <= 1:\n        return n\n    return fib(n - 1) + fib(n - 2)");
}

// Generics use angle brackets: <T>
#[test]
fn parse_generic_function() {
    parse_ok("fn identity<T>(x: T) -> T:\n    return x");
}

// Where clause tests
#[test]
fn parse_function_where_clause() {
    parse_ok("fn show<T>(x: T) where T: Display:\n    return x");
}

#[test]
fn parse_function_where_clause_multiple_bounds() {
    parse_ok("fn process<T>(x: T) where T: Clone + Debug:\n    return x");
}

#[test]
fn parse_function_where_clause_multiple_params() {
    parse_ok("fn combine<T, U>(a: T, b: U) where T: Clone, U: Copy:\n    return a");
}

// Named arguments use = not :
#[test]
fn parse_named_arguments() {
    parse_ok("let x = foo(a = 1, b = 2)");
}

#[test]
fn parse_labeled_tuple_return_type() {
    let items = parse("fn div_rem(n: i64, d: i64) -> (quotient: i64, remainder: i64):\n    return (quotient: n / d, remainder: n % d)");
    let Node::Function(f) = &items[0] else {
        panic!("expected function");
    };
    let Some(Type::LabeledTuple(fields)) = &f.return_type else {
        panic!("expected labeled tuple return type");
    };
    assert_eq!(fields[0].label, "quotient");
    assert_eq!(fields[1].label, "remainder");
}

#[test]
fn parse_labeled_tuple_expression() {
    let items =
        parse("fn full_add(a: bool, b: bool) -> (sum: bool, carry: bool):\n    return (sum: a or b, carry: a and b)");
    let Node::Function(f) = &items[0] else {
        panic!("expected function");
    };
    let Node::Return(ret) = &f.body.statements[0] else {
        panic!("expected return");
    };
    let Some(Expr::LabeledTuple(fields)) = &ret.value else {
        panic!("expected labeled tuple expression");
    };
    assert_eq!(fields[0].label, "sum");
    assert_eq!(fields[1].label, "carry");
}

#[test]
fn rejects_mixed_labeled_tuple_return_type() {
    let mut parser = Parser::new("fn bad() -> (sum: bool, bool):\n    return (true, false)");
    let err = parser.parse().expect_err("mixed tuple labels should fail");
    assert!(format!("{err:?}").contains("expected"));
}

#[test]
fn rejects_duplicate_labeled_tuple_return_type() {
    let mut parser = Parser::new("fn bad() -> (sum: bool, sum: bool):\n    return (sum: true, sum: false)");
    let err = parser.parse().expect_err("duplicate tuple labels should fail");
    assert!(format!("{err:?}").contains("duplicate tuple field label"));
}

// Default parameters
#[test]
fn parse_default_parameters() {
    parse_ok("fn greet(name = 'World'):\n    return name");
}

#[test]
fn reject_reserved_parameter_names() {
    for name in [
        "pass",
        "gen",
        "val",
        "def",
        "exists",
        "actor",
        "join",
        "pass_todo",
        "pass_do_nothing",
        "pass_dn",
    ] {
        let src = format!("fn bad({name}: text):\n    return {name}");
        let mut parser = Parser::new(&src);
        let err = parser.parse().expect_err("reserved parameter name should fail");
        let rendered = format!("{err:?}");
        assert!(
            rendered.contains(&format!("reserved keyword '{name}' cannot be used as a parameter name")),
            "unexpected error for {name}: {rendered}"
        );
    }
}

// Lambda expressions
#[test]
fn parse_lambda_expression() {
    parse_ok(r"let f = \x: x + 1");
    parse_ok(r"let f = \a, b: a + b");
    parse_ok(r"let f = \: 42");
}

// Extern function
#[test]
fn parse_extern_function() {
    let items = parse("extern fn add(a: i64, b: i64) -> i64");
    if let Node::Extern(e) = &items[0] {
        assert_eq!(e.name, "add");
    } else {
        panic!("expected extern");
    }
}

// Macro - syntax is: macro name(params) -> (contract): body
#[test]
fn parse_macro_definition() {
    let items = parse("macro double(x: Int) -> (returns result: Int):\n    emit result:\n        x + x");
    if let Node::Macro(m) = &items[0] {
        assert_eq!(m.name, "double");
    } else {
        panic!("expected macro");
    }
}

// Actor definition
#[test]
fn parse_actor_definition() {
    parse_ok("actor Counter:\n    fn increment():\n        return 0");
}

// Send/recv
#[test]
fn parse_send_recv() {
    parse_ok("let x = recv()");
    parse_ok("send(h, msg)");
}

#[test]
fn parse_method_inline_generic_bounds_and_const_generic_args() {
    let items = parse(
        "trait Iterator:\n    type Item\n    fn collect<C: FromIterator<Self.Item>>(self) -> C:\n        return C.from_iter(self)\nimpl FixedVec<T, const N: u64>:\n    fn dummy():\n        return 0\nfn call_site():\n    val a = iter.collect<FixedVec<i64, 4>>()\n",
    );
    let Node::Trait(t) = &items[0] else {
        panic!("expected trait");
    };
    let collect = t.methods.iter().find(|m| m.name == "collect").expect("collect method");
    assert_eq!(collect.generic_params, vec!["C".to_string()]);
    assert_eq!(collect.where_clause.len(), 1);
    assert_eq!(collect.where_clause[0].type_param, "C");
    assert_eq!(
        collect.where_clause[0].bounds,
        vec![Type::Generic {
            name: "FromIterator".to_string(),
            args: vec![Type::Simple("Self.Item".to_string())],
        }]
    );

    let Node::Function(call_site) = &items[2] else {
        panic!("expected call_site fn");
    };
    let Node::Let(stmt) = &call_site.body.statements[0] else {
        panic!("expected val binding");
    };
    let Some(Expr::MethodCall { generic_args, .. }) = &stmt.value else {
        panic!("expected MethodCall");
    };
    assert_eq!(
        *generic_args,
        vec![Type::Generic {
            name: "FixedVec".to_string(),
            args: vec![Type::Simple("i64".to_string()), Type::Simple("4".to_string())],
        }]
    );
}

// `pass` is a statement keyword and `pass(msg)` is the pass-with-message
// statement, so a bare call can never reach a free function of that name.
// Bug: seed_jit_call_to_function_named_pass_segfaults_2026-11-28.
#[test]
fn reject_free_function_named_pass() {
    for src in [
        "fn pass(o: i64) -> i64:\n    o + 1\n",
        "pub fn pass(o: i64) -> i64:\n    o + 1\n",
        "fn main():\n    print(1)\n\nfn pass():\n    return 1\n",
    ] {
        let mut parser = Parser::new(src);
        let err = parser.parse().expect_err("free function named pass should fail");
        let rendered = format!("{err:?}");
        assert!(
            rendered.contains("reserved keyword 'pass' cannot be used as a function name"),
            "unexpected error for {src:?}: {rendered}"
        );
    }
}

#[test]
fn pass_stays_usable_as_method_name_and_statement() {
    // Members are reached through `.pass(`, which never lexes as the statement.
    parse_ok("class R:\n    ok: bool\n\n    static fn pass(n: i64) -> R:\n        R(ok: true)\n\n    fn pass(self) -> bool:\n        self.ok\n\nfn main():\n    val r = R.pass(1)\n    print(r.pass())\n");
    parse_ok("fn main():\n    pass\n    pass(\"todo\")\n    print(1)\n");
    parse_ok("fn passthrough(o: i64) -> i64:\n    o\n");
}

#[test]
fn result_angle_close_parses_and_mixed_bracket_close_is_uniformly_rejected() {
    // Proper angle close parses cleanly on new top-level fns.
    parse_ok("fn f(path: text) -> Result<[u8], text>:\n    if path.len() == 0:\n        return Err(\"empty\")\n    Ok([1u8])\n");

    // Mixed `<...]` generic close must be rejected uniformly with Gt expected,
    // regardless of body complexity.
    let minimal_mixed = "fn f(path: text) -> Result<[u8], text]:\n    if path.len() == 0:\n        return Err(\"empty\")\n    Ok([1u8])\n";
    let body_mixed = "fn _file_bytes_or_error(path: text) -> Result<[u8], text]:\n    if not file_exists(path):\n        return Err(\"missing: {path}\")\n    val r = unsafe(capabilities: [ffi]):\n        rt_file_read_bytes(path)\n    val raw = match r:\n        Some(value): value\n        nil: return Err(\"fail: {path}\")\n    if raw.len() == 0:\n        return Err(\"empty\")\n    Ok(raw)\n";
    for src in [minimal_mixed, body_mixed] {
        let mut parser = Parser::new(src);
        let err = parser.parse().expect_err("mixed <...] generic close must fail");
        let rendered = format!("{err:?}");
        assert!(
            rendered.contains("Gt") && rendered.contains("RBracket"),
            "expected Gt/RBracket mismatch diagnostic for {src:?}, got {rendered}"
        );
    }
}
