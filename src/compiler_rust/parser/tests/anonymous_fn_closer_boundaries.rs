use simple_parser::{Parser, ast::{Expr, FunctionDef, Node}};

fn require(ok: bool, message: &str) -> Result<(), String> {
    if ok { Ok(()) } else { Err(message.to_owned()) }
}
fn argument<'a>(expr: &'a Expr, name: &str) -> Result<&'a Expr, String> {
    match expr {
        Expr::Call { callee, args } if matches!(callee.as_ref(), Expr::Identifier(n) if n == name) && args.len() == 1 => Ok(&args[0].value),
        other => Err(format!("expected {name} with one argument, got {other:?}")),
    }
}
fn check(source: &str, assigned: bool, nested: bool, matching: bool) -> Result<(), String> {
    let module = Parser::new(source).parse().map_err(|error| format!("{error:?}"))?;
    require(module.items.len() == 2, "delimiter swallowed or prematurely closed a top-level function")?;
    let install: &FunctionDef = match &module.items[0] {
        Node::Function(def) if def.name == "install" => def,
        other => return Err(format!("install function missing: {other:?}")),
    };
    require(matches!(&module.items[1], Node::Function(def) if def.name == "after" && matches!(&def.body.statements[..], [Node::Expression(Expr::Integer(7))])), "following function/body changed")?;
    require(install.body.statements.len() == if assigned || nested { 2 } else { 1 }, "lambda stole or leaked its enclosing function block")?;
    let lambda = if assigned {
        match &install.body.statements[0] {
            Node::Let(binding) => binding.value.as_ref().ok_or("assigned lambda missing")?,
            other => return Err(format!("assigned lambda binding changed: {other:?}")),
        }
    } else {
        let expression = match &install.body.statements[0] {
            Node::Expression(expr) => expr,
            other => return Err(format!("registration call changed: {other:?}")),
        };
        let registration = if nested { argument(expression, "wrap")? } else { expression };
        argument(registration, "registry_register")?
    };
    let body = match lambda {
        Expr::Lambda { params, body, .. } if params.len() == 1 => match body.as_ref() {
            Expr::DoBlock(body) => body,
            other => return Err(format!("lambda block changed: {other:?}")),
        },
        other => return Err(format!("lambda lost: {other:?}")),
    };
    if matching {
        let stmt = match &body[..] {
            [Node::Match(stmt)] => stmt,
            other => return Err(format!("nested match/body changed: {other:?}")),
        };
        require(stmt.arms.len() == 2, "last match arm was swallowed")?;
        require(matches!(argument(&stmt.subject, "handler")?, Expr::Identifier(name) if name == "args"), "match subject argument changed")?;
        for (arm, expected) in stmt.arms.iter().zip(["value", "reason"]) {
            require(matches!(&arm.body.statements[..], [Node::Expression(Expr::Identifier(name))] if name == expected), "match arm expression changed")?;
        }
    } else {
        require(matches!(&body[..], [Node::Expression(Expr::Identifier(name))] if name == "args"), "simple lambda body changed")?;
    }
    if assigned {
        let expr = match &install.body.statements[1] { Node::Expression(expr) => expr, _ => return Err("assigned callback call missing".into()) };
        require(matches!(argument(expr, "registry_register")?, Expr::Identifier(name) if name == "callback"), "assigned callback registration changed")?;
    }
    if nested {
        require(matches!(&install.body.statements[1], Node::Let(binding) if matches!(&binding.value, Some(Expr::Integer(7)))), "outer function tail binding changed")?;
    }
    Ok(())
}
#[test]
fn anonymous_fn_same_line_closer() -> Result<(), String> {
    check(include_str!("fixtures/anonymous_fn_closer/simple_lambda_call.spl"), false, false, false)
}
#[test]
fn anonymous_fn_nested_match_same_line_closer() -> Result<(), String> {
    check(include_str!("fixtures/anonymous_fn_closer/nested_match_call.spl"), false, false, true)
}
#[test]
fn assigned_anonymous_fn_nested_match() -> Result<(), String> {
    check(include_str!("fixtures/anonymous_fn_closer/assigned_nested_match.spl"), true, false, true)
}
#[test]
fn anonymous_fn_nested_match_separate_closer() -> Result<(), String> {
    check(include_str!("fixtures/anonymous_fn_closer/separate_closing_paren.spl"), false, false, true)
}
#[test]
fn anonymous_fn_nested_enclosing_calls_keep_outer_tail() -> Result<(), String> {
    check(include_str!("fixtures/anonymous_fn_closer/nested_enclosing_calls.spl"), false, true, true)
}

#[test]
fn remote_run_command_v1_parses() -> Result<(), String> {
    let src = include_str!("../../../app/orchestrator/remote_run_command_v1.spl");
    Parser::new(src).parse().map(|_| ()).map_err(|error| format!("{error:?}"))
}

fn parse_clean_with_tail(source: &str) -> Result<(), String> {
    let mut parser = Parser::new(source);
    let module = parser.parse().map_err(|error| format!("{error:?}"))?;
    let stmt_end_warns: Vec<_> = parser
        .error_hints()
        .iter()
        .filter(|h| h.message.contains("W-STMT-END-001"))
        .map(|h| h.message.clone())
        .collect();
    require(
        stmt_end_warns.is_empty(),
        &format!("unexpected W-STMT-END-001 hints: {stmt_end_warns:?}"),
    )?;
    require(
        module.items.len() == 2,
        &format!("expected 2 top-level functions, got {}", module.items.len()),
    )?;
    require(
        matches!(&module.items[1], Node::Function(def) if def.name == "after"),
        "following function missing or absorbed into enclosing block",
    )?;
    Ok(())
}

#[test]
fn anonymous_fn_nested_if_else_same_line_closer() -> Result<(), String> {
    let src = "\
fn run(word: text) -> text:
    val out = apply(word, fn(item: text) -> text:
        if item == \"\":
            \"none\"
        else:
            item)
    out

fn after() -> i64:
    42
";
    parse_clean_with_tail(src)
}

#[test]
fn anonymous_fn_nested_for_same_line_closer() -> Result<(), String> {
    let src = "\
fn run(items: [i64]) -> i64:
    val out = apply(items, fn(xs: [i64]) -> i64:
        var sum = 0
        for x in xs:
            sum = sum + x)
    out

fn after() -> i64:
    42
";
    parse_clean_with_tail(src)
}

#[test]
fn anonymous_fn_nested_while_same_line_closer() -> Result<(), String> {
    let src = "\
fn run(n: i64) -> i64:
    val out = apply(n, fn(limit: i64) -> i64:
        var i = 0
        while i < limit:
            i = i + 1)
    out

fn after() -> i64:
    42
";
    parse_clean_with_tail(src)
}

#[test]
fn anonymous_fn_nested_if_elif_else_inside_for_same_line_closer() -> Result<(), String> {
    let src = "\
fn run(items: [i64]) -> i64:
    val out = apply(items, fn(xs: [i64]) -> i64:
        var sum = 0
        for x in xs:
            if x > 0:
                sum = sum + x
            elif x == 0:
                sum = sum
            else:
                sum = sum - x)
    out

fn after() -> i64:
    42
";
    parse_clean_with_tail(src)
}

#[test]
fn anonymous_fn_nested_if_expr_same_line_closer() -> Result<(), String> {
    let src = "\
fn run(word: text) -> text:
    val out = apply(word, fn(item: text) -> text:
        val chosen = if item == \"\":
            \"none\"
        else:
            item)
    out

fn after() -> i64:
    42
";
    parse_clean_with_tail(src)
}

#[test]
fn anonymous_fn_nested_if_double_closer_and_comma() -> Result<(), String> {
    let double_close = "\
fn run(n: i64) -> i64:
    val out = outer(inner(fn(x: i64) -> i64:
        if x > 0:
            x
        else:
            0))
    out

fn after() -> i64:
    42
";
    parse_clean_with_tail(double_close)?;

    let comma_close = "\
fn run(n: i64) -> i64:
    val out = apply2(fn(x: i64) -> i64:
        if x > 0:
            x
        else:
            0, 42)
    out

fn after() -> i64:
    42
";
    parse_clean_with_tail(comma_close)
}

#[test]
fn top_level_stray_closers_are_still_rejected() {
    for (label, bad) in [
        (
            "stray rparen in top-level if",
            "fn top(flag: bool) -> i64:\n    if flag:\n        val x = 1\n        )\n    0\n",
        ),
        (
            "stray rparen after parenthesized expr in top-level if",
            "fn top(flag: bool) -> i64:\n    if flag:\n        (1 + 2)\n        )\n    0\n",
        ),
        (
            "stray rbracket in top-level for",
            "fn top(xs: [i64]) -> i64:\n    var s = 0\n    for x in xs:\n        s = s + x]\n    s\n",
        ),
        (
            "stray rbrace in top-level while",
            "fn top() -> i64:\n    var i = 0\n    while i < 1:\n        i = i + 1}\n    i\n",
        ),
        (
            "stray rparen inside top-level unbracketed lambda",
            "fn top() -> i64:\n    val f = fn(x: i64) -> i64:\n        if x > 0:\n            x)\n        else:\n            0\n    f(1)\n",
        ),
    ] {
        assert!(
            Parser::new(bad).parse().is_err(),
            "{label}: expected parse error, but parser accepted:\n{bad}"
        );
    }
}
