use simple_parser::Parser;

const OPT: &str = "fn opt(i: i64) -> i64?:\n    if i % 2 == 0: Some(i) else: None\n\nfn f(i: i64) -> i64:\n";

const EXPECTED_MSG: &str =
    "`and` / `or` after the value of `if val` / `while val` binds a truth value, not the payload; write `if val x = a:` and test b inside, or `val hit = a and b`";

fn parse_err(body: &str) -> Result<(), String> {
    let source = format!("{OPT}{body}");
    let mut parser = Parser::new(&source);
    parser.parse().map(|_| ()).map_err(|e| format!("{e}"))
}

#[test]
fn top_level_and_or_in_if_val_bound_value_is_refused() {
    let refused = [
        ("if val", 5, "    if val x = opt(i) and i > 0: x\n    else: 1\n"),
        ("if var", 5, "    if var x = opt(i) and i > 0: x\n    else: 1\n"),
        ("if let", 5, "    if let x = opt(i) and i > 0: x\n    else: 1\n"),
        ("or", 5, "    if val x = opt(i) or i > 0: x\n    else: 1\n"),
        ("a pattern", 5, "    if val Some(x) = opt(i) and i > 0: x\n    else: 1\n"),
        ("elif val", 6, "    if i > 9: 2\n    elif val x = opt(i) and i > 0: x\n    else: 1\n"),
        ("a line break", 5, "    if val x = opt(i) and\n            i > 0: x\n    else: 1\n"),
        (
            "a default value and a condition",
            5,
            "    if val x = opt(i) ?? opt(2) and i > 0: x\n    else: 1\n",
        ),
        (
            "two parenthesised parts",
            5,
            "    if val x = (opt(i)) and (i > 0): x\n    else: 1\n",
        ),
        ("while val", 5, "    while val x = opt(i) and i > 0:\n        return x\n    1\n"),
        ("while var", 5, "    while var x = opt(i) or i > 0:\n        return x\n    1\n"),
        ("an if value", 5, "    val r = if val x = opt(i) and i > 0: x else: 1\n    r\n"),
    ];

    for (label, expected_line, body) in refused {
        let err = parse_err(body).expect_err(&format!("expected parse error for {label}"));
        assert!(
            err.contains(EXPECTED_MSG),
            "case {label}: expected message `{EXPECTED_MSG}`, got: {err}"
        );
        assert!(
            err.contains(&format!("at {expected_line}:")),
            "case {label}: expected line {expected_line}, got: {err}"
        );
    }
}

#[test]
fn allowed_if_val_bound_values_still_parse() {
    let allowed = [
        (
            "a test inside the branch",
            "    if val x = opt(i):\n        if i > 0 and x > 1: return x\n    1\n",
        ),
        (
            "a condition inside an argument",
            "    if val x = opt(if i > 0 and i < 9: i else: 1): x\n    else: 1\n",
        ),
        (
            "parentheses around the whole value",
            "    if val x = (opt(i) and i > 0): 2\n    else: 1\n",
        ),
        (
            "a truth value bound on its own",
            "    val hit = opt(i).is_some() and i > 0\n    if hit: 2 else: 1\n",
        ),
        ("a comparison", "    if val x = i == 2: 2\n    else: 1\n"),
        ("a negation", "    if val x = not (i == 2): 2\n    else: 1\n"),
        ("a default value", "    if val x = opt(i) ?? opt(2): x\n    else: 1\n"),
        (
            "a parenthesised logic fallback after ??",
            "    if val x = opt(i) ?? (opt(2) and i > 0): 2\n    else: 1\n",
        ),
    ];

    for (label, body) in allowed {
        if let Err(err) = parse_err(body) {
            panic!("case {label}: expected parse success, got: {err}");
        }
    }
}

#[test]
fn repro_fixture_if_val_and_condition_is_refused() {
    let fixture = include_str!("../../../../test/fixtures/repro/rel100_laned/if_val_and_condition.spl");
    let mut parser = Parser::new(fixture);
    let err = format!("{}", parser.parse().expect_err("repro fixture must be refused"));
    assert!(err.contains(EXPECTED_MSG), "unexpected error: {err}");
}
