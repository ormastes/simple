// Regression gate for
// doc/08_tracking/bug/parser_same_indent_leading_operator_continuation_2026-08-17.md
//
// Owner decision 2026-11-29 + disambiguation rule (consume_leading_binary_operator
// in expressions/binary.rs, pinned by multiline_shapes_test.rs):
// - A line starting with a spaced binary operator (`- 1`, `+ "y"`, `* b`, ...)
//   at the SAME indent (or deeper indent) continues the previous expression.
// - At the SAME indent, an attached unary-looking operator (`-1`, `-x`, `+x`,
//   `*p`, `&x` with no space after the operator) is refused as
//   "ambiguous leading operator": authors must write `return -1` / `(-1)` for a
//   new statement, or add a space (`- 1`) / deeper indent to continue.
//
// Run: cargo test -p simple-parser --test leading_operator_indent_gate

fn parses(src: &str) -> bool {
    simple_parser::Parser::new(src).parse().is_ok()
}

fn debug_ast(src: &str) -> String {
    let module = simple_parser::Parser::new(src)
        .parse()
        .unwrap_or_else(|e| panic!("parse failed for:\n{src}\nerror: {e:?}"));
    format!("{module:?}")
}

fn assert_no_binop(src: &str, op: &str, what: &str) {
    let ast = debug_ast(src);
    assert!(
        !ast.contains(op),
        "{what}: unexpected binary `{op}`.\nsource:\n{src}\nast:\n{ast}"
    );
}

fn assert_has_binop(src: &str, op: &str, what: &str) {
    let ast = debug_ast(src);
    assert!(
        ast.contains(op),
        "{what}: leading operator lost its continuation (expected binary `{op}`).\nsource:\n{src}\nast:\n{ast}"
    );
}

fn assert_ambiguous_leading_op(src: &str, what: &str) {
    let err = simple_parser::Parser::new(src)
        .parse()
        .expect_err(&format!("{what}: expected ambiguous leading operator error for:\n{src}"));
    assert!(
        err.to_string().contains("ambiguous leading operator"),
        "{what}: unexpected error for:\n{src}\nerror: {err}"
    );
}

#[test]
fn same_indent_leading_minus_continues_expression() {
    assert_ambiguous_leading_op("fn f() -> i64:\n    15\n    -1\n", "attached same-indent `-1`");
    assert_has_binop("fn f() -> i64:\n    15\n    - 1\n", "Sub", "spaced same-indent `- 1`");
}

#[test]
fn same_indent_leading_plus_continues_expression() {
    assert_has_binop(
        "fn f(a: text) -> text:\n    \"x\" + a\n    + \"y\"\n",
        "Add",
        "same-indent leading `+`",
    );
}

#[test]
fn same_indent_leading_minus_after_single_line_if_continues_and_return_stays_separate() {
    assert_ambiguous_leading_op(
        "fn hex_digit(c: text) -> i64:\n    if c == \"f\": return 15\n    -1\n",
        "attached same-indent `-1` after `return 15`",
    );
    assert_has_binop(
        "fn hex_digit(c: text) -> i64:\n    if c == \"f\": return 15\n    - 1\n",
        "Sub",
        "spaced same-indent `- 1` after `return 15`",
    );
    assert_no_binop(
        "fn hex_digit(c: text) -> i64:\n    if c == \"f\": return 15\n    return -1\n",
        "Sub",
        "explicit `return -1` after `return 15`",
    );
}

#[test]
fn a_blank_line_allows_same_indent_continuation() {
    assert_ambiguous_leading_op(
        "fn f(c: text) -> i64:\n    if c == \"f\": return 15\n\n    -1\n",
        "blank line before attached same-indent `-1`",
    );
    assert_has_binop(
        "fn f(c: text) -> i64:\n    if c == \"f\": return 15\n\n    - 1\n",
        "Sub",
        "blank line before spaced same-indent `- 1`",
    );
}

#[test]
fn same_indent_leading_minus_after_an_assignment_continues_and_return_stays_separate() {
    assert_ambiguous_leading_op(
        "fn f(c: text) -> i64:\n    var r = 0\n    if c == \"f\": r = 15\n    -1\n    return r\n",
        "attached same-indent `-1` after assignment",
    );
    assert_has_binop(
        "fn f(c: text) -> i64:\n    var r = 0\n    if c == \"f\": r = 15\n    - 1\n    return r\n",
        "Sub",
        "spaced same-indent `- 1` after assignment",
    );
    assert_no_binop(
        "fn f(c: text) -> i64:\n    var r = 0\n    if c == \"f\": r = 15\n    return -1\n",
        "Sub",
        "explicit `return -1` after assignment",
    );
}

#[test]
fn dedented_implicit_return_stays_separate() {
    assert_no_binop(
        "fn f(n: i64) -> i64:\n    var i = 0\n    while i < n:\n        i = i + 1\n    -1\n",
        "Sub",
        "dedented `-1` after while block",
    );
}

#[test]
fn same_indent_all_binary_operators_continue() {
    for (src, op) in [
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    + b\n", "Add"),
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    - b\n", "Sub"),
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    * b\n", "Mul"),
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    / b\n", "Div"),
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    % b\n", "Mod"),
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    ** b\n", "Pow"),
        ("fn f(a: i64, g: fn(i64) -> i64) -> i64:\n    a\n    |> g\n", "PipeForward"),
        ("fn f(a: bool, b: bool) -> bool:\n    a\n    and b\n", "And"),
        ("fn f(a: bool, b: bool) -> bool:\n    a\n    or b\n", "Or"),
        ("fn f(a: i64, b: i64) -> bool:\n    a\n    == b\n", "Eq"),
        ("fn f(a: i64, b: i64) -> bool:\n    a\n    != b\n", "NotEq"),
        ("fn f(a: i64, b: i64) -> bool:\n    a\n    < b\n", "Lt"),
        ("fn f(a: i64, b: i64) -> bool:\n    a\n    <= b\n", "LtEq"),
        ("fn f(a: i64, b: i64) -> bool:\n    a\n    > b\n", "Gt"),
        ("fn f(a: i64, b: i64) -> bool:\n    a\n    >= b\n", "GtEq"),
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    & b\n", "BitAnd"),
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    ^ b\n", "BitXor"),
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    | b\n", "BitOr"),
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    << b\n", "ShiftLeft"),
        ("fn f(a: i64, b: i64) -> i64:\n    a\n    >> b\n", "ShiftRight"),
        ("fn f(a: i64?, b: i64) -> i64:\n    a\n    ?? b\n", "Coalesce"),
    ] {
        assert_has_binop(src, op, "same-indent operator");
    }
    assert!(
        parses("fn f(a: i32) -> i64:\n    a\n    as i64\n"),
        "same-indent `as` continuation must parse"
    );
}

#[test]
fn keeps_deeper_indented_leading_minus_as_a_continuation() {
    assert_has_binop(
        "fn f() -> i64:\n    val s = 10\n        - 5\n    return s\n",
        "Sub",
        "deeper-indented `- 5`",
    );
}

#[test]
fn keeps_deeper_indented_leading_plus_as_a_continuation() {
    assert_has_binop(
        "fn f() -> i64:\n    val s = 10\n        + 5\n    return s\n",
        "Add",
        "deeper-indented `+ 5`",
    );
}

#[test]
fn keeps_deeper_indented_leading_plus_builder_chain() {
    // The `+ RB()` JSON-builder chains in src/app/mcpgdb/** and
    // src/app/serial_mcp/main.spl are deeper-indented continuations and must
    // survive the fix.
    assert_has_binop(
        "fn body() -> text:\n    return lb()\n        + jp(\"a\")\n        + \",\"\n        + rb()\n",
        "Add",
        "builder chain",
    );
}

#[test]
fn keeps_trailing_operator_continuation() {
    // Case 1 (trailing operator) is untouched by the fix.
    assert_has_binop(
        "fn f(a: i64, b: i64) -> i64:\n    val x = a +\n       b\n    return x\n",
        "Add",
        "trailing `+`",
    );
}
