#[cfg(test)]
mod multiline_shapes {
    fn parses(src: &str) -> bool {
        crate::Parser::new(src).parse().is_ok()
    }

    /// Two consecutive trailing-`=` continuations. The dedent drain consumed
    /// the RHS line's terminating Newline, erasing the statement boundary, so
    /// the no-paren-call scan then swallowed the next statement and died on its
    /// `=` with "expected expression, found Assign". A single continuation
    /// parsed fine, which is what hid this.
    /// See doc/08_tracking/bug/
    /// parser_consecutive_trailing_equals_continuations_2026-08-04.md.
    #[test]
    fn consecutive_trailing_equals_continuations_parse() {
        assert!(
            parses("fn f(c: C, v: text):\n    c.a =\n        v\n    c.b =\n        v\n"),
            "two consecutive multi-line assignments must parse"
        );
        assert!(
            parses("fn f(c: C, v: text):\n    c.a =\n        v\n    c.b =\n        g(\n            c)\n"),
            "multi-line assign followed by multi-line-call assign must parse"
        );
    }

    /// A single continuation followed by a keyword-led statement always worked;
    /// keep it green so the reordering cannot regress the no-paren-call form.
    #[test]
    fn single_trailing_equals_and_no_paren_call_still_parse() {
        assert!(
            parses("fn f(c: C, v: text):\n    c.a =\n        v\n    return c\n"),
            "single multi-line assignment regressed"
        );
        assert!(
            parses("fn f(x: i64):\n    val y = double 5\n    y\n"),
            "no-paren call in assignment regressed"
        );
    }

    /// Trailing-`->` signature continuation: the arrow stays on the parameter
    /// line and the return type wraps to the next. The leading form
    /// (`->` starting the next line) was already handled; this one failed with
    /// "expected identifier, found Newline".
    #[test]
    fn trailing_arrow_signature_continuation_parses() {
        assert!(
            parses("fn f(\n        a: text,\n        b: text) ->\n        Result<text, text>:\n    Ok(a)\n"),
            "trailing-arrow return type must parse"
        );
    }

    /// Guard both pre-existing arrow forms.
    #[test]
    fn other_arrow_forms_still_parse() {
        assert!(
            parses("fn f(\n        a: text,\n        b: text) -> Result<text, text>:\n    Ok(a)\n"),
            "same-line arrow regressed"
        );
        assert!(
            parses("fn f(a: text)\n        -> text:\n    a\n"),
            "leading arrow regressed"
        );
    }

    /// Inline `if cond: <assignment>`. The block form always worked; the
    /// inline form parsed its body as an expression and rejected the `=`.
    /// See doc/08_tracking/bug/parser_inline_if_assignment_body_2026-08-04.md.
    #[test]
    fn inline_if_assignment_body_parses() {
        assert!(
            parses("fn f(d: D, k: text):\n    if k == \"t\": d[k] = true\n"),
            "inline if with assignment body must parse"
        );
        assert!(
            parses("fn f(d: D, e: D, k: text):\n    if k == \"t\": d[k] = true\n    else: e[k] = true\n"),
            "inline if/else with assignment bodies must parse"
        );
        assert!(
            parses("fn f(d: D, k: text):\n    if k == \"a\": d[k] = 1\n    elif k == \"b\": d[k] = 2\n    else: d[k] = 3\n"),
            "inline if/elif/else with assignment bodies must parse"
        );
    }

    /// Inline `if cond: <call>` followed by `else: <assignment>`. An
    /// expression then-body sent the `else` body through the expression parser,
    /// which rejected the `=` ("expected expression, found Assign") although
    /// the same `else` after an assignment then-body parsed.
    /// (src/os/apps/smux/runtime_primary_control_service_v4.spl:131.)
    #[test]
    fn inline_else_assignment_after_call_then_body_parses() {
        let src = "fn f(xs: [i64], i: i64, v: i64):\n    if i < 0: xs.push(v)\n    else: xs[i] = v\n";
        let module = crate::Parser::new(src).parse().expect("call then-body with assignment else-body must parse");
        let dump = format!("{module:?}");
        assert!(dump.contains("Assignment"), "else body must be kept as an assignment: {dump}");
        assert!(
            parses("fn f(c: C, v: i64):\n    if v < 0: c.reset()\n    else: c.total += v\n"),
            "compound assignment in the else body must parse"
        );
    }

    /// The inline `if` must still work as a ternary-style EXPRESSION, and as a
    /// plain call statement — the two shapes the assignment path branches away
    /// from.
    #[test]
    fn inline_if_expression_and_call_forms_still_parse() {
        assert!(
            parses("fn f(x: i64) -> i64:\n    if x < 0: -x\n    else: x\n"),
            "inline if expression form regressed"
        );
        assert!(
            parses("fn f(k: text):\n    if k == \"t\": g(k)\n"),
            "inline if call statement regressed"
        );
    }

    /// `val x = if <condition spanning lines>:` — the statement form drained
    /// the compensating DEDENT but the expression form did not, so it hit the
    /// DEDENT where it wanted the body's INDENT.
    /// See doc/08_tracking/bug/
    /// parser_if_expression_multiline_condition_dedent_2026-08-04.md.
    #[test]
    fn if_expression_with_multiline_condition_parses() {
        assert!(
            parses("fn f(a: text, b: text) -> text:\n    val r = if a == \"x\" and\n            b == \"y\":\n        a\n    else:\n        b\n    r\n"),
            "if-expression with multi-line condition must parse"
        );
        assert!(
            parses("fn f(a: text, b: text) -> text:\n    val r = if a == \"x\" and\n            b == \"y\":\n        a\n    elif a == \"z\" and\n            b == \"w\":\n        b\n    else:\n        a\n    r\n"),
            "if-expression with multi-line condition and elif must parse"
        );
    }

    /// Guard the single-line-condition if-expression and the statement form
    /// that already worked.
    #[test]
    fn single_line_condition_forms_still_parse() {
        assert!(
            parses(
                "fn f(a: text, b: text) -> text:\n    val r = if a == \"x\":\n        a\n    else:\n        b\n    r\n"
            ),
            "single-line-condition if-expression regressed"
        );
        assert!(
            parses("fn f(a: text, b: text) -> text:\n    if a == \"x\" and\n            b == \"y\":\n        return a\n    b\n"),
            "statement if with multi-line condition regressed"
        );
    }

    /// Bug closer_after_nested_if_or_for_block_refused_2026-12-24: `)` or `,`
    /// on the last line of a block nested in a lambda ends every open block.
    #[test]
    fn a_closer_on_the_last_line_of_a_nested_block_ends_the_lambda() {
        for head in ["fn(x: i64) -> i64:", "\\x:"] {
            for body in [
                "        if x == 1:\n            2\n        else:\n            x",
                "        if x == 1:\n            2\n        elif x == 2:\n            x",
                "        for i in xs:\n            g(i)",
                "        while x < 1:\n            g(x)",
                "        for i in xs:\n            if i == 1:\n                g(i)",
                "        match x:\n            case 1:\n                g(x)\n            case _:\n                g(x)",
            ] {
                for tail in [")", ", 7)", ", key: 7)"] {
                    let src = format!("fn f():\n    val r = apply({head}\n{body}{tail}\n    return\nfn after():\n    return\n");
                    let module = crate::Parser::new(&src)
                        .parse()
                        .unwrap_or_else(|e| panic!("{e:?}\n{src}"));
                    assert_eq!(module.items.len(), 2, "the next function was swallowed:\n{src}");
                    let crate::Node::Function(f) = &module.items[0] else { panic!("{src}") };
                    assert_eq!(f.body.statements.len(), 2, "{src}");
                }
            }
        }
        assert!(parses("fn f():\n    val r = [\\x:\n        if x:\n            1]\n    return\n"));
    }

    #[test]
    fn a_stray_closer_in_a_block_is_still_refused() {
        for src in [
            "fn f(c: bool):\n    if c:\n        g(1))\n    return\n",
            "fn f(c: bool):\n    if c:\n        g(1),\n    return\n",
            "fn f():\n    apply(\\x:\n        if x:\n            1))\n    return\n",
            "fn f():\n    apply(\\x:\n        if x:\n            1]\n    return\n",
        ] {
            assert!(!parses(src), "{src}");
        }
    }

    fn assert_ambiguous(src: &str) {
        let error = crate::Parser::new(src).parse().expect_err("ambiguous continuation parsed");
        assert!(
            error.to_string().contains("ambiguous leading operator"),
            "unexpected diagnostic for {src:?}: {error}"
        );
    }

    #[test]
    fn attached_unary_continuations_are_ambiguous() {
        for operand in ["-1", "-x", "-(1 << 3)", "+x", "*p", "&x"] {
            assert_ambiguous(&format!("fn f():\n    val n = 15\n    {operand}\n"));
        }
        assert_ambiguous("fn f():\n    if true: return 15\n    -1\n");
        assert_ambiguous("fn f():\n    \"\"\"doc\"\"\"\n    -(1 << 3)\n");
    }

    #[test]
    fn unambiguous_unary_and_binary_lines_parse() {
        for op in ["-", "+", "*", "&"] {
            assert!(parses(&format!("fn f():\n    val n = 15\n    {op} x\n")));
            assert!(parses(&format!("fn f():\n    val n = 15\n        {op}x\n")));
        }
        assert!(parses("fn f():\n    val n = 15\n    return -1\n"));
        assert!(parses("fn f():\n    if true:\n        return 1\n    -1\n"));
        assert!(parses("cli Args:\n    gc_off = false\n    -g gc_log = false\n"));
        assert!(parses("fn f():\n    val d = {\n        1: 2,\n        -1: 3\n    }\n"));
    }

    /// Parentheses distinguish a deref lvalue after an expression line.
    #[test]
    fn deref_assign_after_multiline_call_parses() {
        assert!(
            parses("fn f(p: rawptr<i64>, v: i64):\n    val s = g(\n        1)\n    (*p) = v\n"),
            "parenthesized deref assignment after a multi-line call must parse"
        );
        assert!(
            parses(
                "fn f(p: rawptr<i64>, q: rawptr<i64>, v: i64):\n    val s = g(\n        1)\n    (*p) = v\n    (*q) = v\n"
            ),
            "two consecutive parenthesized deref assignments after a multi-line call must parse"
        );
        assert_ambiguous("fn f(p: rawptr<i64>, v: i64):\n    val s = g(\n        1)\n    *p = v\n");
        assert!(
            parses("fn f(p: rawptr<i64>, v: i64):\n    *p = v\n"),
            "bare deref assignment regressed"
        );
    }

    /// Multiplicative continuations (`*`, `/`, `%`) at both deeper and same indent.
    #[test]
    fn multiplicative_continuations_still_parse() {
        // trailing `*`
        assert!(
            parses("fn f(a: i64, b: i64) -> i64:\n    a *\n        b\n"),
            "trailing-`*` continuation regressed"
        );
        // leading `*` on a strictly deeper line
        assert!(
            parses("fn f(a: i64, b: i64) -> i64:\n    val r = a\n        * b\n    r\n"),
            "indented leading-`*` continuation regressed"
        );
        // leading `*` at the same indent
        assert!(
            parses("fn f(a: i64, b: i64) -> i64:\n    val r = a\n    * b\n    r\n"),
            "same-indent leading-`*` continuation must parse"
        );
        // `/` and `%` keep same-indent leading continuation
        assert!(
            parses("fn f(a: i64, b: i64) -> i64:\n    val r = a\n    / b\n    r\n"),
            "leading-`/` continuation regressed"
        );
        assert!(
            parses("fn f(a: i64, b: i64) -> i64:\n    val r = a\n    % b\n    r\n"),
            "leading-`%` continuation regressed"
        );
    }
}
