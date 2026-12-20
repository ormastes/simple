#[cfg(test)]
mod match_negative_arm_continuation {
    fn parses(src: &str) -> bool {
        crate::Parser::new(src).parse().is_ok()
    }

    fn err(src: &str) -> String {
        match crate::Parser::new(src).parse() {
            Ok(_) => String::new(),
            Err(e) => format!("{:?}", e),
        }
    }

    /// verify_sweep b3_multi (todo row 934 item b): a match arm whose pattern
    /// starts with a negative literal (`-1: "m1"`) directly after the previous
    /// arm's INLINE body was consumed as a leading-operator continuation of
    /// that body (`"AV"\n-1` parsed as `"AV" - 1`), leaving the arm's own `:`
    /// to fail the parse. The hand-written BitOr level already guards this
    /// shape via `match_arm_column` ("at an arm's column this starts the NEXT
    /// arm"); the `parse_binary_multi!` levels (here: Minus in `parse_term`)
    /// did not. Owner decision 2026-11-29
    /// (parser_same_indent_leading_operator_continuation_2026-08-17) keeps
    /// same-indent leading-operator continuation for ordinary expressions —
    /// this pins only the arm-column exception.
    #[test]
    fn negative_literal_arm_after_inline_body_parses() {
        let src = "fn neg_label(c: i64) -> text:\n    match c:\n        -1073741819: \"AV\"\n        -1: \"m1\"\n        0: \"zero\"\n        _: \"other\"\n";
        assert!(
            parses(src),
            "a `-1:` arm after an inline arm body must parse as a new arm, not a continuation: {}",
            err(src)
        );
    }

    /// The arms must stay four separate arms: a parse that silently folded
    /// `-1` into the previous arm's body would mis-dispatch at runtime even
    /// where it happens to parse.
    #[test]
    fn negative_literal_arm_count_is_preserved() {
        let src = "fn neg_label(c: i64) -> text:\n    match c:\n        -1073741819: \"AV\"\n        -1: \"m1\"\n        0: \"zero\"\n        _: \"other\"\n";
        let module = crate::Parser::new(src).parse().expect("fixture must parse");
        let arms = module
            .items
            .iter()
            .find_map(|item| match item {
                crate::ast::Node::Function(f) => f.body.statements.iter().find_map(|stmt| match stmt {
                    crate::ast::Node::Match(m) => Some(m.arms.len()),
                    _ => None,
                }),
                _ => None,
            })
            .expect("fixture must contain a match statement");
        assert_eq!(arms, 4, "all four match arms must survive parsing");
    }

    /// Control: a `- x` line DEEPER than the arm's column still continues the
    /// arm body (the owner-decision continuation is untouched inside a block
    /// body).
    #[test]
    fn deeper_continuation_inside_arm_body_still_parses() {
        let src = "fn f(c: i64) -> i64:\n    match c:\n        1:\n            val a = 10\n            a\n                - 1\n        _: 0\n";
        assert!(
            parses(src),
            "a deeper-indented `- 1` continuation inside a block arm body regressed: {}",
            err(src)
        );
    }

    /// Control: same-indent leading-operator continuation OUTSIDE any match
    /// keeps working exactly as the owner decision specifies.
    #[test]
    fn same_indent_continuation_outside_match_still_parses() {
        let src = "fn f(a: i64, b: i64) -> i64:\n    val x = a\n    - b\n    x\n";
        assert!(
            parses(src),
            "same-indent leading-operator continuation outside a match regressed: {}",
            err(src)
        );
    }

    /// The whole verify_sweep b3_multi fixture body (negative arms plus the
    /// `?`-on-Option, map, and `??` shapes it co-compiles with) must parse.
    #[test]
    fn b3_multi_fixture_shape_parses() {
        let src = "fn neg_label(c: i64) -> text:\n    match c:\n        -1073741819: \"AV\"\n        -1: \"m1\"\n        0: \"zero\"\n        _: \"other\"\n\nfn opt3() -> i64?:\n    3\n\nfn sum_opt() -> Result<i64, text>:\n    val v = opt3()?\n    Ok(v + 1)\n\nfn fu() -> u64?:\n    Some(7)\n\nfn main() -> i64:\n    var ok = true\n    if neg_label(-1073741819) != \"AV\":\n        print(\"FAIL neg1 \" + neg_label(-1073741819))\n        ok = false\n    if neg_label(-1) != \"m1\":\n        print(\"FAIL neg2 \" + neg_label(-1))\n        ok = false\n    val parts = [\"a\", \"b\"].map(\\p: p)\n    val sep = \",\"\n    if parts.join(sep) != \"a,b\":\n        print(\"FAIL map \" + parts.join(sep))\n        ok = false\n    val r = sum_opt()\n    match r:\n        Ok(x):\n            if x != 4:\n                print(\"FAIL try \" + x.to_string())\n                ok = false\n        Err(e):\n            print(\"FAIL try err \" + e)\n            ok = false\n    val u = (fu() ?? 0) + 1\n    if u != 8:\n        print(\"FAIL u64 \" + u.to_string())\n        ok = false\n    if ok:\n        print(\"PASS\")\n    return 0\n";
        assert!(parses(src), "the b3_multi fixture must parse: {}", err(src));
    }
}
