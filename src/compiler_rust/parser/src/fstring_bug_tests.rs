#[cfg(test)]
mod tests {
    use crate::ast::{Expr, FStringPart};
    use crate::lexer::Lexer;
    use crate::parser_impl::core::Parser;
    use crate::token::{FStringToken, TokenKind};

    fn find_errors(source: &str) -> Vec<(usize, usize, String)> {
        let mut lexer = Lexer::new(source);
        let tokens = lexer.tokenize();
        let mut errors = Vec::new();
        for tok in &tokens {
            if let TokenKind::Error(msg) = &tok.kind {
                errors.push((tok.span.line, tok.span.column, msg.clone()));
            }
        }
        errors
    }

    fn get_fstring_tokens(source: &str) -> Vec<TokenKind> {
        let mut lexer = Lexer::new(source);
        let tokens = lexer.tokenize();
        tokens
            .into_iter()
            .filter_map(|tok| match tok.kind {
                TokenKind::FString(_) => Some(tok.kind),
                TokenKind::Error(_) => Some(tok.kind),
                _ => None,
            })
            .collect()
    }

    // ===== File-level regression tests =====

    // NOTE: sffi_usage.spl and profile.spl use multi-line double-quoted strings
    // which the self-hosted Simple parser supports but are not safe to enable in
    // the Rust parser (causes 16+ regressions in other files). Skipped.

    #[test]
    fn test_utilities_file() {
        let source = r#"
fn sample(version, serialized):
    val prefix = "{v: "
    if not serialized.starts_with("{v: "):
        return "{v: {version}, data: " + serialized + "}"
    serialized
"#;
        let errors = find_errors(source);
        for (line, col, msg) in &errors {
            eprintln!("utilities.spl: line {} col {}: {}", line, col, msg);
        }
        assert!(errors.is_empty(), "Expected no errors, got: {:?}", errors);
    }

    // ===== Targeted pattern tests =====

    /// Literal brace in string without closing } (the utilities.spl pattern)
    /// "{v: " should parse the { as a literal character since the expression
    /// scanning hits the closing " before finding a matching }
    #[test]
    fn test_literal_brace_in_string() {
        let source = r#"val x = "{v: ""#;
        let mut warn_lexer = Lexer::new(source);
        let _ = warn_lexer.tokenize();
        assert!(
            warn_lexer.brace_warnings.iter().any(|w| w.contains("W-STR-BRACE-001") && w.contains("`{{`")),
            "unmatched brace must warn with the escape hint: {:?}",
            warn_lexer.brace_warnings
        );
        let errors = find_errors(source);
        assert!(
            errors.is_empty(),
            "Literal brace in string should not error: {:?}",
            errors
        );
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 1);
                assert_eq!(parts[0], FStringToken::Literal("{v: ".to_string()));
            }
            other => panic!("Expected FString with literal, got: {:?}", other),
        }
    }

    #[test]
    fn test_unmatched_open_brace_stops_at_current_string_boundary() {
        let source = r#"fn open_brace(x: text) -> text:
    " { "

fn main():
    val ob = open_brace("unused")
    val rule = ".a" + ob + "color: red" + " } "
    print("RULE: [" + rule + "]")

main()
"#;
        assert!(find_errors(source).is_empty());
        let tokens = get_fstring_tokens(source);
        assert_eq!(
            tokens.len(),
            7,
            "the first unmatched brace must not consume later strings/functions"
        );
        assert_eq!(
            tokens[0],
            TokenKind::FString(vec![FStringToken::Literal(" { ".to_string())])
        );
        assert_eq!(
            tokens[4],
            TokenKind::FString(vec![FStringToken::Literal(" } ".to_string())])
        );
    }

    /// The exact pattern from utilities.spl line 153:
    /// "{v: {version}, data: " + serialized + "}"
    #[test]
    fn test_utilities_version_pattern() {
        let source = r#"val x = "{v: {version}, data: " + serialized + "}""#;
        let errors = find_errors(source);
        assert!(errors.is_empty(), "Version pattern should not error: {:?}", errors);
    }

    /// String starting with { that contains a valid interpolation later
    #[test]
    fn test_brace_before_valid_interpolation() {
        let source = r#"val x = "{key}: {value}""#;
        let errors = find_errors(source);
        assert!(
            errors.is_empty(),
            "Brace before interpolation should not error: {:?}",
            errors
        );
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                // {key} should be treated as interpolation, not literal
                // because the expression scanner finds } before "
                assert!(parts.iter().any(|p| *p == FStringToken::Expr("key".to_string())));
                assert!(parts.iter().any(|p| *p == FStringToken::Expr("value".to_string())));
            }
            other => panic!("Expected FString, got: {:?}", other),
        }
    }

    /// The starts_with pattern from utilities.spl line 157
    #[test]
    fn test_starts_with_brace_string() {
        let source = r#"if not x.starts_with("{v: "):"#;
        let errors = find_errors(source);
        assert!(
            errors.is_empty(),
            "starts_with brace string should not error: {:?}",
            errors
        );
    }

    /// Normal interpolation still works
    #[test]
    fn test_normal_interpolation_still_works() {
        let source = r#"val x = "hello {name}!""#;
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 3);
                assert_eq!(parts[0], FStringToken::Literal("hello ".to_string()));
                assert_eq!(parts[1], FStringToken::Expr("name".to_string()));
                assert_eq!(parts[2], FStringToken::Literal("!".to_string()));
            }
            other => panic!("Expected FString, got: {:?}", other),
        }
    }

    /// Bug: string_literal_brace_breaks_concat_2026-06-29.
    /// A literal `{` on the SAME line as a `+` concatenation must not let the
    /// interpolation scanner swallow the closing quote and the `+` operators,
    /// which emitted the source `" + x + "` verbatim (blank CSS/JSON render).
    /// The newline guard cannot see this case -- it is all one line.
    #[test]
    fn test_literal_brace_does_not_swallow_same_line_concat() {
        let tokens = get_fstring_tokens(r#"print "p { " + x + " }""#);
        assert_eq!(
            tokens,
            vec![
                TokenKind::FString(vec![FStringToken::Literal("p { ".to_string())]),
                TokenKind::FString(vec![FStringToken::Literal(" }".to_string())]),
            ],
            "a literal brace must not consume the concatenation operators"
        );
    }

    #[test]
    fn test_literal_brace_with_colon_does_not_swallow_same_line_concat() {
        let tokens = get_fstring_tokens(r#"val css = "p { q: " + x + "; }""#);
        assert_eq!(
            tokens,
            vec![
                TokenKind::FString(vec![FStringToken::Literal("p { q: ".to_string())]),
                TokenKind::FString(vec![FStringToken::Literal("; }".to_string())]),
            ],
            "a literal brace with a colon must not consume the concatenation operators"
        );
    }

    /// Operand-position quotes at paren_depth 0 stay real interpolation:
    /// a comparison against a string literal, and inline-if string branches.
    #[test]
    fn test_top_level_quote_in_operand_position_is_still_interpolation() {
        let tokens = get_fstring_tokens(r#"print "found={key != ""}""#);
        assert_eq!(
            tokens,
            vec![TokenKind::FString(vec![
                FStringToken::Literal("found=".to_string()),
                FStringToken::Expr("key != \"\"".to_string()),
            ])]
        );

        let tokens = get_fstring_tokens(r#"print "mode: {if dry: "on" else: "off"}""#);
        assert_eq!(
            tokens,
            vec![TokenKind::FString(vec![
                FStringToken::Literal("mode: ".to_string()),
                FStringToken::Expr("if dry: \"on\" else: \"off\"".to_string()),
            ])]
        );
    }

    #[test]
    fn test_nested_string_literal_in_interpolation() {
        let tokens = get_fstring_tokens(r#"val j = "j={xs.join("-")}""#);
        assert_eq!(
            tokens,
            vec![TokenKind::FString(vec![
                FStringToken::Literal("j=".to_string()),
                FStringToken::Expr("xs.join(\"-\")".to_string()),
            ])]
        );
    }

    #[test]
    fn test_nested_interpolation_literal_does_not_change_outer_brace_depth() {
        let tokens = get_fstring_tokens(r#"val ty = "struct_{member_ids.map("{_}").join("_")}""#);
        assert_eq!(
            tokens,
            vec![TokenKind::FString(vec![
                FStringToken::Literal("struct_".to_string()),
                FStringToken::Expr("member_ids.map(\"{_}\").join(\"_\")".to_string()),
            ])]
        );
    }

    #[test]
    fn test_inline_if_colons_are_expression_syntax_not_format_spec() {
        let mut parser = Parser::new_expression(r#""x={if true: 1 else: 0}""#);
        let parsed = parser.parse_expression().expect("inline if interpolation should parse");
        match parsed {
            Expr::FString { parts, .. } => {
                assert_eq!(parts.len(), 2);
                assert!(matches!(parts[0], FStringPart::Literal(ref s) if s == "x="));
                assert!(matches!(parts[1], FStringPart::Expr(Expr::If { .. })));
            }
            other => panic!("expected FString, got {other:?}"),
        }
    }

    /// {{ escape still works
    #[test]
    fn test_double_brace_escape_still_works() {
        let source = r#"val x = "literal {{braces}}""#;
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 1);
                assert_eq!(parts[0], FStringToken::Literal("literal {braces}".to_string()));
            }
            other => panic!("Expected FString with literal braces, got: {:?}", other),
        }
    }

    // =========================================================================
    // Format specifier tests
    // =========================================================================

    #[test]
    fn test_format_spec_float_precision() {
        // {pi:.2f} should parse as ExprWithFormat("pi", ".2f")
        let source = r#"val x = "{pi:.2f}""#;
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 1);
                assert_eq!(
                    parts[0],
                    FStringToken::ExprWithFormat("pi".to_string(), ".2f".to_string())
                );
            }
            other => panic!("Expected FString with format spec, got: {:?}", other),
        }
    }

    #[test]
    fn test_format_spec_zero_padded_int() {
        // {count:05d} should parse as ExprWithFormat("count", "05d")
        let source = r#"val x = "{count:05d}""#;
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 1);
                assert_eq!(
                    parts[0],
                    FStringToken::ExprWithFormat("count".to_string(), "05d".to_string())
                );
            }
            other => panic!("Expected FString with format spec, got: {:?}", other),
        }
    }

    #[test]
    fn test_format_spec_right_align() {
        // {name:>20} should parse as ExprWithFormat("name", ">20")
        let source = r#"val x = "{name:>20}""#;
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 1);
                assert_eq!(
                    parts[0],
                    FStringToken::ExprWithFormat("name".to_string(), ">20".to_string())
                );
            }
            other => panic!("Expected FString with format spec, got: {:?}", other),
        }
    }

    #[test]
    fn test_format_spec_percentage() {
        // {ratio:.1%} should parse as ExprWithFormat("ratio", ".1%")
        let source = r#"val x = "{ratio:.1%}""#;
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 1);
                assert_eq!(
                    parts[0],
                    FStringToken::ExprWithFormat("ratio".to_string(), ".1%".to_string())
                );
            }
            other => panic!("Expected FString with format spec, got: {:?}", other),
        }
    }

    #[test]
    fn test_format_spec_with_literal_parts() {
        // "value: {x:.3f} end" should have Literal, ExprWithFormat, Literal
        let source = r#"val x = "value: {x:.3f} end""#;
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 3);
                assert_eq!(parts[0], FStringToken::Literal("value: ".to_string()));
                assert_eq!(
                    parts[1],
                    FStringToken::ExprWithFormat("x".to_string(), ".3f".to_string())
                );
                assert_eq!(parts[2], FStringToken::Literal(" end".to_string()));
            }
            other => panic!("Expected FString with format spec and literals, got: {:?}", other),
        }
    }

    #[test]
    fn test_format_spec_hex() {
        // {val:x} should parse as ExprWithFormat("val", "x")
        let source = r#"val x = "{val:x}""#;
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 1);
                assert_eq!(
                    parts[0],
                    FStringToken::ExprWithFormat("val".to_string(), "x".to_string())
                );
            }
            other => panic!("Expected FString with hex format spec, got: {:?}", other),
        }
    }

    #[test]
    fn test_format_spec_center_align_with_fill() {
        // {text:*^20} should parse as ExprWithFormat("text", "*^20")
        let source = r#"val x = "{text:*^20}""#;
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 1);
                assert_eq!(
                    parts[0],
                    FStringToken::ExprWithFormat("text".to_string(), "*^20".to_string())
                );
            }
            other => panic!("Expected FString with center-aligned format spec, got: {:?}", other),
        }
    }

    #[test]
    fn test_format_spec_does_not_interfere_with_plain_interpolation() {
        // {name} without format spec should still work
        let source = r#"val x = "Hello {name}!""#;
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(parts.len(), 3);
                assert_eq!(parts[0], FStringToken::Literal("Hello ".to_string()));
                assert_eq!(parts[1], FStringToken::Expr("name".to_string()));
                assert_eq!(parts[2], FStringToken::Literal("!".to_string()));
            }
            other => panic!("Expected plain FString, got: {:?}", other),
        }
    }

    // =========================================================================
    // Python-style specs are not Simple syntax: the text stays literal
    // =========================================================================

    /// The literal text of a string made of literal parts only, and its
    /// W-STR-BRACE-001 warnings.
    fn literal_and_warnings(source: &str) -> (Option<String>, Vec<String>) {
        let mut parser = Parser::new_expression(source);
        let parsed = parser.parse_expression().expect("string must parse");
        let warnings = parser
            .error_hints()
            .iter()
            .filter(|h| h.message.contains("W-STR-BRACE-001"))
            .map(|h| h.message.clone())
            .collect();
        let text = match parsed {
            Expr::String(s) => Some(s),
            Expr::FString { parts, .. } => parts
                .into_iter()
                .map(|p| match p {
                    FStringPart::Literal(s) => Some(s),
                    _ => None,
                })
                .collect(),
            other => panic!("expected a string, got {other:?}"),
        };
        (text, warnings)
    }

    #[test]
    #[rustfmt::skip]
    fn python_format_specs_stay_literal_and_name_the_library() {
        for hole in [
            "{x:.2}", "{x:.0f}", "{x:.2f}", "{x:.1%}", "{x:02}", "{x:05d}", "{x:x}", "{x:04x}", "{x:08X}", "{x:#x}",
            "{x:#06x}", "{x:b}", "{x:o}", "{x:>5}", "{x:<20}", "{x:^9}", "{x:*^20}", "{x:>7.1f}", "{x:+.1f}",
            "{x:>+6.1f}", "{x:010.1f}", "{x:,}", "{x:e}", "{x:5d}", "{f(x, 1):.2f}", "{a.b:<4}", "{a - b:.2f}",
        ] {
            let (text, warnings) = literal_and_warnings(&format!("\"{hole}\""));
            assert_eq!(text.as_deref(), Some(hole));
            assert_eq!(warnings.len(), 1, "{hole}: {warnings:?}");
            assert!(warnings[0].contains("std.common.format"), "{hole}: {warnings:?}");
        }
    }

    #[test]
    #[rustfmt::skip]
    fn css_js_json_and_dict_text_stays_literal_without_a_format_warning() {
        for hole in [
            // CSS
            "{color:#fff}", "{color:#000}", "{color:#00b}", "{color:#123456}", "{color:#11223344}", "{margin:0}",
            "{opacity:.5}", "{opacity:0.5}", "{scale:1.5}", "{line-height:.9}", "{max-width:100%}", "{margin-left:-10%}",
            "{display:none}", "{order:2}", "{transition:5s}",
            // JavaScript, JSON and dictionaries
            "{a:1}", "{a:-1}", "{a: 1}", "{port:8080}", "{1: 10}", "{1:10}", "{'id':42}", "{n: x}",
            // shell parameter text
            "{HOME:-}", "{JOBS:-2}", "{1:-}",
        ] {
            let (text, warnings) = literal_and_warnings(&format!("\"{hole}\""));
            assert_eq!(text.as_deref(), Some(hole));
            assert!(!warnings.iter().any(|w| w.contains("std.common.format")), "{hole}: {warnings:?}");
        }
    }

    #[test]
    fn text_around_a_format_spec_still_interpolates() {
        let mut parser = Parser::new_expression(r#""{a} {b:.2f} {c}""#);
        match parser.parse_expression().expect("string must parse") {
            Expr::FString { parts, .. } => {
                let shape: Vec<bool> = parts.iter().map(|p| matches!(p, FStringPart::Expr(_))).collect();
                assert_eq!(shape, [true, false, false, false, true], "{parts:?}");
            }
            other => panic!("expected FString, got {other:?}"),
        }
    }

    // =========================================================================
    // Nested-quote tests (the reported bug)
    // =========================================================================

    /// Nested double-quoted string inside f-string interpolation
    /// This is the exact case reported as broken: f"prefix {m.get("key")} suffix"
    #[test]
    fn test_nested_double_quote_in_interpolation() {
        let source = r#"val x = f"prefix {m.get("key")} suffix""#;
        let errors = find_errors(source);
        assert!(
            errors.is_empty(),
            "Nested double-quoted string should not error: {:?}",
            errors
        );
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert!(parts
                    .iter()
                    .any(|p| *p == FStringToken::Expr(r#"m.get("key")"#.to_string())));
            }
            other => panic!("Expected FString with nested quote, got: {:?}", other),
        }
    }

    /// Nested single-quoted string inside f-string interpolation
    #[test]
    fn test_nested_single_quote_in_interpolation() {
        let source = r#"val x = f"value {a ?? 'default'} end""#;
        let errors = find_errors(source);
        assert!(
            errors.is_empty(),
            "Nested single-quoted string should not error: {:?}",
            errors
        );
    }

    /// Multiple nested quotes in same f-string
    #[test]
    fn test_multiple_nested_quotes() {
        let source = r#"val x = f"a {x.get("k1")} b {y.get("k2")} c""#;
        let errors = find_errors(source);
        assert!(
            errors.is_empty(),
            "Multiple nested quotes should not error: {:?}",
            errors
        );
    }

    /// Complex nested case with method call and nested dict access
    #[test]
    fn test_complex_nested_interpolation() {
        let source = r#"val x = f"result: {data["key"]["nested"]}""#;
        let errors = find_errors(source);
        assert!(
            errors.is_empty(),
            "Complex nested access should not error: {:?}",
            errors
        );
    }

    /// Bug str_literal_brace_group_with_escaped_quote_skips_escapes_2026-11-28:
    /// A literal `{...}` group holding `\"` must not swallow subsequent `\n`
    /// escapes through a later `{...}` group containing `\"`.
    #[test]
    fn test_literal_brace_group_with_escaped_quote_decodes_escapes() {
        let source = r##"val sheet = "#m{font-family:\"x\\\"/*y\";height:34px}\n#n{height:36px}\n#q{font-family:\"x/*k\n;height:42px}\n""##;
        let errors = find_errors(source);
        assert!(errors.is_empty(), "Expected no lex errors, got: {:?}", errors);
        let tokens = get_fstring_tokens(source);
        assert_eq!(tokens.len(), 1);
        match &tokens[0] {
            TokenKind::FString(parts) => {
                assert_eq!(
                    parts,
                    &vec![
                        FStringToken::Literal("#m{font-family:\"x\\\"/*y\";height:34px}\n#n".to_string()),
                        FStringToken::Expr("height:36px".to_string()),
                        FStringToken::Literal("\n#q{font-family:\"x/*k\n;height:42px}\n".to_string()),
                    ]
                );
            }
            other => panic!("Expected FString, got: {:?}", other),
        }
        let expr_src = r##""#m{font-family:\"x\\\"/*y\";height:34px}\n#n{height:36px}\n#q{font-family:\"x/*k\n;height:42px}\n""##;
        let mut parser = Parser::new_expression(expr_src);
        let parsed = parser.parse_expression().expect("sheet literal should parse");
        match parsed {
            Expr::FString { parts, .. } => {
                let mut combined = String::new();
                for part in parts {
                    match part {
                        FStringPart::Literal(s) => combined.push_str(&s),
                        other => panic!("Expected all parts literalized, got: {other:?}"),
                    }
                }
                assert_eq!(
                    combined,
                    "#m{font-family:\"x\\\"/*y\";height:34px}\n#n{height:36px}\n#q{font-family:\"x/*k\n;height:42px}\n"
                );
            }
            other => panic!("Expected Expr::FString, got: {other:?}"),
        }
    }

    /// Escaped quotes in operand position inside an interpolation must still work,
    /// including an escaped inner quote before `}`.
    #[test]
    fn test_escaped_quote_in_operand_interpolation_still_works() {
        let source = r#"val s = "j={xs.join(\"-\")}\n""#;
        let errors = find_errors(source);
        assert!(errors.is_empty(), "Expected no lex errors, got: {:?}", errors);
        let tokens = get_fstring_tokens(source);
        assert_eq!(
            tokens,
            vec![TokenKind::FString(vec![
                FStringToken::Literal("j=".to_string()),
                FStringToken::Expr("xs.join(\"-\")".to_string()),
                FStringToken::Literal("\n".to_string()),
            ])]
        );
    }

    /// Bug: option_debug_format_seed_literal_stage2_renders_2026-12-23.
    /// `{expr:?}` is Simple's debug interpolation specifier: it must lex as
    /// `ExprWithFormat(_, "?")` and parse into `FStringPart::DebugExpr` with
    /// zero `W-STR-BRACE-001` warnings, while Python-style format specs like
    /// `{x:.2f}` stay literalized with a warning.
    #[test]
    fn test_debug_format_spec_question_mark_parses_as_debug_expr_without_warning() {
        let mut lexer = Lexer::new(r#"val s = "A {a:?} B {a.?:?}""#);
        let tokens = lexer.tokenize();
        assert!(
            lexer.brace_warnings.is_empty(),
            "debug format spec `:?` must not emit brace warnings: {:?}",
            lexer.brace_warnings
        );
        let fstring_toks: Vec<_> = tokens
            .into_iter()
            .filter(|t| matches!(t.kind, TokenKind::FString(_)))
            .collect();
        assert_eq!(fstring_toks.len(), 1);
        assert_eq!(
            fstring_toks[0].kind,
            TokenKind::FString(vec![
                FStringToken::Literal("A ".to_string()),
                FStringToken::ExprWithFormat("a".to_string(), "?".to_string()),
                FStringToken::Literal(" B ".to_string()),
                FStringToken::ExprWithFormat("a.?".to_string(), "?".to_string()),
            ])
        );

        let mut parser = Parser::new_expression(r#""A {a:?} B {a.?:?}""#);
        let parsed = parser.parse_expression().expect("debug fstring should parse");
        assert!(
            parser.error_hints.is_empty(),
            "debug format spec `:?` must not emit parser warnings: {:?}",
            parser.error_hints
        );
        match parsed {
            Expr::FString { parts, .. } => {
                assert_eq!(parts.len(), 4);
                assert!(matches!(&parts[0], FStringPart::Literal(s) if s == "A "));
                assert!(matches!(&parts[1], FStringPart::DebugExpr(Expr::Identifier(n)) if n == "a"));
                assert!(matches!(&parts[2], FStringPart::Literal(s) if s == " B "));
                assert!(matches!(&parts[3], FStringPart::DebugExpr(Expr::ExistsCheck(_))));
            }
            other => panic!("expected Expr::FString, got {other:?}"),
        }

        // Non-`?` Python-style format specs must remain literalized and still warn.
        let mut py_parser = Parser::new_expression(r#""{x:.2f}""#);
        let py_parsed = py_parser.parse_expression().expect("python-style spec parses as literal");
        assert!(
            py_parser.error_hints.iter().any(|h| h.message.contains("W-STR-BRACE-001")),
            "Python-style format spec must keep W-STR-BRACE-001 warning: {:?}",
            py_parser.error_hints
        );
        match py_parsed {
            Expr::FString { parts, .. } => {
                assert_eq!(parts, vec![FStringPart::Literal("{x:.2f}".to_string())]);
            }
            other => panic!("expected Expr::FString, got {other:?}"),
        }
    }
}
