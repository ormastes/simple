//! Tests for error recovery and common mistake detection

use simple_parser::{
    error_recovery::{detect_common_mistake, CommonMistake},
    Parser,
};

#[test]
fn test_python_def_detection() {
    // Test the detection function directly since 'def' is treated as an identifier
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let def_token = Token::new(
        TokenKind::Identifier {
            name: "def".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(0, 3, 1, 1),
        "def".to_string(),
    );
    let prev = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "\n".to_string());

    // `def` alone is a legal name; the function name after it makes it Python.
    assert_eq!(detect_common_mistake(&def_token, &prev, None), None);
    let name = Token::new(
        TokenKind::Identifier {
            name: "add".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(4, 7, 1, 5),
        "add".to_string(),
    );
    let mistake = detect_common_mistake(&def_token, &prev, Some(&name));
    assert_eq!(mistake, Some(CommonMistake::PythonDef));
    assert!(CommonMistake::PythonDef.message().contains("Use 'fn'"));
    assert!(CommonMistake::PythonDef.message().contains("not 'def'"));
}

#[test]
fn test_python_none_detection() {
    // `None` is a valid Simple enum/unit variant. The parser does not have type
    // information here, so it must not warn on ambiguous unqualified `None`.
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let none_token = Token::new(
        TokenKind::Identifier {
            name: "None".to_string(),
            pattern: NamePattern::TypeName,
        },
        Span::new(0, 4, 1, 1),
        "None".to_string(),
    );
    let prev_token = Token::new(TokenKind::If, Span::new(0, 2, 1, 1), "if".to_string());

    let mistake = detect_common_mistake(&none_token, &prev_token, None);
    assert_eq!(mistake, None);

    // Test that None after '=' is NOT flagged (could be Option::None variant)
    let none_token2 = Token::new(
        TokenKind::Identifier {
            name: "None".to_string(),
            pattern: NamePattern::TypeName,
        },
        Span::new(8, 12, 1, 9),
        "None".to_string(),
    );
    let assign_token = Token::new(TokenKind::Assign, Span::new(6, 7, 1, 7), "=".to_string());

    let mistake2 = detect_common_mistake(&none_token2, &assign_token, None);
    assert_eq!(mistake2, None); // Should NOT flag as mistake after '='
}

#[test]
fn test_valid_none_variant_contexts_are_not_python_warnings() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let none_token = Token::new(
        TokenKind::Identifier {
            name: "None".to_string(),
            pattern: NamePattern::TypeName,
        },
        Span::new(13, 17, 1, 14),
        "None".to_string(),
    );

    let dot_token = Token::new(TokenKind::Dot, Span::new(12, 13, 1, 13), ".".to_string());
    assert_eq!(detect_common_mistake(&none_token, &dot_token, None), None);

    let double_colon_token = Token::new(TokenKind::DoubleColon, Span::new(11, 13, 1, 12), "::".to_string());
    assert_eq!(detect_common_mistake(&none_token, &double_colon_token, None), None);

    let colon_token = Token::new(TokenKind::Colon, Span::new(9, 10, 1, 10), ":".to_string());
    assert_eq!(detect_common_mistake(&none_token, &colon_token, None), None);
}

#[test]
fn test_python_true_false_detection() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    // Test True
    let true_token = Token::new(
        TokenKind::Identifier {
            name: "True".to_string(),
            pattern: NamePattern::TypeName,
        },
        Span::new(0, 4, 1, 1),
        "True".to_string(),
    );
    let prev = Token::new(TokenKind::Assign, Span::new(0, 0, 1, 1), "=".to_string());

    let mistake = detect_common_mistake(&true_token, &prev, None);
    assert_eq!(mistake, Some(CommonMistake::PythonTrue));

    // Test False
    let false_token = Token::new(
        TokenKind::Identifier {
            name: "False".to_string(),
            pattern: NamePattern::TypeName,
        },
        Span::new(0, 5, 1, 1),
        "False".to_string(),
    );

    let mistake = detect_common_mistake(&false_token, &prev, None);
    assert_eq!(mistake, Some(CommonMistake::PythonFalse));
}

#[test]
fn test_rust_let_mut_detection() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let mut_token = Token::new(
        TokenKind::Identifier {
            name: "mut".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(4, 7, 1, 5),
        "mut".to_string(),
    );
    let let_token = Token::new(TokenKind::Let, Span::new(0, 3, 1, 1), "let".to_string());

    let mistake = detect_common_mistake(&mut_token, &let_token, None);
    assert_eq!(mistake, Some(CommonMistake::RustLetMut));
}

#[test]
fn test_typescript_const_detection() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let const_token = Token::new(
        TokenKind::Identifier {
            name: "const".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(0, 5, 1, 1),
        "const".to_string(),
    );
    let prev = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "\n".to_string());

    let mistake = detect_common_mistake(&const_token, &prev, None);
    assert_eq!(mistake, Some(CommonMistake::TsConst));
}

#[test]
fn test_typescript_function_detection() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let function_token = Token::new(
        TokenKind::Identifier {
            name: "function".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(0, 8, 1, 1),
        "function".to_string(),
    );
    let prev = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "\n".to_string());
    let name = Token::new(
        TokenKind::Identifier {
            name: "add".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(9, 12, 1, 10),
        "add".to_string(),
    );

    let mistake = detect_common_mistake(&function_token, &prev, Some(&name));
    assert_eq!(mistake, Some(CommonMistake::TsFunction));
}

#[test]
fn test_function_identifier_in_for_binder_is_not_typescript() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let function_token = Token::new(
        TokenKind::Identifier {
            name: "function".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(4, 12, 1, 5),
        "function".to_string(),
    );
    let prev = Token::new(TokenKind::For, Span::new(0, 3, 1, 1), "for".to_string());
    let next = Token::new(TokenKind::In, Span::new(13, 15, 1, 14), "in".to_string());

    assert_eq!(detect_common_mistake(&function_token, &prev, Some(&next)), None);
}

#[test]
fn test_typescript_function_detection_uses_parser_lookahead() {
    let mut parser = Parser::new("val ready = true\nfunction add(a, b):\n    a + b\n");
    let _ = parser.parse();

    assert!(
        parser
            .error_hints()
            .iter()
            .any(|hint| hint.message.contains("Replace 'function' with 'fn'")),
        "expected parser-level TypeScript function hint"
    );
}

#[test]
fn test_java_public_class_detection() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let public_token = Token::new(
        TokenKind::Identifier {
            name: "public".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(0, 6, 1, 1),
        "public".to_string(),
    );
    let prev = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "\n".to_string());
    let class_token = Token::new(
        TokenKind::Identifier {
            name: "class".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(7, 12, 1, 8),
        "class".to_string(),
    );

    let mistake = detect_common_mistake(&public_token, &prev, Some(&class_token));
    assert_eq!(mistake, Some(CommonMistake::JavaPublicClass));
}

#[test]
fn test_common_mistake_messages() {
    assert!(CommonMistake::PythonDef.message().contains("fn"));
    assert!(CommonMistake::RustLetMut.message().contains("var"));
    assert!(CommonMistake::TsConst.message().contains("val"));
    assert!(CommonMistake::TsFunction.message().contains("fn"));
}

#[test]
fn test_common_mistake_suggestions() {
    assert!(CommonMistake::PythonDef.suggestion().contains("fn"));
    assert!(CommonMistake::RustLetMut.suggestion().contains("var"));
    assert!(CommonMistake::TsConst.suggestion().contains("val"));
}

#[test]
fn test_typescript_let_detection() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let let_token = Token::new(TokenKind::Let, Span::new(0, 3, 1, 1), "let".to_string());
    let prev = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "\n".to_string());
    let next = Token::new(
        TokenKind::Identifier {
            name: "x".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(4, 5, 1, 5),
        "x".to_string(),
    );

    let mistake = detect_common_mistake(&let_token, &prev, Some(&next));
    assert_eq!(mistake, Some(CommonMistake::TsLet));
    assert!(CommonMistake::TsLet.message().contains("val"));
    assert!(CommonMistake::TsLet.message().contains("var"));
}

#[test]
fn test_explicit_self_field_access_is_valid_simple() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let self_token = Token::new(TokenKind::Self_, Span::new(0, 4, 1, 1), "self".to_string());
    let prev = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "\n".to_string());
    let dot_token = Token::new(TokenKind::Dot, Span::new(4, 5, 1, 5), ".".to_string());

    assert_eq!(detect_common_mistake(&self_token, &prev, Some(&dot_token)), None);

    let mut parser = Parser::new("class Point:\n    x: i64\n    me set_x(value: i64):\n        self.x = value\n");
    assert!(parser.parse().is_ok());
    assert!(parser.error_hints().is_empty());
}

#[test]
fn java_new_is_flagged_only_when_a_type_name_follows() {
    // D4. The rule used to be "flag `new` unless the PREVIOUS token is on a
    // denylist", which had to enumerate every position `new` can legally
    // appear in as an ordinary identifier — and silently missed several. The
    // one that surfaced was `for new in [1, 2]`, whose previous token is `for`:
    // a valid program was rejected outright with "Common mistake detected".
    //
    // The rule now keys on a positive LOOKAHEAD instead, mirroring the
    // neighbouring `function` rule: the Java mistake is `new Type(...)`, so it
    // is a mistake only when a type NAME follows. Both directions are pinned
    // here, because asserting only the negative would pass equally well if the
    // rule were deleted outright.
    // doc/08_tracking/bug/
    // seed_parser_arrow_lambda_block_expr_wrapped_return_type_2026-08-23.md
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let new_tok = Token::new(TokenKind::New, Span::new(0, 3, 1, 1), "new".to_string());
    // Statement-start `new Point(...)` — the actual Java shape the rule targets.
    // NOT `= new Point`: `Assign` has always been on the rule's previous-token
    // denylist, so that form was never flagged and this change does not alter it.
    let stmt_start = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "\n".to_string());
    let type_name = Token::new(
        TokenKind::Identifier {
            name: "Point".to_string(),
            pattern: NamePattern::TypeName,
        },
        Span::new(4, 9, 1, 5),
        "Point".to_string(),
    );
    let in_kw = Token::new(TokenKind::In, Span::new(4, 6, 1, 5), "in".to_string());
    let for_kw = Token::new(TokenKind::For, Span::new(0, 3, 1, 1), "for".to_string());

    // POSITIVE: statement-start `new Point` is still the Java mistake and must still be caught.
    assert_eq!(
        detect_common_mistake(&new_tok, &stmt_start, Some(&type_name)),
        Some(CommonMistake::JavaNew)
    );
    // NEGATIVE: `for new in ...` — `new` as an ordinary loop binding. This is
    // the exact shape that used to abort a valid program.
    assert_eq!(detect_common_mistake(&new_tok, &for_kw, Some(&in_kw)), None);
}

#[test]
fn test_typescript_arrow_function_no_longer_flagged_after_arrow_lambda_landed() {
    // INVERTED 2026-08-23, deliberately, because the GRAMMAR changed under it.
    //
    // This used to assert `) =>` reports `CommonMistake::TsArrowFunction`. The
    // rule's premise was that the TypeScript text `(a, b) => a + b` is not
    // Simple. It now IS Simple: the parenthesised arrow lambda is a supported
    // production in both parsers (`try_arrow_lambda_from_paren_list`,
    // expressions/primary/collections.rs). `) =>` therefore matches only valid
    // code — an arrow lambda, or a match arm after a tuple/call-shaped pattern
    // — so the rule could no longer discriminate anything and was removed.
    //
    // The assertion is kept and inverted rather than deleted, so that
    // reinstating the rule fails loudly here instead of silently re-emitting a
    // "this is a TypeScript mistake" hint on correct Simple.
    //
    // The `TsArrowFunction` VARIANT survives on purpose: its guidance text is
    // still the right advice for the BARE `x => e` form, which is
    // unimplemented in both parsers.
    // doc/08_tracking/bug/
    // seed_parser_arrow_lambda_block_expr_wrapped_return_type_2026-08-23.md
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let fat_arrow = Token::new(TokenKind::FatArrow, Span::new(8, 10, 1, 9), "=>".to_string());
    let rparen = Token::new(TokenKind::RParen, Span::new(7, 8, 1, 8), ")".to_string());

    let mistake = detect_common_mistake(&fat_arrow, &rparen, None);
    assert_eq!(mistake, None);
    // The variant and its guidance text remain available for the bare form.
    assert!(CommonMistake::TsArrowFunction.message().contains("lambda"));
}

#[test]
fn test_rust_turbofish_detection() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let lt = Token::new(TokenKind::Lt, Span::new(4, 5, 1, 5), "<".to_string());
    let double_colon = Token::new(TokenKind::DoubleColon, Span::new(2, 4, 1, 3), "::".to_string());

    let mistake = detect_common_mistake(&lt, &double_colon, None);
    assert_eq!(mistake, Some(CommonMistake::RustTurbofish));
}

#[test]
fn test_rust_macro_detection() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let not = Token::new(TokenKind::Not, Span::new(5, 6, 1, 6), "!".to_string());
    let ident = Token::new(
        TokenKind::Identifier {
            name: "println".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(0, 5, 1, 1),
        "println".to_string(),
    );

    let mistake = detect_common_mistake(&not, &ident, None);
    assert_eq!(mistake, Some(CommonMistake::RustMacro));
    assert!(CommonMistake::RustMacro.suggestion().contains("@"));
}

#[test]
fn test_wrong_brackets_detection() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    let lbracket = Token::new(TokenKind::LBracket, Span::new(4, 5, 1, 5), "[".to_string());
    let ident = Token::new(
        TokenKind::Identifier {
            name: "Vec".to_string(),
            pattern: NamePattern::TypeName,
        },
        Span::new(0, 3, 1, 1),
        "Vec".to_string(),
    );
    let type_param = Token::new(
        TokenKind::Identifier {
            name: "String".to_string(),
            pattern: NamePattern::TypeName,
        },
        Span::new(5, 11, 1, 6),
        "String".to_string(),
    );

    let mistake = detect_common_mistake(&lbracket, &ident, Some(&type_param));
    assert_eq!(mistake, Some(CommonMistake::WrongBrackets));
    assert!(CommonMistake::WrongBrackets.suggestion().contains("<>"));
}

#[test]
fn test_c_type_first_detection() {
    use simple_parser::token::{NamePattern, Span, Token, TokenKind};

    // Test "int x"
    let int_token = Token::new(
        TokenKind::Identifier {
            name: "int".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(0, 3, 1, 1),
        "int".to_string(),
    );
    let prev = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "\n".to_string());
    let var_token = Token::new(
        TokenKind::Identifier {
            name: "x".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(4, 5, 1, 5),
        "x".to_string(),
    );

    let mistake = detect_common_mistake(&int_token, &prev, Some(&var_token));
    assert_eq!(mistake, Some(CommonMistake::CTypeFirst));

    // Test "float y"
    let float_token = Token::new(
        TokenKind::Identifier {
            name: "float".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(0, 5, 1, 1),
        "float".to_string(),
    );
    let y_token = Token::new(
        TokenKind::Identifier {
            name: "y".to_string(),
            pattern: NamePattern::Immutable,
        },
        Span::new(6, 7, 1, 7),
        "y".to_string(),
    );

    let mistake = detect_common_mistake(&float_token, &prev, Some(&y_token));
    assert_eq!(mistake, Some(CommonMistake::CTypeFirst));

    // Test message content
    assert!(CommonMistake::CTypeFirst.message().contains("Type comes after"));
    assert!(CommonMistake::CTypeFirst.suggestion().contains("val"));
}
