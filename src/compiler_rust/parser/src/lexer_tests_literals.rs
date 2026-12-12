// === Literal Tests ===

#[test]
fn test_integer_literals() {
    assert_eq!(tokenize("42"), vec![TokenKind::Integer(42), TokenKind::Eof]);
    assert_eq!(tokenize("0"), vec![TokenKind::Integer(0), TokenKind::Eof]);
    assert_eq!(
        tokenize("1_000_000"),
        vec![TokenKind::Integer(1000000), TokenKind::Eof]
    );
}

#[test]
fn test_hex_literals() {
    assert_eq!(
        tokenize("0xFF"),
        vec![TokenKind::Integer(255), TokenKind::Eof]
    );
    assert_eq!(
        tokenize("0x1A2B"),
        vec![TokenKind::Integer(0x1A2B), TokenKind::Eof]
    );
}

#[test]
fn test_hex_u64_literals_preserve_high_bit_patterns() {
    assert_eq!(
        tokenize("0x8000000000000000u64"),
        vec![
            TokenKind::TypedInteger(i64::MIN, crate::token::NumericSuffix::U64),
            TokenKind::Eof
        ]
    );
    assert_eq!(
        tokenize("0xFFFFFFFFFFFFFFFFu64"),
        vec![
            TokenKind::TypedInteger(-1, crate::token::NumericSuffix::U64),
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_binary_literals() {
    assert_eq!(
        tokenize("0b1010"),
        vec![TokenKind::Integer(10), TokenKind::Eof]
    );
    assert_eq!(
        tokenize("0b1111_0000"),
        vec![TokenKind::Integer(0xF0), TokenKind::Eof]
    );
}

#[test]
fn test_octal_literals() {
    assert_eq!(
        tokenize("0o77"),
        vec![TokenKind::Integer(63), TokenKind::Eof]
    );
}

#[test]
fn test_float_literals() {
    assert_eq!(
        tokenize("3.15"),
        vec![TokenKind::Float(3.15), TokenKind::Eof]
    );
    assert_eq!(
        tokenize("1.0e10"),
        vec![TokenKind::Float(1.0e10), TokenKind::Eof]
    );
    assert_eq!(
        tokenize("2.5E-3"),
        vec![TokenKind::Float(2.5e-3), TokenKind::Eof]
    );
}

#[test]
fn test_string_literals() {
    use crate::token::FStringToken;
    // Double-quoted strings are now FStrings (interpolated by default)
    assert_eq!(
        tokenize(r#""hello""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("hello".to_string())]),
            TokenKind::Eof
        ]
    );
    assert_eq!(
        tokenize(r#""hello\nworld""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("hello\nworld".to_string())]),
            TokenKind::Eof
        ]
    );
    assert_eq!(
        tokenize(r#""tab\there""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("tab\there".to_string())]),
            TokenKind::Eof
        ]
    );
}

/// seed_escaped_backslash_n_lexes_as_newline_2026-11-23: an escaped backslash
/// is consumed once, so the following letter stays a plain letter.
#[test]
fn test_escaped_backslash_before_escape_letter_is_consumed_once() {
    use crate::token::FStringToken;
    let cases = [
        (r#""\\n""#, "\\n"),
        (r#""a\\nb""#, "a\\nb"),
        (r#""\\t""#, "\\t"),
        (r#""\\r""#, "\\r"),
        (r#""\\\\""#, "\\\\"),
        (r#""\\N""#, "\\N"),
        (r#""\\\n""#, "\\\n"),
    ];
    for (src, want) in cases {
        assert_eq!(
            tokenize(src),
            vec![TokenKind::FString(vec![FStringToken::Literal(want.to_string())]), TokenKind::Eof],
            "source {src}"
        );
    }
}

#[test]
fn test_string_escape_octal_null() {
    use crate::token::FStringToken;
    // \0 alone is null byte
    assert_eq!(
        tokenize(r#""hello\0world""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("hello\0world".to_string())]),
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_string_escape_octal_esc() {
    use crate::token::FStringToken;
    // \033 = ESC (0x1b = 27 decimal)
    assert_eq!(
        tokenize(r#""\033""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("\x1b".to_string())]),
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_string_escape_octal_in_sequence() {
    use crate::token::FStringToken;
    // "\033[2J" should lex to ESC + "[2J" (4 chars total)
    assert_eq!(
        tokenize(r#""\033[2J""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("\x1b[2J".to_string())]),
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_string_escape_octal_max_byte() {
    use crate::token::FStringToken;
    // \377 = 255 decimal = 0xFF = U+00FF
    assert_eq!(
        tokenize(r#""\377""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("\u{00FF}".to_string())]),
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_unknown_escape_preserves_backslash() {
    // Pure-Simple lexer contract (lexer_struct.spl scan_string): only
    // n/t/r/\\/"/'/x/u/octal are escapes; every other `\X` keeps BOTH bytes.
    // Regression: lexer_drops_backslash_escape_in_string_literal_2026-09-02 —
    // the default arm used to drop the backslash, so "a\b" measured 2
    // ("a" + backspace via the removed 'b' arm) and `C:\Users` lost its
    // separators entirely.
    use crate::token::FStringToken;
    assert_eq!(
        tokenize(r#""a\b""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("a\\b".to_string())]),
            TokenKind::Eof
        ]
    );
    assert_eq!(
        tokenize(r#""C:\Users""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("C:\\Users".to_string())]),
            TokenKind::Eof
        ]
    );
    assert_eq!(
        tokenize(r#""x\Ty""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("x\\Ty".to_string())]),
            TokenKind::Eof
        ]
    );
    // Non-escape punctuation keeps the backslash too (\: \/. \. \- are NOT
    // escapes in the pure-Simple lexer; the seed's extra arms were removed).
    assert_eq!(
        tokenize(r#""a\:b\/c\.d\-e""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("a\\:b\\/c\\.d\\-e".to_string())]),
            TokenKind::Eof
        ]
    );
    // Known escapes still collapse to one char.
    assert_eq!(
        tokenize(r#""a\nb\tc\rd\\e\"f\0g""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("a\nb\tc\rd\\e\"f\0g".to_string())]),
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_unknown_escape_in_char_literal_is_error() {
    // `\b` is two scalars (backslash + b), which a char literal cannot hold
    // under the pure-Simple contract.
    let kinds = tokenize_char_mode(r"'\b'", true);
    let msg = first_error(&kinds).unwrap_or_else(|| panic!("'\\b' must be a lex error: {kinds:?}"));
    assert!(msg.contains("more than one Unicode scalar"), "{msg}");
}

#[test]
fn test_raw_string_literals() {
    // Single-quoted strings are raw (no escape processing, no interpolation)
    assert_eq!(
        tokenize(r#"'hello'"#),
        vec![TokenKind::RawString("hello".to_string()), TokenKind::Eof]
    );
    // Backslashes are literal in raw strings
    assert_eq!(
        tokenize(r#"'hello\nworld'"#),
        vec![TokenKind::RawString("hello\\nworld".to_string()), TokenKind::Eof]
    );
    // Braces are literal in raw strings (no interpolation)
    assert_eq!(
        tokenize(r#"'{name}'"#),
        vec![TokenKind::RawString("{name}".to_string()), TokenKind::Eof]
    );
}

#[test]
fn test_raw_double_string_literals() {
    // r"..." prefix creates raw double-quoted strings (no escapes, no interpolation)
    assert_eq!(
        tokenize(r#"r"hello""#),
        vec![TokenKind::RawString("hello".to_string()), TokenKind::Eof]
    );
    // Backslashes are literal in r"..." strings
    assert_eq!(
        tokenize(r#"r"hello\nworld""#),
        vec![TokenKind::RawString("hello\\nworld".to_string()), TokenKind::Eof]
    );
    // Braces are literal in r"..." strings (no interpolation)
    assert_eq!(
        tokenize(r#"r"{name}""#),
        vec![TokenKind::RawString("{name}".to_string()), TokenKind::Eof]
    );
    // Escape sequences are not processed
    assert_eq!(
        tokenize(r#"r"tab\there""#),
        vec![TokenKind::RawString("tab\\there".to_string()), TokenKind::Eof]
    );
}

#[test]
fn test_raw_triple_string_literals() {
    // r"""...""" prefix creates raw triple-quoted strings
    assert_eq!(
        tokenize(r#"r"""hello""""#),
        vec![TokenKind::String("hello".to_string()), TokenKind::Eof]
    );
    // Multi-line raw triple-quoted strings
    assert_eq!(
        tokenize("r\"\"\"line1\nline2\"\"\""),
        vec![TokenKind::String("line1\nline2".to_string()), TokenKind::Eof]
    );
    // Backslashes are literal in r"""...""" strings
    assert_eq!(
        tokenize(r#"r"""hello\nworld""""#),
        vec![TokenKind::String("hello\\nworld".to_string()), TokenKind::Eof]
    );
}

#[test]
fn test_triple_quoted_strings() {
    // Triple-quoted strings are raw by default (no interpolation)
    assert_eq!(
        tokenize(r#""""hello""""#),
        vec![TokenKind::String("hello".to_string()), TokenKind::Eof]
    );
    // Braces are literal in triple-quoted strings
    assert_eq!(
        tokenize(r#""""{name}""""#),
        vec![TokenKind::String("{name}".to_string()), TokenKind::Eof]
    );
    // Multi-line triple-quoted strings
    assert_eq!(
        tokenize("\"\"\"line1\nline2\"\"\""),
        vec![TokenKind::String("line1\nline2".to_string()), TokenKind::Eof]
    );
}

#[test]
fn test_triple_fstring_literals() {
    use crate::token::FStringToken;
    // Triple-quoted f-strings support interpolation and multi-line
    assert_eq!(
        tokenize(r#"f"""hello""""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("hello".to_string())]),
            TokenKind::Eof
        ]
    );
    // Interpolation in triple-quoted f-strings
    assert_eq!(
        tokenize(r#"f"""hello {name}""""#),
        vec![
            TokenKind::FString(vec![
                FStringToken::Literal("hello ".to_string()),
                FStringToken::Expr("name".to_string()),
            ]),
            TokenKind::Eof
        ]
    );
    // Multi-line triple-quoted f-strings
    assert_eq!(
        tokenize("f\"\"\"line1\nline2\"\"\""),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("line1\nline2".to_string())]),
            TokenKind::Eof
        ]
    );
    // Multi-line f-string with interpolation
    assert_eq!(
        tokenize("f\"\"\"Hello {name}!\nWelcome!\"\"\""),
        vec![
            TokenKind::FString(vec![
                FStringToken::Literal("Hello ".to_string()),
                FStringToken::Expr("name".to_string()),
                FStringToken::Literal("!\nWelcome!".to_string()),
            ]),
            TokenKind::Eof
        ]
    );
    // Double quotes inside triple f-string
    assert_eq!(
        tokenize(r#"f"""He said "hello""""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("He said \"hello".to_string())]),
            TokenKind::Eof
        ]
    );
    // Escaped braces in triple f-string
    assert_eq!(
        tokenize(r#"f"""JSON: {{"key": {value}}}""""#),
        vec![
            TokenKind::FString(vec![
                FStringToken::Literal("JSON: {\"key\": ".to_string()),
                FStringToken::Expr("value".to_string()),
                FStringToken::Literal("}".to_string()),
            ]),
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_interpolated_strings() {
    use crate::token::FStringToken;
    // Test interpolation in double-quoted strings
    assert_eq!(
        tokenize(r#""hello {name}""#),
        vec![
            TokenKind::FString(vec![
                FStringToken::Literal("hello ".to_string()),
                FStringToken::Expr("name".to_string()),
            ]),
            TokenKind::Eof
        ]
    );
    // Test escaped braces
    assert_eq!(
        tokenize(r#""literal {{braces}}""#),
        vec![
            TokenKind::FString(vec![FStringToken::Literal("literal {braces}".to_string()),]),
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_bool_literals() {
    assert_eq!(tokenize("true"), vec![TokenKind::Bool(true), TokenKind::Eof]);
    assert_eq!(tokenize("false"), vec![TokenKind::Bool(false), TokenKind::Eof]);
}

#[test]
fn test_nil_literal() {
    assert_eq!(tokenize("nil"), vec![TokenKind::Nil, TokenKind::Eof]);
}

#[test]
fn test_symbol_literals() {
    assert_eq!(
        tokenize(":ok"),
        vec![TokenKind::Symbol("ok".to_string()), TokenKind::Eof]
    );
    assert_eq!(
        tokenize(":error_code"),
        vec![TokenKind::Symbol("error_code".to_string()), TokenKind::Eof]
    );
}

// === Identifier and Keyword Tests ===

#[test]
fn test_identifiers() {
    assert_eq!(
        tokenize("foo"),
        vec![
            TokenKind::Identifier {
                name: "foo".to_string(),
                pattern: NamePattern::Immutable
            },
            TokenKind::Eof
        ]
    );
    assert_eq!(
        tokenize("_bar"),
        vec![
            TokenKind::Identifier {
                name: "_bar".to_string(),
                pattern: NamePattern::Private
            },
            TokenKind::Eof
        ]
    );
    assert_eq!(
        tokenize("baz123"),
        vec![
            TokenKind::Identifier {
                name: "baz123".to_string(),
                pattern: NamePattern::Immutable
            },
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_keywords() {
    assert_eq!(tokenize("fn"), vec![TokenKind::Fn, TokenKind::Eof]);
    assert_eq!(tokenize("let"), vec![TokenKind::Let, TokenKind::Eof]);
    assert_eq!(tokenize("if"), vec![TokenKind::If, TokenKind::Eof]);
    assert_eq!(tokenize("else"), vec![TokenKind::Else, TokenKind::Eof]);
    assert_eq!(tokenize("for"), vec![TokenKind::For, TokenKind::Eof]);
    assert_eq!(tokenize("while"), vec![TokenKind::While, TokenKind::Eof]);
    assert_eq!(tokenize("return"), vec![TokenKind::Return, TokenKind::Eof]);
    assert_eq!(tokenize("struct"), vec![TokenKind::Struct, TokenKind::Eof]);
    assert_eq!(tokenize("class"), vec![TokenKind::Class, TokenKind::Eof]);
    assert_eq!(tokenize("trait"), vec![TokenKind::Trait, TokenKind::Eof]);
    assert_eq!(tokenize("impl"), vec![TokenKind::Impl, TokenKind::Eof]);
    assert_eq!(tokenize("actor"), vec![TokenKind::Actor, TokenKind::Eof]);
    assert_eq!(tokenize("spawn"), vec![TokenKind::Spawn, TokenKind::Eof]);
    assert_eq!(tokenize("go"), vec![TokenKind::Go, TokenKind::Eof]);
}

#[test]
fn test_suspension_keywords() {
    // Suspension control flow keywords (async-by-default #45)
    assert_eq!(tokenize("if~"), vec![TokenKind::IfSuspend, TokenKind::Eof]);
    assert_eq!(tokenize("while~"), vec![TokenKind::WhileSuspend, TokenKind::Eof]);
    assert_eq!(tokenize("for~"), vec![TokenKind::ForSuspend, TokenKind::Eof]);

    // Verify that regular keywords without ~ are still parsed correctly
    assert_eq!(tokenize("if"), vec![TokenKind::If, TokenKind::Eof]);
    assert_eq!(tokenize("while"), vec![TokenKind::While, TokenKind::Eof]);
    assert_eq!(tokenize("for"), vec![TokenKind::For, TokenKind::Eof]);

    // Verify that ~ alone is still a tilde operator
    assert_eq!(tokenize("~"), vec![TokenKind::Tilde, TokenKind::Eof]);
}

// === Contextual Keyword Tests ===

#[test]
fn test_contextual_keyword_skip_as_keyword() {
    // Branch 1: skip as keyword (NOT followed by '(')
    // Standalone skip statement
    assert_eq!(tokenize("skip"), vec![TokenKind::Skip, TokenKind::Eof]);

    // skip followed by newline
    assert_eq!(
        tokenize("skip\n"),
        vec![TokenKind::Skip, TokenKind::Newline, TokenKind::Eof]
    );

    // skip followed by other tokens
    assert_eq!(
        tokenize("skip;"),
        vec![TokenKind::Skip, TokenKind::Semicolon, TokenKind::Eof]
    );

    // skip in expression context
    assert_eq!(
        tokenize("x = skip"),
        vec![
            TokenKind::Identifier {
                name: "x".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::Assign,
            TokenKind::Skip,
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_contextual_keyword_skip_as_identifier() {
    // Branch 2: skip as identifier (followed by '(')
    // Function call: skip(...)
    assert_eq!(
        tokenize("skip(5)"),
        vec![
            TokenKind::Identifier {
                name: "skip".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::LParen,
            TokenKind::Integer(5),
            TokenKind::RParen,
            TokenKind::Eof
        ]
    );

    // Method call: obj.skip(...)
    assert_eq!(
        tokenize("obj.skip(10)"),
        vec![
            TokenKind::Identifier {
                name: "obj".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::Dot,
            TokenKind::Identifier {
                name: "skip".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::LParen,
            TokenKind::Integer(10),
            TokenKind::RParen,
            TokenKind::Eof
        ]
    );

    // Function definition: fn skip(...)
    assert_eq!(
        tokenize("fn skip(n)"),
        vec![
            TokenKind::Fn,
            TokenKind::Identifier {
                name: "skip".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::LParen,
            TokenKind::Identifier {
                name: "n".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::RParen,
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_contextual_keyword_static_as_keyword() {
    // Branch 1: static as keyword (NOT followed by '(')
    // Static method declaration: static fn ...
    assert_eq!(
        tokenize("static fn"),
        vec![TokenKind::Static, TokenKind::Fn, TokenKind::Eof]
    );

    // Standalone static
    assert_eq!(tokenize("static"), vec![TokenKind::Static, TokenKind::Eof]);

    // Static followed by identifier
    assert_eq!(
        tokenize("static x"),
        vec![
            TokenKind::Static,
            TokenKind::Identifier {
                name: "x".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_contextual_keyword_static_as_identifier() {
    // Branch 2: static as identifier (followed by '(')
    // Function call: static(...)
    assert_eq!(
        tokenize("static()"),
        vec![
            TokenKind::Identifier {
                name: "static".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::LParen,
            TokenKind::RParen,
            TokenKind::Eof
        ]
    );

    // Method call: obj.static(...)
    assert_eq!(
        tokenize("obj.static(42)"),
        vec![
            TokenKind::Identifier {
                name: "obj".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::Dot,
            TokenKind::Identifier {
                name: "static".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::LParen,
            TokenKind::Integer(42),
            TokenKind::RParen,
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_contextual_keyword_default_as_keyword() {
    // Branch 1: default as keyword (NOT followed by '(')
    // Match default case: default ->
    assert_eq!(
        tokenize("default ->"),
        vec![TokenKind::Default, TokenKind::Arrow, TokenKind::Eof]
    );

    // Standalone default
    assert_eq!(tokenize("default"), vec![TokenKind::Default, TokenKind::Eof]);

    // default followed by colon
    assert_eq!(
        tokenize("default:"),
        vec![TokenKind::Default, TokenKind::Colon, TokenKind::Eof]
    );
}

#[test]
fn test_contextual_keyword_default_as_identifier() {
    // Branch 2: default as identifier (followed by '(')
    // Function call: default(...)
    assert_eq!(
        tokenize("default()"),
        vec![
            TokenKind::Identifier {
                name: "default".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::LParen,
            TokenKind::RParen,
            TokenKind::Eof
        ]
    );

    // Method call with arguments
    assert_eq!(
        tokenize("config.default(100)"),
        vec![
            TokenKind::Identifier {
                name: "config".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::Dot,
            TokenKind::Identifier {
                name: "default".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::LParen,
            TokenKind::Integer(100),
            TokenKind::RParen,
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_contextual_keywords_edge_cases() {
    // Test keywords with various whitespace and combinations

    // skip with multiple spaces before (
    assert_eq!(
        tokenize("skip (5)"),
        vec![
            TokenKind::Skip,
            TokenKind::LParen,
            TokenKind::Integer(5),
            TokenKind::RParen,
            TokenKind::Eof
        ]
    );

    // Keywords as part of longer identifiers (should not trigger contextual logic)
    assert_eq!(
        tokenize("skip_all"),
        vec![
            TokenKind::Identifier {
                name: "skip_all".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::Eof
        ]
    );

    assert_eq!(
        tokenize("static_var"),
        vec![
            TokenKind::Identifier {
                name: "static_var".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::Eof
        ]
    );

    assert_eq!(
        tokenize("default_value"),
        vec![
            TokenKind::Identifier {
                name: "default_value".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::Eof
        ]
    );
}

#[test]
fn test_contextual_keywords_in_complex_expressions() {
    // Test contextual keywords in realistic code patterns

    // skip() in method chain
    assert_eq!(
        tokenize("items.skip(2).take(5)"),
        vec![
            TokenKind::Identifier {
                name: "items".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::Dot,
            TokenKind::Identifier {
                name: "skip".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::LParen,
            TokenKind::Integer(2),
            TokenKind::RParen,
            TokenKind::Dot,
            TokenKind::Identifier {
                name: "take".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::LParen,
            TokenKind::Integer(5),
            TokenKind::RParen,
            TokenKind::Eof
        ]
    );

    // static method call on class
    assert_eq!(
        tokenize("MyClass.static()"),
        vec![
            TokenKind::Identifier {
                name: "MyClass".to_string(),
                pattern: NamePattern::TypeName,
            },
            TokenKind::Dot,
            TokenKind::Identifier {
                name: "static".to_string(),
                pattern: NamePattern::Immutable,
            },
            TokenKind::LParen,
            TokenKind::RParen,
            TokenKind::Eof
        ]
    );
}

// === String-interpolation brace-escape / invalid-expression regression tests ===
//
// Repro spec: test/01_unit/compiler/interpreter/string_interpolation_spec.spl
//   "evaluates variables expressions and multiple regions"  ("{{literal}} {a}")
//   "keeps escaped and non-expression braces literal"       ("{ color: red; }")
// Bugs: doc/08_tracking/bug/string_interpolation_silently_evaluates_literal_braces_2026-07-28.md
//       doc/08_tracking/bug/interp_brace_literal_collides_with_string_interpolation_2026-07-03.md
//
// These pin the LEXER contract that those specs depend on: `{{`/`}}` collapse to
// a single literal brace and never open an interpolation hole, and a brace
// region whose contents are not a complete expression is literalized by the
// parser (see parser/src/expressions/primary/literals.rs) instead of being
// evaluated.
#[cfg(test)]
mod fstring_brace_escape_tests {
    use super::tokenize;
    use crate::token::{FStringToken, TokenKind};

    fn fstring_parts(source: &str) -> Vec<FStringToken> {
        match tokenize(source).into_iter().next() {
            Some(TokenKind::FString(parts)) => parts,
            Some(TokenKind::String(s)) => vec![FStringToken::Literal(s)],
            other => panic!("expected an f-string token for {source}, got {other:?}"),
        }
    }

    #[test]
    fn double_braces_collapse_to_one_literal_brace() {
        assert_eq!(
            fstring_parts(r#""{{literal}}""#),
            vec![FStringToken::Literal("{literal}".to_string())]
        );
    }

    #[test]
    fn double_braces_do_not_swallow_a_following_real_hole() {
        let parts = fstring_parts(r#""{{literal}} {a}""#);
        assert_eq!(parts.len(), 2, "expected literal + expr, got {parts:?}");
        assert_eq!(parts[0], FStringToken::Literal("{literal} ".to_string()));
        assert_eq!(parts[1], FStringToken::Expr("a".to_string()));
    }

    // The lexer deliberately hands `{ color: red; }` to the parser as one
    // candidate hole; the parser is the layer that decides. Assert the contract
    // where it is actually decided: a hole whose contents are not a complete
    // expression must come out as a LITERAL part, braces included, never as an
    // `FStringPart::Expr` the interpreter would evaluate.
    fn fstring_ast_parts(source: &str) -> Vec<crate::ast::FStringPart> {
        let mut parser = crate::parser_impl::core::Parser::new_expression(source);
        match parser.parse_expression() {
            Ok(crate::ast::Expr::FString { parts, .. }) => parts,
            Ok(crate::ast::Expr::String(s)) => vec![crate::ast::FStringPart::Literal(s)],
            other => panic!("expected an f-string expression for {source}, got {other:?}"),
        }
    }

    #[test]
    fn css_like_brace_region_stays_literal_after_parsing() {
        let mut hint_parser = crate::parser_impl::core::Parser::new_expression(r#""{ color: red; }""#);
        let _ = hint_parser.parse_expression();
        assert!(
            hint_parser.error_hints().iter().any(|h| h.message.contains("W-STR-BRACE-001")),
            "non-expression hole must warn: {:?}",
            hint_parser.error_hints()
        );
        let parts = fstring_ast_parts(r#""{ color: red; }""#);
        for part in &parts {
            assert!(
                matches!(part, crate::ast::FStringPart::Literal(_)),
                "CSS brace text must parse to literal parts only: {parts:?}"
            );
        }
        let joined: String = parts
            .iter()
            .map(|p| match p {
                crate::ast::FStringPart::Literal(s) => s.clone(),
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(joined, "{ color: red; }");
    }

    #[test]
    fn a_valid_hole_next_to_css_text_still_interpolates() {
        let parts = fstring_ast_parts(r#""before {a} then { color: red; }""#);
        assert!(
            parts
                .iter()
                .any(|p| matches!(p, crate::ast::FStringPart::Expr(_))),
            "the valid `{{a}}` hole must survive: {parts:?}"
        );
    }
}

// === ADR-005 char-literal lexer gate (char_literal_lexer_switch_staged_2026-11-03) ===

fn tokenize_char_mode(source: &str, on: bool) -> Vec<TokenKind> {
    Lexer::new(source)
        .with_char_literals(on)
        .tokenize()
        .into_iter()
        .map(|t| t.kind)
        .collect()
}

fn first_error(kinds: &[TokenKind]) -> Option<String> {
    kinds.iter().find_map(|k| match k {
        TokenKind::Error(m) => Some(m.clone()),
        _ => None,
    })
}

#[test]
fn test_char_gate_on_single_scalars() {
    for (src, ch) in [("'a'", 'a'), ("'é'", 'é'), ("'한'", '한'), ("'😀'", '😀'), ("' '", ' ')] {
        assert_eq!(tokenize_char_mode(src, true), vec![TokenKind::CharLit(ch), TokenKind::Eof], "{src}");
    }
}

#[test]
fn test_char_gate_on_escapes() {
    for (src, ch) in [
        (r"'\n'", '\n'),
        (r"'\t'", '\t'),
        (r"'\0'", '\0'),
        (r"'\\'", '\\'),
        (r"'\''", '\''),
        (r"'\u{1F600}'", '😀'),
    ] {
        assert_eq!(tokenize_char_mode(src, true), vec![TokenKind::CharLit(ch), TokenKind::Eof], "{src}");
    }
}

#[test]
fn test_char_gate_on_errors_point_at_raw_text() {
    for src in ["'ab'", "'hello world'", "''", "'1"] {
        let kinds = tokenize_char_mode(src, true);
        let msg = first_error(&kinds).unwrap_or_else(|| panic!("{src} must be a lex error: {kinds:?}"));
        assert!(msg.contains("r\"...\""), "{src}: {msg}");
    }
    // Decomposed e + U+0301 is two scalars: not a char literal.
    assert!(first_error(&tokenize_char_mode("'e\u{301}'", true)).is_some());
}

/// Escape-set parity with the pure-Simple `CoreLexer.scan_char_literal`
/// (src/compiler/10.frontend/core/lexer_struct.spl): both front ends must
/// accept and reject the same char literals under the gate.
#[test]
fn test_char_gate_on_escape_set_matches_pure_simple() {
    // Accepted by both: \u{...}, \xNN, octal <= 255.
    for (src, ch) in [(r"'\u{e9}'", 'é'), (r"'\x41'", 'A'), (r"'\101'", 'A'), (r"'\377'", '\u{ff}')] {
        assert_eq!(tokenize_char_mode(src, true), vec![TokenKind::CharLit(ch), TokenKind::Eof], "{src}");
    }
    // Rejected by both: bare \u (ADR-005 spells only \u{...}), surrogates,
    // octal past 255 (two scalars), non-escapes (\a \b \f \v \: \/ \. \- \q).
    for src in [
        r"'\u0041'", r"'\u41'", r"'\u'", r"'\uD800'", r"'\u{D800}'", r"'\777'", r"'\a'", r"'\b'", r"'\f'", r"'\v'",
        r"'\:'", r"'\/'", r"'\.'", r"'\-'", r"'\q'",
    ] {
        let kinds = tokenize_char_mode(src, true);
        assert!(first_error(&kinds).is_some(), "{src} must be a lex error: {kinds:?}");
    }
}

#[test]
fn test_char_gate_on_label_unchanged() {
    let kinds = tokenize_char_mode("break 'outer", true);
    assert!(kinds.contains(&TokenKind::Label("outer".to_string())), "{kinds:?}");
}

#[test]
fn test_char_gate_off_keeps_legacy_raw_strings() {
    assert_eq!(
        tokenize_char_mode("'a'", false),
        vec![TokenKind::RawString("a".to_string()), TokenKind::Eof]
    );
    assert_eq!(
        tokenize_char_mode("'hello world'", false),
        vec![TokenKind::RawString("hello world".to_string()), TokenKind::Eof]
    );
    assert_eq!(
        tokenize_char_mode(r"'\n'", false),
        vec![TokenKind::RawString("\\n".to_string()), TokenKind::Eof]
    );
    let kinds = tokenize_char_mode("break 'outer", false);
    assert!(kinds.contains(&TokenKind::Label("outer".to_string())), "{kinds:?}");
}

// === Brace-escape parity (interp_brace_literal_collides_with_string_interpolation_2026-07-03) ===
// Owner rule: in a double-quoted literal `{expr}` interpolates, `{{` is a literal `{`,
// `}}` is a literal `}`; a `{...}` that is not a valid expression is an ERROR that
// suggests `{{`/`}}` -- never silently literal text.
mod brace_escape_strict {
    use crate::ast::{Expr, FStringPart};
    use crate::lexer::Lexer;
    use crate::parser_impl::core::Parser;
    use crate::token::{FStringToken, TokenKind};

    fn lex(source: &str) -> TokenKind {
        Lexer::new(source).tokenize().into_iter().next().expect("token").kind
    }

    fn lex_parts(source: &str) -> Vec<FStringToken> {
        match lex(source) {
            TokenKind::FString(p) => p,
            TokenKind::String(s) => vec![FStringToken::Literal(s)],
            other => panic!("expected string token for {source}: {other:?}"),
        }
    }

    fn lit(s: &str) -> FStringToken {
        FStringToken::Literal(s.to_string())
    }

    fn ast_parts(source: &str) -> Result<Vec<FStringPart>, String> {
        let mut parser = Parser::new_expression(source);
        match parser.parse_expression() {
            Ok(Expr::FString { parts, .. }) => Ok(parts),
            Ok(Expr::String(s)) => Ok(vec![FStringPart::Literal(s)]),
            Ok(other) => panic!("unexpected {other:?}"),
            Err(e) => Err(format!("{e:?}")),
        }
    }

    #[test]
    fn escaped_braces_collapse_around_real_holes() {
        assert_eq!(
            lex_parts(r#""css {{margin:0}} then {name}""#),
            vec![lit("css {margin:0} then "), FStringToken::Expr("name".into())]
        );
        assert_eq!(
            lex_parts(r#""{{ {inner} }}""#),
            vec![lit("{ "), FStringToken::Expr("inner".into()), lit(" }")]
        );
        assert_eq!(
            lex_parts(r#""N1:{{ {inner} }}|END""#),
            vec![lit("N1:{ "), FStringToken::Expr("inner".into()), lit(" }|END")]
        );
        assert_eq!(
            lex_parts(r#""a {{ b }} {name} c""#),
            vec![lit("a { b } "), FStringToken::Expr("name".into()), lit(" c")]
        );
        assert_eq!(lex_parts(r#""{{}}""#), vec![lit("{}")]);
        assert_eq!(lex_parts(r#""{{ only }}""#), vec![lit("{ only }")]);
    }

    fn lex_warnings(source: &str) -> Vec<String> {
        let mut lexer = Lexer::new(source);
        let _ = lexer.tokenize();
        lexer.brace_warnings.clone()
    }

    fn assert_warned(warnings: &[String], what: &str) {
        assert!(
            warnings.iter().any(|w| w.contains("W-STR-BRACE-001") && w.contains("`{{`")),
            "{what}: expected a W-STR-BRACE-001 warning with the `{{{{` hint, got {warnings:?}"
        );
    }

    #[test]
    fn unmatched_open_brace_warns_and_stays_literal() {
        for src in [r#""x { y""#, r#""{v: ""#, r#""open {""#] {
            assert_warned(&lex_warnings(src), src);
            assert!(matches!(lex(src), TokenKind::FString(_) | TokenKind::String(_)), "{src}");
        }
        assert_eq!(lex_parts(r#""x { y""#), vec![lit("x { y")]);
    }

    #[test]
    fn empty_hole_warns_and_stays_literal() {
        assert_warned(&lex_warnings(r#""m{} block""#), "empty hole");
        let joined: String = lex_parts(r#""m{} block""#)
            .iter()
            .map(|p| match p {
                FStringToken::Literal(s) => s.clone(),
                other => panic!("{other:?}"),
            })
            .collect();
        assert_eq!(joined, "m{} block");
    }

    #[test]
    fn well_formed_escapes_and_holes_do_not_warn() {
        // Well-formed `{{`/`}}` escapes never produce W-STR-BRACE-001; they do
        // produce the W-STR-BRACE-002 raw-string advisory (asserted below).
        for src in [r#""css {{margin:0}} then {name}""#, r#""{{ {inner} }}""#, r#""{{{x}}}""#, r#""{{}}""#] {
            let w = lex_warnings(src);
            assert!(!w.iter().any(|m| m.contains("W-STR-BRACE-001")), "{src}: {w:?}");
        }
    }

    fn escape_warnings(source: &str) -> Vec<String> {
        lex_warnings(source).into_iter().filter(|w| w.contains("W-STR-BRACE-002")).collect()
    }

    #[test]
    fn json_closing_brace_escape_warns_w_str_brace_002() {
        // `}}` collapses to one `}`, silently truncating the JSON payload.
        let w = escape_warnings(r#""{\"a\":{\"b\":1}}""#);
        assert_eq!(w.len(), 1, "{w:?}");
        assert!(w[0].contains("`}}`"), "{w:?}");
        assert!(w[0].contains("line 1 column 17"), "{w:?}");
        assert!(w[0].contains("r\"...\"") && w[0].contains("\"\"\"...\"\"\""), "{w:?}");
    }

    #[test]
    fn open_brace_escape_warns_w_str_brace_002() {
        let w = escape_warnings(r#""a {{b""#);
        assert_eq!(w.len(), 1, "{w:?}");
        assert!(w[0].contains("`{{`") && w[0].contains("line 1 column 4"), "{w:?}");
        // One warning per literal, even with several escapes.
        assert_eq!(escape_warnings(r#""{{x}} {{y}}""#).len(), 1);
    }

    #[test]
    fn raw_triple_and_interpolation_do_not_warn_w_str_brace_002() {
        for src in [r#"r"{a:{b:1}}""#, "\"\"\"{\"a\":{\"b\":1}}\"\"\"", r#""{name}""#, r#""hi {name}!""#] {
            assert!(escape_warnings(src).is_empty(), "{src}: {:?}", escape_warnings(src));
        }
    }

    #[test]
    fn triple_brace_is_escape_hole_escape() {
        assert_eq!(
            lex_parts(r#""{{{x}}}""#),
            vec![lit("{"), FStringToken::Expr("x".into()), lit("}")]
        );
    }

    #[test]
    fn non_expression_hole_warns_in_parser_and_stays_literal() {
        for src in [r#""{ color: red; }""#, r#""before {a} then { color: red; }""#, r#""{k: 1, d: 2}""#] {
            let mut parser = Parser::new_expression(src);
            let _ = parser.parse_expression().expect(src);
            assert!(
                parser
                    .error_hints()
                    .iter()
                    .any(|h| h.message.contains("W-STR-BRACE-001") && h.message.contains("`{{`")),
                "{src}: {:?}",
                parser.error_hints()
            );
        }
    }

    #[test]
    fn valid_holes_and_escapes_parse_to_expected_parts() {
        let parts = ast_parts(r#""{{ {inner} }}""#).expect("parse");
        assert_eq!(parts.len(), 3, "{parts:?}");
        assert!(matches!(&parts[0], FStringPart::Literal(s) if s == "{ "));
        assert!(matches!(&parts[1], FStringPart::Expr(_)));
        assert!(matches!(&parts[2], FStringPart::Literal(s) if s == " }"));
    }
}

/// Corpus scan (run manually): lists every `.spl` string literal the strict brace rule rejects.
/// `BRACE_SCAN_ROOTS=src,test cargo test -p simple-parser --lib brace_corpus_scan -- --ignored --nocapture`
#[test]
#[ignore]
fn brace_corpus_scan() {
    fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        let Ok(rd) = std::fs::read_dir(dir) else { return };
        for e in rd.flatten() {
            let p = e.path();
            let name = e.file_name().to_string_lossy().to_string();
            if p.is_dir() {
                if name == "vendor" || name == "compiler_rust" || name == ".git" || name == "build" { continue; }
                walk(&p, out);
            } else if name.ends_with(".spl") {
                out.push(p);
            }
        }
    }
    let root = std::env::var("BRACE_SCAN_BASE").unwrap_or_else(|_| "../../..".into());
    let roots = std::env::var("BRACE_SCAN_ROOTS").unwrap_or_else(|_| "src,test".into());
    let mut files = Vec::new();
    for r in roots.split(',') { walk(&std::path::Path::new(&root).join(r), &mut files); }
    let mut bad = 0;
    for f in &files {
        let Ok(src) = std::fs::read_to_string(f) else { continue };
        let mut lexer = Lexer::new(&src);
        let tokens = lexer.tokenize();
        for w in lexer.brace_warnings.iter().filter(|w| w.contains("W-STR-BRACE-001")) {
            bad += 1;
            println!("BRACE {}: {}", f.display(), w.chars().take(100).collect::<String>());
        }
        for tok in tokens {
            let msg = match &tok.kind {
                TokenKind::FString(parts) => parts.iter().find_map(|p| match p {
                    crate::token::FStringToken::Expr(e) => {
                        let mut ps = crate::parser_impl::core::Parser::new_expression(e);
                        let ok = ps.parse_expression().is_ok() && (ps.is_at_end() || matches!(ps.current.kind, TokenKind::Eof));
                        if ok { None } else { Some(format!("bad hole {{{e}}}")) }
                    }
                    _ => None,
                }),
                _ => None,
            };
            if let Some(m) = msg {
                bad += 1;
                println!("BRACE {}:{}: {}", f.display(), tok.span.line, m.chars().take(100).collect::<String>());
            }
        }
    }
    println!("BRACE_TOTAL files={} offenders={}", files.len(), bad);
}
