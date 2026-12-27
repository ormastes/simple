use crate::ast::{extract_fstring_keys, Argument, Expr, FStringPart, TypeMeta};
use crate::error::ParseError;
use crate::parser_impl::core::Parser;
use crate::token::{FStringToken, TokenKind};

impl<'a> Parser<'a> {
    fn reject_detached_path_suffix(&self) -> Result<(), ParseError> {
        if matches!(
            &self.current.kind,
            TokenKind::Identifier { name, .. } if name == "_path"
        ) {
            return Err(ParseError::syntax_error_with_span(
                "_path suffix must be adjacent to its string literal",
                self.current.span,
            ));
        }
        Ok(())
    }

    fn push_python_format_warning(&mut self, hole: &str) {
        self.push_brace_warning(format!(
            "{}: `{{{hole}}}` in string literal is kept as literal text: Simple has no Python-style format specs; \
             call std.common.format inside the braces (format_fixed, format_zero_pad, format_hex, format_left, \
             format_right, ...), or {}",
            crate::lexer::strings::BRACE_WARNING_CODE,
            crate::lexer::strings::BRACE_ESCAPE_HINT
        ));
    }

    fn push_brace_warning(&mut self, message: String) {
        let suggestion = if message.starts_with(crate::lexer::strings::BRACE_ESCAPE_WARNING_CODE) {
            "r\"...\" or \"\"\"...\"\"\""
        } else {
            "{{ and }}"
        };
        self.error_hints.push(crate::error_recovery::ErrorHint {
            level: crate::error_recovery::ErrorHintLevel::Warning,
            message,
            span: self.previous.span,
            suggestion: Some(suggestion.to_string()),
            help: None,
        });
    }

    pub(super) fn parse_primary_literal(&mut self) -> Result<Expr, ParseError> {
        match &self.current.kind.clone() {
            TokenKind::Integer(n) => {
                let n = *n;
                self.advance();
                Ok(Expr::Integer(n))
            }
            TokenKind::TypedInteger(n, suffix) => {
                let n = *n;
                let suffix = suffix.clone();
                self.advance();
                Ok(Expr::TypedInteger(n, suffix))
            }
            TokenKind::Float(n) => {
                let n = *n;
                self.advance();
                Ok(Expr::Float(n))
            }
            TokenKind::TypedFloat(n, suffix) => {
                let n = *n;
                let suffix = suffix.clone();
                self.advance();
                Ok(Expr::TypedFloat(n, suffix))
            }
            TokenKind::String(s) => {
                let s = s.clone();
                self.advance();
                self.reject_detached_path_suffix()?;
                Ok(Expr::String(s))
            }
            TokenKind::RawString(s) => {
                // Raw strings are just plain strings with no interpolation
                let s = s.clone();
                self.advance();
                self.reject_detached_path_suffix()?;
                Ok(Expr::String(s))
            }
            TokenKind::CharLit(c) => {
                // Char literal (SIMPLE_CHAR_LITERAL_LEXER gate): a char is a
                // one-scalar string in the seed (see hir control.rs CHAR/STRING
                // equality), so it lowers to the same node legacy `'x'` did.
                let s = c.to_string();
                self.advance();
                Ok(Expr::String(s))
            }
            TokenKind::TypedString(s, suffix) => {
                // String with unit suffix: "127.0.0.1"_ip
                let s = s.clone();
                let suffix = suffix.clone();
                self.advance();
                if suffix == "path" {
                    return Ok(Expr::Call {
                        callee: Box::new(Expr::Identifier("Path".to_string())),
                        args: vec![Argument::new(Some("path".to_string()), Expr::String(s))],
                    });
                }
                Ok(Expr::TypedString(s, suffix))
            }
            TokenKind::TypedRawString(s, suffix) => {
                // Raw string with unit suffix: '127.0.0.1'_ip
                let s = s.clone();
                let suffix = suffix.clone();
                self.advance();
                if suffix == "path" {
                    return Ok(Expr::Call {
                        callee: Box::new(Expr::Identifier("Path".to_string())),
                        args: vec![Argument::new(Some("path".to_string()), Expr::String(s))],
                    });
                }
                Ok(Expr::TypedString(s, suffix))
            }
            TokenKind::FString(parts) => {
                let parts = parts.clone();
                self.advance();
                self.reject_detached_path_suffix()?;
                let mut result_parts = Vec::new();
                let mut bad_holes: Vec<String> = Vec::new();
                let mut python_format_holes: Vec<String> = Vec::new();
                let inherited_ho_arg_depth = self.ho_arg_depth;
                let parse_complete_expr = |source: &str| {
                    let mut parser = Parser::new_expression(source);
                    parser.ho_arg_depth = inherited_ho_arg_depth;
                    match parser.parse_expression() {
                        Ok(expr) if parser.is_at_end() || matches!(parser.current.kind, TokenKind::Eof) => Some(expr),
                        _ => None,
                    }
                };
                for part in parts {
                    match part {
                        FStringToken::Literal(s) => {
                            result_parts.push(FStringPart::Literal(s));
                        }
                        FStringToken::Expr(expr_str) => {
                            if let Some(expr) = parse_complete_expr(&expr_str) {
                                result_parts.push(FStringPart::Expr(expr));
                            } else {
                                // Keep brace-bearing regex/CSS text compatible.
                                bad_holes.push(expr_str.clone());
                                literalize_braced(&expr_str, &mut result_parts, &parse_complete_expr);
                            }
                        }
                        FStringToken::ExprWithFormat(expr_str, format_spec) => {
                            // `{x:?}` is Simple's only supported interpolation format spec
                            // (Option debug form, owner decision 2026-12-22 / 2026-11-06).
                            // Python-style specs remain literal text with W-STR-BRACE-001.
                            let complete = format!("{}:{}", expr_str, format_spec);
                            if format_spec == "?" {
                                if let Some(expr) = parse_complete_expr(&expr_str) {
                                    result_parts.push(FStringPart::DebugExpr(expr));
                                } else {
                                    bad_holes.push(complete.clone());
                                    literalize_braced(&complete, &mut result_parts, &parse_complete_expr);
                                }
                            } else if let Some(expr) = parse_complete_expr(&complete) {
                                result_parts.push(FStringPart::Expr(expr));
                            } else {
                                match parse_complete_expr(&expr_str) {
                                    None => bad_holes.push(complete.clone()),
                                    Some(operand) if is_python_format_hole(&operand, &expr_str, &format_spec) => {
                                        python_format_holes.push(complete.clone())
                                    }
                                    // `{color:#fff}`, `{a:1}`: text that only looks like a spec.
                                    Some(_) => {}
                                }
                                literalize_braced(&complete, &mut result_parts, &parse_complete_expr);
                            }
                        }
                    }
                }
                for hole in bad_holes {
                    self.push_brace_warning(format!(
                        "{}: `{{{}}}` in string literal is not a valid interpolation expression and is kept as literal text; {}",
                        crate::lexer::strings::BRACE_WARNING_CODE,
                        hole,
                        crate::lexer::strings::BRACE_ESCAPE_HINT
                    ));
                }
                for hole in python_format_holes {
                    self.push_python_format_warning(&hole);
                }
                let lexed: Vec<String> = std::mem::take(&mut self.lexer.brace_warnings);
                for msg in lexed {
                    self.push_brace_warning(msg);
                }
                // Extract const_keys from placeholders and create TypeMeta
                let const_keys = extract_fstring_keys(&result_parts);
                let type_meta = TypeMeta::with_const_keys(const_keys);
                Ok(Expr::FString {
                    parts: result_parts,
                    type_meta,
                })
            }
            TokenKind::Bool(b) => {
                let b = *b;
                self.advance();
                Ok(Expr::Bool(b))
            }
            TokenKind::Nil => {
                self.advance();
                Ok(Expr::Nil)
            }
            TokenKind::Symbol(s) => {
                let s = s.clone();
                self.advance();
                Ok(Expr::Symbol(s))
            }
            TokenKind::Atom(s) => {
                let s = s.clone();
                self.advance();
                Ok(Expr::Atom(s))
            }
            TokenKind::CustomBlock { kind, payload, .. } => {
                // Custom block expression: m{...}, sh{...}, sql{...}, re{...}, etc.
                let kind = kind.clone();
                let payload = payload.clone();
                self.advance();
                Ok(Expr::BlockExpr { kind, payload })
            }
            _ => Err(ParseError::unexpected_token(
                "literal",
                format!("{:?}", self.current.kind),
                self.current.span,
            )),
        }
    }
}

/// Does `{operand:spec}` read as a Python-style format spec its author expected
/// to be applied? Only then is the literal text worth a warning.
///
/// Grammar: `[[fill]align][sign][#][0][width][,|_][.precision][type]`. Text that
/// fits it but is normally something else is excluded: a plain number (`{a:1}`,
/// `{scale:1.5}`, `{width:100%}`), a hex colour (`{color:#000}`), a CSS property
/// with a fraction (`{opacity:.5}`), and any operand that is itself a literal
/// (`{1:10}`). So `{n:5}` gives no warning although Python would pad it.
fn is_python_format_hole(operand: &Expr, operand_text: &str, spec: &str) -> bool {
    if matches!(
        operand,
        Expr::Integer(_)
            | Expr::TypedInteger(..)
            | Expr::Float(_)
            | Expr::TypedFloat(..)
            | Expr::String(_)
            | Expr::FString { .. }
            | Expr::Bool(_)
            | Expr::Nil
    ) {
        return false;
    }
    let chars: Vec<char> = spec.chars().collect();
    let is_align = |c: Option<&char>| matches!(c, Some('<' | '>' | '^'));
    let mut i = 0;
    let digits = |i: &mut usize| {
        let start = *i;
        while chars.get(*i).is_some_and(|c| c.is_ascii_digit()) {
            *i += 1;
        }
        start..*i
    };
    let aligned = if is_align(chars.get(1)) {
        i = 2;
        true
    } else if is_align(chars.first()) {
        i = 1;
        true
    } else {
        false
    };
    let sign = matches!(chars.get(i), Some('+' | '-'));
    i += sign as usize;
    let alternate = chars.get(i) == Some(&'#');
    i += alternate as usize;
    let width = digits(&mut i);
    let grouping = matches!(chars.get(i), Some(',' | '_'));
    i += grouping as usize;
    let precision = chars.get(i) == Some(&'.');
    if precision {
        i += 1;
        if digits(&mut i).is_empty() {
            return false;
        }
    }
    let kind = chars.get(i).copied().filter(|c| "bcdeEfFgGnosxX%".contains(*c));
    i += kind.is_some() as usize;
    if i != chars.len() {
        return false;
    }
    if aligned {
        return !width.is_empty();
    }
    if alternate {
        let body = &spec[spec.find('#').map_or(0, |at| at + 1)..];
        let colour = matches!(body.len(), 3 | 4 | 6 | 8) && body.chars().all(|c| c.is_ascii_hexdigit());
        return !colour && matches!(kind, Some('x' | 'X' | 'o' | 'b'));
    }
    let zero_padded = width.len() > 1 && chars[width.start] == '0';
    if grouping || zero_padded {
        return true;
    }
    if !width.is_empty() {
        // `5`, `1.5`, `100%`, `5s` are values; `5d` and `7.1f` are specs.
        return !matches!(kind, None | Some('%' | 's'));
    }
    if precision {
        return !(matches!(kind, None | Some('s')) && is_css_fraction_property(operand_text));
    }
    // A type alone; `-x` is a negated name.
    kind.is_some() && !spec.starts_with('-')
}

/// CSS properties whose value is commonly written `.5`, and every hyphenated name.
fn is_css_fraction_property(name: &str) -> bool {
    matches!(name, "opacity" | "scale" | "zoom" | "flex" | "transition" | "animation")
        || (name.contains('-') && name.chars().all(|c| c.is_ascii_lowercase() || c == '-'))
}

/// A `{...}` hole that is not a complete expression (e.g. the dict-like text
/// `{k: 1, d: "{d}"}`) stays literal, but any complete `{expr}` holes nested
/// inside it are still interpolated.
fn literalize_braced(
    inner: &str,
    out: &mut Vec<FStringPart>,
    parse: &dyn Fn(&str) -> Option<Expr>,
) {
    let mut lit = String::from("{");
    let mut chars = inner.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if c == '{' {
            let mut depth = 1;
            let mut end = None;
            for (j, d) in inner[i + 1..].char_indices() {
                match d {
                    '{' => depth += 1,
                    '}' => {
                        depth -= 1;
                        if depth == 0 {
                            end = Some(i + 1 + j);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if let Some(end) = end {
                let hole = &inner[i + 1..end];
                if let Some(expr) = parse(hole) {
                    if !lit.is_empty() {
                        out.push(FStringPart::Literal(std::mem::take(&mut lit)));
                    }
                    out.push(FStringPart::Expr(expr));
                    while chars.peek().is_some_and(|&(k, _)| k <= end) {
                        chars.next();
                    }
                    continue;
                }
            }
        }
        lit.push(c);
    }
    lit.push('}');
    out.push(FStringPart::Literal(lit));
}
