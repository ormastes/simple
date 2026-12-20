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
                let parse_complete_expr = |source: &str| {
                    let mut parser = Parser::new_expression(source);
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
                            if let Some(expr) = parse_complete_expr(&expr_str) {
                                result_parts.push(FStringPart::ExprWithFormat(expr, format_spec));
                            } else {
                                // A top-level colon can belong to the expression grammar
                                // (`if cond: yes else: no`). The lexer only marks a format
                                // candidate, so retry the complete hole before literalizing it.
                                let complete = format!("{}:{}", expr_str, format_spec);
                                if let Some(expr) = parse_complete_expr(&complete) {
                                    result_parts.push(FStringPart::Expr(expr));
                                } else {
                                    bad_holes.push(complete.clone());
                                    literalize_braced(&complete, &mut result_parts, &parse_complete_expr);
                                }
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
