//! Attribute and decorator parsing
//!
//! This module handles parsing of attributes (@name and legacy #[...]) and decorators (@...).
//! New code should prefer @name attributes, but #[...] remains accepted for compatibility.

use crate::ast::*;
use crate::error::ParseError;
use crate::token::{Span, Token, TokenKind};

use super::core::Parser;

/// Known attribute names that should be parsed as Attribute (not Decorator) when using @ syntax.
/// These are non-effect, non-decorator tags used for metadata, lint control, test config, etc.
pub const KNOWN_ATTRIBUTE_NAMES: &[&str] = &[
    // Lint control
    "abi",
    "allow",
    "warn",
    "deny",
    // Test/spec metadata
    "timeout",
    "tag",
    "skip",
    "ignore",
    "only",
    "slow",
    "flaky",
    "modes",
    "skip_modes",
    "only_modes",
    "mode_failure_strategy",
    // Module/compiler directives
    "inline",
    "always_inline",
    "force_inline",
    "gc",
    "bypass",
    "no_gc",
    "no_prelude",
    "no_auto_defer",
    "no_mangle",
    "default",
    "derive",
    "repr",
    "packed",
    "cfg",
    // Layout/memory
    "layout",
    "variant",
    "id",
    "no_alloc",
    "alloc",
    "immutable",
    // Misc
    "retry",
    "ratelimit",
    "gpu",
    "gpu_kernel",
    "distributed",
    "cache",
    "mock",
    "deprecated",
    "config",
    "extern",
    "concurrency_mode",
    "no_auto_defer",
    // SimpleOS / codegen
    "entry",
    "noreturn",
    "naked",
    "section",
    "interrupt",
    "boot",
    "align",
    "global",
    "export",
    // Driver framework (FR-DRIVER-0001): @driver(...) / @native_lib(...)
    // routed through the attribute (not decorator) path so named args like
    // `class = DriverClass.Block, vendor = ..., device = [...], version = "..."`
    // are stored on the owning declaration for FR-DRIVER-0004 to consume.
    "driver",
    "native_lib",
    // SIMD/GPU optimization requirements (Phase 1 implementation)
    "must",
    "prefer",
    "collection_algorithm",
    "error_not",
    "warn_not",
    // A5 representation boundary manifest (`@representation_boundary(...)`)
    "representation_boundary",
];

/// Check if a name is a known attribute (should produce Attribute, not Decorator)
pub fn is_known_attribute_name(name: &str) -> bool {
    KNOWN_ATTRIBUTE_NAMES.contains(&name)
}

impl<'a> Parser<'a> {
    pub(crate) fn collection_owner_push(&mut self, name: &str) -> String {
        let previous = self.collection_owner.clone();
        self.collection_owner = if previous.is_empty() {
            name.to_string()
        } else {
            format!("{previous}/{name}")
        };
        previous
    }

    pub(crate) fn collection_site_id(&mut self, name: &str, declaration: Span, field: bool) -> String {
        // Hash the declaration without its attribute so a policy switch reuses
        // feedback; comments and insignificant whitespace do not count.
        let text = self.source.get(declaration.start..declaration.end).unwrap_or("");
        let hash = collection_declaration_hash(text);
        let module = if self.collection_module_path.is_empty() {
            "<unknown>".to_string()
        } else {
            self.collection_module_path.replace(';', "_").replace('\n', "_").replace('\r', "_")
        };
        let owner = &self.collection_owner;
        let stem = if field && owner.is_empty() {
            format!("ast://{module}/{name}#{hash}")
        } else if field {
            format!("ast://{module}/{owner}/{name}#{hash}")
        } else if owner.is_empty() {
            format!("ast://{module}/local/{name}#{hash}")
        } else {
            format!("ast://{module}/{owner}/local/{name}#{hash}")
        };
        if field {
            return stem;
        }
        let ordinal = self.collection_site_ordinals.entry(stem.clone()).or_insert(0);
        let site = if *ordinal == 0 { stem.clone() } else { format!("{stem}:{ordinal}") };
        *ordinal += 1;
        site
    }

    /// True when `@...` starts a field-level annotation rather than a method
    /// decorator/attribute (`@collection_algorithm`, `@attr_storage`, or
    /// `@allow(...)` / `@warn(...)` / `@deny(...)` preceding a field).
    pub(crate) fn is_at_field_annotation(&mut self) -> bool {
        if self.is_at_collection_algorithm()
            || (self.check(&TokenKind::At)
                && matches!(&self.peek_next().kind, TokenKind::Identifier { name, .. } if name == "attr_storage"))
        {
            return true;
        }
        if !self.check(&TokenKind::At) {
            return false;
        }
        let is_lint_attr = match &self.peek_next().kind {
            TokenKind::Allow => true,
            TokenKind::Identifier { name, .. } => matches!(name.as_str(), "allow" | "warn" | "deny"),
            _ => false,
        };
        if !is_lint_attr {
            return false;
        }

        let saved_current = self.current.clone();
        let saved_previous = self.previous.clone();
        let mut peeked_tokens: Vec<Token> = Vec::new();
        let mut found_field_only_attr = false;

        while self.check(&TokenKind::At) {
            self.advance();
            peeked_tokens.push(self.current.clone());
            if matches!(
                &self.current.kind,
                TokenKind::Identifier { name, .. }
                    if name == "collection_algorithm" || name == "attr_storage"
            ) {
                found_field_only_attr = true;
                break;
            }
            self.advance();
            peeked_tokens.push(self.current.clone());
            if self.check(&TokenKind::LParen) {
                let mut depth = 0usize;
                loop {
                    if self.check(&TokenKind::LParen) {
                        depth += 1;
                    } else if self.check(&TokenKind::RParen) {
                        depth = depth.saturating_sub(1);
                    }
                    self.advance();
                    peeked_tokens.push(self.current.clone());
                    if depth == 0 || self.is_at_end() {
                        break;
                    }
                }
            }
            while self.check(&TokenKind::Newline) {
                self.advance();
                peeked_tokens.push(self.current.clone());
            }
        }

        let is_field = if found_field_only_attr {
            true
        } else {
            if self.check(&TokenKind::Pub) || self.check(&TokenKind::Priv) {
                self.advance();
                peeked_tokens.push(self.current.clone());
                if self.check(&TokenKind::LParen) {
                    let mut depth = 0usize;
                    loop {
                        if self.check(&TokenKind::LParen) {
                            depth += 1;
                        } else if self.check(&TokenKind::RParen) {
                            depth = depth.saturating_sub(1);
                        }
                        self.advance();
                        peeked_tokens.push(self.current.clone());
                        if depth == 0 || self.is_at_end() {
                            break;
                        }
                    }
                }
            }
            let is_method = if self.check(&TokenKind::Var) {
                self.advance();
                peeked_tokens.push(self.current.clone());
                self.check(&TokenKind::Fn)
            } else {
                matches!(
                    &self.current.kind,
                    TokenKind::Fn | TokenKind::Me | TokenKind::Async | TokenKind::Static | TokenKind::Hash
                )
            };
            !is_method && !self.is_at_end()
        };

        for tok in peeked_tokens.into_iter().rev() {
            self.pending_tokens.push_front(tok);
        }
        self.current = saved_current;
        self.previous = saved_previous;
        is_field
    }

    pub(crate) fn is_at_collection_algorithm(&mut self) -> bool {
        self.check(&TokenKind::At)
            && matches!(&self.peek_next().kind, TokenKind::Identifier { name, .. } if name == "collection_algorithm")
    }

    /// Site ID for a user label. Labels share one namespace per module.
    pub(crate) fn collection_label_site_id(&mut self, label: &str, span: Span) -> Result<String, ParseError> {
        if !self.collection_site_labels.insert(label.to_string()) {
            return Err(ParseError::contextual_error(
                "collection algorithm",
                format!("duplicate collection site label in this module: {label}"),
                span,
            ));
        }
        let module = if self.collection_module_path.is_empty() {
            "<unknown>".to_string()
        } else {
            self.collection_module_path.replace(';', "_").replace('\n', "_").replace('\r', "_")
        };
        Ok(format!("ast://{module}/label/{label}"))
    }

    /// Returns the algorithm name and the optional site label.
    pub(crate) fn collection_algorithm_attribute(
        &self,
        attributes: &[Attribute],
    ) -> Result<Option<(String, Option<String>)>, ParseError> {
        let mut algorithm = None;
        for attribute in attributes {
            if attribute.name != "collection_algorithm" {
                continue;
            }
            if algorithm.is_some() {
                return Err(ParseError::contextual_error(
                    "collection algorithm",
                    "duplicate @collection_algorithm on one declaration",
                    attribute.span,
                ));
            }
            let label = match (&attribute.args, &attribute.named_args) {
                (Some(args), None) if args.len() == 2 => match collection_literal_text(&args[1]) {
                    Some(label) if collection_label_valid(label) => Some(label.to_string()),
                    _ => {
                        return Err(ParseError::contextual_error(
                            "collection algorithm",
                            "@collection_algorithm site label must be a dotted name of letters, digits, '_', '-' or '.'",
                            attribute.span,
                        ));
                    }
                },
                (Some(args), None) if args.len() > 2 => {
                    return Err(ParseError::contextual_error(
                        "collection algorithm",
                        "@collection_algorithm takes an algorithm name and at most one site label",
                        attribute.span,
                    ));
                }
                _ => None,
            };
            let name = match (&attribute.args, &attribute.named_args) {
                (Some(args), None) if args.len() == 1 || args.len() == 2 => match &args[0] {
                    Expr::String(name) => name.as_str(),
                    Expr::FString { parts, .. } => match parts.as_slice() {
                        [FStringPart::Literal(name)] => name.as_str(),
                        _ => {
                            return Err(ParseError::contextual_error(
                                "collection algorithm",
                                "@collection_algorithm requires one literal string algorithm name",
                                attribute.span,
                            ));
                        }
                    },
                    _ => {
                        return Err(ParseError::contextual_error(
                            "collection algorithm",
                            "@collection_algorithm requires one string algorithm name",
                            attribute.span,
                        ));
                    }
                },
                _ => {
                    return Err(ParseError::contextual_error(
                        "collection algorithm",
                        "@collection_algorithm requires one string algorithm name",
                        attribute.span,
                    ));
                }
            };
            if !matches!(name, "auto" | "linear" | "hash" | "ordered") {
                return Err(ParseError::contextual_error(
                    "collection algorithm",
                    format!("unknown collection algorithm: {name}"),
                    attribute.span,
                ));
            }
            algorithm = Some((name.to_string(), label));
        }
        Ok(algorithm)
    }

    pub(crate) fn collection_attributed_value(
        &self,
        value: Expr,
        algorithm: &str,
        site_id: &str,
        span: Span,
        declared_type: Option<&Type>,
    ) -> Result<Expr, ParseError> {
        let (receiver, constructor) = match &value {
            Expr::MethodCall { receiver, method, .. } => (receiver.as_ref(), method.as_str()),
            Expr::Call { callee, .. } => match callee.as_ref() {
                Expr::FieldAccess { receiver, field } => (receiver.as_ref(), field.as_str()),
                _ => (&value, ""),
            },
            _ => (&value, ""),
        };
        let receiver_family = match receiver {
            Expr::Identifier(name) if matches!(name.as_str(), "AdaptiveTextSet" | "AdaptiveTextMap" | "AdaptiveSet" | "AdaptiveMap") => Some(name.as_str()),
            _ => None,
        };
        let declared_family = match declared_type {
            Some(Type::Simple(name) | Type::Generic { name, .. })
                if matches!(name.as_str(), "AdaptiveTextSet" | "AdaptiveTextMap" | "AdaptiveSet" | "AdaptiveMap") => Some(name.as_str()),
            _ => None,
        };
        let common_constructor = matches!(constructor, "new" | "with_profile" | "with_site_and_target");
        let text_constructor = matches!(constructor, "with_site" | "with_attribute")
            && matches!(receiver_family, Some("AdaptiveTextSet" | "AdaptiveTextMap"));
        let direct_family = if common_constructor || text_constructor { receiver_family } else { None };
        if receiver_family.is_some() && direct_family.is_none() && declared_family != receiver_family {
            return Err(ParseError::contextual_error(
                "collection algorithm",
                "@collection_algorithm requires a written adaptive family for this method",
                span,
            ));
        }
        if direct_family.is_some() && declared_family.is_some() && direct_family != declared_family {
            return Err(ParseError::contextual_error(
                "collection algorithm",
                "@collection_algorithm constructor conflicts with the written adaptive family",
                span,
            ));
        }
        let family = direct_family.or(declared_family).ok_or_else(|| ParseError::contextual_error(
            "collection algorithm",
            "@collection_algorithm requires an adaptive set or map initializer with a known family",
            span,
        ))?;
        let effective_site = if direct_family.is_some() && matches!(constructor, "with_site" | "with_site_and_target" | "with_attribute") {
            let args = match &value {
                Expr::MethodCall { args, .. } | Expr::Call { args, .. } => args,
                _ => unreachable!("validated collection constructor is a call"),
            };
            let literal_site = match args.get(1).map(|argument| &argument.value) {
                Some(Expr::String(explicit)) => Some(explicit.as_str()),
                Some(Expr::FString { parts, .. }) if parts.len() == 1 => match &parts[0] {
                    FStringPart::Literal(explicit) => Some(explicit.as_str()),
                    _ => None,
                },
                _ => None,
            };
            match literal_site {
                Some(explicit) if explicit.starts_with("ast://") => explicit.to_string(),
                Some(_) => {
                    return Err(ParseError::contextual_error(
                        "collection algorithm",
                        "@collection_algorithm requires an ast:// explicit site",
                        span,
                    ));
                }
                _ => {
                    return Err(ParseError::contextual_error(
                        "collection algorithm",
                        "@collection_algorithm requires a literal ast:// explicit site",
                        span,
                    ));
                }
            }
        } else {
            site_id.to_string()
        };
        Ok(Expr::MethodCall {
            receiver: Box::new(Expr::Identifier(family.to_string())),
            method: "attributed_at_site".to_string(),
            args: vec![
                Argument::with_span(None, value, span),
                Argument::with_span(None, Expr::String(algorithm.to_string()), span),
                Argument::with_span(None, Expr::String(effective_site), span),
            ],
            generic_args: Vec::new(),
        })
    }

    /// Check if current token is @ followed by a known attribute name.
    /// Used to distinguish lint-style attributes from effect decorators such as
    /// `@async`.
    pub(crate) fn is_at_known_attribute(&mut self) -> bool {
        if !self.check(&TokenKind::At) {
            return false;
        }
        let next = self.peek_next();
        match &next.kind {
            TokenKind::Identifier { name, .. } => is_known_attribute_name(name),
            TokenKind::Allow => true,
            TokenKind::Default => true,
            TokenKind::Extern => true,
            TokenKind::Export => true,
            _ => false,
        }
    }

    /// Parse a single attribute: #[name] or #[name = value] or #[name(args)]
    /// DEPRECATED: This method parses the legacy #[...] syntax. All attributes should
    /// use @name(args) syntax instead. This method is retained for reference but is no
    /// longer called from the main parsing pipeline.
    pub(crate) fn parse_attribute(&mut self) -> Result<Attribute, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Hash)?;
        self.expect(&TokenKind::LBracket)?;

        // Parse the attribute name - accept identifiers and some keywords
        let name = match &self.current.kind {
            TokenKind::Identifier { name: s, .. } => {
                let name = s.clone();
                self.advance();
                name
            }
            // Accept keywords that can be used as attribute names
            TokenKind::Allow => {
                self.advance();
                "allow".to_string()
            }
            TokenKind::Default => {
                self.advance();
                "default".to_string()
            }
            _ => {
                return Err(ParseError::unexpected_token(
                    "identifier or attribute keyword",
                    format!("{:?}", self.current.kind),
                    self.current.span,
                ));
            }
        };

        // Check for value: #[name = value]
        let value = if self.check(&TokenKind::Assign) {
            self.advance();
            Some(self.parse_expression()?)
        } else {
            None
        };

        // Check for arguments: #[name(arg1, arg2)]
        let args = self.parse_optional_paren_args()?;

        self.expect(&TokenKind::RBracket)?;

        Ok(Attribute {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            name,
            value,
            args,
            named_args: None,
        })
    }

    /// Parse a single decorator: @name or @name(args)
    /// Also handles @async which uses a keyword instead of identifier.
    /// Supports named arguments: @bounds(default="return", strict=true)
    pub(crate) fn parse_decorator(&mut self) -> Result<Decorator, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::At)?;

        // Handle keywords specially since they can be decorator names.
        // Allow/Warn/Deny/Forbid are also keywords (used in arch rules) but can
        // appear as decorator names in lint-level and policy decorators.
        let expr = if self.check(&TokenKind::Async) {
            self.advance();
            Expr::Identifier("async".to_string())
        } else if self.check(&TokenKind::Bounds) {
            self.advance();
            Expr::Identifier("bounds".to_string())
        } else if self.check(&TokenKind::Extern) {
            self.advance();
            Expr::Identifier("extern".to_string())
        } else if self.check(&TokenKind::Allow) {
            self.advance();
            Expr::Identifier("allow".to_string())
        } else if self.check(&TokenKind::Forbid) {
            self.advance();
            Expr::Identifier("forbid".to_string())
        } else if self.check(&TokenKind::Default) {
            self.advance();
            Expr::Identifier("default".to_string())
        } else {
            // Parse the decorator expression (can be dotted/called: @module.decorator or @trainer.on(Events.X))
            self.parse_postfix()?
        };

        // If the expression is a Call, extract the callee as name and arguments
        // This handles both @decorator(args) and @obj.method(args)
        let (name, args) = match expr {
            Expr::Call {
                callee,
                args: call_args,
            } => {
                // Convert Argument to the decorator's args format
                (*callee, Some(call_args))
            }
            other => {
                // Check for additional arguments after a non-call expression
                // This handles the rare case of @decorator followed by separate args
                let args = if self.check(&TokenKind::LParen) {
                    Some(self.parse_arguments()?)
                } else {
                    None
                };
                (other, args)
            }
        };

        Ok(Decorator {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            name,
            args,
        })
    }

    /// Parse @name or @name(args) as an Attribute (not Decorator).
    /// Used when @ is followed by a known attribute name.
    pub(crate) fn parse_at_as_attribute(&mut self) -> Result<Attribute, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::At)?;

        // Parse the attribute name
        let name = match &self.current.kind {
            TokenKind::Identifier { name: s, .. } => {
                let name = s.clone();
                self.advance();
                name
            }
            TokenKind::Allow => {
                self.advance();
                "allow".to_string()
            }
            TokenKind::Default => {
                self.advance();
                "default".to_string()
            }
            TokenKind::Async => {
                self.advance();
                "async".to_string()
            }
            TokenKind::Extern => {
                self.advance();
                "extern".to_string()
            }
            TokenKind::Export => {
                self.advance();
                "export".to_string()
            }
            _ => {
                return Err(ParseError::unexpected_token(
                    "attribute name",
                    format!("{:?}", self.current.kind),
                    self.current.span,
                ));
            }
        };

        // Check for arguments: @name(arg1, arg2) OR @name(key = value, ...).
        //
        // FR-DRIVER-0004: parse via `parse_arguments()` (not the flat
        // `parse_optional_paren_args`) so named arguments like
        // `@driver(dclass = DriverClass.Block, vendor = 0x8086, ...)`
        // survive parse with their names intact. `parse_arguments` already
        // accepts keywords (`class`, `default`, ...) as named-arg keys.
        //
        // The typed `name = value` pairs land on `Attribute.named_args`;
        // the `args` field keeps a flat `Vec<Expr>` (positional-first,
        // then named-as-Identifier-placeholders) for backward-compat with
        // pre-FR-0004 consumers that still expect raw `Expr`.
        let (args, named_args) = if self.check(&TokenKind::LParen) {
            let arguments = self.parse_arguments()?;
            let mut positional: Vec<crate::ast::Expr> = Vec::new();
            let mut named: Vec<(String, crate::ast::Expr)> = Vec::new();
            for argument in arguments {
                match argument.name {
                    Some(nm) => {
                        // Preserve the key as an Identifier in the flat
                        // `args` list so legacy Identifier-matching code
                        // still sees the name; the real value moves to
                        // `named_args`.
                        positional.push(crate::ast::Expr::Identifier(nm.clone()));
                        named.push((nm, argument.value));
                    }
                    None => positional.push(argument.value),
                }
            }
            let named_opt = if named.is_empty() { None } else { Some(named) };
            (Some(positional), named_opt)
        } else {
            (None, None)
        };

        Ok(Attribute {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            name,
            value: None,
            args,
            named_args,
        })
    }

    /// Parse optional parenthesized argument list: `(arg1, arg2, ...)`
    pub(super) fn parse_optional_paren_args(&mut self) -> Result<Option<Vec<Expr>>, ParseError> {
        if self.check(&TokenKind::LParen) {
            self.advance();
            let mut args = Vec::new();
            while !self.check(&TokenKind::RParen) {
                args.push(self.parse_expression()?);
                if !self.check(&TokenKind::RParen) {
                    self.expect(&TokenKind::Comma)?;
                }
            }
            self.expect(&TokenKind::RParen)?;
            Ok(Some(args))
        } else {
            Ok(None)
        }
    }
}

fn collection_literal_text(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::String(text) => Some(text.as_str()),
        Expr::FString { parts, .. } => match parts.as_slice() {
            [FStringPart::Literal(text)] => Some(text.as_str()),
            _ => None,
        },
        _ => None,
    }
}

fn collection_word_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || (c as u32) >= 128
}

/// Same rules as `collection_label_valid` in pure-Simple `collection_feedback.spl`.
pub(crate) fn collection_label_valid(label: &str) -> bool {
    !label.is_empty()
        && label.chars().count() <= 128
        && label.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '-')
}

/// Drop comments and insignificant whitespace; keep string contents. One space
/// survives only between two word characters. Twin of pure-Simple
/// `parser_collection_normalize_declaration`.
pub(crate) fn normalize_collection_declaration(source: &str) -> String {
    let mut out = String::with_capacity(source.len());
    let mut quote: Option<char> = None;
    let mut raw = false;
    let mut escaped = false;
    let mut prev: char = '\0';
    let mut prev_prev_word = false;
    let mut in_comment = false;
    let mut pending_space = false;
    let mut last_word = false;
    for c in source.chars() {
        if in_comment {
            if c == '\n' {
                in_comment = false;
                pending_space = true;
            }
            continue;
        }
        if let Some(open) = quote {
            out.push(c);
            if escaped {
                escaped = false;
            } else if c == '\\' && !raw {
                escaped = true;
            } else if c == open {
                quote = None;
                prev = c;
            }
            continue;
        }
        if c == '#' {
            in_comment = true;
            prev = ' ';
            continue;
        }
        if matches!(c, ' ' | '\t' | '\n' | '\r') {
            pending_space = true;
            prev = ' ';
            continue;
        }
        let word = collection_word_char(c);
        if pending_space && word && last_word {
            out.push(' ');
        }
        // `r"..."` is raw only when the `r` stands alone, right before the quote.
        let raw_prefix = !pending_space && prev == 'r' && !prev_prev_word;
        pending_space = false;
        out.push(c);
        if c == '"' || c == '\'' {
            quote = Some(c);
            raw = c == '"' && raw_prefix;
            last_word = false;
        } else {
            last_word = word;
        }
        prev_prev_word = prev != '\0' && collection_word_char(prev);
        prev = c;
    }
    out
}

/// Versioned site hash: `n1.` plus FNV-1a (the `hash_text` ABI) of the
/// normalized declaration.
pub(crate) fn collection_declaration_hash(declaration: &str) -> String {
    let hash = normalize_collection_declaration(declaration)
        .bytes()
        .fold(0xcbf29ce484222325_u64, |value, byte| (value ^ u64::from(byte)).wrapping_mul(0x100000001b3))
        as i64;
    format!("n1.{hash}")
}

#[cfg(test)]
mod collection_site_hash_tests {
    use super::collection_declaration_hash as hash;

    #[test]
    fn raw_string_ending_in_backslash_does_not_swallow_a_comment() {
        assert_eq!(hash("var p = r\"a\\\"  # c"), hash("var p = r\"a\\\""));
    }

    #[test]
    fn whitespace_and_comments_do_not_change_the_hash() {
        assert_eq!(hash("var  hot = x  # c"), hash("var hot=x"));
        assert_ne!(hash("var hot = ab"), hash("var hot = a b"));
        assert!(hash("var hot = x").starts_with("n1."));
    }

    #[test]
    fn representation_boundary_parses_as_attribute_not_decorator() {
        let src = "@representation_boundary(kind: \"ffi\", reason: \"test\", reviewers: [\"ormastes\", \"opus-review\"], capabilities: [\"ffi\"])\npub fn f():\n    0\n";
        let mut parser = crate::Parser::new(src);
        let module = parser.parse().expect("parse @representation_boundary");
        match &module.items[0] {
            crate::ast::Node::Function(f) => {
                assert!(f.decorators.is_empty(), "must not be parsed as runtime decorator");
                assert!(f.attributes.iter().any(|a| a.name == "representation_boundary"));
            }
            other => panic!("expected Function, got {:?}", other),
        }
    }
}
