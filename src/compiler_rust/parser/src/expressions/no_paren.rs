use crate::ast::{Argument, AssignOp, AssignmentStmt, BinOp, Expr, LetStmt, Mutability, Node, Pattern, StorageClass};
use crate::error::ParseError;
use crate::parser_impl::core::{Parser, ParserMode};
use crate::token::TokenKind;

impl<'a> Parser<'a> {
    /// Initializer / assignment right-hand side. Accepts the bare
    /// `unsafe:` / `danger:` block EXPRESSION (`val x = unsafe:` + indented
    /// block, value = last expression) here only, never in general expression
    /// position: there `for e in unsafe:` would swallow the header colon (see
    /// parse_unsafe_block_primary).
    pub(crate) fn parse_rhs_expression(&mut self) -> Result<Expr, ParseError> {
        let bare_unsafe = matches!(&self.current.kind, TokenKind::Identifier { name, .. } if name == "unsafe" || name == "danger")
            && matches!(self.peek_next().kind, TokenKind::Colon);
        if bare_unsafe {
            self.advance();
            self.expect(&TokenKind::Colon)?;
            let block = self.parse_inline_or_block()?;
            return Ok(Expr::UnsafeBlock(block.statements, vec![]));
        }
        self.parse_expression()
    }

    pub(crate) fn parse_expression_or_assignment(&mut self) -> Result<Node, ParseError> {
        let stmt_span = self.current.span;
        let expr = self.parse_expression()?;
        let expr = self.normalize_bare_expect_comparison(expr);

        // Check for assignment
        let assign_op = match &self.current.kind {
            TokenKind::Assign => Some(AssignOp::Assign),
            TokenKind::PlusAssign => Some(AssignOp::AddAssign),
            TokenKind::MinusAssign => Some(AssignOp::SubAssign),
            TokenKind::StarAssign => Some(AssignOp::MulAssign),
            TokenKind::SlashAssign => Some(AssignOp::DivAssign),
            TokenKind::PercentAssign => Some(AssignOp::ModAssign),
            TokenKind::TildeAssign => Some(AssignOp::SuspendAssign),
            TokenKind::TildePlusAssign => Some(AssignOp::SuspendAddAssign),
            TokenKind::TildeMinusAssign => Some(AssignOp::SuspendSubAssign),
            TokenKind::TildeStarAssign => Some(AssignOp::SuspendMulAssign),
            TokenKind::TildeSlashAssign => Some(AssignOp::SuspendDivAssign),
            _ => None,
        };

        if let Some(op) = assign_op {
            // `vec[...]` remains SIMD literal syntax in expressions. In an
            // assignment target, its one element is instead the index of the
            // ordinary identifier `vec`; a literal itself is not an lvalue.
            // Name existence and mutability remain semantic checks.
            let expr = match expr {
                Expr::VecLiteral(mut elements) if elements.len() == 1 => Expr::Index {
                    receiver: Box::new(Expr::Identifier("vec".to_string())),
                    index: Box::new(elements.remove(0)),
                },
                target => target,
            };
            let span = self.current.span;
            self.advance();
            // Trailing-`=` line continuation (`x =\n    value`). Unlike the
            // binary operators handled in expressions/binary.rs, the RHS here
            // is parsed by a *fresh* top-level parse_expression() call rather
            // than mid-chain, so the operator token itself (plain `=` or a
            // compound `+=`/`-=`/... form) must skip any Newline/Indent
            // before that call, and the matching Dedent must be drained once
            // the RHS is fully parsed — the same save/skip/drain shape used
            // by expressions/binary.rs's hand-written comparison/equality
            // parsers. See doc/08_tracking/bug/
            // seed_assignment_trailing_equals_continuation_2026-07-31.md.
            let indent_count = self.skip_newlines_and_indents_for_method_chain();
            let mut value = self.parse_rhs_expression()?;
            // Support no-paren calls in assignment: x = double 5
            //
            // This MUST run before the DEDENT drain below. Draining consumes
            // the RHS line's terminating Newline along with the Dedent, which
            // erases the statement boundary; a no-paren scan performed after
            // that sees the *next statement* sitting at the current token and
            // swallows it as an argument list. Two consecutive trailing-`=`
            // continuations then died on the second `=` with "expected
            // expression, found Assign" — one continuation alone parsed,
            // because EOF or a keyword-led statement gave the scan nothing to
            // eat. Running first, the scan still sees the Newline and stops.
            // See doc/08_tracking/bug/
            // parser_consecutive_trailing_equals_continuations_2026-08-04.md.
            value = self.parse_with_no_paren_calls(value)?;
            if indent_count > 0 {
                self.consume_dedents_for_method_chain(indent_count);
            }

            // B4: desugar `x.bits[lo..hi] = v` to `x = (x & ~mask) | ((v & mask) << lo)`.
            // Phase 2 also desugars arithmetic augmented assigns
            // (`+=`, `-=`, `*=`, `/=`, `%=`) into the same plain-`=` shape with
            // the new field value computed from a read of the current field.
            // Bitwise augmented assigns (`&=`, `|=`, `^=`) are not supported —
            // the language has no token for them. Suspend forms (`~=`, `~+=`,
            // ...) on a bitfield slice are intentionally left as a fall-through
            // since their semantics on a synthetic L-value are ambiguous.
            if op == AssignOp::Assign {
                if let Some((lvalue, lo, hi)) = super::bitfield::match_bits_write_target(&expr) {
                    // Phase 3 (2026-04-25): reject side-effecting receivers
                    // up front — the desugar duplicates the lvalue, so a
                    // call/method on the lvalue spine would double-evaluate
                    // its side effect. Full single-eval temp binding is
                    // deferred; diagnose-only is the Phase 3 contract.
                    if !super::bitfield::is_pure_lvalue(&lvalue) {
                        return Err(ParseError::syntax_error_with_span(
                            "bitfield assignment with side-effecting receiver/index \
                             — bind to a temp first (e.g. `var t = arr[next()]; \
                             t.bits[lo..hi] = v; arr[idx] = t`). The desugar \
                             duplicates the lvalue, so calls on the lvalue \
                             spine would re-execute their side effects.",
                            span,
                        ));
                    }
                    let new_value = super::bitfield::build_bits_write_value(lvalue.clone(), lo, hi, value);
                    return Ok(Node::Assignment(AssignmentStmt {
                        span,
                        target: lvalue,
                        op,
                        value: new_value,
                    }));
                }
            } else if let Some(binop) = super::bitfield::augmented_assign_binop(op) {
                if let Some((lvalue, lo, hi)) = super::bitfield::match_bits_write_target(&expr) {
                    if !super::bitfield::is_pure_lvalue(&lvalue) {
                        return Err(ParseError::syntax_error_with_span(
                            "bitfield augmented assignment with side-effecting \
                             receiver/index — bind to a temp first. The desugar \
                             duplicates the lvalue three times, so calls on the \
                             lvalue spine would re-execute their side effects.",
                            span,
                        ));
                    }
                    let new_value = super::bitfield::build_bits_augmented_value(lvalue.clone(), lo, hi, binop, value);
                    return Ok(Node::Assignment(AssignmentStmt {
                        span,
                        target: lvalue,
                        op: AssignOp::Assign,
                        value: new_value,
                    }));
                }
            }

            Ok(Node::Assignment(AssignmentStmt {
                span,
                target: expr,
                op,
                value,
            }))
        } else {
            // Parse the expression with potential no-paren calls
            let expr = self.parse_with_no_paren_calls(expr)?;

            // Check for infix keywords (to, not_to) and convert to method calls
            // e.g., `expect 5 to eq 5` → `expect(5).to(eq(5))`
            let expr = self.parse_infix_keywords(expr)?;

            // Statement-level `discard <expr>` / `discard(<expr>)` evaluates the
            // expression once for its effects and drops its value, exactly like
            // `_ = <expr>`. Expression-position calls (`val y = discard(x)`) and
            // assignments/indexing (`discard = 1`, `discard.f()`) keep their
            // ordinary identifier meaning.
            if let Expr::Call { callee, args } = &expr {
                if matches!(callee.as_ref(), Expr::Identifier(name) if name == "discard") {
                    if args.len() != 1 || args[0].name.is_some() {
                        return Err(ParseError::syntax_error_with_span(
                            "discard expects exactly one expression",
                            stmt_span,
                        ));
                    }
                    return Ok(Node::Let(LetStmt {
                        span: crate::token::Span::new(stmt_span.start, self.previous.span.end, stmt_span.line, stmt_span.column),
                        pattern: Pattern::Wildcard,
                        ty: None,
                        value: Some(args[0].value.clone()),
                        mutability: Mutability::Immutable,
                        storage_class: StorageClass::Auto,
                        is_ghost: false,
                        is_suspend: false,
                    }));
                }
            }

            Ok(Node::Expression(expr))
        }
    }

    fn normalize_bare_expect_comparison(&self, expr: Expr) -> Expr {
        if let Expr::Binary { op, left, right } = expr {
            if matches!(
                op,
                BinOp::Eq
                    | BinOp::NotEq
                    | BinOp::Is
                    | BinOp::In
                    | BinOp::NotIn
                    | BinOp::Lt
                    | BinOp::Gt
                    | BinOp::LtEq
                    | BinOp::GtEq
            ) {
                if let Expr::Call { callee, mut args } = *left {
                    if matches!(callee.as_ref(), Expr::Identifier(name) if name == "expect")
                        && args.len() == 1
                        && args[0].name.is_none()
                    {
                        let lhs = args[0].value.clone();
                        args[0].value = Expr::Binary {
                            op,
                            left: Box::new(lhs),
                            right,
                        };
                        return Expr::Call { callee, args };
                    }
                    return Expr::Binary {
                        op,
                        left: Box::new(Expr::Call { callee, args }),
                        right,
                    };
                }
            }
            return Expr::Binary { op, left, right };
        }
        expr
    }

    /// Parse no-paren calls on an expression
    pub(crate) fn parse_with_no_paren_calls(&mut self, expr: Expr) -> Result<Expr, ParseError> {
        // Handle trailing colon-block on an already-parenthesized call:
        //     describe("x"):
        //         ...
        // becomes describe("x", fn(): ...). The existing `is_callable_expr`
        // branches only cover bare Identifier/FieldAccess/Path; without this
        // branch, Call/MethodCall followed by `:\n<indent>` leaks the colon
        // back to the statement-level parser which then errors with
        // "expected expression, found Colon".
        if matches!(expr, Expr::Call { .. } | Expr::MethodCall { .. }) && self.is_at_colon_block() {
            if let Some(block_lambda) = self.try_parse_colon_block()? {
                return Ok(match expr {
                    Expr::Call { callee, mut args } => {
                        args.push(Argument::new(None, block_lambda));
                        Expr::Call { callee, args }
                    }
                    Expr::MethodCall {
                        receiver,
                        method,
                        mut args,
                        generic_args,
                    } => {
                        args.push(Argument::new(None, block_lambda));
                        Expr::MethodCall {
                            receiver,
                            method,
                            args,
                            generic_args,
                        }
                    }
                    _ => unreachable!(),
                });
            }
        }
        // Check for colon-block on plain identifier FIRST
        // e.g., `given:` or `describe:` without arguments
        // This must come before can_start_argument() check because colon is in that list
        if self.is_callable_expr(&expr) && self.is_at_colon_block() {
            if let Some(block_lambda) = self.try_parse_colon_block()? {
                let args = vec![Argument::new(None, block_lambda)];
                return Ok(self.make_call_expr(expr, args));
            }
        }
        // Check for no-parentheses call at statement level
        // Only for identifiers or field access followed by argument-starting tokens
        else if self.is_callable_expr(&expr) && self.can_start_argument() {
            // In strict mode, only allow outermost no-paren call
            // If we're already inside a no-paren call (depth > 0), require parentheses
            if self.mode == ParserMode::Strict && self.no_paren_depth > 0 {
                return Ok(expr);
            }

            // Track depth for strict mode
            self.no_paren_depth += 1;
            let mut args = self.parse_no_paren_arguments()?;
            self.extend_bare_expect_argument(&expr, &mut args)?;
            self.no_paren_depth -= 1;

            // Check for trailing lambda: func arg \x: body
            if self.check(&TokenKind::Backslash) {
                let trailing_lambda = self.parse_trailing_lambda()?;
                args.push(Argument::new(None, trailing_lambda));
            }
            // Check for trailing colon-block: func arg:
            //     body
            // This becomes: func(arg, fn(): body)
            else if self.check(&TokenKind::Colon) {
                if let Some(block_lambda) = self.try_parse_colon_block()? {
                    args.push(Argument::new(None, block_lambda));
                }
            }

            if !args.is_empty() {
                let call = self.make_call_expr(expr, args);
                return self.parse_matcher_word_suffix(call);
            }
        }
        // Parenthesized subject with a matcher word: `expect(a) to_equal(b)`.
        // `expect(a)` is already a Call (not a no-paren callee), so without
        // this the matcher word was left behind as an orphan `to_equal(b)`
        // and the expect was never consumed by a matcher.
        self.parse_matcher_word_suffix(expr)
    }

    /// Matcher words known to the BDD `.to_*()` matcher chain
    /// (`interpreter_method/mod.rs`). Only these names are folded — anything
    /// else keeps its current meaning (and keeps failing loudly if undefined).
    const BDD_MATCHER_WORDS: &'static [&'static str] = &[
        "to_equal",
        "to_be",
        "to_contain",
        "to_include",
        "to_be_truthy",
        "to_be_falsy",
        "to_be_true",
        "to_be_false",
        "to_be_nil",
        "to_be_none",
        "to_be_greater_than",
        "to_be_less_than",
        "to_be_greater_than_or_equal",
        "to_be_gte",
        "to_be_less_than_or_equal",
        "to_be_lte",
        "to_start_with",
        "to_end_with",
        "to_not_equal",
        "to_not_contain",
        "to_not_include",
        "to_not_be_nil",
    ];

    /// Fold the parenthesis-free matcher-word form
    ///     `expect <subject> to_equal <expected>`
    /// into the method form the BDD matcher chain actually evaluates:
    ///     `expect(<subject>).to_equal(<expected>)`
    ///
    /// Without this, `expect 1 to_equal 2` parsed as TWO unrelated
    /// expression-statements — `expect(1)` (truthy, passes) followed by an
    /// orphan `to_equal(2)` whose matcher value is built and discarded. The
    /// subject and the matcher were never connected, so no assertion was ever
    /// registered and the example could not fail on the `simple run` path.
    /// `simple test` only scored these because its test-runner applies a
    /// *textual* pre-pass (`rewrite_infix_expect_line` in
    /// driver/src/cli/test_runner/execution.rs) that `simple run` never runs —
    /// that divergence is what this fold removes at the AST level.
    /// See doc/08_tracking/bug/test_runner_multi_path_drops_all_but_first_2026-08-01.md.
    fn parse_matcher_word_suffix(&mut self, call: Expr) -> Result<Expr, ParseError> {
        let is_bare_expect = matches!(
            &call,
            Expr::Call { callee, args }
                if matches!(callee.as_ref(), Expr::Identifier(n) if n == "expect")
                    && args.len() == 1
                    && args[0].name.is_none()
        );
        if !is_bare_expect {
            return Ok(call);
        }
        let matcher = match &self.current.kind {
            TokenKind::Identifier { name, .. } if Self::BDD_MATCHER_WORDS.contains(&name.as_str()) => name.clone(),
            _ => return Ok(call),
        };
        self.advance(); // consume the matcher word

        // Zero-argument matchers (`expect x to_be_nil`) have nothing after the
        // matcher word; argument-taking ones parse exactly one expression.
        let args = if self.can_start_argument() && !self.check(&TokenKind::Colon) {
            let arg_expr = self.parse_expression()?;
            let arg_expr = self.parse_with_no_paren_calls(arg_expr)?;
            vec![Argument::new(None, arg_expr)]
        } else {
            vec![]
        };

        Ok(Expr::MethodCall {
            receiver: Box::new(call),
            method: matcher,
            args,
            generic_args: vec![],
        })
    }

    /// Parse infix keywords (to, not_to) as method calls
    /// e.g., `expect 5 to eq 5` → `expect(5).to(eq(5))`
    fn parse_infix_keywords(&mut self, mut expr: Expr) -> Result<Expr, ParseError> {
        loop {
            let method_name = match &self.current.kind {
                TokenKind::To => "to",
                TokenKind::NotTo => "not_to",
                _ => break,
            };

            self.advance(); // consume `to` or `not_to`

            // Parse the argument expression (with no-paren calls allowed)
            let arg_expr = self.parse_expression()?;
            let arg_expr = self.parse_with_no_paren_calls(arg_expr)?;

            // Convert to method call: expr.to(arg) or expr.not_to(arg)
            expr = Expr::MethodCall {
                receiver: Box::new(expr),
                method: method_name.to_string(),
                args: vec![Argument::new(None, arg_expr)],
                generic_args: vec![],
            };
        }
        Ok(expr)
    }

    /// `expect` is statement-like in specs: `expect (a and b) == c` should mean
    /// `expect((a and b) == c)`, not `(expect(a and b)) == c`.
    fn extend_bare_expect_argument(&mut self, callee: &Expr, args: &mut Vec<Argument>) -> Result<(), ParseError> {
        if !matches!(callee, Expr::Identifier(name) if name == "expect") || args.len() != 1 {
            return Ok(());
        }

        let current_kind = self.current.kind.clone();
        let op = match current_kind {
            TokenKind::Eq => Some(BinOp::Eq),
            TokenKind::NotEq => Some(BinOp::NotEq),
            TokenKind::Is => Some(BinOp::Is),
            TokenKind::In => Some(BinOp::In),
            TokenKind::Lt => Some(BinOp::Lt),
            TokenKind::Gt => Some(BinOp::Gt),
            TokenKind::LtEq => Some(BinOp::LtEq),
            TokenKind::GtEq => Some(BinOp::GtEq),
            TokenKind::Not if self.peek_is(&TokenKind::In) => {
                self.advance();
                Some(BinOp::NotIn)
            }
            _ => None,
        };

        if let Some(op) = op {
            self.advance();
            let left = args[0].value.clone();
            let right = self.parse_expression()?;
            args[0].value = Expr::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
            };
        }

        Ok(())
    }

    /// Check if an expression can be a callee for no-parens calls
    fn is_callable_expr(&self, expr: &Expr) -> bool {
        matches!(expr, Expr::Identifier(_) | Expr::FieldAccess { .. } | Expr::Path(_))
    }

    /// Check if we're at a colon-block pattern: `:` followed by newline and indent
    /// This is used to distinguish `func:` blocks from `func name: value` named args
    fn is_at_colon_block(&mut self) -> bool {
        if !self.check(&TokenKind::Colon) {
            return false;
        }

        // Peek ahead to see if there's a newline after the colon
        self.peek_is(&TokenKind::Newline)
    }

    /// Check if current token can start an argument (for no-parens calls)
    fn can_start_argument(&self) -> bool {
        matches!(
            self.current.kind,
            TokenKind::Integer(_)
                | TokenKind::TypedInteger(_, _)
                | TokenKind::Float(_)
                | TokenKind::TypedFloat(_, _)
                | TokenKind::String(_)
                | TokenKind::RawString(_)
                | TokenKind::CharLit(_)
                | TokenKind::TypedString(_, _)
                | TokenKind::TypedRawString(_, _)
                | TokenKind::FString(_)
                | TokenKind::Bool(_)
                | TokenKind::Nil
                | TokenKind::Symbol(_)
                | TokenKind::Identifier { .. }
                | TokenKind::Result
                | TokenKind::Type
                | TokenKind::Out
                | TokenKind::OutErr
                | TokenKind::Context
                | TokenKind::Feature
                | TokenKind::Scenario
                | TokenKind::Given
                | TokenKind::When
                | TokenKind::Then
                | TokenKind::Common
                | TokenKind::LParen
                | TokenKind::LBracket
                | TokenKind::LBrace
                | TokenKind::Backslash
                | TokenKind::Colon
                | TokenKind::Await
                | TokenKind::Yield
                | TokenKind::Not
                | TokenKind::Minus
                | TokenKind::Plus
                | TokenKind::Tilde
                | TokenKind::Ampersand
                | TokenKind::Star
                | TokenKind::New
                | TokenKind::Old
                | TokenKind::From
                | TokenKind::To
                | TokenKind::Skip
        )
    }

    /// Parse arguments without parentheses.
    /// - Normal mode: comma-separated (required)
    /// - Strict mode: commas optional, space-separated allowed
    fn parse_no_paren_arguments(&mut self) -> Result<Vec<Argument>, ParseError> {
        let mut args = Vec::new();

        // Parse first argument
        if let Ok(arg) = self.parse_single_argument() {
            args.push(arg);
        } else {
            return Ok(args);
        }

        // Parse remaining arguments
        loop {
            // Check for comma (required in normal mode, optional in strict mode)
            let has_comma = self.check(&TokenKind::Comma);
            if has_comma {
                self.advance(); // consume comma
            }

            // In strict mode, continue parsing if we can start another argument
            // In normal mode, require comma to continue
            if self.mode == ParserMode::Strict {
                // Strict mode: commas optional, continue if can start argument
                // But stop at infix keywords (to, not_to) so they can be handled
                // by parse_infix_keywords as method calls
                if !self.can_start_argument() || matches!(self.current.kind, TokenKind::To | TokenKind::NotTo) {
                    break;
                }
            } else {
                // Normal mode: require comma to continue
                if !has_comma {
                    break;
                }
            }

            // Parse next argument
            if let Ok(arg) = self.parse_single_argument() {
                args.push(arg);
            } else {
                break;
            }
        }

        Ok(args)
    }

    /// Parse a single argument (possibly named)
    fn parse_single_argument(&mut self) -> Result<Argument, ParseError> {
        // Check for named argument: name: value
        if let TokenKind::Identifier { name, .. } = &self.current.kind {
            let name_clone = name.clone();
            // Peek ahead to check for colon
            if self.peek_is(&TokenKind::Colon) {
                self.advance(); // consume identifier
                self.advance(); // consume colon
                                // In strict mode, track depth when parsing named argument value
                let prev_depth = self.no_paren_depth;
                if self.mode == ParserMode::Strict {
                    self.no_paren_depth += 1;
                }
                let value = self.parse_expression()?;
                self.no_paren_depth = prev_depth;
                return Ok(Argument::new(Some(name_clone), value));
            }
        }
        // Positional argument
        // In strict mode, track depth when parsing argument value
        let prev_depth = self.no_paren_depth;
        if self.mode == ParserMode::Strict {
            self.no_paren_depth += 1;
        }
        let value = self.parse_expression()?;
        self.no_paren_depth = prev_depth;
        Ok(Argument::new(None, value))
    }
}

#[cfg(test)]
mod assignment_continuation_tests {
    /// Trailing-`=` line continuation for assignment statements
    /// (`target =\n    value`). `parse_expression_or_assignment` consumes the
    /// assign-op token and then calls a *fresh* top-level `parse_expression()`
    /// for the RHS, so a Newline right after `=` hit "expected expression,
    /// found Newline" before any expression-level continuation handling ever
    /// ran. Blocked native-build discovery of
    /// src/os/hosted/hosted_browser_renderer_worker.spl:1066.
    ///
    /// See doc/08_tracking/bug/
    /// seed_assignment_trailing_equals_continuation_2026-07-31.md.
    fn parses(src: &str) -> bool {
        crate::Parser::new(src).parse().is_ok()
    }

    #[test]
    fn plain_assign_trailing_equals_continuation_parses() {
        // The exact real-world shape: field target, `=` at end of line,
        // field-access RHS on the next (deeper-indented) line.
        assert!(
            parses(
                "class C:\n    var x: i64 = 0\n    fn f(self, frame: C):\n        self.x =\n            frame.x\n        self.x\n"
            ),
            "field assignment with `=`-continuation must parse"
        );
        // Plain local var target.
        assert!(
            parses("fn f(a: i64) -> i64:\n    var x = 0\n    x =\n        a + 1\n    x\n"),
            "local var assignment with `=`-continuation must parse"
        );
    }

    #[test]
    fn compound_assign_trailing_operator_continuation_parses() {
        for (op, tok) in [
            ("+=", "AddAssign"),
            ("-=", "SubAssign"),
            ("*=", "MulAssign"),
            ("/=", "DivAssign"),
            ("%=", "ModAssign"),
        ] {
            assert!(
                parses(&format!(
                    "fn f(a: i64) -> i64:\n    var x = a\n    x {op}\n        a\n    x\n"
                )),
                "compound assignment `{tok}` ({op}) with continuation must parse"
            );
        }
    }

    /// Guard: assignment with the value on the SAME line still parses (no
    /// regression from the added skip-newlines-after-op call).
    #[test]
    fn same_line_assignment_still_parses() {
        assert!(parses("fn f(a: i64) -> i64:\n    var x = 0\n    x = a\n    x\n"));
        assert!(parses("fn g(a: i64) -> i64:\n    var x = 0\n    x += a\n    x\n"));
    }

    /// Sibling statement after a continued assignment must still parse —
    /// this is the non-vacuity signal for the deferred-dedent drain: without
    /// it, the leaked Dedent breaks whatever comes after the assignment, the
    /// same failure shape the elif-drain fix (a7e5fbccf85) guarded against.
    #[test]
    fn statement_after_continued_assignment_parses() {
        assert!(parses(
            "fn f(a: i64, b: i64) -> i64:\n    var x = 0\n    x =\n        a + b\n    var y = x + 1\n    y\n"
        ));
    }
}
