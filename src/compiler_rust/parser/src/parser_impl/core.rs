//! Core parser implementation
//!
//! This module contains the Parser struct, constructor methods, and main parse entry point.

use std::collections::{HashMap, HashSet, VecDeque};

use crate::ast::*;
use crate::error::ParseError;
use crate::error_recovery::ErrorHint;
use crate::lexer::Lexer;
use crate::macro_registry::MacroRegistry;
use crate::token::{Span, Token, TokenKind};

/// Maximum iterations allowed in a single parsing loop before detecting a potential infinite loop.
/// This prevents hangs when the lexer doesn't emit proper tokens or token consumption fails.
pub const MAX_LOOP_ITERATIONS: usize = 100_000;

/// Maximum recursive-descent nesting depth for expression/type parsing before the
/// parser bails out with a located, graceful error instead of overflowing the
/// native stack. A misparse (e.g. an unsupported token) can otherwise drive the
/// mutually-recursive expression/type parsers without ever advancing, aborting
/// the process with SIGABRT. This budget converts that into a diagnosable error.
pub const MAX_PARSE_RECURSION_DEPTH: u32 = 512;

/// Parser mode controlling strictness of no-parentheses call syntax.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ParserMode {
    /// Normal mode: Allow nested no-paren calls (current behavior)
    #[default]
    Normal,
    /// Strict mode: Allow only ONE level of no-paren call.
    /// Inner function calls within arguments must use parentheses.
    /// Used for GPU kernel code to prevent ambiguity.
    Strict,
}

/// Debug mode for parser diagnostics
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum DebugMode {
    /// No debug output
    #[default]
    Off,
    /// Basic debug output (function entry/exit)
    Basic,
    /// Verbose debug output (every token consumed)
    Verbose,
}

pub struct Parser<'a> {
    pub(crate) lexer: Lexer<'a>,
    pub(crate) current: Token,
    pub(crate) previous: Token,
    pub(crate) source: &'a str,
    /// Source identity and lexical owner used by collection profile sites.
    pub(crate) collection_module_path: String,
    pub(crate) collection_owner: String,
    pub(crate) collection_site_ordinals: HashMap<String, usize>,
    pub(crate) collection_site_labels: HashSet<String>,
    /// Buffer for lookahead tokens (used for multi-token peek operations)
    pub(crate) pending_tokens: VecDeque<Token>,
    /// Parser mode (Normal or Strict)
    pub(crate) mode: ParserMode,
    /// Depth of no-paren calls (for strict mode enforcement)
    pub(crate) no_paren_depth: u32,
    /// Debug mode for diagnostics
    pub(crate) debug_mode: DebugMode,
    /// Call depth for debug tracing
    pub(crate) debug_depth: usize,
    /// Macro registry for LL(1) macro integration
    pub(crate) macro_registry: MacroRegistry,
    /// Current scope for macro symbol registration (e.g., "module", "class:ClassName")
    pub(crate) current_scope: String,
    /// Collected error hints (helpful messages for common mistakes)
    pub(crate) error_hints: Vec<ErrorHint>,
    /// Value names bound so far in the enclosing `fn` (parameters, then simple
    /// `val`/`var`/`let` names). Used only to decide whether a call-position
    /// `[T]` deprecation would sit on a call that lowering rejects (E1003).
    pub(crate) bound_value_names: Vec<String>,
    /// A parameter, local or pattern named `skip` is in scope, so a bare `skip`
    /// is that name and not the statement. Restored by `in_name_scope`.
    pub(crate) skip_is_name: bool,
    /// `skip_is_name` before the innermost `if`, for its `elif` and `else` arms.
    pub(crate) skip_is_name_outside_if: bool,
    /// Malformed `@when`/`@elif`/`@else`/`@end`/`@cfg` directives: `parse()` fails
    /// closed with this message instead of compiling both branches (the same
    /// contract as the text-level strip path in the compiler crate).
    pub(crate) cond_structural_error: Option<String>,
    /// Count of INDENT tokens consumed during pattern parsing that need matching DEDENTs
    /// consumed after the match arm body. Reset to 0 after consuming the dedents.
    pub(crate) pattern_indent_count: usize,
    /// Nesting depth of `match`/`match suspend` ARM LISTS currently being
    /// parsed. Non-zero means a `=>` in this position is the match-arm
    /// separator, which is core Simple grammar — not the TypeScript
    /// arrow-function mistake. `Some(code) =>` ends in `)`, so the
    /// `) =>` heuristic in `detect_common_mistake` flagged every
    /// call-shaped or tuple-shaped match pattern; std
    /// `tooling/url_utils.spl` alone produced 160 lines of spurious
    /// TsArrowFunction hints. Matches nest (a match inside an arm body), so
    /// this is a counter rather than a flag.
    pub(crate) match_arm_depth: usize,
    /// Column of the innermost arm being parsed. A next-line `|` at this
    /// boundary starts another arm rather than continuing bitwise OR.
    pub(crate) match_arm_column: Option<usize>,
    // Only the top-level expression of a pipe-arm guard owns its separator.
    pub(crate) match_guard_arrow_depth: Option<u32>,
    /// When true, postfix parsing won't consume `{ ... }` after field access.
    /// Used to prevent ambiguity in `if cond { body }` syntax.
    pub(crate) no_brace_postfix: bool,
    /// Buffer for statements produced by multi-node desugaring (e.g., structured_export)
    pub(crate) pending_statements: Vec<Node>,
    /// `alias TraitName = field` lines seen in the class body being parsed.
    pub(crate) class_trait_aliases: Vec<(String, String)>,
    /// (class, trait, field) trait-alias forwards, expanded after the module parse.
    pub(crate) trait_alias_forwards: Vec<(String, String, String)>,
    /// Count of INDENT tokens consumed during binary expression line continuation
    /// that need matching DEDENTs consumed after the expression.
    pub(crate) binary_indent_count: usize,
    /// Count of unmatched DEDENTs from multi-line expression continuation.
    /// When `consume_dedents_for_method_chain` can't consume all DEDENTs immediately
    /// (because the DEDENTs appear later in the token stream, after block bodies),
    /// this counter tracks how many should be consumed at a later point (e.g., after
    /// an if-block before checking for elif/else).
    pub(crate) deferred_dedent_count: usize,
    /// Set by `parse_block_body` when the body loop ended on a same-line
    /// trailing `else:`/`elif` (at the body's own column, no closing Dedent
    /// in between) instead of the block's own `Dedent`. The still-open INDENT
    /// is closed by the DEDENT that trails the else/elif arm, so an `if` chain
    /// reader must consume it once the whole chain is parsed. Always assigned
    /// (true or false) by `parse_block_body`; consumers clear it before
    /// parsing the branch they want to interrogate. See doc/08_tracking/bug/
    /// riscv_scalar_product_vhdl_else_parse_2026-08-12.md.
    pub(crate) block_body_ended_on_else: bool,
    /// Set while parsing an `asm` block body, whose constraint lines
    /// (`out(reg) x`) are juxtaposed tokens re-read by
    /// `extract_asm_block_contents`; `check_statement_end` is suspended there.
    pub(crate) in_asm_block_body: bool,
    /// `Some(call_arg_depth)` while parsing the INLINE then-branch of an `if`
    /// expression. At that depth an `else:` after `expr as Type` belongs to the
    /// `if`, not to the `CastElse` form: `if c: x as i64 else: 0` is an if/else
    /// (as the pure-Simple parser reads it), never a fallback cast inside an
    /// `if` that silently lost its else branch.
    pub(crate) inline_if_then_call_depth: Option<usize>,
    /// Nesting depth while parsing call arguments. Placeholder short grammar is
    /// transformed for the direct argument expression and deferred for nested
    /// ordinary call arguments so outer callbacks can own the placeholder scope.
    pub(crate) call_arg_depth: usize,
    /// Number of enclosing higher-order-callee arguments being parsed. Only
    /// those defer nested ordinary calls' placeholders to the outer lambda.
    pub(crate) ho_arg_depth: usize,
    /// Set by a call site just before `parse_arguments` when the callee is
    /// higher-order; consumed (cleared) by `parse_arguments`.
    pub(crate) next_args_higher_order: bool,
    /// Recursive-descent nesting depth for expression/type parsing. Bounded by
    /// `MAX_PARSE_RECURSION_DEPTH` so a non-advancing misparse yields a located
    /// `parse error (recovery limit)` instead of a native stack overflow / SIGABRT.
    pub(crate) parse_recursion_depth: u32,
    /// Nesting depth while parsing a grid literal row's cell expression (task #184).
    /// `|` is both the grid row/cell delimiter (`grid:\n    | 1 | 2 |`) and the
    /// bitwise-or operator. While > 0, `parse_bitwise_or` treats `|` as a
    /// delimiter to close the cell rather than consuming it as a continuing
    /// BitOr operand. See `grid_literal_remains_contextual`.
    pub(crate) grid_row_depth: u32,
    /// Set when `parse_and` / `parse_or` constructs an unparenthesized
    /// `BinOp::And` / `BinOp::Or` expression, and cleared when a grouping
    /// parenthesis `(expr)` closes around it. Used by
    /// `parse_optional_let_pattern` to allow `(a and b)` while refusing
    /// top-level `if val x = a and b`.
    pub(crate) unparenthesized_logic_op: bool,
    /// Byte span `(open_start, close_end)` of the most recent grouping
    /// parenthesis `(expr)` (without a glued unit suffix). Used by
    /// `parse_coalesce` to tell whether an operator expression on the left of
    /// `??` was explicitly parenthesized (`(x + a) ?? b` vs `x + (a) ?? b`).
    pub(crate) last_paren_span: Option<(usize, usize)>,
}

impl<'a> Parser<'a> {
    pub fn new(source: &'a str) -> Self {
        Self::from_lexer(source, Lexer::new(source))
    }

    /// Parse with `@when(...)` conditional-compilation blocks evaluated against
    /// an explicit target (`os`, `arch`) instead of `SIMPLE_TARGET_*`/host.
    pub fn new_for_target(source: &'a str, os: &str, arch: &str) -> Self {
        Self::from_lexer(source, Lexer::new_for_target(source, os, arch))
    }

    /// Test hook: parse with the ADR-005 char-literal lexer forced on/off,
    /// independent of `SIMPLE_CHAR_LITERAL_LEXER`.
    #[cfg(test)]
    pub(crate) fn new_with_char_literals(source: &'a str, on: bool) -> Self {
        Self::from_lexer(source, Lexer::new(source).with_char_literals(on))
    }

    fn from_lexer(source: &'a str, mut lexer: Lexer<'a>) -> Self {
        let cond_diagnostics = std::mem::take(&mut lexer.cond_diagnostics);
        let cond_structural_error = (!lexer.cond_balanced).then(|| {
            format!(
                "invalid conditional compilation: {}",
                cond_diagnostics.join("; ")
            )
        });
        let current = lexer.next_token();
        let previous = Token::new(TokenKind::Eof, Span::new(0, 0, 1, 1), String::new());

        let mut parser = Self {
            lexer,
            current,
            previous,
            source,
            collection_module_path: String::new(),
            collection_owner: String::new(),
            collection_site_ordinals: HashMap::new(),
            collection_site_labels: HashSet::new(),
            pending_tokens: VecDeque::new(),
            mode: ParserMode::Normal,
            no_paren_depth: 0,
            debug_mode: DebugMode::Off,
            debug_depth: 0,
            macro_registry: MacroRegistry::new(),
            current_scope: "module".to_string(),
            error_hints: Vec::new(),
            bound_value_names: Vec::new(),
            skip_is_name: false,
            skip_is_name_outside_if: false,
            cond_structural_error: None,
            pattern_indent_count: 0,
            match_arm_depth: 0,
            match_arm_column: None,
            match_guard_arrow_depth: None,
            no_brace_postfix: false,
            pending_statements: Vec::new(),
            class_trait_aliases: Vec::new(),
            trait_alias_forwards: Vec::new(),
            binary_indent_count: 0,
            deferred_dedent_count: 0,
            block_body_ended_on_else: false,
            in_asm_block_body: false,
            inline_if_then_call_depth: None,
            call_arg_depth: 0,
            ho_arg_depth: 0,
            next_args_higher_order: false,
            parse_recursion_depth: 0,
            grid_row_depth: 0,
            unparenthesized_logic_op: false,
            last_paren_span: None,
        };

        parser.cond_structural_error = cond_structural_error;
        // Check for common mistakes in the initial token
        // (since it was loaded via lexer.next_token() bypassing advance())
        let next = parser.lexer.next_token();
        parser.pending_tokens.push_back(next.clone());
        let next_token = Some(&parser.pending_tokens[0]);

        use crate::error_recovery::detect_common_mistake;
        if let Some(mistake) = detect_common_mistake(&parser.current, &parser.previous, next_token) {
            use crate::error_recovery::ErrorHint;
            // Shared classification - see CommonMistake::hint_level.
            let level = mistake.hint_level();

            let hint = ErrorHint {
                level,
                message: format!("Common mistake detected: {}", mistake.suggestion()),
                span: parser.current.span,
                suggestion: Some(mistake.suggestion()),
                help: Some(mistake.message()),
            };

            parser.error_hints.push(hint);
        }

        parser
    }

    /// Attach the same path passed to the source parser before parsing begins.
    pub fn with_collection_module_path(mut self, path: &str) -> Self {
        let source_path = std::path::Path::new(path);
        let project_root = if source_path.is_absolute() {
            // current_dir preserves the ordinary Windows path prefix used by
            // source discovery; canonicalize(".") may produce a \\?\ prefix,
            // making strip_prefix fail for the same physical source path.
            std::env::current_dir().ok()
        } else {
            None
        };
        let relative = project_root
            .as_ref()
            .and_then(|root| source_path.strip_prefix(root).ok())
            .unwrap_or(source_path);
        self.collection_module_path = relative.to_string_lossy().replace('\\', "/");
        self
    }

    /// Create a parser for parsing inline expressions (e.g., f-string interpolations).
    /// Unlike `new()`, this parser does NOT treat leading whitespace as indentation,
    /// which allows expressions like ` x + y ` to parse correctly.
    pub fn new_expression(source: &'a str) -> Self {
        let mut lexer = Lexer::new_expression(source);
        let current = lexer.next_token();
        let previous = Token::new(TokenKind::Eof, Span::new(0, 0, 1, 1), String::new());

        Self {
            lexer,
            current,
            previous,
            source,
            collection_module_path: String::new(),
            collection_owner: String::new(),
            collection_site_ordinals: HashMap::new(),
            collection_site_labels: HashSet::new(),
            pending_tokens: VecDeque::new(),
            mode: ParserMode::Normal,
            no_paren_depth: 0,
            debug_mode: DebugMode::Off,
            debug_depth: 0,
            macro_registry: MacroRegistry::new(),
            current_scope: "module".to_string(),
            error_hints: Vec::new(),
            bound_value_names: Vec::new(),
            skip_is_name: false,
            skip_is_name_outside_if: false,
            cond_structural_error: None,
            pattern_indent_count: 0,
            match_arm_depth: 0,
            match_arm_column: None,
            match_guard_arrow_depth: None,
            no_brace_postfix: false,
            pending_statements: Vec::new(),
            class_trait_aliases: Vec::new(),
            trait_alias_forwards: Vec::new(),
            binary_indent_count: 0,
            deferred_dedent_count: 0,
            block_body_ended_on_else: false,
            in_asm_block_body: false,
            inline_if_then_call_depth: None,
            call_arg_depth: 0,
            ho_arg_depth: 0,
            next_args_higher_order: false,
            parse_recursion_depth: 0,
            grid_row_depth: 0,
            unparenthesized_logic_op: false,
            last_paren_span: None,
        }
    }

    /// Create a parser with LL(1) macro integration enabled.
    /// When enabled, macro contracts are processed at parse time and
    /// introduced symbols are immediately registered in the symbol table.
    pub fn with_ll1_macros(source: &'a str) -> Self {
        let mut parser = Self::new(source);
        parser.macro_registry.set_ll1_mode(true);
        parser
    }

    /// Get a reference to the macro registry
    pub fn macro_registry(&self) -> &MacroRegistry {
        &self.macro_registry
    }

    /// Get a mutable reference to the macro registry
    pub fn macro_registry_mut(&mut self) -> &mut MacroRegistry {
        &mut self.macro_registry
    }

    /// Create a parser with a specific mode (Normal or Strict).
    /// Strict mode requires parentheses for inner function calls within no-paren call arguments.
    pub fn with_mode(source: &'a str, mode: ParserMode) -> Self {
        let mut parser = Self::new(source);
        parser.mode = mode;
        parser
    }

    /// Create a parser with debug mode enabled.
    /// Debug mode outputs parsing trace information to stderr.
    pub fn with_debug(source: &'a str, debug_mode: DebugMode) -> Self {
        let mut parser = Self::new(source);
        parser.debug_mode = debug_mode;
        parser
    }

    /// Set debug mode on an existing parser
    pub fn set_debug_mode(&mut self, mode: DebugMode) {
        self.debug_mode = mode;
    }

    /// Get accumulated error hints (helpful messages for common mistakes)
    pub fn error_hints(&self) -> &[ErrorHint] {
        &self.error_hints
    }

    /// Clear accumulated error hints
    pub fn clear_error_hints(&mut self) {
        self.error_hints.clear();
    }

    /// Output debug trace message if debug mode is enabled
    #[inline]
    pub(crate) fn debug_trace(&self, msg: &str) {
        if self.debug_mode != DebugMode::Off {
            let indent = "  ".repeat(self.debug_depth);
            eprintln!("[PARSER] {}{}", indent, msg);
        }
    }

    /// Output verbose debug trace (token-level)
    #[inline]
    pub(crate) fn debug_verbose(&self, msg: &str) {
        if self.debug_mode == DebugMode::Verbose {
            let indent = "  ".repeat(self.debug_depth);
            eprintln!("[PARSER] {}{}", indent, msg);
        }
    }

    /// Enter a parsing function (for debug tracing)
    #[inline]
    pub(crate) fn debug_enter(&mut self, name: &str) {
        if self.debug_mode != DebugMode::Off {
            let indent = "  ".repeat(self.debug_depth);
            eprintln!("[PARSER] {}> {} (token: {:?})", indent, name, self.current.kind);
            self.debug_depth += 1;
        }
    }

    /// Exit a parsing function (for debug tracing)
    #[inline]
    pub(crate) fn debug_exit(&mut self, name: &str) {
        if self.debug_mode != DebugMode::Off {
            if self.debug_depth > 0 {
                self.debug_depth -= 1;
            }
            let indent = "  ".repeat(self.debug_depth);
            eprintln!("[PARSER] {}< {}", indent, name);
        }
    }

    /// Check for potential infinite loop in parsing
    /// Returns an error if iteration count exceeds MAX_LOOP_ITERATIONS
    #[inline]
    pub(crate) fn check_loop_limit(&self, iterations: usize, context: &str) -> Result<(), ParseError> {
        if iterations >= MAX_LOOP_ITERATIONS {
            Err(ParseError::syntax_error_with_span(
                format!(
                    "Parser iteration limit exceeded in {} (possible infinite loop). \
                     Current token: {:?} at line {}, col {}",
                    context, self.current.kind, self.current.span.line, self.current.span.column
                ),
                self.current.span,
            ))
        } else {
            Ok(())
        }
    }

    pub fn parse(&mut self) -> Result<Module, ParseError> {
        self.debug_trace("Starting parse()");
        if let Some(message) = self.cond_structural_error.take() {
            return Err(ParseError::SyntaxError {
                message,
                line: 1,
                column: 1,
                span: None,
                context: None,
            });
        }
        let mut items = Vec::new();
        let mut iterations = 0usize;

        while !self.is_at_end() {
            self.check_loop_limit(iterations, "parse_module")?;
            iterations += 1;

            // Semicolons separate same-line statements just like newlines.
            while self.check(&TokenKind::Newline) || self.check(&TokenKind::Semicolon) {
                self.advance();
            }
            if self.is_at_end() {
                break;
            }

            self.debug_verbose(&format!("Parsing item {}", iterations));
            let item = self.parse_item()?;
            // `pass(x)` is the pass-with-message statement, so a bare call can
            // never reach a free function of that name. Members stay legal:
            // `T.pass(..)` is reached through `.` and parsed by the type body.
            if let Node::Function(f) = &item {
                if f.name == "pass" {
                    return Err(ParseError::syntax_error_with_span(
                        "reserved keyword 'pass' cannot be used as a function name",
                        f.span,
                    ));
                }
            }
            items.push(item);
            items.append(&mut self.pending_statements);
            self.check_statement_end();
        }

        if !self.trait_alias_forwards.is_empty() {
            let forwards = std::mem::take(&mut self.trait_alias_forwards);
            expand_trait_alias_forwards(&mut items, &forwards)?;
        }
        if let Some(error) = crate::assign_before_decl::find(&items) {
            return Err(error);
        }
        self.debug_trace(&format!("Finished parse(), {} items", items.len()));
        if std::env::var_os("SIMPLE_TRY_PROBE").is_some() {
            let dump = format!("{:?}", items);
            eprintln!(
                "[parse-out-probe] items={} has_try={}",
                items.len(),
                dump.contains("Try(")
            );
        }
        Ok(Module { name: None, items })
    }

    pub(crate) fn parse_item(&mut self) -> Result<Node, ParseError> {
        // Drain pending statements from multi-node desugaring (e.g., structured_export)
        if !self.pending_statements.is_empty() {
            return Ok(self.pending_statements.remove(0));
        }

        // Skip leading statement separators.
        while self.check(&TokenKind::Newline) || self.check(&TokenKind::Semicolon) {
            self.advance();
        }

        // Check for doc comment before item
        let doc_comment = self.try_parse_doc_comment();

        // Handle metadata/config blocks: `arch { ... }`, `config { ... }` etc.
        // These are identifier followed by `{` containing key = value pairs.
        // Check before the match to avoid borrow checker issues with match guards.
        let is_metadata_block = matches!(&self.current.kind,
            TokenKind::Identifier { name, .. }
                if name == "arch" || name == "config" || name == "metadata"
        ) && self.peek_is(&TokenKind::LBrace);

        if is_metadata_block {
            return self.parse_metadata_block();
        }

        // Handle `cli Name:` blocks — skip entire DSL block (not yet supported in bootstrap)
        let is_cli_block = matches!(&self.current.kind,
            TokenKind::Identifier { name, .. } if name == "cli"
        ) && matches!(self.peek_next().kind, TokenKind::Identifier { .. });
        if is_cli_block {
            // Skip: cli <Name> : <indented block>
            self.advance(); // consume 'cli'
            self.advance(); // consume name
            if self.check(&TokenKind::Colon) {
                self.advance(); // consume ':'
            }
            // Skip indented block
            if self.check(&TokenKind::Newline) {
                self.advance();
            }
            if self.check(&TokenKind::Indent) {
                let mut depth = 1u32;
                self.advance();
                while depth > 0 && !self.check(&TokenKind::Eof) {
                    if self.check(&TokenKind::Indent) {
                        depth += 1;
                    } else if self.check(&TokenKind::Dedent) {
                        depth -= 1;
                    }
                    self.advance();
                }
            }
            return Ok(Node::Pass(crate::ast::PassStmt {
                span: self.current.span,
            })); // treat as no-op
        }

        // `me` starts a mutable method declaration (me method_name(...):)
        // BUT `me.field` or `me.method()` is an expression (field access/method call on self).
        // Similarly, `gen` and `kernel` start function declarations but can also be variable names.
        // Disambiguate by checking what follows: dot/assign/lparen means expression, identifier means decl.
        // Check before the match to avoid borrow checker issues with match guards.
        let is_me_method_decl = matches!(&self.current.kind, TokenKind::Me) && !self.peek_is(&TokenKind::Dot);
        let is_gen_or_kernel_decl = matches!(&self.current.kind, TokenKind::Gen | TokenKind::Kernel)
            && !self.peek_is(&TokenKind::Dot)
            && !self.peek_is(&TokenKind::Assign)
            && !self.peek_is(&TokenKind::LParen)
            && !self.peek_is(&TokenKind::TripleLt);
        // `match` is usually a statement keyword, but can be used as a variable name:
        //   for match in matches: results.push(match.0)
        // If followed by `.` or `=`, treat as an expression/identifier.
        let is_match_stmt = matches!(&self.current.kind, TokenKind::Match)
            && !self.peek_is(&TokenKind::Dot)
            && !self.peek_is(&TokenKind::Assign)
            && !self.peek_is(&TokenKind::Colon)
            && !self.peek_is(&TokenKind::And)
            && !self.peek_is(&TokenKind::Or)
            && !self.peek_is(&TokenKind::Eq)
            && !self.peek_is(&TokenKind::NotEq)
            && !self.peek_is(&TokenKind::RParen)
            && !self.peek_is(&TokenKind::Comma)
            && !self.peek_is(&TokenKind::Newline)
            && !self.peek_is(&TokenKind::Eof);
        // Allow 'continue', 'break', 'return' as variable names at statement level
        // e.g., `continue = false`, `break.field`
        let is_continue_as_ident = matches!(&self.current.kind, TokenKind::Continue)
            && (self.peek_is(&TokenKind::Assign) || self.peek_is(&TokenKind::Dot));
        let is_break_as_ident = matches!(&self.current.kind, TokenKind::Break)
            && (self.peek_is(&TokenKind::Assign) || self.peek_is(&TokenKind::Dot));
        let is_return_as_ident = matches!(&self.current.kind, TokenKind::Return)
            && (self.peek_is(&TokenKind::Assign) || self.peek_is(&TokenKind::Dot));
        // Soft keywords that also introduce a statement (`skip`, `bind …`, `on …`,
        // `with …`) are bindable as ordinary variables. `<kw> = …` / `<kw>.field`
        // at statement level is a use of that variable, never the statement form.
        //
        // `use` is deliberately EXCLUDED from the `.`-peek half: `use .mod.X` and
        // `use ..parent.X` are RELATIVE IMPORTS, so `Use` followed by `Dot` is the
        // statement form, not a field access on a variable named `use`. Including
        // it broke every relative import in the tree (200 `^use \.` lines under
        // `src/`) with `Unexpected token: expected identifier, found LBrace`, which
        // took `bin/simple test` down entirely — the runner's module graph reaches
        // `src/compiler/70.backend/backend/vhdl_backend.spl`, which has 9 of them.
        // `use = x` / `use.field` (assignment/field on a variable named `use`) still
        // work via the Assign half below. `export`/`mod` have no `.`-leading form
        // in the tree (0 occurrences each), but they are harmless here and are left
        // as they were.
        let soft_kw_stmt_as_ident = (matches!(
            &self.current.kind,
            TokenKind::Skip
                | TokenKind::Bind
                | TokenKind::On
                | TokenKind::With
                | TokenKind::Export
                | TokenKind::Requires
                | TokenKind::Auto
                | TokenKind::Mod
                | TokenKind::Examples
                | TokenKind::AndThen
                // A proof statement is `assume <cond>` / `admit <cond>`; it can
                // never be followed by `=` or `.`, so those shapes mean the
                // name is being used as an lvalue (`admit = admit * 10`).
                // Bug: doc/08_tracking/bug/
                // admit_is_a_hard_keyword_unusable_as_identifier_2026-08-21.md
                | TokenKind::Assume
                | TokenKind::Admit
        ) && (self.peek_is(&TokenKind::Assign) || self.peek_is(&TokenKind::Dot)))
            || (matches!(&self.current.kind, TokenKind::Use) && self.peek_is(&TokenKind::Assign));
        // `skip` alone and `skip:` are the statement. An operator after it means a
        // variable: `skip + 1`, `skip += 1`, `skip < n`.
        let is_skip_operand = matches!(&self.current.kind, TokenKind::Skip)
            && matches!(
                self.peek_next().kind,
                TokenKind::Plus
                    | TokenKind::Minus
                    | TokenKind::Star
                    | TokenKind::Slash
                    | TokenKind::Percent
                    | TokenKind::PlusAssign
                    | TokenKind::MinusAssign
                    | TokenKind::StarAssign
                    | TokenKind::SlashAssign
                    | TokenKind::PercentAssign
                    | TokenKind::Eq
                    | TokenKind::NotEq
                    | TokenKind::Lt
                    | TokenKind::Gt
                    | TokenKind::LtEq
                    | TokenKind::GtEq
                    | TokenKind::And
                    | TokenKind::Or
                    | TokenKind::As
                    | TokenKind::DoubleQuestion
            );
        // With a binding named `skip` in scope only `skip:` is the statement.
        let is_skip_operand =
            is_skip_operand || (self.skip_is_name && self.check(&TokenKind::Skip) && !self.peek_is(&TokenKind::Colon));
        // `common` keyword: only treat as `common use` when followed by `use`.
        // Otherwise it's used as a variable name (e.g., `common.push(x)`).
        let is_common_use = matches!(&self.current.kind, TokenKind::Common) && self.peek_is(&TokenKind::Use);
        // `lazy` keyword: treat `lazy val` / `lazy var` as lazy declaration,
        // otherwise treat as identifier expression (e.g., lazy = false, lazy.field)
        let is_lazy_decl = matches!(&self.current.kind, TokenKind::Lazy)
            && (self.peek_is(&TokenKind::Val) || self.peek_is(&TokenKind::Var));
        // `mock` keyword: only treat as mock declaration when followed by identifier
        // (mock Name implements Trait:). Otherwise treat as expression (mock.field, etc.)
        let is_mock_decl = matches!(&self.current.kind, TokenKind::Mock)
            && matches!(self.peek_next().kind, TokenKind::Identifier { .. });
        // `mut` / `shared` / `ghost` are declaration prefixes ONLY when the
        // `let` they prefix actually follows: `parse_mut_let`, `parse_shared_let`
        // and `parse_ghost_let` all `expect(&TokenKind::Let)` as their second
        // token, so the declaration form is always exactly this two-token prefix.
        // Routing here unconditionally meant a statement like `ghost.set(k, v)`
        // or `shared = x` (using a variable named `ghost`/`shared`, which
        // expression position already accepts) died with the misleading
        // `expected Let, found Dot`. Same disambiguation pattern as `lazy`,
        // `common`, `mock` and `literal`.
        let is_prefixed_let_decl = matches!(
            &self.current.kind,
            TokenKind::Mut | TokenKind::Shared | TokenKind::Ghost
        ) && self.peek_is(&TokenKind::Let);
        let is_inject_graph_decl = matches!(&self.current.kind, TokenKind::Identifier { name, .. } if name == "inject")
            && matches!(self.peek_next().kind, TokenKind::Identifier { .. });
        let is_capability_policy_decl = matches!(&self.current.kind, TokenKind::Identifier { name, .. } if name == "capability")
            && matches!(self.peek_next().kind, TokenKind::Identifier { .. });
        let is_resource_decl = matches!(&self.current.kind, TokenKind::Identifier { name, .. } if name == "resource")
            && matches!(self.peek_next().kind, TokenKind::Identifier { .. });
        // `sandbox Name:` / `ui_policy Name:` declarations; any other use of
        // those identifiers is an ordinary expression/assignment.
        let is_named_policy_decl = matches!(&self.current.kind, TokenKind::Identifier { name, .. } if name == "sandbox" || name == "ui_policy")
            && matches!(self.peek_next().kind, TokenKind::Identifier { .. })
            && matches!(self.peek_nth(2).kind, TokenKind::Colon);
        match &self.current.kind {
            // Route @ and legacy #[...] to attributed_item.
            TokenKind::At | TokenKind::Hash => self.parse_attributed_item_with_doc(doc_comment),
            TokenKind::Async => {
                // `async fn` — route through the async parser so the
                // Effect::Async marker is recorded. Parsing as a regular
                // function here dropped the effect, so interpreted no-await
                // async calls returned their raw body value instead of a
                // ready future (no_await_future_behavior_spec).
                self.parse_async_function_with_doc(doc_comment)
            }
            TokenKind::Fn => {
                // Disambiguate: fn name(...) is function definition,
                // fn(...) is lambda or function call (expression statement)
                let next = self.peek_next();
                if matches!(next.kind, TokenKind::LParen) {
                    // fn( — could be lambda or call to variable named 'fn'
                    // Treat as expression statement (parse_primary handles fn( disambiguation)
                    self.parse_expression_or_assignment()
                } else if matches!(next.kind, TokenKind::Identifier { .. }) {
                    // fn name — function definition
                    self.parse_function_with_doc(doc_comment)
                } else {
                    // fn followed by something else — try as function definition first
                    self.parse_function_with_doc(doc_comment)
                }
            }
            TokenKind::Kernel | TokenKind::Gen if is_gen_or_kernel_decl => self.parse_function_with_doc(doc_comment),
            TokenKind::Me if is_me_method_decl => self.parse_function_with_doc(doc_comment),
            TokenKind::Sync => self.parse_sync_function_with_doc(doc_comment),
            TokenKind::Struct => self.parse_struct_with_doc(doc_comment),
            TokenKind::Class => self.parse_class_with_doc(doc_comment),
            TokenKind::Enum => self.parse_enum_with_doc(doc_comment),
            TokenKind::Union => self.parse_union_with_doc(doc_comment),
            TokenKind::Trait => self.parse_trait_with_doc(doc_comment),
            TokenKind::Mixin => self.parse_mixin(),
            // Domain-specific block declarations (FR-COMPILER-005).
            // These tokens are only emitted when the domain word is NOT followed
            // immediately by `{`; the `kind{payload}` form is already consumed
            // as CustomBlock by the lexer before keyword matching runs.
            TokenKind::Schema => self.parse_schema_block(),
            TokenKind::Style => self.parse_style_block(),
            TokenKind::Ui => self.parse_ui_block(),
            TokenKind::Music => self.parse_music_block(),
            TokenKind::Bim => self.parse_bim_block(),
            TokenKind::City => self.parse_city_block(),
            TokenKind::Cad => self.parse_cad_block(),
            TokenKind::Rtl => self.parse_rtl_block(),
            TokenKind::Impl => self.parse_impl(),
            TokenKind::Actor => self.parse_actor(),
            TokenKind::Pub => {
                self.advance();
                self.parse_pub_item_with_doc(doc_comment)
            }
            TokenKind::Mut if is_prefixed_let_decl => self.parse_mut_let(), // Legacy: mut let
            TokenKind::Let => self.parse_let(),                             // Legacy: let
            TokenKind::Val => self.parse_val(),                             // New: val (immutable)
            TokenKind::Var => self.parse_var(),                             // New: var (mutable)
            TokenKind::Const => self.parse_const(),
            TokenKind::Static => self.parse_static(),
            TokenKind::Shared if is_prefixed_let_decl => self.parse_shared_let(),
            TokenKind::Ghost if is_prefixed_let_decl => self.parse_ghost_let(),
            TokenKind::Alias => {
                // Check if this is a class alias (alias NewName = OldName) or identifier usage
                // Class alias names must be PascalCase (start with uppercase)
                let next = self.peek_next();

                // Check if next token is an uppercase identifier (class alias pattern)
                if let TokenKind::Identifier { name, .. } = &next.kind {
                    if name.chars().next().is_some_and(|c| c.is_uppercase()) {
                        // PascalCase identifier after 'alias' - treat as class alias
                        self.parse_class_alias()
                    } else {
                        // lowercase identifier after 'alias' - treat as expression
                        self.parse_expression_or_assignment()
                    }
                } else {
                    // Not followed by identifier - treat 'alias' as expression
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Type => {
                // Check if this is a type alias (type Name = ...) or expression (expect type to eq)
                // Simple heuristic: type alias names are PascalCase (start with uppercase)
                // Expression context uses lowercase like "expect type to eq"
                let next = self.peek_next();

                // Check if next token is an uppercase identifier (type alias pattern)
                if let TokenKind::Identifier { name, .. } = &next.kind {
                    if name.chars().next().is_some_and(|c| c.is_uppercase()) {
                        // PascalCase identifier after 'type' - treat as type alias
                        self.parse_type_alias()
                    } else {
                        // lowercase identifier after 'type' - treat as expression
                        self.parse_expression_or_assignment()
                    }
                } else {
                    // Not followed by identifier - treat 'type' as expression
                    self.parse_expression_or_assignment()
                }
            }
            // Low-level features - disambiguate keyword vs identifier usage
            TokenKind::Asm => {
                // asm { ... }, legacy asm(...), or asm match: ... -> inline assembly
                // asm volatile { ... } or legacy asm volatile(...) -> volatile inline assembly
                // asm = ... or asm.method() -> expression (variable named 'asm')
                let next = self.peek_next();
                if matches!(
                    next.kind,
                    TokenKind::Colon
                        | TokenKind::LBrace
                        | TokenKind::LParen
                        | TokenKind::Match
                        | TokenKind::String(_)
                        | TokenKind::FString(_)
                        | TokenKind::RawString(_)
                        | TokenKind::CharLit(_)
                        | TokenKind::TypedString(_, _)
                        | TokenKind::TypedRawString(_, _)
                ) || matches!(&next.kind, TokenKind::Identifier { name, .. } if name == "volatile")
                {
                    self.parse_asm()
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Bitfield => {
                // bitfield Name...: -> bitfield definition
                // bitfield as identifier (import path, variable) -> expression
                let next = self.peek_next();
                if matches!(&next.kind, TokenKind::Identifier { name, .. } if name.chars().next().is_some_and(|c| c.is_uppercase()))
                {
                    self.parse_bitfield()
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Newtype => {
                // newtype Name = ... -> newtype definition
                // newtype as identifier -> expression
                let next = self.peek_next();
                if matches!(&next.kind, TokenKind::Identifier { name, .. } if name.chars().next().is_some_and(|c| c.is_uppercase()))
                {
                    self.parse_newtype()
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Extend => {
                // extend TypeName: -> extension block
                // extend as identifier (method call, import, etc.) -> expression
                let next = self.peek_next();
                if matches!(&next.kind, TokenKind::Identifier { name, .. } if name.chars().next().is_some_and(|c| c.is_uppercase()))
                {
                    self.parse_extend()
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Comptime => {
                // comptime val ... or comptime fn ... -> compile-time marker
                // comptime as identifier -> expression
                let next = self.peek_next();
                if matches!(next.kind, TokenKind::Val | TokenKind::Fn) {
                    self.parse_comptime_val()
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Lazy if is_lazy_decl => {
                // lazy val name = expr or lazy var name = expr
                self.advance(); // consume 'lazy'
                if self.check(&TokenKind::Val) {
                    self.parse_val() // parse as val (the lazy modifier is ignored in bootstrap)
                } else {
                    self.parse_var() // parse as var
                }
            }
            // `unit`/`newunit` declarations are always `unit <Name> ...`, so the
            // declaration parser is entered only when an identifier directly
            // follows. Every other statement starting with `unit` — `unit = x`,
            // `unit == x`, `unit + 1`, `unit(...)`, `unit.f`, `unit[i]`, a bare
            // `unit` expression — is an expression statement using a variable
            // named `unit` (expression position already reads it via
            // `parse_keyword_identifier("unit")`). The previous allow-list
            // routed only assignment ops, `.` and `[` to the expression path,
            // so `unit == x` fell into parse_unit() and died with
            // `expected identifier, found Eq`.
            TokenKind::Unit => {
                if matches!(self.peek_next().kind, TokenKind::Identifier { .. }) {
                    self.parse_unit()
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::HandlePool => self.parse_handle_pool(),
            TokenKind::Extern => self.parse_extern(),
            TokenKind::Macro => self.parse_macro_def(),
            // Disambiguate: `literal fn _suffix ...` (a literal-function
            // declaration) vs `literal` used as an ordinary identifier.
            // `parse_literal_function` immediately `expect`s `Fn` after
            // `literal`, so the declaration form is always exactly this
            // two-token prefix. Routing here unconditionally meant a statement
            // like `literal = 2` (reassigning a variable named `literal`, which
            // expression position ALREADY accepts via
            // `parse_keyword_identifier("literal")`) died with the misleading
            // `expected Fn, found Assign` — a diagnostic that never names the
            // keyword collision. Same disambiguation pattern as `from` below.
            // (Checked in the arm body, not a guard: the match borrows
            // `&self.current.kind` and `peek_next` needs `&mut self`.)
            TokenKind::Literal => {
                if self.peek_next().kind == TokenKind::Fn {
                    self.parse_literal_function()
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            // Module system (Features #104-111)
            TokenKind::Use if soft_kw_stmt_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Use => self.parse_use(),
            TokenKind::Import => self.parse_import(), // alias for use
            TokenKind::From => {
                // Disambiguate: 'from module import ...' vs 'from' as identifier
                // Only route to parse_from_import when followed by a valid module name.
                // NOTE: Do NOT include String/FString here — that would catch
                // `import X from "path"` where `from` appears after the import target.
                let next = self.peek_next();
                if matches!(
                    next.kind,
                    TokenKind::Identifier { .. }
                    | TokenKind::Match  // used as module name in lz77/match.spl
                    | TokenKind::Mod    // used as module name in failsafe/__init__.spl
                    | TokenKind::Shared // used as module root in shared/contracts.spl
                    | TokenKind::Dot // from .module import (relative import)
                    | TokenKind::DoubleDot // from ..pkg import (parent-relative import)
                    | TokenKind::Ellipsis // from ...pkg import (grandparent-relative import)
                ) {
                    self.parse_from_import() // Python-style: from module import {...}
                } else {
                    // Not followed by module name - treat 'from' as expression
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Mod if soft_kw_stmt_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Mod => self.parse_mod(Visibility::Private, vec![]),
            TokenKind::Common if is_common_use => self.parse_common_use(),
            TokenKind::Common => self.parse_expression_or_assignment(),
            TokenKind::Export if soft_kw_stmt_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Export => self.parse_export_use(),
            TokenKind::StructuredExport => self.parse_structured_export(),
            TokenKind::Auto if soft_kw_stmt_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Auto => self.parse_auto_import(),
            TokenKind::Requires if soft_kw_stmt_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Requires => self.parse_requires_capabilities(),
            // AOP & Unified Predicates (#1000-1050)
            TokenKind::On if soft_kw_stmt_as_ident => self.parse_expression_or_assignment(),
            TokenKind::On => self.parse_aop_advice().map(Node::AopAdvice),
            TokenKind::Identifier { .. } if is_inject_graph_decl => self.parse_inject_graph().map(Node::InjectGraph),
            // `security` is contextual: a declaration only for `security:`,
            // `security <name>:` or `security gate ...`; anything else
            // (`security.x = v`, `security = s`, `security(...)`) is an
            // ordinary expression/assignment.
            // Module-level package/export/layer directives matching the
            // pure-Simple frontend (`enum_module_body.spl`):
            // `friend <pkg.path>`, `internal_export <name>`, `layer <name> [uses ..]`.
            // Keeps the word usable as an ordinary variable/call identifier
            // unless followed by a directive target.
            TokenKind::Identifier { name, .. } if name == "friend" => {
                if matches!(self.peek_next().kind, TokenKind::Identifier { .. }) {
                    self.parse_friend_decl()
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Identifier { name, .. } if name == "internal_export" => {
                if matches!(self.peek_next().kind, TokenKind::Identifier { .. } | TokenKind::LBrace) {
                    self.parse_internal_export_decl()
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Identifier { name, .. } if name == "layer" => {
                if matches!(self.peek_next().kind, TokenKind::Identifier { .. }) {
                    self.parse_layer_decl()
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Identifier { name, .. } if name == "security" => {
                let next = self.peek_next();
                match &next.kind {
                    TokenKind::Identifier { name, .. } if name == "gate" => {
                        self.parse_top_level_security_gate().map(Node::SecurityGate)
                    }
                    TokenKind::Colon => self.parse_security_policy().map(Node::SecurityPolicy),
                    TokenKind::Identifier { .. }
                        if matches!(self.peek_nth(2).kind, TokenKind::Colon) =>
                    {
                        self.parse_security_policy().map(Node::SecurityPolicy)
                    }
                    _ => self.parse_expression_or_assignment(),
                }
            }
            // `resource Name` (soft keyword): bare form is rejected inside
            // parse_resource_decl because `@sffi(prefix: ...)` is required.
            TokenKind::Identifier { .. } if is_resource_decl => self.parse_resource_decl(Vec::new(), Visibility::Private),
            // `sandbox` / `ui_policy` are contextual too: declaration only for
            // `<kw> <Name>:`.
            TokenKind::Identifier { name, .. }
                if name == "sandbox" && is_named_policy_decl =>
            {
                self.parse_sandbox_policy().map(Node::SandboxPolicy)
            }
            TokenKind::Identifier { name, .. }
                if name == "ui_policy" && is_named_policy_decl =>
            {
                self.parse_ui_policy().map(Node::UiPolicy)
            }
            TokenKind::Identifier { .. } if is_capability_policy_decl => {
                self.parse_capability_policy().map(Node::CapabilityPolicy)
            }
            // `bind` is bindable as a variable too: `bind = ...` / `bind.field`
            // is a use of that variable, not a DI/interface binding.
            TokenKind::Bind if soft_kw_stmt_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Bind => {
                // Disambiguate between:
                // - DI binding: `bind on pc{...} -> Impl`
                // - Interface binding: `bind [static|dyn] Interface = ImplType`
                let next = self.peek_next();
                if matches!(next.kind, TokenKind::On) {
                    self.parse_di_binding().map(Node::DiBinding)
                } else {
                    self.parse_interface_binding()
                }
            }
            TokenKind::Forbid | TokenKind::Allow => self.parse_arch_rule().map(Node::ArchitectureRule),
            TokenKind::Mock if is_mock_decl => self.parse_mock_decl().map(Node::MockDecl),
            TokenKind::Mock => self.parse_expression_or_assignment(),
            TokenKind::If => self.in_if_scope(Self::parse_if),
            TokenKind::IfSuspend => self.in_if_scope(Self::parse_if_suspend),
            TokenKind::Match if is_match_stmt => self.parse_match_stmt(),
            TokenKind::MatchSuspend => self.parse_match_suspend(),
            TokenKind::Label(_) => self.parse_labeled_loop(),
            TokenKind::For => self.in_name_scope(|p| p.parse_for_with_label(None)),
            TokenKind::ForSuspend => self.parse_for_suspend(),
            TokenKind::While => self.in_name_scope(|p| p.parse_while_with_label(None)),
            TokenKind::WhileSuspend => self.parse_while_suspend(),
            TokenKind::Loop => self.parse_loop_with_label(None),
            TokenKind::Return if is_return_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Break if is_break_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Continue if is_continue_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Return => self.parse_return(),
            TokenKind::Break => self.parse_break(),
            TokenKind::Continue => self.parse_continue(),
            TokenKind::Pass => self.parse_pass(),
            TokenKind::Skip if soft_kw_stmt_as_ident || is_skip_operand => self.parse_expression_or_assignment(),
            TokenKind::Skip => self.parse_skip(),
            TokenKind::Defer => self.parse_defer(),
            TokenKind::Errdefer => self.parse_errdefer(),
            TokenKind::Assert => self.parse_assert(),
            TokenKind::Assume | TokenKind::Admit if soft_kw_stmt_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Assume => self.parse_assume(),
            TokenKind::Admit => self.parse_admit(),
            // "calc" is parsed contextually - not a reserved keyword
            TokenKind::Identifier { name, .. } if name == "calc" => {
                // Check if followed by colon - if so, it's a calc statement
                let next = self.peek_next();
                if matches!(next.kind, TokenKind::Colon) {
                    self.parse_calc()
                } else {
                    // Just an identifier named "calc" - parse as expression
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Context => {
                // Check if this is a context statement (context expr:) or function call (context(...)) or BDD DSL (context "string":)
                let next = self.peek_next();

                // Comparison operators continue the identifier expression,
                // including an implicit function tail such as `context != ""`.
                // A DSL receiver still begins after `context` (e.g. `active:`).
                if matches!(
                    &next.kind,
                    TokenKind::Eq
                        | TokenKind::NotEq
                        | TokenKind::Lt
                        | TokenKind::Gt
                        | TokenKind::LtEq
                        | TokenKind::GtEq
                        | TokenKind::Assign
                        | TokenKind::PlusAssign
                        | TokenKind::MinusAssign
                        | TokenKind::StarAssign
                        | TokenKind::SlashAssign
                        | TokenKind::Plus
                        | TokenKind::Star
                        | TokenKind::Slash
                        | TokenKind::Percent
                        | TokenKind::And
                        | TokenKind::Or
                        | TokenKind::Dot
                        | TokenKind::LParen
                        | TokenKind::String(_)
                        | TokenKind::RawString(_)
                        | TokenKind::FString(_)
                        // A bare `context` at a line, block, or file boundary
                        // is an identifier, not a context DSL header.
                        | TokenKind::Newline
                        | TokenKind::Dedent
                        | TokenKind::Eof
                ) {
                    self.parse_expression_or_assignment()
                } else {
                    self.parse_context()
                }
            }
            TokenKind::With if soft_kw_stmt_as_ident => self.parse_expression_or_assignment(),
            TokenKind::With => self.parse_with(),
            // Lean 4 verification blocks
            // Note: lean{...} (no space) is handled as CustomBlock by lexer
            TokenKind::CustomBlock { kind, .. } if kind == "lean" => self.parse_lean_custom_block_as_node(),
            // lean import "..." and lean hint: "..." need contextual check since "lean" is also a valid identifier
            TokenKind::Identifier { name, .. } if name == "lean" => {
                // Check if this is "lean import" or "lean hint" - if so, parse as lean block/hint
                let next = self.peek_next();
                if matches!(next.kind, TokenKind::Import) {
                    self.parse_lean_import_block()
                } else if matches!(&next.kind, TokenKind::Identifier { name, .. } if name == "hint") {
                    // VER-020: Parse lean hint: "tactic"
                    self.parse_lean_hint()
                } else {
                    // Just an identifier named "lean" - parse as expression
                    self.parse_expression_or_assignment()
                }
            }
            // Gherkin-style system test DSL (Features #606-610)
            TokenKind::Feature => self.parse_feature(),
            TokenKind::Scenario => self.parse_scenario(),
            TokenKind::Examples => {
                // Check if this is an expression/assignment vs a Gherkin examples block
                // Gherkin examples: `examples name:` - followed by identifier then colon
                // Expression uses: assignment, method call, index, return value
                if self.peek_is(&TokenKind::Assign)
                    || self.peek_is(&TokenKind::Dot)
                    || self.peek_is(&TokenKind::LBracket)
                    || self.peek_is(&TokenKind::LParen)
                    || self.peek_is(&TokenKind::Newline)
                    || self.peek_is(&TokenKind::Dedent)
                {
                    self.parse_expression_or_assignment()
                } else {
                    self.parse_examples()
                }
            }
            TokenKind::AndThen if soft_kw_stmt_as_ident => self.parse_expression_or_assignment(),
            TokenKind::Given | TokenKind::Then | TokenKind::AndThen => self.parse_step_ref_as_node(),
            TokenKind::When => {
                // Disambiguate `when COND:` (conditional compilation) from `when "step":` (BDD/Gherkin)
                // If followed by an identifier (not a string), treat as conditional compilation
                let next = self.peek_next();
                if matches!(next.kind, TokenKind::Identifier { .. } | TokenKind::Not) {
                    self.parse_when_block()
                } else {
                    self.parse_step_ref_as_node()
                }
            }
            // Wildcard suspension: _ ~= expr (discard awaited result)
            TokenKind::Underscore => self.parse_wildcard_suspend(),
            // `module name:` is an alias for `mod name:` (inline module block)
            TokenKind::Identifier { name, .. } if name == "module" => {
                // Check if followed by an identifier (module name) - if so, treat like mod
                let next = self.peek_next();
                if matches!(next.kind, TokenKind::Identifier { .. }) {
                    // Replace 'module' identifier with Mod keyword behavior
                    self.advance(); // consume 'module' identifier
                                    // Now parse the rest like `mod name: ...` but without expecting 'mod' keyword
                    let start_span = self.previous.span;
                    let mod_name = self.expect_identifier()?;
                    let body = if self.check(&TokenKind::Colon) {
                        self.advance();
                        self.expect(&TokenKind::Newline)?;
                        self.expect(&TokenKind::Indent)?;
                        let mut items = Vec::new();
                        while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
                            while self.check(&TokenKind::Newline) {
                                self.advance();
                            }
                            if self.check(&TokenKind::Dedent) {
                                break;
                            }
                            items.push(self.parse_item()?);
                        }
                        if self.check(&TokenKind::Dedent) {
                            self.advance();
                        }
                        Some(items)
                    } else {
                        None
                    };
                    Ok(Node::ModDecl(crate::ast::ModDecl {
                        span: crate::token::Span::new(
                            start_span.start,
                            self.previous.span.end,
                            start_span.line,
                            start_span.column,
                        ),
                        name: mod_name,
                        visibility: crate::ast::Visibility::Private,
                        attributes: vec![],
                        body,
                    }))
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            // pass_do_nothing, pass_dn, pass_todo, todo — lexed as identifiers but are
            // semantic keywords meaning "no-op / not yet implemented".  Handle them
            // as Pass statements so they don't cause "expected expression, found Indent".
            TokenKind::Identifier { ref name, .. } if name == "danger" || name == "unsafe" => {
                if self.peek_is(&TokenKind::Colon) {
                    self.advance();
                    self.expect(&TokenKind::Colon)?;
                    let block = self.parse_block()?;
                    Ok(Node::Expression(Expr::UnsafeBlock(block.statements, vec![])))
                } else if self.peek_is(&TokenKind::LParen) && self.unsafe_block_header_is_valid() {
                    // Capability-scoped form at STATEMENT position:
                    // `unsafe(capabilities: [ffi]):`. Delegate to the single
                    // expression-position implementation so the header is
                    // consumed exactly once. Parsing the header here with
                    // `parse_expression()` would re-enter that same rule and
                    // swallow the block's colon, breaking statement position.
                    Ok(Node::Expression(self.parse_unsafe_block_primary()?))
                } else if self.peek_is(&TokenKind::LParen) {
                    // Capability-scoped form:
                    // `unsafe(capabilities: [ffi, raw_ptr]): ...`
                    //
                    // Legacy call-shaped header fallback. The validated
                    // capability-scoped form above preserves capability names;
                    // this branch stays capability-empty and therefore cannot
                    // grant FFI authority accidentally.
                    // A named header still requires a colon. An ordinary
                    // contextual call can end at a statement boundary.
                    let named_header = matches!(&self.peek_nth(2).kind,
                        TokenKind::Identifier { name, .. } if name == "reason" || name == "capabilities")
                        && self.peek_nth(3).kind == TokenKind::Colon;
                    let call = self.parse_expression()?;
                    if !named_header && !self.check(&TokenKind::Colon) {
                        return Ok(Node::Expression(call));
                    }
                    self.expect(&TokenKind::Colon)?;
                    let block = self.parse_block()?;
                    Ok(Node::Expression(Expr::UnsafeBlock(block.statements, vec![])))
                } else {
                    self.parse_expression_or_assignment()
                }
            }
            TokenKind::Identifier { ref name, .. }
                if name == "pass_dn" || name == "pass_do_nothing" || name == "pass_todo" || name == "todo" =>
            {
                let start_span = self.current.span;
                self.advance();
                // Optional parenthesised rationale arguments.
                if self.check(&TokenKind::LParen) {
                    self.advance();
                    while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
                        let _ = self.parse_expression();
                        if self.check(&TokenKind::Comma) {
                            self.advance();
                        } else {
                            break;
                        }
                    }
                    if self.check(&TokenKind::RParen) {
                        self.advance();
                    }
                }
                Ok(Node::Pass(PassStmt {
                    span: Span::new(
                        start_span.start,
                        self.previous.span.end,
                        start_span.line,
                        start_span.column,
                    ),
                }))
            }
            // Note: Implicit val/var (`name = expr`) is experimental/future.
            // Currently disabled because it conflicts with assignment syntax.
            // When enabled, it needs scope analysis to distinguish new bindings from reassignment.
            // The parse_implicit_val() method exists in var_decl.rs for future use.
            _ => self.parse_expression_or_assignment(),
        }
    }

    pub(crate) fn parse_block(&mut self) -> Result<Block, ParseError> {
        // Expect NEWLINE then INDENT
        self.expect(&TokenKind::Newline)?;
        self.parse_block_after_newline()
    }

    /// Parse a condition's block body (`if`/`elif`/`else if`/`while`/`for`/
    /// match subject/match-arm-guard bodies), reconciling any pending
    /// pseudo-INDENT DEDENT(s) left by the condition's own multi-line
    /// operator-continuation. A single "drain before Indent" or "drain after
    /// the block" strategy alone only covers one of the two possible token
    /// shapes (deep vs. shallow continuation column) — see
    /// `drain_available_deferred_dedents` in `parser_helpers.rs` and
    /// doc/08_tracking/bug/
    /// seed_elif_while_condition_continuation_indent_ambiguity_2026-07-31.md
    /// for the full mechanism. Draining at both points is safe: whichever
    /// point doesn't have a real DEDENT waiting is simply a no-op there.
    ///
    /// Equal-column headers are handled explicitly rather than through
    /// `parse_block_after_newline`'s flat-body path. When the condition's
    /// continuation line sits at the body's column the lexer emits no fresh
    /// `Indent` — the continuation's pseudo-INDENT IS the block's own INDENT —
    /// so the body looks exactly like a "flat body", and the flat-body path
    /// parses only ONE statement. Every further statement of a genuinely
    /// indented body then leaks out to the enclosing block and the surplus
    /// deferred DEDENT desynchronises the rest of the file. `while`/`for`/
    /// `match` already special-case this shape in their own header parsers
    /// (`header_continuation_is_equal_column` /
    /// `header_continuation_dedents_to_reconcile` in `parser_helpers.rs`);
    /// `if`/`elif` reach it through here, so the same reconciliation lives
    /// here. See doc/08_tracking/bug/
    /// parser_while_continuation_swallows_following_declarations_2026-08-01.md.
    pub(crate) fn parse_condition_block(&mut self) -> Result<Block, ParseError> {
        // Conditionals (`if`/`elif`/`else`/`while`/`for`) forbid an empty body:
        // Simple has `pass` for a deliberate no-op, and the pure-Simple front
        // end has always rejected a bodyless header. Match-arm bodies reach the
        // same code through `parse_inline_or_block`, which passes `true`.
        self.parse_condition_block_allowing_empty(false)
    }

    pub(crate) fn parse_condition_block_allowing_empty(&mut self, allow_empty_body: bool) -> Result<Block, ParseError> {
        self.expect(&TokenKind::Newline)?;

        // Deep shape: the compensating DEDENT(s) appear right here, before
        // the block's own Indent.
        self.drain_available_deferred_dedents();
        let deferred_before = self.deferred_dedent_count;
        self.deferred_dedent_count = 0;

        // Equal-column shape: no fresh `Indent` because the continuation's
        // pseudo-INDENT already opened this block. `parse_block_body` does not
        // require the `Indent` to have been physically consumed — it just loops
        // until `Dedent` — so the body parses in full, and the `Dedent` it eats
        // as the terminator IS the pseudo-INDENT's compensating one (hence the
        // `saturating_sub(1)` inside `header_continuation_dedents_to_reconcile`).
        let equal_column = self.header_continuation_is_equal_column(deferred_before);
        let block = if equal_column {
            self.parse_block_body()?
        } else {
            self.parse_block_after_newline_allowing_empty(allow_empty_body)?
        };

        // Shallow shape: the compensating DEDENT(s) don't appear until after
        // the whole block body, alongside the block's own terminating DEDENT.
        let deferred = self.header_continuation_dedents_to_reconcile(deferred_before, equal_column);
        self.consume_dedents_for_method_chain(deferred);

        Ok(block)
    }

    /// Parse a block body assuming the leading NEWLINE has already been
    /// consumed by the caller (shared by `parse_block` and
    /// `parse_condition_block`).
    fn parse_block_after_newline(&mut self) -> Result<Block, ParseError> {
        self.parse_block_after_newline_allowing_empty(true)
    }

    /// `allow_empty_body` gates the "empty body before Dedent/Eof" arm below.
    /// That arm exists for `case nil:` match arms (reached via `parse_block`,
    /// which passes `true`). It used to leak into `if`/`elif`/`else`/`while`/
    /// `for` through `parse_condition_block`, so a BODYLESS `if cond:` whose
    /// next line dedents was silently accepted as a no-op — while the
    /// pure-Simple front end rejected the same source. Conditionals now pass
    /// `false` and get a parse error; Simple has `pass` for a deliberate no-op.
    /// See doc/08_tracking/bug/
    /// seed_accepts_bodyless_if_native_build_rejects_2026-08-22.md
    fn parse_block_after_newline_allowing_empty(&mut self, allow_empty_body: bool) -> Result<Block, ParseError> {
        // Simple supports "flat body" pattern where block body appears on the
        // next line at the SAME indentation level (no indent token):
        //   if cond:
        //   return val          # <-- same indent as `if`
        //
        // Handle by checking if next token is a valid statement-start token
        // instead of an Indent. If so, parse a single-statement body.
        if !self.check(&TokenKind::Indent) {
            // Line of the header's terminating Newline (already consumed by
            // the caller). A flat body is only legal on the very next line:
            // comment-only / blank lines emit no Indent, so a sibling
            // statement after them must NOT be taken as the body. See
            // doc/08_tracking/bug/
            // comment_only_block_swallows_next_statement_2026-10-04.md
            let header_line = self.previous.span.line;

            // Skip blank lines before checking
            while self.check(&TokenKind::Newline) {
                self.advance();
            }

            let flat_body_adjacent = self.current.span.line <= header_line + 1;

            if flat_body_adjacent && self.is_statement_start() {
                let start_span = self.current.span;
                let stmt = self.parse_item()?;
                let mut statements = vec![stmt];
                statements.append(&mut self.pending_statements);
                return Ok(Block {
                    span: Span::new(
                        start_span.start,
                        self.previous.span.end,
                        start_span.line,
                        start_span.column,
                    ),
                    statements,
                });
            }

            // Empty body: `case nil:` followed by dedent or another case
            if allow_empty_body && (self.check(&TokenKind::Dedent) || self.check(&TokenKind::Eof)) {
                let span = self.current.span;
                return Ok(Block {
                    span,
                    statements: vec![],
                });
            }

            // Fall through to expect Indent (will produce error)
        }

        self.expect(&TokenKind::Indent)?;

        // Handle empty block: Indent immediately followed by Dedent
        if self.check(&TokenKind::Dedent) {
            let span = self.current.span;
            self.advance(); // consume Dedent
            return Ok(Block {
                span,
                statements: vec![],
            });
        }

        self.parse_block_body()
    }

    /// Check if the current token can start a statement.
    /// Used to detect "flat body" patterns (body at same indentation after colon).
    pub(crate) fn is_statement_start(&self) -> bool {
        matches!(
            self.current.kind,
            TokenKind::Return
                | TokenKind::Break
                | TokenKind::Continue
                | TokenKind::If
                | TokenKind::For
                | TokenKind::While
                | TokenKind::Match
                | TokenKind::Loop
                | TokenKind::Pass
                | TokenKind::Val
                | TokenKind::Var
                | TokenKind::Fn
                | TokenKind::Me
                | TokenKind::Defer
                | TokenKind::Errdefer
                | TokenKind::Assert
                | TokenKind::Assume
                | TokenKind::Use
                | TokenKind::Import
                | TokenKind::Export
                | TokenKind::Requires
                | TokenKind::Auto
                | TokenKind::Mod
                | TokenKind::Examples
                | TokenKind::AndThen
                | TokenKind::Identifier { .. }
                // `self` and `_` start a statement just as an identifier does
                // (`self.slots[i].state = X`, `_ = f()`), but were missing from
                // this list. Both callers ask "can a statement start here?":
                // `parse_block_after_newline` (flat-body shape) and
                // `header_continuation_is_equal_column`. The second is what made
                // this visible: an `if`/`while` whose condition used a
                // multi-line operator continuation at the SAME column as the
                // body emits no fresh Indent for the body, so the parser must
                // recognise the body's first token as a statement start. With
                // `self` missing it fell through to `expect(Indent)` and failed
                // with "expected Indent, found Self_" — the exact error in
                // src/os/kernel/loader/authenticated_fs_exec_submission_service_v1.spl.
                // Item 23 of doc/08_tracking/bug/
                // unit_sweep_language_and_interpreter_gaps_2026-08-26.md.
                | TokenKind::Self_
                | TokenKind::Underscore
                // Literal-expression body starts (`"completion_" + field[0]`,
                // `1 + 2`, `[a, b]`, ...): a block body's first statement is
                // frequently a bare expression statement, and the same "self
                // was missing" gap applies to every literal/expression-start
                // token kind, not just identifiers and `self`. Found via
                // `riscv_scalar_csr_owner.spl`'s equal-column
                // `if <multi-line cond>:\n    "completion_" + field[0]`
                // shape, which fell through to `expect(Indent)` and failed
                // with "expected Indent, found FString(...)" even after the
                // `self`/`_` fix above. See doc/08_tracking/bug/
                // backslash_lambda_multiline_inline_body_dedent_2026-08-28.md.
                | TokenKind::Integer(_)
                | TokenKind::Float(_)
                | TokenKind::TypedInteger(_, _)
                | TokenKind::TypedFloat(_, _)
                | TokenKind::String(_)
                | TokenKind::FString(_)
                | TokenKind::RawString(_)
                | TokenKind::CharLit(_)
                | TokenKind::TypedString(_, _)
                | TokenKind::TypedRawString(_, _)
                | TokenKind::Bool(_)
                | TokenKind::Nil
                | TokenKind::LParen
                | TokenKind::LBracket
                | TokenKind::Minus
                | TokenKind::Not
                | TokenKind::Backslash
        )
    }

    pub(crate) fn is_reserved_parameter_name(name: &str) -> bool {
        matches!(
            name,
            "pass"
                | "gen"
                | "val"
                | "def"
                | "exists"
                | "actor"
                | "assert"
                | "join"
                | "pass_todo"
                | "pass_do_nothing"
                | "pass_dn"
        )
        // Note: "out" is intentionally NOT reserved here — it is a context-dependent
        // keyword (used in contract clauses at statement level: `out x: expr`) but is
        // legitimately used as a parameter name throughout the codebase for output
        // buffer parameters (e.g., `fn f(out: [u8])`).  The ambiguity is resolved
        // positionally: inside a parameter list `out` binds as a name; at statement
        // position inside a function body it binds as the contract keyword.
    }

    /// A statement must be followed by NEWLINE, `;`, DEDENT, EOF or a
    /// continuation keyword the block already allows (`else`/`elif`). A
    /// statement that itself ended a block (previous token NEWLINE/DEDENT/
    /// INDENT) is already terminated. Without this `42 43 44` and
    /// `val y = 42 43` parsed silently as juxtaposed statements and ran.
    ///
    /// Fable ruling 2026-12-11 item 3(a), staged: the census found 49 tree
    /// files past the ruling's ~30-hit threshold, so this redeploy WARNS
    /// (W-STMT-END-001) and the next one makes it a parse error.
    /// Bug compiler_parser_accepts_malformed_expression_runs_2026_12_11.
    pub(crate) fn check_statement_end(&mut self) {
        if self.in_asm_block_body
            || matches!(
                self.previous.kind,
                TokenKind::Newline | TokenKind::Dedent | TokenKind::Indent
            )
        {
            return;
        }
        if matches!(
            self.current.kind,
            TokenKind::Newline
                | TokenKind::Semicolon
                | TokenKind::Dedent
                | TokenKind::Eof
                | TokenKind::Else
                | TokenKind::Elif
        ) {
            return;
        }
        use crate::error_recovery::{ErrorHint, ErrorHintLevel};
        self.error_hints.push(ErrorHint {
            level: ErrorHintLevel::Warning,
            message: format!(
                "W-STMT-END-001: expected end of statement (newline or `;`), found {:?}",
                self.current.kind
            ),
            span: self.current.span,
            suggestion: Some("put each statement on its own line or separate them with `;`".to_string()),
            help: Some("this becomes a parse error in the next seed redeploy".to_string()),
        });
    }

    /// Parse block body (assumes INDENT has already been consumed).
    /// Used when we need to manually handle what comes before the block body.
    pub(crate) fn parse_block_body(&mut self) -> Result<Block, ParseError> {
        self.in_name_scope(Self::parse_block_body_inner)
    }

    /// Run `parse` and forget the bindings it made (see `skip_is_name`).
    pub(crate) fn in_name_scope<T>(&mut self, parse: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.skip_is_name;
        let result = parse(self);
        self.skip_is_name = saved;
        result
    }

    /// `in_name_scope` for a whole `if`, whose arms do not see each other's names.
    pub(crate) fn in_if_scope<T>(&mut self, parse: impl FnOnce(&mut Self) -> T) -> T {
        let saved = std::mem::replace(&mut self.skip_is_name_outside_if, self.skip_is_name);
        let result = self.in_name_scope(parse);
        self.skip_is_name_outside_if = saved;
        result
    }

    /// Consume the `elif` or `else` that starts the next arm of an `if`.
    pub(crate) fn next_if_arm(&mut self) {
        self.skip_is_name = self.skip_is_name_outside_if;
        self.advance();
    }

    fn parse_block_body_inner(&mut self) -> Result<Block, ParseError> {
        self.debug_enter("parse_block_body");
        let start_span = self.current.span;
        let in_enclosing_brackets = self.lexer.has_enclosing_forced_brackets();

        let mut statements = Vec::new();
        let mut iterations = 0usize;
        let mut ended_on_enclosing_delimiter = false;

        // A block body statement may be followed by a same-line trailing
        // `else:`/`elif` at the body's own column (no Dedent in between) —
        // e.g. `if c:\n    stmt else: stmt`. The self-hosted grammar accepts
        // that form; without the Else/Elif break below the loop fed the
        // `else` to `parse_item` and died with "expected expression, found
        // Else". The body's INDENT is still open in that case (its Dedent
        // only follows the else/elif arm), so flag it for the if-chain
        // reader. See doc/08_tracking/bug/
        // riscv_scalar_product_vhdl_else_parse_2026-08-12.md.
        while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
            self.check_loop_limit(iterations, "parse_block_body")?;
            iterations += 1;

            // Skip empty lines
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
            if self.check(&TokenKind::Dedent)
                || self.is_at_end()
                || self.check(&TokenKind::Else)
                || self.check(&TokenKind::Elif)
            {
                break;
            }
            // Inside enclosing brackets (e.g. an anonymous `fn(...) -> T:` call
            // argument), the closing delimiter or argument comma may sit on the
            // last line of a nested indented block (`if`/`else`/`for`/`while`/
            // `loop`) before the lexer flushes a Dedent. Stop cleanly, pop only
            // this block's indent below, and leave the delimiter for the
            // enclosing block/call/collection. Top-level blocks have
            // `in_enclosing_brackets == false` and still reject stray closers.
            if in_enclosing_brackets
                && !statements.is_empty()
                && matches!(
                    self.current.kind,
                    TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace | TokenKind::Comma
                )
            {
                ended_on_enclosing_delimiter = true;
                break;
            }

            statements.push(self.parse_item()?);
            statements.append(&mut self.pending_statements);
            if !(in_enclosing_brackets
                && matches!(
                    self.current.kind,
                    TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace | TokenKind::Comma
                ))
            {
                self.check_statement_end();
            }

            // Consume newline after statement if present
            if self.check(&TokenKind::Newline) {
                self.advance();
            }
        }

        self.block_body_ended_on_else = self.check(&TokenKind::Else) || self.check(&TokenKind::Elif);

        if self.check(&TokenKind::Dedent) {
            self.advance();
        } else if ended_on_enclosing_delimiter {
            self.lexer.pop_indent();
        }

        self.debug_exit("parse_block_body");
        Ok(Block {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            statements,
        })
    }

    pub(crate) fn parse_parameters(&mut self) -> Result<Vec<Parameter>, ParseError> {
        self.expect(&TokenKind::LParen)?;

        let mut params = Vec::new();

        // Skip newlines after opening paren (allow multi-line parameter lists)
        self.skip_newlines();

        while !self.check(&TokenKind::RParen) {
            let param_span = self.current.span;

            // Check for @inject attribute on parameter (#1013)
            let inject = if self.check(&TokenKind::At) {
                self.advance();
                let attr_name = self.expect_identifier()?;
                if attr_name != "inject" {
                    return Err(ParseError::unexpected_token("inject", attr_name, self.current.span));
                }
                true
            } else {
                false
            };

            let mutability = if self.check(&TokenKind::Mut) {
                self.advance();
                Mutability::Mutable
            } else {
                Mutability::Immutable
            };

            // Allow 'self' as a parameter name for method definitions
            let name = if self.check(&TokenKind::Self_) {
                self.advance();
                "self".to_string()
            } else {
                self.expect_identifier()?
            };

            if Self::is_reserved_parameter_name(name.as_str()) {
                return Err(ParseError::syntax_error_with_span(
                    format!("reserved keyword '{}' cannot be used as a parameter name", name),
                    param_span,
                ));
            }

            let ty = if self.check(&TokenKind::Colon) {
                self.advance();
                Some(self.parse_type()?)
            } else {
                None
            };

            // Check for variadic parameter (e.g., items: T...)
            let variadic = if self.check(&TokenKind::Ellipsis) {
                self.advance();
                true
            } else {
                false
            };

            let default = if self.check(&TokenKind::Assign) {
                self.advance();
                Some(self.parse_expression()?)
            } else {
                None
            };

            // Check for call-site label keyword after type (e.g., `from: text to`)
            let call_site_label = if self.check(&TokenKind::To) {
                self.advance();
                Some("to".to_string())
            } else if self.check(&TokenKind::From) {
                self.advance();
                Some("from".to_string())
            } else if self.check(&TokenKind::By) {
                self.advance();
                Some("by".to_string())
            } else if self.check(&TokenKind::Into) {
                self.advance();
                Some("into".to_string())
            } else if self.check(&TokenKind::Onto) {
                self.advance();
                Some("onto".to_string())
            } else if self.check(&TokenKind::With) {
                self.advance();
                Some("with".to_string())
            } else {
                None
            };

            params.push(Parameter {
                span: param_span,
                name,
                ty,
                default,
                mutability,
                inject,
                variadic,
                call_site_label,
            });

            // Handle comma or newline between parameters
            if !self.check(&TokenKind::RParen) {
                if self.check(&TokenKind::Comma) {
                    self.advance();
                    // Skip newlines after comma (allow multi-line parameter lists)
                    self.skip_newlines();
                } else if self.check(&TokenKind::Newline) {
                    // Allow newline without comma in multi-line parameter lists
                    self.skip_newlines();
                } else {
                    return Err(ParseError::unexpected_token(
                        "comma or newline",
                        format!("{:?}", self.current.kind),
                        self.current.span,
                    ));
                }
            }
        }

        self.expect(&TokenKind::RParen)?;
        Ok(params)
    }

    /// Parse parenthesized type list: `(Type1, Type2, ...)`
    pub(crate) fn parse_paren_type_list(&mut self) -> Result<Vec<Type>, ParseError> {
        self.expect(&TokenKind::LParen)?;
        let mut types = Vec::new();
        while !self.check(&TokenKind::RParen) {
            types.push(self.parse_type()?);
            if !self.check(&TokenKind::RParen) {
                self.expect(&TokenKind::Comma)?;
            }
        }
        self.expect(&TokenKind::RParen)?;
        Ok(types)
    }

    /// Parse a metadata/config block: `arch { key = value ... }`
    /// This consumes the identifier, opening brace, all contents (balancing nested braces),
    /// and the closing brace. Returns a Pass node since metadata blocks don't affect AST.
    pub(crate) fn parse_metadata_block(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.advance(); // consume the identifier (arch, config, etc.)

        // Skip newlines before the opening brace
        while self.check(&TokenKind::Newline) {
            self.advance();
        }

        self.expect(&TokenKind::LBrace)?;

        // Consume everything until we find the matching closing brace
        let mut depth = 1u32;
        while depth > 0 && !self.is_at_end() {
            match &self.current.kind {
                TokenKind::LBrace => {
                    depth += 1;
                    self.advance();
                }
                TokenKind::RBrace => {
                    depth -= 1;
                    if depth > 0 {
                        self.advance();
                    }
                }
                _ => {
                    self.advance();
                }
            }
        }

        if self.check(&TokenKind::RBrace) {
            self.advance(); // consume final }
        }

        Ok(Node::Pass(PassStmt { span: start_span }))
    }
}

/// Expand `alias TraitName = field` declarations recorded during class-body
/// parsing into real forwarding methods, mirroring
/// src/app/desugar/forwarding.spl Phase 3: each abstract method of the trait
/// becomes `fn m(params) -> R: self.field.m(params)` (`me` kept). A method the
/// class already defines explicitly is NOT forwarded (explicit beats
/// forwarded). Because the result is ordinary AST, the interpreter, HIR/JIT
/// and native paths all see the same methods.
fn expand_trait_alias_forwards(items: &mut [Node], forwards: &[(String, String, String)]) -> Result<(), ParseError> {
    let syntax_error = |message: String, span: Span| ParseError::SyntaxError {
        message,
        line: span.line,
        column: span.column,
        span: Some(span),
        context: None,
    };
    for (class_name, trait_name, field_name) in forwards {
        let trait_methods: Vec<FunctionDef> = items
            .iter()
            .find_map(|n| match n {
                Node::Trait(t) if &t.name == trait_name => Some(t.methods.clone()),
                _ => None,
            })
            .unwrap_or_default();
        let Some(class) = items.iter_mut().find_map(|n| match n {
            Node::Class(c) if &c.name == class_name => Some(c),
            _ => None,
        }) else {
            return Err(syntax_error(
                format!("alias {trait_name} = {field_name}: trait-alias forwarding is only supported in a top-level class (class {class_name} is nested)"),
                Span::new(0, 0, 0, 0),
            ));
        };
        if trait_methods.is_empty() {
            return Err(syntax_error(
                format!("alias {trait_name} = {field_name} in class {class_name}: trait `{trait_name}` is not defined in this module"),
                class.span,
            ));
        }
        if !class.fields.iter().any(|f| &f.name == field_name) {
            return Err(syntax_error(
                format!("alias {trait_name} = {field_name} in class {class_name}: `{field_name}` is not a field of {class_name}"),
                class.span,
            ));
        }
        for tm in trait_methods.into_iter().filter(|m| m.is_abstract) {
            if class.methods.iter().any(|m| m.name == tm.name) {
                continue;
            }
            let span = tm.span;
            let args = tm
                .params
                .iter()
                .filter(|p| p.name != "self")
                .map(|p| Argument::new(None, Expr::Identifier(p.name.clone())))
                .collect();
            let call = Expr::MethodCall {
                receiver: Box::new(Expr::FieldAccess {
                    receiver: Box::new(Expr::Identifier("self".to_string())),
                    field: field_name.clone(),
                }),
                method: tm.name.clone(),
                args,
                generic_args: vec![],
            };
            let mut forwarded = tm;
            forwarded.is_abstract = false;
            forwarded.body = Block {
                span,
                statements: vec![Node::Expression(call)],
            };
            class.methods.push(forwarded);
        }
    }
    Ok(())
}
