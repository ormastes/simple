//! Compiler error types with rich diagnostic support.
//!
//! This module provides error types that can be converted to rich diagnostics
//! with source context, labels, and suggestions.

use crate::value::Value;
use simple_parser::{Diagnostic, Severity, Span};
use thiserror::Error;

/// Error codes for compiler errors.
///
/// Format: E1xxx for semantic, E2xxx for codegen, E3xxx for runtime
pub mod codes {
    // Semantic errors (E10xx)
    pub const UNDEFINED_VARIABLE: &str = "E1001";
    pub const UNDEFINED_FUNCTION: &str = "E1002";
    pub const TYPE_MISMATCH: &str = "E1003";
    pub const INVALID_ASSIGNMENT: &str = "E1004";
    pub const INVALID_OPERATION: &str = "E1005";
    pub const INVALID_PATTERN: &str = "E1006";
    pub const MISSING_FIELD: &str = "E1007";
    pub const DUPLICATE_DEFINITION: &str = "E1008";
    pub const CIRCULAR_DEPENDENCY: &str = "E1009";
    pub const MODULE_NOT_FOUND: &str = "E1010";
    pub const UNDEFINED_TYPE: &str = "E1011";
    pub const UNDEFINED_FIELD: &str = "E1012";
    pub const UNKNOWN_METHOD: &str = "E1013";
    pub const UNKNOWN_CLASS: &str = "E1014";
    pub const UNKNOWN_ENUM: &str = "E1015";
    pub const LET_BINDING_FAILED: &str = "E1016";
    pub const IMPURE_FUNCTION_IN_CONTRACT: &str = "E1017";
    pub const EFFECT_DECLARATION_FAILED: &str = "E1018";
    pub const DUPLICATE_BINDING: &str = "E1019";
    pub const ARGUMENT_COUNT_MISMATCH: &str = "E1020";
    pub const MISSING_STRUCT_FIELDS: &str = "E1021";
    pub const INVALID_LHS_ASSIGNMENT: &str = "E1022";
    pub const INVALID_STRUCT_LITERAL: &str = "E1023";
    pub const CONST_EVAL_FAILED: &str = "E1024";
    pub const DUPLICATE_METHOD: &str = "E1025";
    pub const UNKNOWN_ASSOC_TYPE: &str = "E1026";
    pub const UNCONSTRAINED_TYPE_PARAM: &str = "E1027";
    pub const UNKNOWN_ASSOC_TYPE_NAME: &str = "E1028";
    pub const CONFLICTING_TRAIT_BOUNDS: &str = "E1029";
    pub const INVALID_LIFETIME_ON_TRAIT: &str = "E1030";
    pub const MISSING_TRAIT_METHOD: &str = "E1031";
    /// SFFI v2 return-contract violation: a declared value return fell through.
    pub const SFFI_MISSING_RETURN: &str = "E-SFFI-016";
    /// SFFI v2 return-contract violation: nil reached a non-optional return.
    pub const SFFI_NULL_FORBIDDEN: &str = "E-SFFI-007";
    /// SFFI v2 admission failure: a required foreign symbol was unresolved.
    pub const SFFI_UNRESOLVED_SYMBOL: &str = "E-SFFI-001";
    /// SFFI v2 conversion failure: no typed ABI conversion admits the value.
    pub const SFFI_UNSUPPORTED_CONVERSION: &str = "E-SFFI-006";
    pub const SELF_IN_STATIC: &str = "E1032";
    pub const INVALID_SELF_IMPORT: &str = "E1033";
    pub const UNRESOLVED_IMPORT: &str = "E1034";
    pub const INVALID_SELF_CONTEXT: &str = "E1035";
    pub const CLOSURE_CAPTURE_FAILED: &str = "E1036";
    pub const INVALID_SELF_PARAM: &str = "E1037";
    pub const PRIVATE_IN_PUBLIC: &str = "E1038";
    pub const INVALID_VISIBILITY: &str = "E1039";
    pub const PRIVATE_FIELD_ACCESS: &str = "E1040";
    pub const INVALID_UNARY_OP: &str = "E1041";
    pub const INVALID_SELF_TYPE: &str = "E1042";
    pub const INVALID_INDEX_TYPE: &str = "E1043";
    pub const TUPLE_INDEX_OOB: &str = "E1044";
    pub const INVALID_FIELD_ASSIGN: &str = "E1045";
    pub const PRIVATE_FIELD: &str = "E1046";
    pub const CANNOT_BORROW_MUT_FIELD: &str = "E1047";
    pub const NOT_CALLABLE: &str = "E1048";
    pub const CANNOT_CALL_NON_FUNCTION: &str = "E1049";
    pub const DISALLOWED_COERCION: &str = "E1050";
    pub const CLOSURE_SIGNATURE_MISMATCH: &str = "E1051";
    pub const INVALID_LET_ELSE_PATTERN: &str = "E1052";
    pub const CANNOT_BORROW_IMMUTABLE: &str = "E1053";
    pub const INVALID_DEREFERENCE: &str = "E1054";
    pub const TYPE_ALIAS_BOUNDS: &str = "E1055";
    pub const INVALID_RANGE: &str = "E1056";
    pub const YIELD_OUTSIDE_GENERATOR: &str = "E1057";
    pub const INVALID_DOC_COMMENT: &str = "E1058";
    pub const INVALID_IMPLICIT_DEREFERENCE: &str = "E1059";
    pub const INVALID_CONST_EXPRESSION: &str = "E1060";
    pub const EMPTY_ENUM: &str = "E1061";
    pub const RECURSION_LIMIT_EXCEEDED: &str = "E1062";
    pub const TYPE_SIZE_LIMIT_EXCEEDED: &str = "E1063";
    pub const WRONG_INTRINSIC_TYPE: &str = "E1064";
    pub const INVALID_RETURN_TYPE: &str = "E1065";
    pub const INVALID_MAIN_SIGNATURE: &str = "E1066";
    pub const INVALID_BUILTIN_ATTRIBUTE: &str = "E1067";
    pub const INCONSISTENT_BINDINGS: &str = "E1068";
    pub const MISMATCHED_BINDING: &str = "E1069";
    pub const INVALID_DEFAULT_VARIANT: &str = "E1070";
    pub const INVALID_ATTRIBUTE_POSITION: &str = "E1071";
    pub const INVALID_DESTRUCTURING: &str = "E1072";
    pub const NON_EXHAUSTIVE_TYPE: &str = "E1073";
    pub const CONFLICTING_REPRESENTATION: &str = "E1074";
    pub const DISCRIMINANT_OVERFLOW: &str = "E1075";
    pub const UNKNOWN_INTRINSIC: &str = "E1076";
    pub const WRONG_INTRINSIC_SIGNATURE: &str = "E1077";
    pub const INVALID_INTRINSIC_RETURN: &str = "E1078";
    pub const MISSING_GENERIC_ARGUMENTS: &str = "E1079";
    pub const TYPE_TOO_COMPLEX: &str = "E1080";

    // Control flow errors (E11xx)
    pub const BREAK_OUTSIDE_LOOP: &str = "E1101";
    pub const CONTINUE_OUTSIDE_LOOP: &str = "E1102";
    pub const RETURN_OUTSIDE_FUNCTION: &str = "E1103";
    pub const RETURN_IN_CLOSURE: &str = "E1104";
    pub const INVALID_CONTROL_FLOW: &str = "E1105";

    // Actor/concurrency errors (E12xx)
    pub const ACTOR_SEND_FAILED: &str = "E1201";
    pub const ACTOR_RECV_FAILED: &str = "E1202";
    pub const CHANNEL_CLOSED: &str = "E1203";
    pub const DEADLOCK_DETECTED: &str = "E1204";
    pub const ACTOR_JOIN_FAILED: &str = "E1205";

    // Context errors (E10xx continued)
    pub const INVALID_CONTEXT: &str = "E1081";

    // Capability errors (E13xx)
    pub const CAPABILITY_VIOLATION: &str = "E1301";
    pub const ISOLATION_VIOLATION: &str = "E1302";
    pub const BORROW_VIOLATION: &str = "E1303";
    pub const USE_AFTER_FREE: &str = "E1304";

    // Macro errors (E14xx)
    pub const MACRO_UNDEFINED: &str = "E1401";
    pub const MACRO_USED_BEFORE_DEFINITION: &str = "E1402";
    pub const KEYWORD_IN_MACRO: &str = "E1403";
    pub const MACRO_SHADOWING: &str = "E1403"; // Alias for backward compatibility
    pub const MACRO_INVALID_BLOCK_POSITION: &str = "E1404";
    pub const MACRO_MISSING_TYPE_ANNOTATION: &str = "E1405";
    pub const MACRO_INVALID_QIDENT: &str = "E1406";

    // AOP errors (E15xx)
    pub const INVALID_POINTCUT_SYNTAX: &str = "E1501";
    pub const UNDEFINED_JOINPOINT: &str = "E1502";
    pub const INVALID_ADVICE_TYPE: &str = "E1503";
    pub const CONFLICTING_ADVICE_ORDER: &str = "E1504";
    pub const INVALID_WEAVING_TARGET: &str = "E1505";
    pub const ASPECT_CIRCULAR_DEPENDENCY: &str = "E1506";
    pub const INVALID_POINTCUT_SELECTOR: &str = "E1507";
    pub const ASPECT_NOT_ENABLED: &str = "E1508";

    // Custom block errors (E16xx)
    pub const UNKNOWN_BLOCK_TYPE: &str = "E1601";
    pub const INVALID_BLOCK_SYNTAX: &str = "E1602";
    pub const MATH_BLOCK_INVALID_EXPR: &str = "E1603";
    pub const MATH_BLOCK_UNDEFINED_VAR: &str = "E1604";
    pub const SHELL_BLOCK_INVALID_CMD: &str = "E1605";
    pub const SHELL_BLOCK_UNSAFE_OP: &str = "E1606";
    pub const SQL_BLOCK_SYNTAX_ERROR: &str = "E1607";
    pub const SQL_BLOCK_INVALID_PARAM: &str = "E1608";
    pub const REGEX_BLOCK_INVALID: &str = "E1609";
    pub const REGEX_BLOCK_UNKNOWN_FLAG: &str = "E1610";
    pub const BLOCK_MISSING_CLOSING: &str = "E1611";
    pub const BLOCK_TYPE_MISMATCH: &str = "E1612";

    // Mixin errors (E17xx)
    pub const MIXIN_NOT_FOUND: &str = "E1701";
    pub const MIXIN_METHOD_CONFLICT: &str = "E1702";
    pub const MIXIN_MISSING_REQUIRED: &str = "E1703";
    pub const MIXIN_CIRCULAR_DEPENDENCY: &str = "E1704";
    pub const MIXIN_INVALID_USE: &str = "E1705";
    pub const MIXIN_FIELD_CONFLICT: &str = "E1706";
    pub const MIXIN_SELF_REFERENCE: &str = "E1707";
    pub const MIXIN_TYPE_MISMATCH: &str = "E1708";

    // SDN errors (E18xx)
    pub const SDN_SYNTAX_ERROR: &str = "E1801";
    pub const SDN_UNKNOWN_KEY: &str = "E1802";
    pub const SDN_TYPE_MISMATCH: &str = "E1803";
    pub const SDN_MISSING_REQUIRED: &str = "E1804";
    pub const SDN_DUPLICATE_KEY: &str = "E1805";
    pub const SDN_INVALID_VALUE: &str = "E1806";
    pub const SDN_NESTING_LIMIT: &str = "E1807";
    pub const SDN_CIRCULAR_REFERENCE: &str = "E1808";

    // DI errors (E19xx)
    pub const DI_MISSING_BINDING: &str = "E1901";
    pub const DI_AMBIGUOUS_BINDING: &str = "E1902";
    pub const DI_CIRCULAR_DEPENDENCY: &str = "E1903";
    pub const DI_INVALID_SCOPE: &str = "E1904";
    pub const DI_INJECT_FAILED: &str = "E1905";
    pub const DI_INVALID_ATTRIBUTE: &str = "E1906";
    pub const DI_SCOPE_MISMATCH: &str = "E1907";
    pub const DI_MOCK_NOT_TEST: &str = "E1908";

    // Architecture rule errors (E1Axx)
    pub const ARCH_FORBIDDEN_IMPORT: &str = "E1A01";
    pub const ARCH_FORBIDDEN_DEPEND: &str = "E1A02";
    pub const ARCH_LAYER_VIOLATION: &str = "E1A03";
    pub const ARCH_INVALID_RULE: &str = "E1A04";
    pub const ARCH_CONFLICTING_RULES: &str = "E1A05";
    pub const ARCH_CIRCULAR_MODULES: &str = "E1A06";

    // Codegen errors (E20xx)
    pub const UNSUPPORTED_FEATURE: &str = "E2001";
    pub const SFFI_ERROR: &str = "E2002";
    pub const FAILED_BUILD_LOAD: &str = "E2003";
    pub const FAILED_BUILD_STORE: &str = "E2004";
    pub const FAILED_BUILD_ALLOCA: &str = "E2005";
    pub const FAILED_BUILD_CALL: &str = "E2006";
    pub const FAILED_TO_CAST: &str = "E2007";
    pub const FAILED_BUILD_GEP: &str = "E2008";
    pub const UNSUPPORTED_RETURN_TYPE: &str = "E2009";

    // Runtime errors (E30xx)
    pub const DIVISION_BY_ZERO: &str = "E3001";
    pub const INDEX_OUT_OF_BOUNDS: &str = "E3002";
    pub const STACK_OVERFLOW: &str = "E3003";
    pub const ASSERTION_FAILED: &str = "E3004";
    pub const TIMEOUT: &str = "E3005";
    pub const AWAIT_FAILED: &str = "E3006";
    pub const PROMISE_REJECTED: &str = "E3007";
    pub const FUNCTION_NOT_FOUND: &str = "E3008";
    pub const METHOD_NOT_FOUND: &str = "E3009";
    /// `panic(...)` / `panic!(...)`; distinct from ASSERTION_FAILED so the spec
    /// panic boundary (`spec_catch_panic`) can match on the code, not text.
    pub const PANIC: &str = "E3017";

    // SFFI errors (E40xx)
    pub const TYPE_NOT_SFFI_SAFE: &str = "E4005";

    // Contract errors (E50xx)
    pub const CONTRACT_PRECONDITION_FAILED: &str = "E5001";
    pub const CONTRACT_POSTCONDITION_FAILED: &str = "E5002";
    pub const CONTRACT_INVARIANT_FAILED: &str = "E5003";
    pub const CONTRACT_OLD_EXPR_FAILED: &str = "E5004";
}

/// Typo detection and suggestion utilities.
pub mod typo {
    /// Calculate the Levenshtein distance between two strings.
    ///
    /// This measures the minimum number of single-character edits
    /// (insertions, deletions, substitutions) required to change
    /// one string into the other.
    pub fn levenshtein_distance(a: &str, b: &str) -> usize {
        let a_chars: Vec<char> = a.chars().collect();
        let b_chars: Vec<char> = b.chars().collect();
        let a_len = a_chars.len();
        let b_len = b_chars.len();

        if a_len == 0 {
            return b_len;
        }
        if b_len == 0 {
            return a_len;
        }

        // Use two rows instead of full matrix for space efficiency
        let mut prev_row: Vec<usize> = (0..=b_len).collect();
        let mut curr_row: Vec<usize> = vec![0; b_len + 1];

        for (i, a_char) in a_chars.iter().enumerate() {
            curr_row[0] = i + 1;

            for (j, b_char) in b_chars.iter().enumerate() {
                let cost = if a_char == b_char { 0 } else { 1 };
                curr_row[j + 1] = (prev_row[j + 1] + 1) // deletion
                    .min(curr_row[j] + 1) // insertion
                    .min(prev_row[j] + cost); // substitution
            }

            std::mem::swap(&mut prev_row, &mut curr_row);
        }

        prev_row[b_len]
    }

    /// Find similar names from a list of candidates.
    ///
    /// Returns names that are within the given edit distance threshold.
    /// Results are sorted by similarity (closest first).
    pub fn find_similar<'a>(
        name: &str,
        candidates: impl IntoIterator<Item = &'a str>,
        max_distance: usize,
    ) -> Vec<&'a str> {
        let mut matches: Vec<(&str, usize)> = candidates
            .into_iter()
            .filter_map(|candidate| {
                // Skip if lengths differ too much
                let len_diff = (name.len() as isize - candidate.len() as isize).unsigned_abs();
                if len_diff > max_distance {
                    return None;
                }

                let distance = levenshtein_distance(name, candidate);
                if distance <= max_distance && distance > 0 {
                    Some((candidate, distance))
                } else {
                    None
                }
            })
            .collect();

        // Sort by distance (closest first), then alphabetically
        matches.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(b.0)));

        matches.into_iter().map(|(name, _)| name).collect()
    }

    /// Find the best matching name from a list of candidates.
    ///
    /// Uses dynamic threshold based on name length:
    /// - Short names (≤3 chars): max 1 edit
    /// - Medium names (4-6 chars): max 2 edits
    /// - Long names (>6 chars): max 3 edits
    pub fn suggest_name<'a>(name: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
        let max_distance = match name.len() {
            0..=3 => 1,
            4..=6 => 2,
            _ => 3,
        };

        find_similar(name, candidates, max_distance).into_iter().next()
    }

    /// Format a suggestion message for a typo.
    ///
    /// Returns `Some("did you mean 'foo'?")` if a suggestion is found,
    /// or `None` if no good match exists.
    pub fn format_suggestion<'a>(name: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<String> {
        suggest_name(name, candidates).map(|suggestion| format!("did you mean '{}'?", suggestion))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn test_levenshtein_distance() {
            assert_eq!(levenshtein_distance("", ""), 0);
            assert_eq!(levenshtein_distance("abc", "abc"), 0);
            assert_eq!(levenshtein_distance("abc", ""), 3);
            assert_eq!(levenshtein_distance("", "abc"), 3);
            assert_eq!(levenshtein_distance("abc", "abd"), 1);
            assert_eq!(levenshtein_distance("abc", "abcd"), 1);
            assert_eq!(levenshtein_distance("kitten", "sitting"), 3);
        }

        #[test]
        fn test_find_similar() {
            let candidates = ["count", "counter", "amount", "account", "mouse"];

            let similar = find_similar("coutn", candidates.iter().copied(), 2);
            assert!(similar.contains(&"count"));

            let similar = find_similar("xyz", candidates.iter().copied(), 2);
            assert!(similar.is_empty());
        }

        #[test]
        fn test_suggest_name() {
            let candidates = ["println", "print", "printf", "sprint"];

            assert_eq!(suggest_name("pritn", candidates.iter().copied()), Some("print"));
            // "printl" has distance 1 to both "print" and "println", alphabetically "print" comes first
            assert_eq!(suggest_name("printl", candidates.iter().copied()), Some("print"));
            assert_eq!(suggest_name("printlnn", candidates.iter().copied()), Some("println"));
            assert_eq!(suggest_name("xyz", candidates.iter().copied()), None);
        }

        #[test]
        fn test_format_suggestion() {
            let candidates = ["foo", "bar", "baz"];

            assert_eq!(
                format_suggestion("fo", candidates.iter().copied()),
                Some("did you mean 'foo'?".to_string())
            );
            assert_eq!(format_suggestion("xyz", candidates.iter().copied()), None);
        }
    }
}

/// Error factory functions for common error patterns.
///
/// This module provides constructor functions for frequently-used error messages,
/// reducing duplication and ensuring consistent error text across the codebase.
#[path = "error_factory/mod.rs"]
mod _error_factory;
pub use _error_factory::factory;

/// Note prefix carrying the original message of a `CompileError::panic_raised`.
const PANIC_NOTE_PREFIX: &str = "panic message: ";

/// Error context for rich diagnostics.
#[derive(Debug, Clone)]
pub struct ErrorContext {
    /// Primary span where the error occurred
    pub span: Option<Span>,
    /// Secondary spans with labels (for related locations)
    pub secondary_spans: Vec<(Span, String)>,
    /// The source file path
    pub file: Option<String>,
    /// The source code (for formatting)
    pub source: Option<String>,
    /// Error code
    pub code: Option<String>,
    /// Additional notes
    pub notes: Vec<String>,
    /// Help suggestions
    pub help: Vec<String>,
}

impl Default for ErrorContext {
    fn default() -> Self {
        Self::new()
    }
}

impl ErrorContext {
    /// Create a new empty error context.
    pub fn new() -> Self {
        Self {
            span: None,
            secondary_spans: Vec::new(),
            file: None,
            source: None,
            code: None,
            notes: Vec::new(),
            help: Vec::new(),
        }
    }

    /// Set the primary span.
    pub fn with_span(mut self, span: Span) -> Self {
        self.span = Some(span);
        self
    }

    /// Add a secondary span with a label.
    pub fn with_secondary(mut self, span: Span, label: impl Into<String>) -> Self {
        self.secondary_spans.push((span, label.into()));
        self
    }

    /// Set the file path.
    pub fn with_file(mut self, file: impl Into<String>) -> Self {
        self.file = Some(file.into());
        self
    }

    /// Set the source code.
    pub fn with_source(mut self, source: impl Into<String>) -> Self {
        self.source = Some(source.into());
        self
    }

    /// Set the error code.
    pub fn with_code(mut self, code: impl Into<String>) -> Self {
        self.code = Some(code.into());
        self
    }

    /// Add a note.
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Add a help suggestion.
    pub fn with_help(mut self, help: impl Into<String>) -> Self {
        self.help.push(help.into());
        self
    }
}

/// Boxed payload for rich-context error variants.
///
/// Kept on the heap so that `CompileError` remains small (pointer-sized payload).
#[derive(Debug, Clone)]
pub struct ContextualError {
    pub message: String,
    pub context: ErrorContext,
}

impl std::fmt::Display for ContextualError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl ContextualError {
    /// Message prefixed with `file:line:col` when the error recorded a
    /// position. Semantic errors raised during interpreted evaluation now
    /// carry the enclosing statement's position (bug row:
    /// seed_semantic_error_missing_position_2026-11-09); the self-hosted
    /// compiler already reports `<file>:<line>:<col>: error: semantic: …`,
    /// and this closes the seed-side diagnosability gap.
    fn positioned_message(&self) -> String {
        match (&self.context.file, self.context.span) {
            (Some(file), Some(span)) => {
                format!("{}:{}:{}: {}", file, span.line, span.column, self.message)
            }
            _ => self.message.clone(),
        }
    }
}

/// Owner keys are normalized absolute paths (`\\?\C:\...` on Windows); show
/// them cwd-relative with `/` separators like the entry path used to read.
fn display_source_path(raw: &str) -> String {
    // `\\?\UNC\server\share` is `\\server\share`, not `UNC\server\share`.
    let unc;
    let plain = if let Some(rest) = raw.strip_prefix(r"\\?\UNC\") {
        unc = format!(r"\\{rest}");
        unc.as_str()
    } else {
        raw.strip_prefix(r"\\?\").unwrap_or(raw)
    };
    let path = std::path::Path::new(plain);
    let shown = std::env::current_dir()
        .ok()
        .and_then(|cwd| {
            let cwd = cwd.to_string_lossy().to_string();
            let cwd = cwd.strip_prefix(r"\\?\").unwrap_or(&cwd).to_string();
            path.strip_prefix(&cwd).ok().map(|p| p.to_string_lossy().to_string())
        })
        .unwrap_or_else(|| plain.to_string());
    shown.replace('\\', "/")
}

/// Compilation errors with optional rich context.
#[derive(Error, Debug)]
pub enum CompileError {
    #[error("io: {0}")]
    Io(String),
    #[error("parse: {0}")]
    Parse(String),
    #[error("semantic: {0}")]
    Semantic(String),
    #[error("codegen: {0}")]
    Codegen(String),
    /// Lint errors (when lint is set to deny level)
    #[error("lint: {0}")]
    Lint(String),
    /// Runtime error during interpretation
    #[error("runtime: {0}")]
    Runtime(String),
    /// Error from ? operator that should be propagated as a return value
    #[error("try: early return")]
    TryError(Box<Value>),
    /// `return` inside a match/if EXPRESSION arm (or lambda/unsafe block body). Propagates
    /// like `TryError` to every function/method/class boundary, but is a distinct variant so
    /// a BDD `it` body can localize it without also swallowing a failing `?`.
    #[error("try: early return")]
    ArmReturn(Box<Value>),
    /// Execution was interrupted by user (Ctrl-C)
    #[error("interrupted: execution stopped by user request")]
    InterruptedByUser,
    /// Ghost code verification error (VER-001)
    #[error("ghost: {0}")]
    GhostError(String),

    /// Execution limit exceeded (infinite loop protection)
    #[error("execution limit exceeded: {message}")]
    ExecutionLimitExceeded { limit: u64, message: String },

    /// Stack overflow (recursion depth exceeded)
    #[error("stack overflow: recursion depth {depth} exceeded limit {limit} in function '{function_name}'")]
    StackOverflow {
        depth: u64,
        limit: u64,
        function_name: String,
    },

    /// Execution timeout exceeded (wall-clock)
    #[error("timeout: execution exceeded {timeout_secs} second limit")]
    TimeoutExceeded { timeout_secs: u64 },

    // Rich variants with context (new API)
    #[error("io: {}", _0.message)]
    IoWithContext(Box<ContextualError>),
    #[error("parse: {}", _0.message)]
    ParseWithContext(Box<ContextualError>),
    #[error("semantic: {}", _0.positioned_message())]
    SemanticWithContext(Box<ContextualError>),
    #[error("codegen: {}", _0.message)]
    CodegenWithContext(Box<ContextualError>),
    #[error("lint: {}", _0.message)]
    LintWithContext(Box<ContextualError>),
    #[error("runtime: {}", _0.message)]
    RuntimeWithContext(Box<ContextualError>),

    #[error("loop break")]
    LoopBreak(Option<crate::value::Value>),
    #[error("loop continue")]
    LoopContinue,
    #[error("loop break to {1}")]
    LabeledBreak(Option<crate::value::Value>, String),
    #[error("loop continue to {0}")]
    LabeledContinue(String),

    /// Explicit `return` reached while executing a lambda/block-closure/BDD
    /// `it`-block body (`interpreter_call::block_execution`'s value-producing
    /// statement executor). That executor's own `Result<Value, CompileError>`
    /// signature has no channel to distinguish "this is the block's value" from
    /// "this is a function-style early return", so — mirroring the
    /// `LoopBreak`/`LoopContinue` sentinel pattern above — `return` raises this
    /// variant, which propagates via `?` through arbitrarily nested
    /// if/match/loop bodies within the SAME lambda/block-closure body and is
    /// caught at that body's own call boundary (`exec_lambda`'s `DoBlock` arm,
    /// `exec_block_closure`), converting it back into `Ok(value)`. See bug
    /// #188b (interpreter_ifval_optioncheck_return_divergence_2026-07-17).
    #[error("block return")]
    BlockReturn(crate::value::Value),
}

impl CompileError {
    /// Create an I/O error with just a message.
    pub fn io(message: impl Into<String>) -> Self {
        Self::Io(message.into())
    }

    /// Create a parse error with just a message.
    pub fn parse(message: impl Into<String>) -> Self {
        Self::Parse(message.into())
    }

    /// Create a semantic error with just a message.
    pub fn semantic(message: impl Into<String>) -> Self {
        Self::Semantic(message.into())
    }

    /// Create a codegen error with just a message.
    pub fn codegen(message: impl Into<String>) -> Self {
        Self::Codegen(message.into())
    }

    /// Create a lint error with just a message.
    pub fn lint(message: impl Into<String>) -> Self {
        Self::Lint(message.into())
    }

    /// Create a runtime error with just a message.
    pub fn runtime(message: impl Into<String>) -> Self {
        Self::Runtime(message.into())
    }

    /// Create a contract violation error with a message.
    /// Used when preconditions, postconditions, or invariants fail at runtime.
    pub fn contract_violation(message: impl Into<String>) -> Self {
        let ctx = ErrorContext::new()
            .with_code(codes::CONTRACT_PRECONDITION_FAILED)
            .with_help("ensure the contract condition is satisfied before function call");
        Self::RuntimeWithContext(Box::new(ContextualError {
            message: message.into(),
            context: ctx,
        }))
    }

    /// Create a semantic error with context.
    ///
    /// When the caller did not record a position, adopt the interpreter's
    /// current statement span and file so the error still carries
    /// `file:line:col` (bug row: seed_semantic_error_missing_position_2026-11-09).
    /// Outside an interpreted evaluation both thread-locals are unset and
    /// this is a no-op. Only fills gaps — an explicitly recorded span/file
    /// always wins.
    pub fn semantic_with_context(message: impl Into<String>, mut context: ErrorContext) -> Self {
        if context.span.is_none() {
            context.span = crate::interpreter::get_current_node_span();
        }
        if context.file.is_none() {
            // The span is the executing statement's, so the file must be the
            // module that lexically wrote that statement, not the entry file
            // (a library error used to print `spec.spl:<lib line>`). This is
            // `private_call_caller`, the same rule lexical coverage uses: a
            // closure body is its writing module (origin stamp, so an `it`
            // block run by std.spec stays in the spec), a module's top level
            // is that module, otherwise the executing fn's owner, else the
            // entry file. "<entry>" means no file is known (in-memory source,
            // where CURRENT_FILE was unset before too).
            // Bug: seed_semantic_error_wrong_file_library_line_2026-11-28.
            let file = crate::interpreter::interpreter_module::private_call_caller();
            if &*file != "<entry>" {
                context.file = Some(display_source_path(&file));
            }
        }
        Self::SemanticWithContext(Box::new(ContextualError {
            message: message.into(),
            context,
        }))
    }

    /// Create a runtime error with context.
    pub fn runtime_with_context(message: impl Into<String>, context: ErrorContext) -> Self {
        Self::RuntimeWithContext(Box::new(ContextualError {
            message: message.into(),
            context,
        }))
    }

    /// Create a parse error with context.
    pub fn parse_with_context(message: impl Into<String>, context: ErrorContext) -> Self {
        Self::ParseWithContext(Box::new(ContextualError {
            message: message.into(),
            context,
        }))
    }

    /// Create an I/O error with context.
    pub fn io_with_context(message: impl Into<String>, context: ErrorContext) -> Self {
        Self::IoWithContext(Box::new(ContextualError {
            message: message.into(),
            context,
        }))
    }

    /// Create a codegen error with context.
    pub fn codegen_with_context(message: impl Into<String>, context: ErrorContext) -> Self {
        Self::CodegenWithContext(Box::new(ContextualError {
            message: message.into(),
            context,
        }))
    }

    /// Error raised by `panic(...)` / `panic!(...)`. Carries `codes::PANIC` and
    /// keeps the original message as a note, because call wrappers such as
    /// `name_callee` prefix the message (`in call to ...: panic: ...`).
    pub fn panic_raised(msg: &str) -> Self {
        let ctx = ErrorContext::new()
            .with_code(codes::PANIC)
            .with_note(format!("{PANIC_NOTE_PREFIX}{msg}"))
            .with_help("this panic was triggered by application code");
        Self::semantic_with_context(format!("panic: {msg}"), ctx)
    }

    /// The original message of a `panic_raised` error, however it was wrapped.
    pub fn panic_payload(&self) -> Option<&str> {
        let ctx = self.context()?;
        if ctx.code.as_deref() != Some(codes::PANIC) {
            return None;
        }
        ctx.notes.iter().find_map(|n| n.strip_prefix(PANIC_NOTE_PREFIX))
    }

    /// Get the error context if available.
    pub fn context(&self) -> Option<&ErrorContext> {
        match self {
            Self::IoWithContext(p) => Some(&p.context),
            Self::ParseWithContext(p) => Some(&p.context),
            Self::SemanticWithContext(p) => Some(&p.context),
            Self::CodegenWithContext(p) => Some(&p.context),
            Self::LintWithContext(p) => Some(&p.context),
            Self::RuntimeWithContext(p) => Some(&p.context),
            _ => None,
        }
    }

    /// Get the error message.
    pub fn message(&self) -> &str {
        match self {
            Self::Io(msg) => msg,
            Self::Parse(msg) => msg,
            Self::Semantic(msg) => msg,
            Self::Codegen(msg) => msg,
            Self::Lint(msg) => msg,
            Self::Runtime(msg) => msg,
            Self::IoWithContext(p) => &p.message,
            Self::ParseWithContext(p) => &p.message,
            Self::SemanticWithContext(p) => &p.message,
            Self::CodegenWithContext(p) => &p.message,
            Self::LintWithContext(p) => &p.message,
            Self::RuntimeWithContext(p) => &p.message,
            Self::TryError(_) => "try: early return",
            Self::ArmReturn(_) => "try: early return",
            Self::InterruptedByUser => "interrupted: execution stopped by user request",
            Self::GhostError(msg) => msg,
            Self::ExecutionLimitExceeded { message, .. } => message,
            Self::StackOverflow { function_name, .. } => function_name,
            Self::TimeoutExceeded { .. } => "timeout exceeded",
            Self::LoopBreak(_) | Self::LabeledBreak(..) => "loop break",
            Self::LoopContinue | Self::LabeledContinue(_) => "loop continue",
            Self::BlockReturn(_) => "block return",
        }
    }

    /// Get the severity for this error type.
    fn severity(&self) -> Severity {
        match self {
            Self::Lint(_) | Self::LintWithContext(_) => Severity::Warning,
            _ => Severity::Error,
        }
    }

    /// Convert this error to a rich diagnostic.
    pub fn to_diagnostic(&self) -> Diagnostic {
        let mut diag = if self.severity() == Severity::Warning {
            Diagnostic::warning(self.message())
        } else {
            Diagnostic::error(self.message())
        };

        if let Some(ctx) = self.context() {
            // Set error code
            if let Some(code) = &ctx.code {
                diag = diag.with_code(code.clone());
            }

            // Set file
            if let Some(file) = &ctx.file {
                diag = diag.with_file(file.clone());
            }

            // Add primary label
            if let Some(span) = &ctx.span {
                diag = diag.with_label((*span).into(), self.message());
            }

            // Add secondary labels
            for (span, label) in &ctx.secondary_spans {
                diag = diag.with_secondary_label((*span).into(), label.clone());
            }

            // Add notes
            for note in &ctx.notes {
                diag = diag.with_note(note.clone());
            }

            // Add help
            for help in &ctx.help {
                diag = diag.with_help(help.clone());
            }
        }

        diag
    }

    /// Format this error with source context.
    pub fn format_with_source(&self, source: &str, use_color: bool) -> String {
        self.to_diagnostic().format(source, use_color)
    }
}

// Backward compatibility: allow creating errors from strings
impl From<String> for CompileError {
    fn from(s: String) -> Self {
        Self::semantic(s)
    }
}

impl From<&str> for CompileError {
    fn from(s: &str) -> Self {
        Self::semantic(s)
    }
}

// SPIR-V error conversion (for Vulkan backend)
#[cfg(feature = "vulkan")]
impl From<rspirv::dr::Error> for CompileError {
    fn from(e: rspirv::dr::Error) -> Self {
        Self::Codegen(format!("SPIR-V error: {}", e))
    }
}

// Helper macro for creating errors with context at call site
#[macro_export]
macro_rules! semantic_error {
    ($msg:expr) => {
        $crate::error::CompileError::semantic($msg)
    };
    ($msg:expr, span = $span:expr) => {
        $crate::error::CompileError::semantic_with_context($msg, $crate::error::ErrorContext::new().with_span($span))
    };
    ($msg:expr, span = $span:expr, code = $code:expr) => {
        $crate::error::CompileError::semantic_with_context(
            $msg,
            $crate::error::ErrorContext::new().with_span($span).with_code($code),
        )
    };
}

#[macro_export]
macro_rules! runtime_error {
    ($msg:expr) => {
        $crate::error::CompileError::runtime($msg)
    };
    ($msg:expr, span = $span:expr) => {
        $crate::error::CompileError::runtime_with_context($msg, $crate::error::ErrorContext::new().with_span($span))
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_error_creation() {
        let err = CompileError::semantic("undefined variable: x");
        assert!(err.message().contains("undefined variable"));
    }

    #[test]
    fn test_error_with_context() {
        let ctx = ErrorContext::new()
            .with_span(Span::new(10, 15, 2, 5))
            .with_code(codes::UNDEFINED_VARIABLE)
            .with_help("did you mean 'y'?");

        let err = CompileError::semantic_with_context("undefined variable: x", ctx);
        let diag = err.to_diagnostic();

        assert!(diag.code.as_ref().is_some_and(|c| c == codes::UNDEFINED_VARIABLE));
        assert!(!diag.help.is_empty());
    }

    #[test]
    fn test_diagnostic_format() {
        let ctx = ErrorContext::new()
            .with_span(Span::new(10, 11, 2, 5))
            .with_code(codes::UNDEFINED_VARIABLE)
            .with_file("test.spl");

        let err = CompileError::semantic_with_context("undefined variable: x", ctx);
        let source = "fn main():\n    x + 1";
        let formatted = err.format_with_source(source, false);

        assert!(formatted.contains("error"));
        assert!(formatted.contains("E1001"));
        assert!(formatted.contains("test.spl"));
    }

    #[test]
    fn test_backward_compatibility() {
        // Old-style tuple variant creation should still work
        let err = CompileError::Semantic("test error".into());
        assert_eq!(err.message(), "test error");

        // Also test the From trait
        let err2: CompileError = "another error".into();
        assert_eq!(err2.message(), "another error");
    }

    /// A semantic error raised while a library function executes must name
    /// the library's file, not the entry/spec file (the span is the library
    /// statement's). Bug: seed_semantic_error_wrong_file_library_line_2026-11-28.
    #[test]
    fn semantic_with_context_uses_lexical_module_file() {
        let lib = "C:/repo/src/lib/x/decompress.spl";
        crate::interpreter::CURRENT_FILE
            .with(|c| *c.borrow_mut() = Some(std::path::PathBuf::from("C:/repo/test/di_spec.spl")));
        crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = Some(std::sync::Arc::from(lib)));
        let err = CompileError::semantic_with_context("boom", ErrorContext::new().with_span(Span::new(0, 1, 25, 9)));
        crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = None);
        crate::interpreter::CURRENT_FILE.with(|c| *c.borrow_mut() = None);
        let shown = err.to_string();
        assert!(shown.contains("decompress.spl:25:9"), "{shown}");
        assert!(!shown.contains("di_spec.spl"), "{shown}");
    }

    /// A closure written in a spec but run by a library function (an `it`
    /// block run by std.spec, a lambda handed to a library HOF) inherits the
    /// library as CURRENT_EXEC_MODULE; the error must still name the spec,
    /// which wrote the statement. Here a module top-level scope stands in for
    /// the closure's origin stamp (both set TOP_LEVEL_MODULE).
    #[test]
    fn semantic_with_context_uses_lexical_module_inside_closure() {
        crate::interpreter::CURRENT_EXEC_MODULE
            .with(|c| *c.borrow_mut() = Some(std::sync::Arc::from("C:/repo/src/lib/spec/runner.spl")));
        let err = {
            let _origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_module_top_level(Some(
                "C:/repo/test/attr_spec.spl",
            ));
            CompileError::semantic_with_context("boom", ErrorContext::new().with_span(Span::new(0, 1, 7, 3)))
        };
        crate::interpreter::CURRENT_EXEC_MODULE.with(|c| *c.borrow_mut() = None);
        let shown = err.to_string();
        assert!(shown.contains("attr_spec.spl:7:3"), "{shown}");
        assert!(!shown.contains("runner.spl"), "{shown}");
    }

    #[test]
    fn display_source_path_maps_verbatim_unc() {
        assert_eq!(display_source_path(r"\\?\UNC\srv\share\a.spl"), "//srv/share/a.spl");
    }
}
