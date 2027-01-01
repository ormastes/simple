// Large AST enums intentionally avoid boxing for the current parser hot path.
#![allow(clippy::large_enum_variant)]

pub mod arena;
pub mod capture_write_check;
pub mod nil_outside_unsafe;
pub mod cond_compile;
pub mod ast;
pub mod diagnostic;
pub mod doc_gen;
pub mod effect_inference;
pub mod error;
pub mod error_recovery;
pub mod interner;
pub mod lexer;
pub mod macro_registry;
pub mod sui_parser;
pub mod test_analyzer;
pub mod token;

// Parser implementation (split across multiple modules)
mod parser_impl;

// Parser submodules (split from parser.rs for maintainability)
mod assign_before_decl;
mod domain_blocks;
mod expressions;
mod parser_helpers;
mod parser_patterns;
mod parser_types;
mod stmt_parsing;
mod types_def;

pub use arena::*;
pub use ast::*;
pub use diagnostic::*;
pub use doc_gen::{generate as generate_docs, DocItem, DocItemKind, ModuleDocs};
pub use error::*;
pub use error_recovery::*;
pub use interner::*;
pub use lexer::*;
pub use macro_registry::*;
pub use parser_impl::{is_known_attribute_name, DebugMode, Parser, ParserMode, KNOWN_ATTRIBUTE_NAMES, MAX_LOOP_ITERATIONS};
pub use sui_parser::*;
pub use test_analyzer::*;
pub use token::*;

#[cfg(test)]
mod fstring_bug_tests;
#[cfg(test)]
mod import_parse_tests;
#[cfg(test)]
mod recovery_bound_tests;
#[cfg(test)]
mod lt_index_hint_leak_tests;
mod multiline_shapes_test;
#[cfg(test)]
mod unsafe_inline_body_test;
#[cfg(test)]
mod coalesce_diverging_fallback_test;
#[cfg(test)]
mod multiline_condition_self_body_test;
#[cfg(test)]
mod discard_statement_test;
mod rejoined_continuation_test;
mod trailing_operator_single_line_body_test;
mod statement_terminator_test;
#[cfg(test)]
mod match_negative_arm_continuation_test;
mod lambda_multiline_inline_body_test;
#[cfg(test)]
mod if_expr_multiline_condition_test;
#[cfg(test)]
mod if_expr_cast_else_test;
mod placeholder_innermost_call_test;
mod try_probe_test;
mod char_literal_parse_test;
mod friend_module_decl_test;
mod pipe_lambda_typed_param_test;
mod nogc_sigil_new_test;
mod inline_if_as_cast_else_test;
#[cfg(test)]
mod if_expr_newline_arm_trailing_else_test;
#[cfg(test)]
mod elif_inline_assign_test;
