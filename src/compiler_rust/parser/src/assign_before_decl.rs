//! A top-level assignment above the declaration of its variable
//! (`later = 3` over `var later = 0`) is refused. The interpreters gave the
//! variable different values, and the self-hosted frontend refuses it too
//! (`_FlatAstBridge/module_assembly.spl`).

use crate::ast::{Expr, Node, Pattern};
use crate::error::ParseError;
use std::collections::HashMap;

/// The first declaration that stands below a plain or compound top-level
/// assignment to the same name. Only the top level counts: a declaration in a
/// function or block is another variable.
pub(crate) fn find(items: &[Node]) -> Option<ParseError> {
    // name -> line of its first assignment, for names not declared so far
    let mut assigned: HashMap<&str, usize> = HashMap::new();
    let mut declared: Vec<&str> = Vec::new();
    for item in items {
        let (name, span) = match item {
            Node::Assignment(assignment) => {
                if let Expr::Identifier(name) = &assignment.target {
                    if name != "_" && !declared.contains(&name.as_str()) {
                        assigned.entry(name).or_insert(assignment.span.line);
                    }
                }
                continue;
            }
            Node::Let(binding) => match declared_name(&binding.pattern) {
                Some(name) => (name, binding.span),
                None => continue,
            },
            Node::Const(constant) => (constant.name.as_str(), constant.span),
            Node::Static(variable) => (variable.name.as_str(), variable.span),
            _ => continue,
        };
        if let Some(line) = assigned.get(name) {
            return Some(ParseError::syntax_error_with_span(
                format!(
                    "top-level assignment to `{name}` at line {line} appears before its declaration at line {}",
                    span.line
                ),
                span,
            ));
        }
        declared.push(name);
    }
    None
}

fn declared_name(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) => Some(name),
        Pattern::Typed { pattern, .. } => declared_name(pattern),
        _ => None,
    }
}
