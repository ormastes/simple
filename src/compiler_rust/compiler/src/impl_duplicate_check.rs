//! Duplicate `impl` method detection shared by the interpreter and the HIR/JIT
//! lowering (bug: compiler_interpreter_integration_real_gaps_found_2026-09-06,
//! gap 1). Two `impl T:` blocks that both define the same method with the same
//! signature used to compile and run silently, the call binding to whichever
//! definition registered last.

use std::collections::HashSet;

use simple_parser::ast::{FunctionDef, Node};

fn signature_key(owner: &str, trait_name: &Option<String>, m: &FunctionDef) -> String {
    let params: Vec<String> = m.params.iter().map(|p| format!("{:?}", p.ty)).collect();
    format!("{owner}|{trait_name:?}|{}|{}|{}", m.name, m.is_static, params.join(","))
}

/// First duplicate method among the `impl` blocks of `items`, rendered as a
/// diagnostic. Methods carrying attributes (`@cfg(..)` variants, drivers) are
/// exempt: they can legitimately coexist under mutually exclusive conditions.
/// Blanket (`#[default]` generic) impls are exempt too.
pub fn find_duplicate_impl_method(items: &[Node]) -> Option<String> {
    let mut seen: HashSet<String> = HashSet::new();
    for item in items {
        let Node::Impl(block) = item else { continue };
        let is_blanket = !block.generic_params.is_empty() && block.attributes.iter().any(|a| a.name == "default");
        if is_blanket {
            continue;
        }
        let owner = format!("{:?}", block.target_type);
        for m in &block.methods {
            if !m.attributes.is_empty() {
                continue;
            }
            if !seen.insert(signature_key(&owner, &block.trait_name, m)) {
                return Some(format!(
                    "duplicate method `{}` in `impl` blocks of the same type (the same signature is defined twice)",
                    m.name
                ));
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::let_literal_mismatch;
    use super::find_duplicate_impl_method;
    use simple_parser::Parser;

    fn check(src: &str) -> Option<String> {
        let parsed = Parser::new(src).parse().expect("fixture");
        find_duplicate_impl_method(&parsed.items)
    }

    #[test]
    fn same_signature_in_two_impl_blocks_is_reported() {
        let src = "class Box:\n    v: i64\nimpl Box:\n    fn get() -> i64:\n        self.v\nimpl Box:\n    fn get() -> i64:\n        self.v + 1\n";
        assert!(check(src).unwrap().contains("`get`"));
    }

    #[test]
    fn different_methods_and_types_are_not_duplicates() {
        let src = "class A:\n    v: i64\nclass B:\n    v: i64\nimpl A:\n    fn get() -> i64:\n        1\nimpl B:\n    fn get() -> i64:\n        2\nimpl A:\n    fn other() -> i64:\n        3\n";
        assert!(check(src).is_none());
    }

    fn let_of(src: &str) -> Option<String> {
        let parsed = Parser::new(src).parse().expect("fixture");
        for item in &parsed.items {
            if let simple_parser::ast::Node::Let(l) = item {
                return let_literal_mismatch(l);
            }
        }
        None
    }

    #[test]
    fn text_literal_for_numeric_binding_is_a_mismatch() {
        assert!(let_of("val x: i64 = \"not a number\"
").unwrap().contains("i64"));
        assert!(let_of("val x: i64 = 5
").is_none());
        assert!(let_of("val s: text = \"ok\"
").is_none());
    }

    #[test]
    fn differently_typed_overloads_are_not_duplicates() {
        let src = "class A:\n    v: i64\nimpl A:\n    fn put(x: i64) -> i64:\n        x\nimpl A:\n    fn put(x: text) -> i64:\n        1\n";
        assert!(check(src).is_none());
    }
}

pub(crate) fn unwrap_optional_type(declared: &simple_parser::ast::Type) -> Option<&simple_parser::ast::Type> {
    use simple_parser::ast::Type;
    match declared {
        Type::Optional(inner) => Some(inner),
        Type::Generic { name, args } if name == "Option" && args.len() == 1 => Some(&args[0]),
        Type::Capability { inner, .. } => unwrap_optional_type(inner),
        _ => None,
    }
}

pub(crate) fn unwrap_some_literal_arg(expr: &simple_parser::ast::Expr) -> Option<&simple_parser::ast::Expr> {
    use simple_parser::ast::Expr;
    match expr {
        Expr::Call { callee, args }
            if args.len() == 1
                && args[0].name.as_deref().is_none_or(|n| n == "value")
                && match callee.as_ref() {
                    Expr::Identifier(n) => n == "Some",
                    Expr::Path(segs) => segs.last().is_some_and(|s| s == "Some"),
                    Expr::FieldAccess { receiver, field } => {
                        field == "Some" && matches!(receiver.as_ref(), Expr::Identifier(r) if r == "Option")
                    }
                    _ => false,
                } =>
        {
            Some(&args[0].value)
        }
        Expr::MethodCall {
            receiver, method, args, ..
        } if method == "Some"
            && args.len() == 1
            && args[0].name.as_deref().is_none_or(|n| n == "value")
            && matches!(receiver.as_ref(), Expr::Identifier(r) if r == "Option") =>
        {
            Some(&args[0].value)
        }
        _ => None,
    }
}

pub(crate) fn has_narrow_integer_payload(declared: &simple_parser::ast::Type) -> bool {
    use simple_parser::ast::Type;
    match declared {
        Type::Capability { inner, .. } | Type::Optional(inner) | Type::Array { element: inner, .. } => {
            has_narrow_integer_payload(inner)
        }
        Type::Generic { name, args } if name == "Option" && args.len() == 1 => {
            has_narrow_integer_payload(&args[0])
        }
        Type::Function { ret: Some(ret), .. } => has_narrow_integer_payload(ret),
        Type::Simple(name) => matches!(name.as_str(), "i8" | "i16" | "i32" | "u8" | "u16" | "u32"),
        _ => false,
    }
}

pub(crate) fn block_tail_range_mismatch(
    declared: &simple_parser::ast::Type,
    block: &simple_parser::ast::Block,
) -> Option<String> {
    block
        .statements
        .last()
        .and_then(|stmt| stmt_tail_range_mismatch(declared, stmt))
}

fn block_return_stmts_range_mismatch(declared: &simple_parser::ast::Type, nodes: &[Node]) -> Option<String> {
    for node in nodes {
        match node {
            Node::Return(ret) => {
                if let Some(expr) = &ret.value {
                    if let Some(msg) = integer_literal_range_mismatch(declared, expr) {
                        return Some(msg);
                    }
                }
            }
            Node::If(if_stmt) => {
                if let Some(msg) = block_return_stmts_range_mismatch(declared, &if_stmt.then_block.statements) {
                    return Some(msg);
                }
                for (_, _, elif_block) in &if_stmt.elif_branches {
                    if let Some(msg) = block_return_stmts_range_mismatch(declared, &elif_block.statements) {
                        return Some(msg);
                    }
                }
                if let Some(else_block) = &if_stmt.else_block {
                    if let Some(msg) = block_return_stmts_range_mismatch(declared, &else_block.statements) {
                        return Some(msg);
                    }
                }
            }
            Node::Match(match_stmt) => {
                for arm in &match_stmt.arms {
                    if let Some(msg) = block_return_stmts_range_mismatch(declared, &arm.body.statements) {
                        return Some(msg);
                    }
                }
            }
            Node::While(w) => {
                if let Some(msg) = block_return_stmts_range_mismatch(declared, &w.body.statements) {
                    return Some(msg);
                }
            }
            Node::For(f) => {
                if let Some(msg) = block_return_stmts_range_mismatch(declared, &f.body.statements) {
                    return Some(msg);
                }
            }
            Node::Loop(l) => {
                if let Some(msg) = block_return_stmts_range_mismatch(declared, &l.body.statements) {
                    return Some(msg);
                }
            }
            _ => {}
        }
    }
    None
}

pub(crate) fn stmt_tail_range_mismatch(declared: &simple_parser::ast::Type, stmt: &Node) -> Option<String> {
    match stmt {
        Node::Expression(expr) => integer_literal_range_mismatch(declared, expr),
        Node::If(if_stmt) => block_tail_range_mismatch(declared, &if_stmt.then_block)
            .or_else(|| {
                if_stmt
                    .elif_branches
                    .iter()
                    .find_map(|(_, _, blk)| block_tail_range_mismatch(declared, blk))
            })
            .or_else(|| {
                if_stmt
                    .else_block
                    .as_ref()
                    .and_then(|blk| block_tail_range_mismatch(declared, blk))
            }),
        Node::Match(match_stmt) => match_stmt
            .arms
            .iter()
            .find_map(|arm| block_tail_range_mismatch(declared, &arm.body)),
        _ => None,
    }
}

/// Check the literal before coercion erases its value. An explicit cast or
/// computed expression owns its conversion and is outside this rule.
pub(crate) fn integer_literal_range_mismatch(declared: &simple_parser::ast::Type, value: &simple_parser::ast::Expr) -> Option<String> {
    use simple_parser::ast::{Expr, Type, UnaryOp};
    use simple_parser::NumericSuffix;
    if let Type::Capability { inner, .. } = declared {
        return integer_literal_range_mismatch(inner, value);
    }
    match (declared, value) {
        (_, Expr::If { then_branch, else_branch, .. }) => {
            integer_literal_range_mismatch(declared, then_branch)
                .or_else(|| else_branch.as_deref().and_then(|e| integer_literal_range_mismatch(declared, e)))
        }
        (_, Expr::Match { arms, .. }) => arms
            .iter()
            .find_map(|arm| block_tail_range_mismatch(declared, &arm.body)),
        (_, Expr::DoBlock(nodes)) | (_, Expr::UnsafeBlock(nodes, _)) => {
            nodes.last().and_then(|stmt| stmt_tail_range_mismatch(declared, stmt))
        }
        (Type::Function { ret: Some(ret), .. }, Expr::Lambda { body, .. }) => {
            if let Expr::DoBlock(nodes) = body.as_ref() {
                if let Some(msg) = block_return_stmts_range_mismatch(ret, nodes) {
                    return Some(msg);
                }
            }
            integer_literal_range_mismatch(ret, body)
        }
        _ => {
            if let Some(inner) = unwrap_optional_type(declared) {
                let target = unwrap_some_literal_arg(value).unwrap_or(value);
                return integer_literal_range_mismatch(inner, target);
            }
            match (declared, value) {
                (Type::Array { element, .. }, Expr::Array(values) | Expr::VecLiteral(values))
                    if has_narrow_integer_payload(element) =>
                {
                    values.iter().find_map(|v| integer_literal_range_mismatch(element, v))
                }
                (Type::Array { element, .. }, Expr::ArrayRepeat { value, .. }) => {
                    integer_literal_range_mismatch(element, value)
                }
                (Type::Simple(name), _) => {
                    let (negative, atom) = match value {
                        Expr::Unary { op: UnaryOp::Neg, operand } => (true, operand.as_ref()),
                        other => (false, other),
                    };
                    let n = match atom {
                        Expr::Integer(n) => i128::from(*n),
                        Expr::TypedInteger(n, NumericSuffix::U64) => i128::from(*n as u64),
                        Expr::TypedInteger(_, NumericSuffix::Unit(_) | NumericSuffix::F32 | NumericSuffix::F64) => {
                            return None
                        }
                        Expr::TypedInteger(n, _) => i128::from(*n),
                        _ => return None,
                    };
                    let n = if negative { -n } else { n };
                    let fits = match name.as_str() {
                        "i8" => i8::try_from(n).is_ok(),
                        "i16" => i16::try_from(n).is_ok(),
                        "i32" => i32::try_from(n).is_ok(),
                        "u8" => u8::try_from(n).is_ok(),
                        "u16" => u16::try_from(n).is_ok(),
                        "u32" => u32::try_from(n).is_ok(),
                        _ => return None,
                    };
                    (!fits).then(|| {
                        format!(
                            "{} type mismatch: literal {n} is out of range for {name}",
                            crate::hir::LOWERING_TYPE_ERROR_TAG
                        )
                    })
                }
                _ => None,
            }
        }
    }
}

fn annotated_initializer(let_stmt: &simple_parser::ast::LetStmt) -> Option<(&simple_parser::ast::Type, &simple_parser::ast::Expr)> {
    use simple_parser::ast::Pattern;
    let ty = match (&let_stmt.ty, &let_stmt.pattern) {
        (Some(ty), _) => ty,
        (None, Pattern::Typed { ty, .. }) => ty,
        _ => return None,
    };
    Some((ty, let_stmt.value.as_ref()?))
}

pub(crate) fn check_declared_integer_literal(
    declared: Option<&simple_parser::ast::Type>,
    value: &simple_parser::ast::Expr,
) -> Result<(), String> {
    match declared.and_then(|ty| integer_literal_range_mismatch(ty, value)) {
        Some(message) => Err(message),
        None => Ok(()),
    }
}

pub(crate) fn let_integer_literal_range_mismatch(let_stmt: &simple_parser::ast::LetStmt) -> Option<String> {
    let (ty, value) = annotated_initializer(let_stmt)?;
    integer_literal_range_mismatch(ty, value)
}

pub(crate) fn interpreted_let_literal_mismatch(let_stmt: &simple_parser::ast::LetStmt) -> Option<String> {
    let_integer_literal_range_mismatch(let_stmt).or_else(|| let_literal_mismatch(let_stmt))
}

/// Static check shared by the interpreter and the HIR/JIT lowering (bug:
/// compiler_interpreter_integration_real_gaps_found_2026-09-06, gap 2):
/// a string literal initializer for a numeric or `bool` annotated binding
/// (`val x: i64 = "s"`) is a type error, not a value to be coerced.
pub fn let_literal_mismatch(let_stmt: &simple_parser::ast::LetStmt) -> Option<String> {
    use simple_parser::ast::{Expr, Type};
    let (Type::Simple(name), value) = annotated_initializer(let_stmt)? else { return None };
    let numeric_or_bool = matches!(
        name.as_str(),
        "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64" | "bool"
    );
    match value {
        Expr::String(_) | Expr::FString { .. } | Expr::TypedString(..) if numeric_or_bool => Some(format!(
            "type mismatch: cannot initialize `{name}` binding with a text literal"
        )),
        _ => None,
    }
}
