//! Control flow expression lowering
//!
//! This module contains expression lowering logic for control flow:
//! if expressions, lambda expressions, yield expressions, and match expressions.

use simple_parser::{self as ast, ast::Mutability, ast::Pattern, Expr, MatchArm};
use std::collections::HashSet;

use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::error::{LowerError, LowerResult, LOWERING_TYPE_ERROR_TAG};
use crate::hir::lower::lowerer::Lowerer;
use crate::hir::types::*;

// `Lowerer::join_class` codes of the two classes numeric promotion joins.
const JOIN_INT: u8 = 1;
const JOIN_FLOAT: u8 = 2;
/// A function value (a lambda, a named function value, a call returning one):
/// it shares a slot only with a function of the same signature (todo 1110).
const JOIN_FN: u8 = 6;

/// Control never falls out of the end: every path returns, or stops the
/// program with `panic(..)` / `exit(..)`.
fn hir_stmts_definitely_returns(stmts: &[HirStmt]) -> bool {
    match stmts.last() {
        Some(HirStmt::Return(_)) => true,
        Some(HirStmt::Expr(inner)) => hir_expr_definitely_returns(inner),
        Some(HirStmt::If {
            then_block,
            else_block: Some(else_block),
            ..
        }) => hir_stmts_definitely_returns(then_block) && hir_stmts_definitely_returns(else_block),
        _ => false,
    }
}

pub(in crate::hir::lower) fn hir_expr_definitely_returns(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            hir_stmts_definitely_returns(stmts)
        }
        HirExprKind::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } => hir_expr_definitely_returns(then_branch) && hir_expr_definitely_returns(else_branch),
        HirExprKind::LetIn { body, .. } => hir_expr_definitely_returns(body),
        HirExprKind::BuiltinCall { name, .. } => name == "rt_panic" || name == "rt_exit",
        _ => false,
    }
}

/// An `if`/`match` arm contributes nothing to the value-position type JOIN
/// when it is BOTTOM: a bare `nil` literal, a call whose result is
/// definitionally absent (`panic(...)` lowers to a `rt_panic` `BuiltinCall`
/// typed `TypeId::NIL` — see `calls.rs` `"panic" => ... TypeId::NIL`), or the
/// arm definitely transfers control away (`return`, or a nested `if` whose
/// both branches return). Such an arm must never win the join over a sibling
/// that actually produces the value: `if c: make() else: nil` and
/// `match x: Err(e): panic(e); Ok(v): v` must both report the OTHER arm's
/// type, not `Nil`/`ANY`.
fn hir_arm_is_bottom(expr: &HirExpr) -> bool {
    expr.ty == TypeId::NIL || hir_expr_definitely_returns(expr)
}

/// An arm whose value is only an EMPTY `[]` / `{}` literal (possibly through
/// blocks, a nested match/if chain whose every value arm is such a literal).
/// Its default element/key type is not evidence about the join type, so a
/// concrete sibling must win (same rule `lower_if` applies to `[]`).
/// Bottom arms (`return`, NIL) are ignored; at least one arm must be weak.
pub(super) fn hir_value_is_weak_empty(expr: &HirExpr) -> bool {
    weak_expr(expr) == Some(true)
}

// Some(true) = weak literal, Some(false) = concrete value, None = bottom.
fn weak_expr(expr: &HirExpr) -> Option<bool> {
    if hir_arm_is_bottom(expr) {
        return None;
    }
    match &expr.kind {
        HirExprKind::Array(items) => Some(items.is_empty()),
        HirExprKind::Dict(pairs) => Some(pairs.is_empty()),
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => weak_stmts(stmts),
        HirExprKind::LetIn { body, .. } => weak_expr(body),
        // `Some([])` is as weak as `[]`: the Option wrapper adds no element evidence.
        HirExprKind::Call { func, args } if args.len() == 1 && matches!(&func.kind, HirExprKind::Global(n) if n == "Some") => {
            weak_expr(&args[0])
        }
        HirExprKind::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } => join_weak(weak_expr(then_branch), weak_expr(else_branch)),
        _ => Some(false),
    }
}

fn weak_stmts(stmts: &[HirStmt]) -> Option<bool> {
    match stmts.last() {
        Some(HirStmt::Expr(expr)) => weak_expr(expr),
        Some(HirStmt::If {
            then_block,
            else_block: Some(else_block),
            ..
        }) => join_weak(weak_stmts(then_block), weak_stmts(else_block)),
        Some(HirStmt::Return(_)) => None,
        _ => Some(false),
    }
}

fn join_weak(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    match (a, b) {
        (None, other) | (other, None) => other,
        (Some(x), Some(y)) => Some(x && y),
    }
}

/// Some(true) when the weak literal reached through `Some(..)`/blocks/ifs is a `{}`, Some(false)
/// for `[]`.
fn weak_literal_is_dict(expr: &HirExpr) -> Option<bool> {
    match &expr.kind {
        HirExprKind::Array(_) => Some(false),
        HirExprKind::Dict(_) => Some(true),
        HirExprKind::Call { func, args } if args.len() == 1 && matches!(&func.kind, HirExprKind::Global(n) if n == "Some") => {
            weak_literal_is_dict(&args[0])
        }
        HirExprKind::LetIn { body, .. } => weak_literal_is_dict(body),
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => match stmts.last() {
            Some(HirStmt::Expr(e)) => weak_literal_is_dict(e),
            _ => None,
        },
        HirExprKind::If { then_branch, else_branch: Some(else_branch), .. } => {
            weak_literal_is_dict(then_branch).or_else(|| weak_literal_is_dict(else_branch))
        }
        _ => None,
    }
}

/// An arm with no value for `Lowerer::join_value_arms` to judge: bottom, or a
/// block that ends in a statement (`continue`, `break`, an assignment, a
/// statement `if`) instead of an expression.
fn hir_arm_yields_no_value(expr: &HirExpr) -> bool {
    if hir_arm_is_bottom(expr) {
        return true;
    }
    match &expr.kind {
        HirExprKind::Block(stmts) => !matches!(stmts.last(), Some(HirStmt::Expr(tail)) if !hir_arm_yields_no_value(tail)),
        HirExprKind::LetIn { body, .. } => hir_arm_yields_no_value(body),
        HirExprKind::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } => hir_arm_yields_no_value(then_branch) && hir_arm_yields_no_value(else_branch),
        _ => false,
    }
}

/// Nesting depth down to which an array literal holds only empty literals
/// (`[]` = 1, `[[]]` and `[[], []]` = 2): below it the literal's default element
/// type is not evidence. `None` for anything else.
fn hir_hollow_literal_depth(expr: &HirExpr) -> Option<usize> {
    match &expr.kind {
        HirExprKind::Array(items) => {
            let mut depth = usize::MAX;
            for item in items {
                depth = depth.min(hir_hollow_literal_depth(item)?);
            }
            Some(if items.is_empty() { 1 } else { depth + 1 })
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => match stmts.last() {
            Some(HirStmt::Expr(tail)) => hir_hollow_literal_depth(tail),
            _ => None,
        },
        HirExprKind::LetIn { body, .. } => hir_hollow_literal_depth(body),
        // A match arm chain: every value arm must be hollow; bottom arms are ignored.
        HirExprKind::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } => match (hir_arm_is_bottom(then_branch), hir_arm_is_bottom(else_branch)) {
            (true, true) => None,
            (true, false) => hir_hollow_literal_depth(else_branch),
            (false, true) => hir_hollow_literal_depth(then_branch),
            (false, false) => Some(hir_hollow_literal_depth(then_branch)?.min(hir_hollow_literal_depth(else_branch)?)),
        },
        _ => None,
    }
}

/// The value of `expr` comes from an `if`/`else` or `match` join.
fn hir_is_value_join(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::If { else_branch: Some(_), .. } => true,
        HirExprKind::LetIn { body, .. } => hir_is_value_join(body),
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            matches!(stmts.last(), Some(HirStmt::Expr(tail)) if hir_is_value_join(tail))
        }
        _ => false,
    }
}

/// True when the arm value is concrete (not bottom, not a weak empty literal).
fn hir_value_is_concrete(expr: &HirExpr) -> bool {
    weak_expr(expr) == Some(false)
}

/// Convert the value of an int arm to the float type `target` of the join.
fn widen_arm(arm: &mut HirExpr, target: TypeId) {
    let value = std::mem::replace(
        arm,
        HirExpr {
            kind: HirExprKind::Nil,
            ty: TypeId::NIL,
        },
    );
    *arm = HirExpr {
        kind: HirExprKind::Cast {
            expr: Box::new(value),
            target,
        },
        ty: target,
    };
}

/// Some path through `expr` ends in a written `nil` / `None`. `panic(..)` has
/// the type NIL too, but it is a call and gives no value.
pub(in crate::hir::lower) fn hir_has_nil_path(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Nil => true,
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            let (mut types, mut nil) = (Vec::new(), false);
            hir_tail_arms(stmts, &mut types, &mut nil);
            nil
        }
        HirExprKind::LetIn { body, .. } => hir_has_nil_path(body),
        HirExprKind::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } => hir_has_nil_path(then_branch) || hir_has_nil_path(else_branch),
        _ => false,
    }
}

/// The value form of `x.?` (`lower_exists_check`): the payload, or nil. A bool
/// slot takes it as the answer "is present".
pub(in crate::hir::lower) fn hir_is_existence_test(expr: &HirExpr) -> bool {
    let HirExprKind::LetIn { local_idx, body, .. } = &expr.kind else {
        return false;
    };
    let HirExprKind::If {
        condition,
        then_branch,
        else_branch: Some(else_branch),
    } = &body.kind
    else {
        return false;
    };
    let asks_subject = |part: &HirExpr, function: &str| {
        matches!(&part.kind, HirExprKind::BuiltinCall { name, args }
            if name == function
                && matches!(args.as_slice(), [HirExpr { kind: HirExprKind::Local(i), .. }] if i == local_idx))
    };
    asks_subject(condition, "rt_is_present")
        && asks_subject(then_branch, "rt_unwrap_or_self")
        && matches!(else_branch.kind, HirExprKind::Nil)
}

/// The types of the values that the tail of `stmts` can give, through tail
/// `if` statements, and whether one of its paths gives nil.
fn hir_tail_arms(stmts: &[HirStmt], types: &mut Vec<TypeId>, nil: &mut bool) {
    match stmts.last() {
        Some(HirStmt::Expr(tail)) => {
            if hir_has_nil_path(tail) {
                *nil = true;
            }
            if !hir_arm_is_bottom(tail) {
                types.push(tail.ty);
            }
        }
        Some(HirStmt::If {
            then_block,
            else_block: Some(else_block),
            ..
        }) => {
            hir_tail_arms(then_block, types, nil);
            hir_tail_arms(else_block, types, nil);
        }
        _ => {}
    }
}

/// `expr` gives a value of its type `expr.ty` (not nil, not only a `return`).
fn hir_gives_typed_value(expr: &HirExpr) -> bool {
    if hir_arm_is_bottom(expr) {
        return false;
    }
    match &expr.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            let (mut types, mut nil) = (Vec::new(), false);
            hir_tail_arms(stmts, &mut types, &mut nil);
            !types.is_empty()
        }
        HirExprKind::LetIn { body, .. } => hir_gives_typed_value(body),
        _ => true,
    }
}

/// Value type of a lowered tail `if`/`else` statement: the first arm whose
/// tail value is neither bottom (NIL) nor an empty `[]` literal (its default
/// element type is not evidence, see `lower_if`); an empty literal is used
/// only when no other arm yields a value. `None` when the statement list does
/// not end in an `if` with an `else`, or no arm yields a value.
fn hir_tail_if_value_type(stmts: &[HirStmt]) -> Option<TypeId> {
    // (type, is_empty_array_literal)
    fn arm_type(stmts: &[HirStmt]) -> Option<(TypeId, bool)> {
        match stmts.last() {
            Some(HirStmt::Expr(expr)) if !hir_arm_is_bottom(expr) => {
                let empty = matches!(&expr.kind, HirExprKind::Array(items) if items.is_empty())
                    || matches!(&expr.kind, HirExprKind::Dict(pairs) if pairs.is_empty());
                Some((expr.ty, empty))
            }
            Some(HirStmt::If { .. }) => tail_if_type(stmts),
            _ => None,
        }
    }
    fn tail_if_type(stmts: &[HirStmt]) -> Option<(TypeId, bool)> {
        match stmts.last() {
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => {
                let then_ty = arm_type(then_block);
                let else_ty = arm_type(else_block);
                match (then_ty, else_ty) {
                    (Some((_, true)), Some(other @ (_, false))) => Some(other),
                    (Some(t), _) => Some(t),
                    (None, e) => e,
                }
            }
            _ => None,
        }
    }
    tail_if_type(stmts).map(|(ty, _)| ty)
}

/// True when the tail value of `expr` (through do-blocks, nested if/match) is
/// an explicit `[x; n]` repeat. That form carries real element evidence even
/// when `n` is 0 (it lowers to an empty HIR array), so it is never "weak".
fn ast_expr_tail_is_array_repeat(expr: &Expr) -> bool {
    match expr {
        Expr::ArrayRepeat { .. } => true,
        // `Some([x; 0])` keeps the repeat evidence through the Option wrapper.
        Expr::Call { callee, args, .. } if args.len() == 1 && matches!(callee.as_ref(), Expr::Identifier(n) if n == "Some") => {
            ast_expr_tail_is_array_repeat(&args[0].value)
        }
        Expr::DoBlock(stmts) => ast_stmts_tail_is_array_repeat(stmts),
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => {
            ast_expr_tail_is_array_repeat(then_branch)
                || else_branch.as_deref().is_some_and(ast_expr_tail_is_array_repeat)
        }
        Expr::Match { arms, .. } => arms.iter().any(|a| ast_stmts_tail_is_array_repeat(&a.body.statements)),
        _ => false,
    }
}

fn ast_stmts_tail_is_array_repeat(stmts: &[ast::Node]) -> bool {
    match stmts.last() {
        Some(ast::Node::Expression(e)) => ast_expr_tail_is_array_repeat(e),
        Some(ast::Node::Match(m)) => m.arms.iter().any(|a| ast_stmts_tail_is_array_repeat(&a.body.statements)),
        Some(ast::Node::If(i)) => {
            ast_stmts_tail_is_array_repeat(&i.then_block.statements)
                || i.elif_branches.iter().any(|(_, _, b)| ast_stmts_tail_is_array_repeat(&b.statements))
                || i.else_block.as_ref().is_some_and(|b| ast_stmts_tail_is_array_repeat(&b.statements))
        }
        _ => false,
    }
}

fn expr_is_empty_array_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Array(items) => items.is_empty(),
        Expr::DoBlock(stmts) => match stmts.last() {
            Some(ast::Node::Expression(tail)) => expr_is_empty_array_literal(tail),
            _ => false,
        },
        Expr::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } => expr_is_empty_array_literal(then_branch) && expr_is_empty_array_literal(else_branch),
        _ => false,
    }
}

fn retype_empty_array_branch(branch: &mut HirExpr, empty_ty: TypeId, slice_ty: TypeId) {
    match &mut branch.kind {
        HirExprKind::Array(items) if items.is_empty() => {
            branch.ty = empty_ty;
        }
        HirExprKind::Block(stmts) => {
            if let Some(HirStmt::Expr(tail)) = stmts.last_mut() {
                retype_empty_array_branch(tail, empty_ty, slice_ty);
                branch.ty = tail.ty;
            }
        }
        HirExprKind::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } => {
            retype_empty_array_branch(then_branch, empty_ty, slice_ty);
            retype_empty_array_branch(else_branch, empty_ty, slice_ty);
            branch.ty = slice_ty;
        }
        _ => {
            branch.ty = empty_ty;
        }
    }
}

/// Inside a tuple arm `(1, [], "...")`, an untyped `[]` defaulted to `[i32; 0]`
/// even when the sibling arm's tuple holds `[text]` / `[u8]` / `[Struct]` at the
/// same position. Walk matching tuple positions (through do-blocks and nested
/// `if`s) and retype only genuinely empty `[]` leaves from the concrete sibling
/// element type; `[x; 0]` repeats and populated arrays are left untouched.
/// Returns the joined tuple type (with slice types at retyped positions).
fn retype_tuple_arm_empty_arrays(
    lowerer: &mut Lowerer,
    weak: &mut HirExpr,
    weak_ast: &Expr,
    sibling: &HirExpr,
) -> Option<TypeId> {
    if ast_expr_tail_is_array_repeat(weak_ast) {
        return None;
    }
    match (&mut weak.kind, weak_ast) {
        (HirExprKind::Tuple(w_items), Expr::Tuple(w_asts)) => {
            let HirExprKind::Tuple(s_items) = &sibling.kind else {
                return None;
            };
            if w_items.len() != w_asts.len() || w_items.len() != s_items.len() {
                return None;
            }
            let mut changed = false;
            let mut weak_types = Vec::with_capacity(w_items.len());
            let mut joined_types = Vec::with_capacity(w_items.len());
            for ((w, wa), s) in w_items.iter_mut().zip(w_asts.iter()).zip(s_items.iter()) {
                if let Some(slice_ty) = retype_empty_array_against_type(lowerer, w, wa, s.ty) {
                    changed = true;
                    joined_types.push(slice_ty);
                } else {
                    joined_types.push(w.ty);
                }
                weak_types.push(w.ty);
            }
            if changed {
                weak.ty = lowerer.module.types.register(HirType::Tuple(weak_types));
                Some(lowerer.module.types.register(HirType::Tuple(joined_types)))
            } else {
                None
            }
        }
        (HirExprKind::Block(stmts), Expr::DoBlock(ast_stmts)) => {
            if let (Some(HirStmt::Expr(tail)), Some(ast::Node::Expression(ast_tail))) =
                (stmts.last_mut(), ast_stmts.last())
            {
                let joined = retype_tuple_arm_empty_arrays(lowerer, tail, ast_tail, sibling);
                if joined.is_some() {
                    weak.ty = tail.ty;
                }
                joined
            } else {
                None
            }
        }
        (
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            },
            Expr::If {
                then_branch: w_then,
                else_branch: Some(w_else),
                ..
            },
        ) => {
            let then_joined = retype_tuple_arm_empty_arrays(lowerer, then_branch, w_then, sibling);
            let else_joined = retype_tuple_arm_empty_arrays(lowerer, else_branch, w_else, sibling);
            let joined = then_joined.or(else_joined)?;
            weak.ty = joined;
            Some(joined)
        }
        _ => None,
    }
}

fn retype_empty_array_against_type(
    lowerer: &mut Lowerer,
    hir: &mut HirExpr,
    ast_expr: &Expr,
    target_ty: TypeId,
) -> Option<TypeId> {
    if ast_expr_tail_is_array_repeat(ast_expr) {
        return None;
    }
    let element = match lowerer.module.types.get(target_ty) {
        Some(HirType::Array { element, .. }) if *element != TypeId::VOID => *element,
        _ => return None,
    };
    let slice_ty = lowerer.module.types.register(HirType::Array { element, size: None });
    match (&mut hir.kind, ast_expr) {
        (HirExprKind::Array(items), Expr::Array(ast_items)) if items.is_empty() && ast_items.is_empty() => {
            hir.ty = lowerer.module.types.register(HirType::Array { element, size: Some(0) });
            Some(slice_ty)
        }
        (HirExprKind::Block(stmts), Expr::DoBlock(ast_stmts)) => {
            if let (Some(HirStmt::Expr(tail)), Some(ast::Node::Expression(ast_tail))) =
                (stmts.last_mut(), ast_stmts.last())
            {
                let joined = retype_empty_array_against_type(lowerer, tail, ast_tail, target_ty);
                if joined.is_some() {
                    hir.ty = tail.ty;
                }
                joined
            } else {
                None
            }
        }
        (
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            },
            Expr::If {
                then_branch: w_then,
                else_branch: Some(w_else),
                ..
            },
        ) => {
            let then_joined = retype_empty_array_against_type(lowerer, then_branch, w_then, target_ty);
            let else_joined = retype_empty_array_against_type(lowerer, else_branch, w_else, target_ty);
            if then_joined.is_some() || else_joined.is_some() {
                hir.ty = slice_ty;
                Some(slice_ty)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Text of the runtime "no arm matched" panic. JIT/native code carries no
/// source path at this point, so the location is the
/// line of the match (statement) or of its first arm (expression).
/// Always starts with [`crate::hir::MATCH_EXHAUSTED_PANIC_PREFIX`], which is
/// what `HirExpr::is_match_exhausted_panic` recognises.
pub(in crate::hir::lower) fn match_exhausted_message(form: &str, site: Option<(&str, usize)>) -> String {
    let mut msg = format!(
        "{}{form} exhausted without matching any pattern (no arm matched)",
        crate::hir::MATCH_EXHAUSTED_PANIC_PREFIX
    );
    if let Some((what, line)) = site {
        msg.push_str(&format!("; {what} at line {line}"));
    }
    msg
}

/// `rt_panic(msg)` typed NIL (bottom): the fail-closed tail of a match chain
/// whose subject hit no arm.
pub(in crate::hir::lower) fn match_exhausted_panic(msg: &str) -> HirExpr {
    HirExpr {
        kind: HirExprKind::BuiltinCall {
            name: "rt_panic".to_string(),
            args: vec![HirExpr {
                kind: HirExprKind::String(msg.to_string()),
                ty: TypeId::STRING,
            }],
        },
        ty: TypeId::NIL,
    }
}

/// Placeholder-lambda parameter names generated by
/// `parser/expressions/placeholder.rs` (`_` / `_1`/`_2`/... -> `__p0`,
/// `__p1`, ...). Used to scope the ANY-default fix (class 3) to exactly the
/// synthetic params the placeholder desugar introduces, never a
/// user-written unannotated lambda parameter.
fn is_placeholder_lambda_param_name(name: &str) -> bool {
    match name.strip_prefix("__p") {
        Some(rest) => !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()),
        None => false,
    }
}

impl Lowerer {
    /// The struct/class or tuple payload type of a `T?` (represented in HIR
    /// as a shared pointer to `T`), or None for every other type.
    ///
    /// Tuples are admitted alongside structs because `.0`/`.1` on a
    /// `(A, B)?` local read after a nil check hits the same boxed-`Some`
    /// receiver: without the payload projection the positional Index ran
    /// over the Option enum object's own slots, so
    /// `sqlite_format.schema._read_ident(...).0` yielded "" and `.1` nil in
    /// the native lane (every CREATE TABLE column name came back empty and
    /// devhub reported `schema column missing in table 'room'`), while the
    /// interpreter auto-unwrapped.
    pub(super) fn optional_struct_inner_type(&self, ty: TypeId) -> Option<TypeId> {
        match self.module.types.get(ty) {
            Some(HirType::Pointer {
                kind: PointerKind::Shared,
                inner,
                ..
            }) if matches!(
                self.module.types.get(*inner),
                Some(HirType::Struct { .. }) | Some(HirType::Tuple(_))
            ) =>
            {
                Some(*inner)
            }
            _ => None,
        }
    }

    /// Payload type of an `Option` enum (only `Option`, never `Result`).
    pub(crate) fn option_enum_payload(&self, ty: TypeId) -> Option<TypeId> {
        match self.module.types.get(ty) {
            Some(HirType::Enum { name, variants, .. }) if name == "Option" => variants
                .iter()
                .find(|(variant, _)| variant == "Some")
                .and_then(|(_, payload)| payload.as_ref())
                .and_then(|fields| fields.first())
                .copied(),
            _ => None,
        }
    }

    pub(super) fn result_like_payload_type(&self, ty: TypeId) -> Option<TypeId> {
        match self.module.types.get(ty) {
            Some(HirType::Enum { name, variants, .. }) if name == "Result" => {
                variants.iter().find_map(|(variant, payload)| {
                    if variant == "Ok" {
                        payload.as_ref().and_then(|fields| fields.first()).copied()
                    } else {
                        None
                    }
                })
            }
            Some(HirType::Enum { name, variants, .. }) if name == "Option" => {
                variants.iter().find_map(|(variant, payload)| {
                    if variant == "Some" {
                        payload.as_ref().and_then(|fields| fields.first()).copied()
                    } else {
                        None
                    }
                })
            }
            Some(HirType::Pointer { inner, .. }) => self.result_like_payload_type(*inner),
            _ => None,
        }
    }

    /// Both types are arrays, or both are dicts: only then may a weak empty
    /// literal defer to its sibling (an unrelated aggregate keeps the default).
    fn same_collection_kind(&self, a: TypeId, b: TypeId) -> bool {
        // Option vs Option (or the ANY-typed `Some([])` vs an Option): compare payloads.
        // Only Option enums are looked through, never Result.
        match (self.option_enum_payload(a), self.option_enum_payload(b)) {
            (Some(pa), Some(pb)) => return self.same_collection_kind(pa, pb),
            _ => {}
        }
        matches!(
            (self.module.types.get(a), self.module.types.get(b)),
            (Some(HirType::Array { .. } | HirType::Any), Some(HirType::Array { .. }))
                | (Some(HirType::Dict { .. } | HirType::Any), Some(HirType::Dict { .. }))
        )
    }

    /// `same_collection_kind` for a weak arm `weak` of type `a`. An erased (ANY) `Some([])` /
    /// `Some({})` carries its kind only in the literal, so derive array-vs-dict from it and
    /// require the sibling Option payload to match.
    fn weak_arm_matches_sibling(&self, weak: &HirExpr, a: TypeId, b: TypeId) -> bool {
        if a == TypeId::ANY {
            if let Some(payload) = self.option_enum_payload(b) {
                return match weak_literal_is_dict(weak) {
                    Some(true) => matches!(self.module.types.get(payload), Some(HirType::Dict { .. })),
                    Some(false) => matches!(self.module.types.get(payload), Some(HirType::Array { .. })),
                    None => false,
                };
            }
        }
        self.same_collection_kind(a, b)
    }

    /// Representation class of an arm type the value join can judge, or
    /// `None` for one it leaves alone (ANY, struct, enum, Option, tuple, a
    /// suffix-guessed method result): there the seed's typing is not
    /// authoritative, see `validate_declared_return_type`.
    fn join_class(&self, ty: TypeId) -> Option<u8> {
        if self.suffix_guessed_return_types.contains(&ty) {
            return None;
        }
        match self.module.types.get(ty)? {
            HirType::Bool => Some(0),
            HirType::Int { .. } => Some(JOIN_INT),
            HirType::Float { .. } if self.guessed_float_in_function.get() => None,
            HirType::Float { .. } => Some(JOIN_FLOAT),
            HirType::String => Some(3),
            HirType::Array { .. } => Some(4),
            HirType::Dict { .. } => Some(5),
            HirType::Function { .. } => Some(JOIN_FN),
            _ => None,
        }
    }

    /// The payload of `T?` / `Option<T>` when it is a plain bool, int or float.
    fn optional_scalar_payload(&self, ty: TypeId) -> Option<TypeId> {
        self.module
            .types
            .optional_inner(ty)
            .or_else(|| self.optional_enum_payload_inner(ty))
            .filter(|&inner| self.is_join_scalar(inner))
    }

    fn is_join_scalar(&self, ty: TypeId) -> bool {
        matches!(self.join_class(ty), Some(0 | JOIN_INT | JOIN_FLOAT))
    }

    /// The type of a join that has a plain scalar beside a nil or beside an
    /// optional scalar: the optional. With the scalar's own type the nil word
    /// (3) was read as the integer 3, and the integer 3 as nil.
    /// `None`: the join is not of this kind, or the payloads do not agree.
    pub(super) fn optional_scalar_join(&mut self, types: &[TypeId], nil: bool) -> Option<TypeId> {
        if !types.iter().any(|&ty| self.is_join_scalar(ty)) {
            return None;
        }
        let optional = types
            .iter()
            .copied()
            .find(|&ty| self.optional_scalar_payload(ty).is_some());
        let payload = match optional {
            Some(ty) => self.optional_scalar_payload(ty)?,
            None if nil => *types.first()?,
            None => return None,
        };
        let class = self.join_class(payload);
        let agree = types.iter().all(|&ty| {
            let arm = self.optional_scalar_payload(ty).unwrap_or(ty);
            self.is_join_scalar(arm) && self.join_class(arm) == class
        });
        if !agree {
            return None;
        }
        match optional {
            Some(ty) if self.module.types.optional_inner(ty).is_some() => Some(ty),
            _ => Some(self.module.types.register_optional(payload)),
        }
    }

    /// One function type for two function values, or `None` when their
    /// signatures conflict (todo 1110, "like Rust"). A parameter or result
    /// that an unannotated lambda left as `any` (or that carries only a
    /// suffix-guessed type) is an inference variable: it takes the other
    /// side's type. Every other position must be the same type.
    /// Compare whether two `HirType::Function` types mark the same parameter
    /// positions as `&mut` (absent row means no borrowed parameters).
    pub(crate) fn borrowed_params_agree(&self, a: TypeId, b: TypeId) -> bool {
        let ra = self.fn_type_borrowed_params.get(&a);
        let rb = self.fn_type_borrowed_params.get(&b);
        match (ra, rb) {
            (None, None) => true,
            (Some(x), Some(y)) => x.len() == y.len() && x.iter().zip(y.iter()).all(|(l, r)| l.is_some() == r.is_some()),
            (Some(x), None) => x.iter().all(Option::is_none),
            (None, Some(y)) => y.iter().all(Option::is_none),
        }
    }

    pub(crate) fn unify_fn_types(&mut self, a: TypeId, b: TypeId) -> Option<TypeId> {
        if a == b {
            return Some(a);
        }
        if !self.borrowed_params_agree(a, b) {
            return None;
        }
        let (Some(HirType::Function { params: pa, ret: ra }), Some(HirType::Function { params: pb, ret: rb })) =
            (self.module.types.get(a).cloned(), self.module.types.get(b).cloned())
        else {
            return None;
        };
        if pa.len() != pb.len() {
            return None;
        }
        let mut params = Vec::with_capacity(pa.len());
        for (&x, &y) in pa.iter().zip(pb.iter()) {
            params.push(self.unify_fn_position(x, y)?);
        }
        let ret = self.unify_fn_position(ra, rb)?;
        if params == pa && ret == ra {
            return Some(a);
        }
        if params == pb && ret == rb {
            return Some(b);
        }
        let unified = self.module.types.register(HirType::Function { params, ret });
        if let Some(row) = self
            .fn_type_borrowed_params
            .get(&a)
            .or_else(|| self.fn_type_borrowed_params.get(&b))
            .cloned()
        {
            if row.iter().any(Option::is_some) {
                self.fn_type_borrowed_params.insert(unified, row);
            }
        }
        Some(unified)
    }

    fn optional_position_payload(&self, ty: TypeId) -> Option<TypeId> {
        self.module
            .types
            .optional_inner(ty)
            .or_else(|| self.option_enum_payload(ty))
            .or_else(|| self.option_payload(ty))
    }

    fn unify_fn_position(&mut self, x: TypeId, y: TypeId) -> Option<TypeId> {
        if self.fn_position_is_open(x) {
            return Some(y);
        }
        if self.fn_position_is_open(y) {
            return Some(x);
        }
        let mut visited = std::collections::HashSet::new();
        if self.hir_types_structurally_equal(x, y, &mut visited, 0) {
            return Some(x);
        }
        if let (Some(px), Some(py)) = (self.optional_position_payload(x), self.optional_position_payload(y)) {
            let unified_payload = self.unify_fn_position(px, py)?;
            if px == unified_payload && self.module.types.optional_inner(x).is_some() {
                return Some(x);
            }
            if py == unified_payload && self.module.types.optional_inner(y).is_some() {
                return Some(y);
            }
            if px == unified_payload {
                return Some(x);
            }
            if py == unified_payload {
                return Some(y);
            }
            return Some(self.module.types.register_optional(unified_payload));
        }
        if self.array_types_agree(x, y) {
            return Some(self.unsized_array(x, y));
        }
        self.unify_fn_types(x, y)
    }

    /// Two array types whose elements agree, whatever their `size` (todo
    /// 1140). An array literal's inferred type carries `size: Some(n)`, so
    /// `\x: [x, x]` answered `[f64; 2]` and was rejected against a declared
    /// `fn(f64) -> [f64]`, printed as two identical signatures. The size is
    /// not part of an array's identity: every array value is the same
    /// `rt_array_new` handle (MIR and codegen never read `size`), and
    /// `val a: [f64; 3] = [1.0, 2.0]` is accepted. Two sizes that are both
    /// given must still be equal: a declared `[T; 3]` is read at index 2 and
    /// binds a const-generic `N` (`mir/lower/lowering_core.rs`), so `[T; 2]`
    /// does not fit it. This runs for a value against a declared slot and
    /// for a join alike (`unify_fn_types` serves both), so two literals of
    /// different lengths do not join either. Elements are compared strictly
    /// (structurally, by the same rule), so `[text]` still differs from
    /// `[f64]` and no `any` element is opened.
    pub(crate) fn array_types_agree(&self, x: TypeId, y: TypeId) -> bool {
        let (
            Some(HirType::Array { element: ex, size: sx }),
            Some(HirType::Array { element: ey, size: sy }),
        ) = (self.module.types.get(x), self.module.types.get(y))
        else {
            return false;
        };
        if matches!((sx, sy), (Some(a), Some(b)) if a != b) {
            return false;
        }
        let (ex, ey) = (*ex, *ey);
        let mut visited = std::collections::HashSet::new();
        ex == ey || self.hir_types_structurally_equal(ex, ey, &mut visited, 0) || self.array_types_agree(ex, ey)
    }

    /// The join of two agreeing array types: `ty` when both carry the same
    /// size, else `ty` unsized.
    fn unsized_array(&mut self, ty: TypeId, other: TypeId) -> TypeId {
        let other_size = match self.module.types.get(other) {
            Some(HirType::Array { size, .. }) => *size,
            _ => None,
        };
        match self.module.types.get(ty) {
            Some(HirType::Array { element, size: Some(n) }) if other_size != Some(*n) => {
                let element = *element;
                self.module.types.register(HirType::Array { element, size: None })
            }
            _ => ty,
        }
    }

    /// `Result<any, E>` for a `Result<T, E>` subject: the type of what a `?`
    /// returns early (only the `Err` variant). `None` for any other subject.
    fn result_err_only_type(&mut self, subject_ty: TypeId) -> Option<TypeId> {
        let Some(HirType::Enum { name, variants, generic_params, is_generic_template, type_bindings }) =
            self.module.types.get(subject_ty).cloned()
        else {
            return None;
        };
        if name != "Result" || !type_bindings.contains_key("T") || !type_bindings.contains_key("E") {
            return None;
        }
        let mut type_bindings = type_bindings;
        type_bindings.insert("T".to_string(), TypeId::ANY);
        let variants = variants
            .into_iter()
            .map(|(v, payload)| if v == "Ok" { (v, payload.map(|p| vec![TypeId::ANY; p.len()])) } else { (v, payload) })
            .collect();
        let id = self.module.types.register(HirType::Enum { name, variants, generic_params, is_generic_template, type_bindings });
        self.try_err_only_types.insert(id);
        Some(id)
    }

    /// Read-only counterpart to `unify_fn_types`: whether two function types
    /// unify without registering a new type in the module registry.
    pub(crate) fn fn_types_unify(&self, a: TypeId, b: TypeId) -> bool {
        if a == b {
            return true;
        }
        if !self.borrowed_params_agree(a, b) {
            return false;
        }
        let (Some(HirType::Function { params: pa, ret: ra }), Some(HirType::Function { params: pb, ret: rb })) =
            (self.module.types.get(a), self.module.types.get(b))
        else {
            return false;
        };
        if pa.len() != pb.len() {
            return false;
        }
        pa.iter().zip(pb.iter()).all(|(&x, &y)| self.fn_positions_unify(x, y))
            && self.fn_positions_unify(*ra, *rb)
    }

    pub(super) fn fn_positions_unify(&self, x: TypeId, y: TypeId) -> bool {
        if self.fn_position_is_open(x) || self.fn_position_is_open(y) {
            return true;
        }
        let mut visited = std::collections::HashSet::new();
        if self.hir_types_structurally_equal(x, y, &mut visited, 0) {
            return true;
        }
        if let (Some(px), Some(py)) = (self.optional_position_payload(x), self.optional_position_payload(y)) {
            return self.fn_positions_unify(px, py);
        }
        // The same array rule as `unify_fn_position` (todo 1140).
        self.array_types_agree(x, y) || self.fn_types_unify(x, y)
    }

    /// A function type position an unannotated lambda left open (see
    /// `unify_fn_types`).
    pub(crate) fn fn_position_is_open(&self, t: TypeId) -> bool {
        matches!(self.module.types.get(t), Some(HirType::Any)) || self.suffix_guessed_return_types.contains(&t)
    }

    /// Whether `value` has a concrete parameter or result type where
    /// `declared` is still open.
    pub(crate) fn fn_type_fills_open_position(&self, declared: TypeId, value: TypeId) -> bool {
        let (Some(HirType::Function { params: pd, ret: rd }), Some(HirType::Function { params: pv, ret: rv })) =
            (self.module.types.get(declared), self.module.types.get(value))
        else {
            return false;
        };
        let fills = |d: TypeId, v: TypeId| self.fn_position_is_open(d) && !self.fn_position_is_open(v);
        pd.len() == pv.len() && (pd.iter().zip(pv.iter()).any(|(&d, &v)| fills(d, v)) || fills(*rd, *rv))
    }

    /// Two function types with the same parameter and result types.
    pub(crate) fn fn_types_equal(&self, a: TypeId, b: TypeId) -> bool {
        let mut visited = std::collections::HashSet::new();
        self.borrowed_params_agree(a, b)
            && self.hir_types_structurally_equal(a, b, &mut visited, 0)
    }

    /// The signature of `e` when it is known to be a lambda closure: a lambda
    /// literal, a composition block, an immutable local bound to one
    /// (`fn_local_resolved_sigs`, which also holds what it was bound to since),
    /// or `if`/`match` arms that all are. Only such a value may have its open
    /// positions unified with a concrete signature: a closure adapts to the
    /// boundary it is called through, while any other value typed
    /// `fn(_) -> _` (a parameter, an element, a call result) may be a
    /// function compiled for one concrete signature.
    pub(crate) fn lambda_closure_signature(&self, e: &HirExpr, ctx: &FunctionContext) -> Option<TypeId> {
        match &e.kind {
            HirExprKind::Lambda { .. } => Some(e.ty),
            HirExprKind::Local(index) => ctx
                .fn_local_resolved_sigs
                .get(&ctx.canonical_fn_local(*index))
                .copied(),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => match stmts.last() {
                Some(HirStmt::Expr(tail)) => self.lambda_closure_signature(tail, ctx).map(|_| e.ty),
                _ => None,
            },
            HirExprKind::LetIn { body, .. } => self.lambda_closure_signature(body, ctx).map(|_| e.ty),
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                self.lambda_closure_signature(then_branch, ctx)?;
                self.lambda_closure_signature(else_branch, ctx)?;
                Some(e.ty)
            }
            _ => None,
        }
    }

    /// Collect the type of every explicit `return` statement inside a lambda
    /// body, stopping at nested callable/actor/generator/future boundaries so
    /// an inner lambda's own `return` never leaks into an outer lambda's
    /// return-type set. `return` with no expression records `TypeId::NIL`.
    pub(crate) fn collect_lambda_early_return_types(body: &HirExpr) -> Vec<TypeId> {
        let mut out = Vec::new();
        walk_return_expr(body, &mut |value| {
            push_unique_return(&mut out, value.map_or(TypeId::NIL, |e| e.ty));
        });
        out
    }

    /// All explicit early-`return` expression types of closure value `e` (same
    /// shapes as `lambda_closure_signature`, plus any local carrying recorded
    /// closure early returns).
    pub(crate) fn closure_early_return_types(&self, e: &HirExpr, ctx: &FunctionContext) -> Vec<TypeId> {
        match &e.kind {
            HirExprKind::Lambda { body, .. } => Self::collect_lambda_early_return_types(body),
            HirExprKind::Local(index) => ctx
                .fn_local_early_returns
                .get(index)
                .or_else(|| ctx.fn_local_early_returns.get(&ctx.canonical_fn_local(*index)))
                .cloned()
                .unwrap_or_default(),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => match stmts.last() {
                Some(HirStmt::Expr(tail)) => self.closure_early_return_types(tail, ctx),
                _ => Vec::new(),
            },
            HirExprKind::LetIn { body, .. } => self.closure_early_return_types(body, ctx),
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                let mut out = self.closure_early_return_types(then_branch, ctx);
                for ty in self.closure_early_return_types(else_branch, ctx) {
                    if !out.contains(&ty) {
                        out.push(ty);
                    }
                }
                out
            }
            _ => Vec::new(),
        }
    }

    /// Whether the closure value `e` (same shapes as
    /// `lambda_closure_signature`) produces its result only at its tail: no
    /// explicit or implied early `return` anywhere in the lambda body.
    pub(crate) fn closure_result_is_tail_only(&self, e: &HirExpr, ctx: &FunctionContext) -> bool {
        match &e.kind {
            HirExprKind::Lambda { body, .. } => !format!("{body:?}").contains("Return("),
            HirExprKind::Local(index) => ctx
                .fn_locals_literal_tail_only
                .contains(&ctx.canonical_fn_local(*index)),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => match stmts.last() {
                Some(HirStmt::Expr(tail)) => self.closure_result_is_tail_only(tail, ctx),
                _ => false,
            },
            HirExprKind::LetIn { body, .. } => self.closure_result_is_tail_only(body, ctx),
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => self.closure_result_is_tail_only(then_branch, ctx)
                && self.closure_result_is_tail_only(else_branch, ctx),
            _ => false,
        }
    }

    /// A value the active lambda gives back, at its end or through `return`,
    /// for the result type `expected`.
    ///
    /// A lambda that declares its result (`fn(x: i64) -> u8: 7`) takes what a
    /// named function with that result takes (`hir_types_compatible`) and
    /// converts it the same way: the wrapping block is lowered like the end of
    /// a function (`lower_block_expr` boxes `x` for `-> i64?`). An integer
    /// becomes a float and a number changes width here. An `any` stays open.
    ///
    /// Left as it is, so the caller refuses it (E1003): nil or nothing, a
    /// number for `bool`, an optional for a result that is not that optional.
    /// Also another type argument (`Result<i64, text>` for `Result<text, text>`,
    /// see `type_arguments_conflict`), and any other `Result` in an `early`
    /// return: only a `?` is judged by its error type alone.
    /// Convert integer arms/payloads inside an optional-integer lambda result
    /// (`if x > 1: x else: nil`, `match`, `Some(x)`) to the declared optional
    /// integer type `expected` (with payload `target_int`), updating enclosing
    /// control-expression types from the old optional integer type to `expected`.
    /// Never converts floats to integers.
    fn coerce_lambda_optional_int_value(
        &self,
        expr: HirExpr,
        expected: TypeId,
        target_int: TypeId,
        ctx: &FunctionContext,
    ) -> HirExpr {
        let is_int = |ty: TypeId| matches!(self.module.types.get(ty), Some(HirType::Int { .. }));
        let updated_ty = |current_ty: TypeId, has_target: bool, has_expected: bool| -> TypeId {
            if has_expected {
                return expected;
            }
            if let Some(opt_inner) = self.optional_declared_payload(current_ty) {
                if is_int(opt_inner) && opt_inner != target_int {
                    return expected;
                }
            }
            if is_int(current_ty) && has_target {
                return target_int;
            }
            if current_ty == TypeId::NIL && has_target {
                return expected;
            }
            current_ty
        };
        let HirExpr { kind, mut ty } = expr;
        match kind {
            HirExprKind::LetIn { local_idx, value, body } => {
                let body = Box::new(self.coerce_lambda_optional_int_value(*body, expected, target_int, ctx));
                ty = updated_ty(ty, body.ty == target_int, body.ty == expected);
                HirExpr {
                    kind: HirExprKind::LetIn { local_idx, value, body },
                    ty,
                }
            }
            HirExprKind::If {
                condition,
                then_branch,
                else_branch: Some(else_branch),
            } => {
                let then_branch = Box::new(self.coerce_lambda_optional_int_value(*then_branch, expected, target_int, ctx));
                let else_branch = Box::new(self.coerce_lambda_optional_int_value(*else_branch, expected, target_int, ctx));
                ty = updated_ty(
                    ty,
                    then_branch.ty == target_int || else_branch.ty == target_int,
                    then_branch.ty == expected || else_branch.ty == expected,
                );
                HirExpr {
                    kind: HirExprKind::If {
                        condition,
                        then_branch,
                        else_branch: Some(else_branch),
                    },
                    ty,
                }
            }
            HirExprKind::Block(mut stmts) => {
                self.coerce_lambda_optional_int_tail(&mut stmts, expected, target_int, ctx);
                let has_target = Self::stmts_tail_matches_type(&stmts, target_int);
                let has_expected = Self::stmts_tail_matches_type(&stmts, expected);
                ty = updated_ty(ty, has_target, has_expected);
                HirExpr {
                    kind: HirExprKind::Block(stmts),
                    ty,
                }
            }
            HirExprKind::UnsafeBlock {
                mut statements,
                capabilities,
            } => {
                self.coerce_lambda_optional_int_tail(&mut statements, expected, target_int, ctx);
                let has_target = Self::stmts_tail_matches_type(&statements, target_int);
                let has_expected = Self::stmts_tail_matches_type(&statements, expected);
                ty = updated_ty(ty, has_target, has_expected);
                HirExpr {
                    kind: HirExprKind::UnsafeBlock {
                        statements,
                        capabilities,
                    },
                    ty,
                }
            }
            HirExprKind::Call { func, mut args }
                if args.len() == 1
                    && matches!(
                        &func.kind,
                        HirExprKind::Global(name)
                            if matches!(name.as_str(), "Some" | "Option::Some" | "Option.Some" | "Option_dot_Some")
                    ) =>
            {
                let arg = args.remove(0);
                let arg = if is_int(arg.ty) && arg.ty != target_int {
                    HirExpr {
                        kind: HirExprKind::Cast {
                            expr: Box::new(arg),
                            target: target_int,
                        },
                        ty: target_int,
                    }
                } else {
                    arg
                };
                HirExpr {
                    kind: HirExprKind::Call { func, args: vec![arg] },
                    ty,
                }
            }
            other => {
                let leaf = HirExpr { kind: other, ty };
                if is_int(leaf.ty)
                    && leaf.ty != target_int
                    && !self.is_slot_yielding_array_accessor(&leaf)
                    && !self.suffix_guessed_return_types.contains(&leaf.ty)
                    && !self.is_erased_runtime_value_expr(&leaf, Some(ctx))
                {
                    HirExpr {
                        kind: HirExprKind::Cast {
                            expr: Box::new(leaf),
                            target: target_int,
                        },
                        ty: target_int,
                    }
                } else {
                    leaf
                }
            }
        }
    }

    fn coerce_lambda_optional_int_tail(
        &self,
        body: &mut [HirStmt],
        expected: TypeId,
        target_int: TypeId,
        ctx: &FunctionContext,
    ) {
        match body.last_mut() {
            Some(HirStmt::Expr(expr)) => {
                let value = std::mem::replace(
                    expr,
                    HirExpr {
                        kind: HirExprKind::Nil,
                        ty: TypeId::NIL,
                    },
                );
                *expr = self.coerce_lambda_optional_int_value(value, expected, target_int, ctx);
            }
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => {
                self.coerce_lambda_optional_int_tail(then_block, expected, target_int, ctx);
                self.coerce_lambda_optional_int_tail(else_block, expected, target_int, ctx);
            }
            _ => {}
        }
    }

    fn stmts_tail_matches_type(stmts: &[HirStmt], target: TypeId) -> bool {
        match stmts.last() {
            Some(HirStmt::Expr(e)) => e.ty == target,
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => Self::stmts_tail_matches_type(then_block, target) || Self::stmts_tail_matches_type(else_block, target),
            _ => false,
        }
    }

    pub(in crate::hir::lower) fn lambda_result_value(
        &mut self,
        expr: HirExpr,
        expected: TypeId,
        early: bool,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let mut expr = self.narrowed_value_for_slot(expr, expected, ctx);
        if !ctx.lambda_return_declared {
            return Ok(expr);
        }
        self.reject_array_element_mismatch(expected, &expr, "the result of the lambda")?;
        self.reject_out_of_range_literal(expected, &expr, "the result of the lambda")?;
        if !hir_expr_definitely_returns(&expr) {
            let allows_nil = self.is_option_type(expected)
                || matches!(
                    self.module.types.get(expected),
                    Some(HirType::Pointer {
                        kind: PointerKind::RawConst | PointerKind::RawMut,
                        ..
                    })
                );
            if !allows_nil && Self::expr_has_nil_return_path(&expr, expected == TypeId::BOOL) {
                let want = self.signature_type_name(expected);
                return Err(LowerError::Unsupported(format!(
                    "{LOWERING_TYPE_ERROR_TAG} type mismatch: lambda return type is declared `{want}` but returns `nil`; declare `-> {want}?` or return a value"
                )));
            }
            if expected == TypeId::BOOL {
                self.validate_bool_return_expr(&expr, ctx)?;
            }
            if let Some(expected_payload) = self.optional_declared_payload(expected) {
                if !matches!(expected_payload, TypeId::ANY | TypeId::VOID | TypeId::NIL) {
                    self.validate_optional_return_payload(expected, expected_payload, &expr, ctx)?;
                }
            }
        }
        if self.is_float_or_optional_float(expected) {
            expr = self.coerce_return_float_value(expr, expected, ctx);
        } else if let Some(target_int) = self
            .optional_declared_payload(expected)
            .filter(|&p| matches!(self.module.types.get(p), Some(HirType::Int { .. })))
        {
            expr = self.coerce_lambda_optional_int_value(expr, expected, target_int, ctx);
        }
        let found = expr.ty;
        if self.fn_positions_unify(expected, found) {
            return Ok(expr);
        }
        let number = Self::is_numeric_type_id;
        let slot = self.option_payload(expected).unwrap_or(expected);
        if matches!(found, TypeId::NIL | TypeId::VOID)
            || (slot == TypeId::BOOL && number(found))
            || self.is_option_type(found)
            || self.type_arguments_conflict(slot, found, 0)
            || (early && matches!(self.module.types.get(found), Some(HirType::Enum { name, .. }) if name == "Result"))
            || !(self.hir_types_compatible(slot, found) || self.is_single_char_literal_for_char(slot, &expr))
        {
            return Ok(expr);
        }
        if number(slot) && number(found) && slot != found {
            expr = HirExpr {
                kind: HirExprKind::Cast {
                    expr: Box::new(expr),
                    target: slot,
                },
                ty: slot,
            };
        }
        Ok(HirExpr {
            kind: HirExprKind::Block(vec![HirStmt::Expr(expr)]),
            ty: expected,
        })
    }

    /// Whether two types of the same shape are known to hold different types:
    /// `G<i64>` and `G<text>`, `Dict<text, i64>` and `Dict<text, f64>`. Nothing
    /// converts the contents, so the slot would read them as the wrong type. An
    /// open or erased argument (`any`) is no conflict, but for a float payload.
    /// A struct literal `G(v: x)` names no argument, so it is one.
    fn type_arguments_conflict(&self, a: TypeId, b: TypeId, depth: usize) -> bool {
        let (Some(ta), Some(tb)) = (self.module.types.get(a), self.module.types.get(b)) else {
            return false;
        };
        if a == b || depth > 16 || matches!(ta, HirType::Any) || matches!(tb, HirType::Any) {
            return false;
        }
        let differ = |x: &TypeId, y: &TypeId| self.type_arguments_conflict(*x, *y, depth + 1);
        if let (Some(x), Some(y)) = (self.option_payload(a), self.option_payload(b)) {
            return differ(&x, &y);
        }
        match (ta, tb) {
            (HirType::Array { size: Some(0), .. }, _) | (_, HirType::Array { size: Some(0), .. }) => false,
            (HirType::Array { element: x, .. }, HirType::Array { element: y, .. }) => differ(x, y),
            (HirType::Dict { key: ka, value: va }, HirType::Dict { key: kb, value: vb }) => {
                differ(ka, kb) || differ(va, vb)
            }
            (HirType::Tuple(xs), HirType::Tuple(ys)) => {
                xs.len() != ys.len() || xs.iter().zip(ys).any(|(x, y)| differ(x, y))
            }
            (HirType::Function { params: xs, ret: x }, HirType::Function { params: ys, ret: y }) => {
                xs.len() != ys.len() || xs.iter().zip(ys).any(|(x, y)| differ(x, y)) || differ(x, y)
            }
            (HirType::Pointer { inner: x, .. }, HirType::Pointer { inner: y, .. }) => differ(x, y),
            (HirType::Struct { name: n, type_bindings: xs, .. }, HirType::Struct { name: m, type_bindings: ys, .. })
                if n == m =>
            {
                xs.len() != ys.len() || xs.iter().any(|(name, x)| ys.get(name).is_none_or(|y| differ(x, y)))
            }
            // The payload of an open enum (`Result<any, text>` from a generic
            // call) is a tagged word: a float slot would read it as raw bits.
            (HirType::Enum { name: n, type_bindings: xs, .. }, HirType::Enum { name: m, type_bindings: ys, .. })
                if n == m =>
            {
                let float = |t: &TypeId| matches!(self.module.types.get(*t), Some(HirType::Float { .. }));
                let open = |t: &TypeId| matches!(self.module.types.get(*t), Some(HirType::Any));
                xs.len() != ys.len()
                    || xs.iter().any(|(name, x)| {
                        ys.get(name)
                            .is_none_or(|y| differ(x, y) || (open(x) && float(y)) || (float(x) && open(y)))
                    })
            }
            // The contents of a container are not converted.
            _ => depth > 0 && !self.fn_positions_unify(a, b),
        }
    }

    /// Whether an explicit early `return` of type `ret_ty` inside a lambda
    /// closure fits the declared fn-slot result type `slot_ret`.
    pub(crate) fn lambda_early_return_fits(&self, slot_ret: TypeId, ret_ty: TypeId) -> bool {
        if slot_ret == TypeId::VOID || self.fn_position_is_open(slot_ret) || self.fn_position_is_open(ret_ty) {
            return true;
        }
        // A `?` propagation (`result_err_only_type`) returns only an `Err`:
        // it fits any `Result` slot whose error type fits. Other forms of a
        // mismatch fall through to the checks below.
        if self.try_err_only_types.contains(&ret_ty) {
            if let (
                Some(HirType::Enum { name: slot_name, type_bindings: slot_b, .. }),
                Some(HirType::Enum { type_bindings, .. }),
            ) = (self.module.types.get(slot_ret), self.module.types.get(ret_ty))
            {
                if slot_name == "Result" {
                    if let (Some(&e), Some(&slot_e)) = (type_bindings.get("E"), slot_b.get("E")) {
                        let mut visited = std::collections::HashSet::new();
                        if self.fn_positions_unify(slot_e, e) || self.hir_types_structurally_equal(slot_e, e, &mut visited, 0)
                        {
                            return true;
                        }
                    }
                }
            }
        }
        if self.unproven_array_literals.contains(&ret_ty) {
            return false;
        }
        if self.literal_result_fits(slot_ret, ret_ty) {
            return true;
        }
        if self.fn_types_unify(slot_ret, ret_ty) {
            return true;
        }
        if ret_ty == TypeId::NIL {
            return matches!(
                self.module.types.get(slot_ret),
                Some(HirType::Nil | HirType::Pointer { kind: PointerKind::Shared, .. })
            ) || matches!(self.module.types.get(slot_ret), Some(HirType::Enum { name, .. }) if name == "Option");
        }
        match (self.module.types.get(slot_ret), self.module.types.get(ret_ty)) {
            (
                Some(HirType::Pointer {
                    kind: PointerKind::Shared,
                    capability: ast::ReferenceCapability::Shared,
                    inner,
                }),
                _,
            ) => {
                let inner = *inner;
                if let Some(payload) = self.option_enum_payload(ret_ty) {
                    if self.lambda_early_return_fits(inner, payload) {
                        return true;
                    }
                }
                if self.lambda_early_return_fits(inner, ret_ty) {
                    return true;
                }
            }
            (Some(HirType::Enum { name, .. }), _) if name == "Option" => {
                if let Some(slot_payload) = self.option_enum_payload(slot_ret) {
                    if let Some(ret_payload) = self.option_enum_payload(ret_ty) {
                        if self.lambda_early_return_fits(slot_payload, ret_payload) {
                            return true;
                        }
                    }
                    if let Some(HirType::Pointer {
                        kind: PointerKind::Shared,
                        inner,
                        ..
                    }) = self.module.types.get(ret_ty)
                    {
                        if self.lambda_early_return_fits(slot_payload, *inner) {
                            return true;
                        }
                    }
                }
            }
            _ => {}
        }
        false
    }

    /// First early-return type of a closure that disagrees with `slot_ret`, or
    /// `None` when every early return fits (or `slot_ret` is `VOID`/open).
    pub(crate) fn first_mismatched_lambda_early_return(
        &self,
        slot_ret: TypeId,
        early_returns: &[TypeId],
    ) -> Option<TypeId> {
        if slot_ret == TypeId::VOID || self.fn_position_is_open(slot_ret) {
            return None;
        }
        early_returns
            .iter()
            .copied()
            .find(|&ret_ty| !self.lambda_early_return_fits(slot_ret, ret_ty))
    }

    /// Reject an incompatible explicit `return` inside a lambda whose
    /// contextual `fn(...) -> expected_ret` slot type is already known.
    pub(crate) fn reject_lambda_early_return_mismatch(
        &self,
        expected_ret: TypeId,
        found_ty: TypeId,
        line: Option<usize>,
    ) -> LowerResult<()> {
        if self.lambda_early_return_fits(expected_ret, found_ty) {
            return Ok(());
        }
        let loc = match line {
            Some(line) => {
                let file = self.body_diagnostic_file();
                if file.is_empty() {
                    format!(" (return at line {line})")
                } else {
                    format!(" ({file}, return at line {line})")
                }
            }
            None => String::new(),
        };
        Err(LowerError::Unsupported(format!(
            "{LOWERING_TYPE_ERROR_TAG} type mismatch: result differs — lambda early `return` has type `{}` (expected `{}`); \
             a function value keeps one signature{loc}",
            self.signature_type_name(found_ty),
            self.signature_type_name(expected_ret),
        )))
    }

    /// Reject a closure carrying an incompatible early `return` when it flows
    /// into a `fn(...) -> slot_ret` slot (annotated binding, assignment,
    /// struct field, function return, or `if`/`match` arm join).
    pub(crate) fn reject_closure_early_return_mismatch(
        &self,
        slot_ty: TypeId,
        value: &HirExpr,
        slot: &str,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        let Some(HirType::Function { ret: slot_ret, .. }) = self.module.types.get(slot_ty) else {
            return Ok(());
        };
        let slot_ret = *slot_ret;
        let early_returns = self.closure_early_return_types(value, ctx);
        if let Some(bad_ret) = self.first_mismatched_lambda_early_return(slot_ret, &early_returns) {
            return Err(LowerError::Unsupported(format!(
                "{LOWERING_TYPE_ERROR_TAG} type mismatch: {slot} is declared `{}` but receives a closure whose early `return` has type `{}` (expected `{}`, result differs); \
                 a function value keeps one signature",
                self.signature_type_name(slot_ty),
                self.signature_type_name(bad_ret),
                self.signature_type_name(slot_ret),
            )));
        }
        Ok(())
    }

    /// A function type whose result holds a sized array (an array literal)
    /// under tuples and arrays.
    pub(crate) fn fn_result_holds_array_literal(&self, fn_ty: TypeId) -> bool {
        fn holds(lowerer: &Lowerer, ty: TypeId, depth: usize) -> bool {
            if depth > 16 {
                return false;
            }
            match lowerer.module.types.get(ty) {
                Some(HirType::Tuple(items)) => items.iter().any(|&t| holds(lowerer, t, depth + 1)),
                Some(HirType::Array { size: Some(_), .. }) => true,
                Some(HirType::Array { element, size: None }) => holds(lowerer, *element, depth + 1),
                _ => false,
            }
        }
        match self.module.types.get(fn_ty) {
            Some(HirType::Function { ret, .. }) => holds(self, *ret, 0),
            _ => false,
        }
    }

    /// Two judged types that cannot share one slot: different classes, or
    /// arrays whose element types disagree (`[f64]` vs `[i64]`). `hollow` is
    /// the depth below which one side is only empty literals
    /// (`hir_hollow_literal_depth`): nothing is compared past it.
    fn join_types_disagree(&self, a: TypeId, b: TypeId, hollow: Option<usize>) -> bool {
        if hollow == Some(0) {
            return false;
        }
        let (Some(ca), Some(cb)) = (self.join_class(a), self.join_class(b)) else {
            return false;
        };
        match (self.module.types.get(a), self.module.types.get(b)) {
            (Some(HirType::Array { element: ea, .. }), Some(HirType::Array { element: eb, .. })) => {
                self.join_types_disagree(*ea, *eb, hollow.map(|d| d - 1))
            }
            _ => ca != cb,
        }
    }

    pub(crate) fn join_type_name(&self, ty: TypeId) -> String {
        match self.module.types.get(ty) {
            Some(HirType::Bool) => "bool".to_string(),
            Some(HirType::String) => "text".to_string(),
            Some(HirType::Float { bits }) => format!("f{bits}"),
            Some(HirType::Int { bits, signedness }) => {
                format!("{}{bits}", if matches!(signedness, Signedness::Unsigned) { "u" } else { "i" })
            }
            Some(HirType::Array { element, .. }) => format!("[{}]", self.join_type_name(*element)),
            Some(HirType::Dict { key, value }) => {
                format!("Dict<{}, {}>", self.join_type_name(*key), self.join_type_name(*value))
            }
            Some(HirType::Function { params, ret }) => {
                let ps: Vec<String> = params.iter().map(|&p| self.join_type_name(p)).collect();
                format!("fn({}) -> {}", ps.join(", "), self.join_type_name(*ret))
            }
            _ => "_".to_string(),
        }
    }

    /// `join_type_name` that also names structs, enums, tuples and `any`, so a
    /// function-signature mismatch never prints two identical `fn(_, _) -> _`.
    pub(crate) fn signature_type_name(&self, ty: TypeId) -> String {
        match self.module.types.get(ty) {
            Some(HirType::Any) => "any".to_string(),
            Some(HirType::Void) => "()".to_string(),
            Some(HirType::Struct { name, fields, .. }) => format!("{name}{{{} fields}}", fields.len()),
            Some(HirType::Enum { name, .. }) => name.clone(),
            Some(HirType::Tuple(elems)) => {
                let es: Vec<String> = elems.iter().map(|&e| self.signature_type_name(e)).collect();
                format!("({})", es.join(", "))
            }
            Some(HirType::Array { element, .. }) => format!("[{}]", self.signature_type_name(*element)),
            Some(HirType::Function { params, ret }) => {
                let ps: Vec<String> = params.iter().map(|&p| self.signature_type_name(p)).collect();
                format!("fn({}) -> {}", ps.join(", "), self.signature_type_name(*ret))
            }
            _ => self.join_type_name(ty),
        }
    }

    /// The first parameter/result position where two function types differ,
    /// with both sides' types and ids (diagnostic detail for E1003).
    pub(crate) fn fn_signature_difference(&self, a: TypeId, b: TypeId) -> Option<String> {
        let (Some(HirType::Function { params: pa, ret: ra }), Some(HirType::Function { params: pb, ret: rb })) =
            (self.module.types.get(a), self.module.types.get(b))
        else {
            return None;
        };
        if pa.len() != pb.len() {
            return Some(format!("arity {} vs {}", pa.len(), pb.len()));
        }
        let positions = pa
            .iter()
            .zip(pb.iter())
            .enumerate()
            .map(|(i, (&x, &y))| (format!("parameter {}", i + 1), x, y))
            .chain(std::iter::once(("result".to_string(), *ra, *rb)));
        for (label, x, y) in positions {
            let mut visited = std::collections::HashSet::new();
            if !self.hir_types_structurally_equal(x, y, &mut visited, 0) {
                // The type printer omits an array's size: name it when it is
                // the only visible difference (`[f64]` vs `[f64]`).
                let sizes = match (self.module.types.get(x), self.module.types.get(y)) {
                    (Some(HirType::Array { size: sx, .. }), Some(HirType::Array { size: sy, .. }))
                        if sx != sy && self.signature_type_name(x) == self.signature_type_name(y) =>
                    {
                        let n = |s: &Option<usize>| s.map_or("unsized".to_string(), |n| n.to_string());
                        format!(", array size {} vs {}", n(sx), n(sy))
                    }
                    _ => String::new(),
                };
                return Some(format!(
                    "{label} differs: `{}` (type #{}) vs `{}` (type #{}){sizes}",
                    self.signature_type_name(x),
                    x.0,
                    self.signature_type_name(y),
                    y.0
                ));
            }
        }
        None
    }

    /// A float-typed `if`/`match` join stored into an integer slot (annotated
    /// binding, assignment target, struct field). The int -> float promotion
    /// of `join_value_arms` must never reach an int slot silently.
    pub(in crate::hir::lower) fn reject_float_join_for_int_slot(
        &self,
        expected: TypeId,
        value: &HirExpr,
        slot: &str,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        if hir_is_value_join(value) {
            self.reject_float_for_int_slot(expected, value, slot)?;
        }
        self.census_option_slot(expected, value, slot, ctx)?;
        Ok(())
    }

    pub(super) fn is_scalar_join_with_nil(&self, value: &HirExpr) -> bool {
        self.optional_scalar_payload(value.ty).is_some() && hir_has_nil_path(value)
    }

    /// `if c: 3 else: nil` is an optional. In a slot declared as the plain
    /// number or bool its nil would be read as 0 or false.
    pub(in crate::hir::lower) fn reject_nil_join_for_scalar_slot(
        &self,
        expected: TypeId,
        value: &HirExpr,
        slot: &str,
    ) -> LowerResult<()> {
        if !self.is_join_scalar(expected)
            || !self.is_scalar_join_with_nil(value)
            || (expected == TypeId::BOOL && hir_is_existence_test(value))
        {
            return Ok(());
        }
        let name = self.join_type_name(expected);
        self.locate_in_function(Err(LowerError::Unsupported(format!(
            "{LOWERING_TYPE_ERROR_TAG} type mismatch: {slot} is declared as `{name}` but one arm of its value is `nil`; \
             declare `{name}?` or give that arm a `{name}`"
        ))))
    }

    /// Typed join of two value-position `if`/`match` arms. The first concrete
    /// arm's type used to win and the sibling was read through it as garbage
    /// (`1` vs `"a"`, `{}` vs `5`, `[f64]` vs `[i64]`).
    ///
    /// - int vs float: the language's implicit int -> float widening (same
    ///   rule as mixed arithmetic); the int arm is converted and the join is
    ///   the float type. A float join stored into an int slot is E1003
    ///   (`reject_float_join_for_int_slot`, index, argument, return).
    /// - any other disagreement is a compile-time type error in safe code.
    ///   Only `unsafe` code and functions of a script entry file (`.shs` /
    ///   `.sscript`, see `set_entry_script_mode`) keep the untyped join.
    ///
    /// Bottom arms, weak empty literals against the same collection kind and
    /// types `join_class` does not judge are left to the existing rules.
    /// `labels` name the two arms in the message.
    fn join_value_arms(
        &mut self,
        then_arm: &mut HirExpr,
        else_arm: &mut HirExpr,
        ty: &mut TypeId,
        labels: (&str, &str),
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        // A `nil` VALUE arm (not a `return`) beside a function arm would be
        // called through nil later; nil is unsafe-only, so safe code may not
        // put it in a function-valued slot (todo 1110).
        // (Lambda and local arms: the shapes MIR's removed closure-local
        // guard refused; a named function value beside nil was never judged.)
        let fn_arm = |arm: &HirExpr| {
            matches!(arm.kind, HirExprKind::Lambda { .. } | HirExprKind::Local(_))
                && matches!(self.module.types.get(arm.ty), Some(HirType::Function { .. }))
        };
        let nil_value_arm = |arm: &HirExpr| arm.ty == TypeId::NIL && !hir_expr_definitely_returns(arm);
        if ctx.unsafe_depth == 0
            && ((fn_arm(then_arm) && nil_value_arm(else_arm)) || (nil_value_arm(then_arm) && fn_arm(else_arm)))
        {
            return Err(LowerError::Unsupported(format!(
                "{LOWERING_TYPE_ERROR_TAG} type mismatch: value arms disagree: one arm is a function and the other \
                 is `nil`, which is not callable (nil is allowed only inside `unsafe`)"
            )));
        }
        let then_arm_ty = then_arm.ty;
        let nil = hir_has_nil_path(then_arm) || hir_has_nil_path(else_arm);
        // An int beside an optional float widens as beside a plain float.
        for (int_arm, sibling) in [(&mut *then_arm, else_arm.ty), (&mut *else_arm, then_arm_ty)] {
            if let Some(target) = self.optional_scalar_payload(sibling) {
                if self.join_class(target) == Some(JOIN_FLOAT)
                    && self.join_class(int_arm.ty) == Some(JOIN_INT)
                    && hir_gives_typed_value(int_arm)
                {
                    widen_arm(int_arm, target);
                }
            }
        }
        let types: Vec<TypeId> = [&*then_arm, &*else_arm]
            .into_iter()
            .filter(|arm| hir_gives_typed_value(arm))
            .map(|arm| arm.ty)
            .collect();
        if let Some(joined) = self.optional_scalar_join(&types, nil) {
            *ty = joined;
            return Ok(());
        }
        let script_fn = crate::hir::lower::lowerer::entry_script_mode() && self.current_function_owner.is_none();
        let optional_beside_other_scalar = types.len() == 2
            && types.iter().any(|&ty| self.is_join_scalar(ty))
            && types.iter().any(|&ty| self.optional_scalar_payload(ty).is_some());
        if optional_beside_other_scalar && ctx.unsafe_depth == 0 && !script_fn {
            return Err(LowerError::Unsupported(format!(
                "{LOWERING_TYPE_ERROR_TAG} type mismatch: value arms disagree: {} is `{}` but {} is `{}`; \
                 give every arm one type (convert explicitly)",
                labels.0,
                self.join_type_name(then_arm.ty),
                labels.1,
                self.join_type_name(else_arm.ty)
            )));
        }
        if hir_arm_yields_no_value(then_arm) || hir_arm_yields_no_value(else_arm) {
            return Ok(());
        }
        // A dict literal is a dict whatever (dynamic) type the seed gave it.
        let class = |arm: &HirExpr| match arm.kind {
            HirExprKind::Dict(_) => Some(5),
            _ => self.join_class(arm.ty),
        };
        let (Some(a), Some(b)) = (class(then_arm), class(else_arm)) else {
            return Ok(());
        };
        if (a == JOIN_INT && b == JOIN_FLOAT) || (a == JOIN_FLOAT && b == JOIN_INT) {
            let (int_arm, target) = if a == JOIN_INT { (then_arm, else_arm.ty) } else { (else_arm, then_arm.ty) };
            widen_arm(int_arm, target);
            *ty = target;
            return Ok(());
        }
        let both_concrete = hir_value_is_concrete(then_arm) && hir_value_is_concrete(else_arm);
        let (then_hollow, else_hollow) = (hir_hollow_literal_depth(then_arm), hir_hollow_literal_depth(else_arm));
        let hollow = [then_hollow, else_hollow].into_iter().flatten().min();
        // A function arm joined with a scalar or with a function of another
        // signature is not exempt for `unsafe` code or scripts: the joined
        // slot is called through its one declared signature (todo 1110).
        // Two function arms unify (an unannotated lambda position takes the
        // sibling's type); the join is the unified signature, so a further
        // arm is judged against what these two settled.
        // Only an arm known to be a lambda closure may have open positions
        // filled by its sibling (`lambda_closure_signature`).
        let (then_sig, else_sig) =
            (self.lambda_closure_signature(then_arm, ctx), self.lambda_closure_signature(else_arm, ctx));
        let (then_ty, else_ty) = (then_sig.unwrap_or(then_arm.ty), else_sig.unwrap_or(else_arm.ty));
        let fn_join = if a == JOIN_FN && b == JOIN_FN {
            self.unify_fn_types(then_ty, else_ty).filter(|&joined| {
                (then_sig.is_some() || self.fn_types_equal(then_ty, joined))
                    && (else_sig.is_some() || self.fn_types_equal(else_ty, joined))
            })
        } else {
            None
        };
        let fn_mismatch = (a == JOIN_FN || b == JOIN_FN) && fn_join.is_none();
        if let Some(joined) = fn_join {
            self.reject_closure_early_return_mismatch(joined, then_arm, labels.0, ctx)?;
            self.reject_closure_early_return_mismatch(joined, else_arm, labels.1, ctx)?;
            *ty = joined;
        }
        let disagree = fn_mismatch
            || a != b
            || (both_concrete && self.join_types_disagree(then_arm.ty, else_arm.ty, hollow));
        // A nested hollow then-arm (`[[]]`) defers to its concrete sibling, as a
        // plain `[]` already does in the callers.
        if !disagree && a == b && then_hollow.is_some_and(|d| d > 1) && else_hollow.is_none() {
            *ty = else_arm.ty;
        }
        if !disagree || ((ctx.unsafe_depth > 0 || script_fn) && !fn_mismatch) {
            return Ok(());
        }
        let mut site = format!("`{}`", self.current_function_name.as_deref().unwrap_or("<module>"));
        if let Some(line) = self.current_function_line {
            site.push_str(&format!(" (fn at line {line}"));
            if let Some(owner) = self.current_function_owner.as_deref() {
                site.push_str(&format!(" of {}", owner.trim_start_matches(r"\\?\")));
            }
            site.push(')');
        }
        let name = |arm: &HirExpr| match arm.kind {
            HirExprKind::Array(ref items) if items.is_empty() => "[]".to_string(),
            HirExprKind::Dict(_) if self.join_class(arm.ty).is_none() => "Dict".to_string(),
            _ => self.join_type_name(arm.ty),
        };
        let exemption = if fn_mismatch {
            "a function-valued slot keeps one signature, in `unsafe` code and scripts too"
        } else {
            "only `unsafe` code or a script may mix arm types"
        };
        let msg = format!(
            "{LOWERING_TYPE_ERROR_TAG} type mismatch: value arms disagree in {site}: {} is `{}` but {} is `{}`; \
             give every arm one type (convert explicitly, or wrap the alternatives in an enum) -- {exemption}",
            labels.0,
            name(then_arm),
            labels.1,
            name(else_arm)
        );
        Err(LowerError::Unsupported(msg))
    }

    /// Lower an if expression to HIR
    ///
    /// Result type follows the then branch, except an empty array literal
    /// acquires its element type from the sibling array branch.
    /// Else branch is optional.
    fn should_propagate_branch_target(&self, target: TypeId) -> bool {
        target == TypeId::BOOL
            || matches!(target, TypeId::F32 | TypeId::F64)
            || matches!(
                self.option_payload(target).or_else(|| self.optional_enum_payload_inner(target)),
                Some(TypeId::F32 | TypeId::F64)
            )
            || matches!(self.module.types.get(target), Some(HirType::Function { .. }))
            || matches!(
                self.module.types.get(target),
                Some(HirType::Array { element, .. }) if self.is_optional_source_type(*element)
            )
    }

    fn lower_if_arm_expr(&mut self, arm: &Expr, join_arms: bool, ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        if join_arms {
            return self.lower_expr(arm, ctx);
        }
        let saved_tail = std::mem::replace(&mut ctx.in_tail_block, false);
        let res = match arm {
            Expr::If {
                let_pattern: elif_pat,
                condition: elif_cond,
                then_branch: elif_then,
                else_branch: elif_else,
            } => self.lower_if_with(elif_pat.as_ref(), elif_cond, elif_then, elif_else.as_deref(), false, ctx),
            Expr::DoBlock(stmts) if stmts.len() == 1 => match &stmts[0] {
                simple_parser::ast::Node::Expression(Expr::If {
                    let_pattern: elif_pat,
                    condition: elif_cond,
                    then_branch: elif_then,
                    else_branch: elif_else,
                }) => self.lower_if_with(elif_pat.as_ref(), elif_cond, elif_then, elif_else.as_deref(), false, ctx),
                _ => self.lower_expr(arm, ctx),
            },
            _ => self.lower_expr(arm, ctx),
        };
        ctx.in_tail_block = saved_tail;
        res
    }

    pub(super) fn lower_if(
        &mut self,
        let_pattern: Option<&Pattern>,
        condition: &Expr,
        then_branch: &Expr,
        else_branch: Option<&Expr>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        self.lower_if_with(let_pattern, condition, then_branch, else_branch, true, ctx)
    }

    pub(in crate::hir::lower) fn lower_if_with(
        &mut self,
        let_pattern: Option<&Pattern>,
        condition: &Expr,
        then_branch: &Expr,
        else_branch: Option<&Expr>,
        join_arms: bool,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // `if val PAT = expr: a else: b` used as an EXPRESSION must thread the
        // pattern binding into the then-arm's scope, exactly like the statement
        // form (`Node::If` in stmt_lowering.rs). This arm previously discarded
        // `let_pattern` (it matched with `..` at the lower_expr call site), so the
        // bound name was never registered as a local. Under `lenient_types` the
        // unresolved name silently became `HirExprKind::Global`, which lowers to
        // `MirInst::GlobalLoad` and finally dies in LLVM codegen with
        // "llvm global load referenced undeclared symbol `<name>`".
        //
        // The tree-walking interpreter had the identical defect and was fixed
        // separately (see interpreter/expr/control.rs and
        // doc/08_tracking/bug/if_val_expression_form_binding_lost_2026-07-20.md);
        // the compiled HIR/MIR/LLVM path was left behind, which is why no
        // interpreter spec catches this.
        if let Some(pattern) = let_pattern {
            return self.lower_if_let_expr_with(pattern, condition, then_branch, else_branch, join_arms, ctx);
        }
        let saved_target = self.expected_target_type.take();
        let cond_res = self.lower_condition(condition, ctx);
        let cond_hir = match cond_res {
            Ok(hir) => Box::new(hir),
            Err(e) => {
                self.expected_target_type = saved_target;
                return Err(e);
            }
        };
        if join_arms {
            if let Some(target) = saved_target.filter(|&t| self.should_propagate_branch_target(t)) {
                self.expected_target_type = Some(target);
            }
        }
        let base_places = ctx.presence_guarded_places.clone();
        let mut cleared_places = vec![false; base_places.len()];
        let mut then_names = Vec::new();
        super::super::stmt_lowering::collect_presence_guard_subjects(condition, &mut then_names);
        super::super::stmt_lowering::filter_place_subjects_for_condition(condition, &mut then_names, ctx);
        let guarded_depth = ctx.presence_guarded.len();
        let guarded_places_depth = ctx.presence_guarded_places.len();
        for subject in &then_names {
            match subject {
                super::super::stmt_lowering::PlaceSubject::Name(name) => {
                    if let Some(idx) = ctx.lookup(name) {
                        ctx.presence_guarded.push(idx);
                    }
                }
                super::super::stmt_lowering::PlaceSubject::Place(key) => {
                    if !ctx.presence_guarded_places.contains(key) {
                        ctx.presence_guarded_places.push(key.clone());
                    }
                }
            }
        }
        if !ctx.presence_guarded_places.is_empty() {
            let mut local_bindings = Vec::new();
            super::super::stmt_lowering::invalidate_presence_guarded_places_in_expr(
                then_branch,
                &mut local_bindings,
                ctx,
                false,
            );
        }
        let then_result = self.lower_if_arm_expr(then_branch, join_arms, ctx);
        ctx.presence_guarded.truncate(guarded_depth);
        ctx.presence_guarded_places.truncate(guarded_places_depth);
        super::super::stmt_lowering::record_cleared_places(
            &base_places,
            &ctx.presence_guarded_places,
            &mut cleared_places,
        );
        ctx.presence_guarded_places.clone_from(&base_places);
        self.expected_target_type = saved_target;
        let mut then_hir = Box::new(then_result?);
        let mut else_hir = if let Some(eb) = else_branch {
            let mut else_names = Vec::new();
            super::super::stmt_lowering::collect_absence_guard_subjects(condition, &mut else_names);
            super::super::stmt_lowering::filter_place_subjects_for_condition(condition, &mut else_names, ctx);
            let guarded_depth = ctx.presence_guarded.len();
            let guarded_places_depth = ctx.presence_guarded_places.len();
            for subject in &else_names {
                match subject {
                    super::super::stmt_lowering::PlaceSubject::Name(name) => {
                        if let Some(idx) = ctx.lookup(name) {
                            ctx.presence_guarded.push(idx);
                        }
                    }
                    super::super::stmt_lowering::PlaceSubject::Place(key) => {
                        if !ctx.presence_guarded_places.contains(key) {
                            ctx.presence_guarded_places.push(key.clone());
                        }
                    }
                }
            }
            if !ctx.presence_guarded_places.is_empty() {
                let mut local_bindings = Vec::new();
                super::super::stmt_lowering::invalidate_presence_guarded_places_in_expr(
                    eb,
                    &mut local_bindings,
                    ctx,
                    false,
                );
            }
            let else_result = self.lower_if_arm_expr(eb, join_arms, ctx);
            ctx.presence_guarded.truncate(guarded_depth);
            ctx.presence_guarded_places.truncate(guarded_places_depth);
            super::super::stmt_lowering::record_cleared_places(
                &base_places,
                &ctx.presence_guarded_places,
                &mut cleared_places,
            );
            self.expected_target_type = saved_target;
            Some(Box::new(else_result?))
        } else {
            None
        };
        ctx.presence_guarded_places = base_places;
        super::super::stmt_lowering::apply_cleared_places(&mut ctx.presence_guarded_places, &cleared_places);

        let mut ty = then_hir.ty;
        // Class 5: a bottom then-arm (bare `nil`, `panic(...)`, or a
        // definitely-returning branch) must not win the join over a real
        // else-arm value. The symmetric case (else bottom, then real) needs
        // no extra handling: `ty` already defaults to `then_hir.ty` above.
        if let Some(other) = else_hir.as_ref() {
            if hir_arm_is_bottom(&then_hir) && !hir_arm_is_bottom(other) {
                ty = other.ty;
            }
            // A then-arm that is only an empty `[]`/`{}` (directly or through a
            // nested match/if chain, see `hir_value_is_weak_empty`) is not
            // evidence about the join type: a concrete else-arm wins.
            if hir_value_is_weak_empty(&then_hir)
                && hir_value_is_concrete(other)
                && other.ty != TypeId::ANY
                && self.weak_arm_matches_sibling(&then_hir, then_hir.ty, other.ty)
                && !ast_expr_tail_is_array_repeat(then_branch)
            {
                ty = other.ty;
            }
        }
        if let Some(other) = else_hir.as_mut() {
            // An empty literal's configured default (normally i32) is not
            // evidence about the sibling's elements. Keeping it here narrows
            // struct elements to i32 when a conditional array (inline or
            // multiline DoBlock, including `if ...: [] elif ...` chains where
            // the sibling may be typed Array or dynamic ANY) is later iterated.
            // Restrict contextualization to actual empty literals: a populated
            // or explicitly typed array must never be silently reinterpreted.
            let then_empty = expr_is_empty_array_literal(then_branch);
            let else_empty = else_branch.is_some_and(expr_is_empty_array_literal);
            if then_empty != else_empty {
                let sibling_ty = if then_empty { other.ty } else { then_hir.ty };
                let inferred_elem = match self.module.types.get(sibling_ty) {
                    Some(HirType::Array { element, .. }) => Some(*element),
                    Some(HirType::Any) => Some(TypeId::ANY),
                    _ if sibling_ty == TypeId::ANY => Some(TypeId::ANY),
                    _ => None,
                };
                if let Some(element) = inferred_elem {
                    let empty_ty = self.module.types.register(HirType::Array { element, size: Some(0) });
                    let slice_ty = self.module.types.register(HirType::Array { element, size: None });
                    if then_empty {
                        retype_empty_array_branch(&mut then_hir, empty_ty, slice_ty);
                    } else {
                        retype_empty_array_branch(other, empty_ty, slice_ty);
                    }
                    ty = slice_ty;
                }
            }
            if let Some(joined) = retype_tuple_arm_empty_arrays(self, &mut then_hir, then_branch, other) {
                ty = joined;
            }
            if let Some(eb) = else_branch {
                if let Some(joined) = retype_tuple_arm_empty_arrays(self, other, eb, &then_hir) {
                    ty = joined;
                }
            }
        }
        if join_arms {
            self.reject_uninferred_join(&then_hir, else_hir.as_deref(), ctx)?;
            if let Some(other) = else_hir.as_mut() {
                self.join_value_arms(&mut then_hir, other, &mut ty, ("the then-arm", "the else-arm"), ctx)?;
            }
        } else {
            ty = TypeId::VOID;
        }

        Ok(HirExpr {
            kind: HirExprKind::If {
                condition: cond_hir,
                then_branch: then_hir,
                else_branch: else_hir,
            },
            ty,
        })
    }

    /// Lower `if val PAT = subject: then else: else` in EXPRESSION position.
    ///
    /// Mirrors the statement lowering in `stmt_lowering.rs` (`Node::If` with a
    /// `let_pattern`), but produces a value instead of a statement list. The
    /// subject store and the pattern payload extraction are emitted as HIR
    /// statements wrapped in `HirExprKind::Block`, the same shape match-arm
    /// bindings use (`lower_match_arms`).
    fn lower_if_let_expr_with(
        &mut self,
        pattern: &Pattern,
        condition: &Expr,
        then_branch: &Expr,
        else_branch: Option<&Expr>,
        join_arms: bool,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // `if val v = expr.?:` parses `expr.?` as `Expr::ExistsCheck` (a bool
        // presence check). Combined with a `val` binding the intent is "bind v to
        // the unwrapped value", so unwrap one ExistsCheck layer to keep the
        // subject Option-typed. Same reasoning as the statement path.
        let saved_target = self.expected_target_type.take();
        let was_exists_check = matches!(condition, Expr::ExistsCheck(_));
        let condition_expr = match condition {
            Expr::ExistsCheck(inner) => inner.as_ref(),
            other => other,
        };
        let subject_hir = match self.lower_subject_for_patterns(condition_expr, [pattern], true, ctx) {
            Ok(hir) => hir,
            Err(e) => {
                self.expected_target_type = saved_target;
                return Err(e);
            }
        };
        let subject_ty = subject_hir.ty;
        if let Err(e) = self.validate_result_presence_binding(subject_ty, pattern, condition) {
            self.expected_target_type = saved_target;
            return Err(e);
        }

        // Temp local holding the subject value, so the pattern condition and the
        // payload extraction both read it without re-evaluating the expression.
        let subject_idx = ctx.locals.len();
        ctx.add_local("$if_let_subject".to_string(), subject_ty, Mutability::Immutable);
        self.carry_optional_trait_subject(condition_expr, subject_idx, ctx);
        let store_stmt = HirStmt::Let {
            local_index: subject_idx,
            ty: subject_ty,
            value: Some(subject_hir),
        };

        // The expression-form `if val` reaches here without a span of its own
        // (`lower_if_let_expr` takes the pattern and condition, not the
        // statement), so CLEAR rather than leave the previous arm's span in
        // place -- a stale location is worse than none.
        self.current_pattern_span = None;
        let cond_hir = self.if_let_pattern_condition(subject_idx, subject_ty, pattern, was_exists_check, ctx)?;

        // Register the bindings BEFORE lowering the then-branch: this is the step
        // whose absence caused the undeclared-global defect.
        let bindings = self.extract_pattern_bindings(pattern, subject_ty);
        let previous_bindings = self.register_match_bindings(pattern, &bindings, ctx);
        let binding_stmts = self.build_if_let_binding_stmts(pattern, subject_idx, subject_ty, &bindings, ctx);

        let base_places = ctx.presence_guarded_places.clone();
        let mut cleared_places = vec![false; base_places.len()];
        if !ctx.presence_guarded_places.is_empty() {
            let mut local_bindings = Vec::new();
            super::super::stmt_lowering::invalidate_presence_guarded_places_in_expr(
                then_branch,
                &mut local_bindings,
                ctx,
                false,
            );
        }
        let branch_target = if join_arms {
            saved_target.filter(|&t| self.should_propagate_branch_target(t))
        } else {
            None
        };
        self.expected_target_type = branch_target;
        let then_res = self.lower_if_arm_expr(then_branch, join_arms, ctx);
        self.expected_target_type = saved_target;
        let then_hir = then_res?;
        super::super::stmt_lowering::record_cleared_places(
            &base_places,
            &ctx.presence_guarded_places,
            &mut cleared_places,
        );
        ctx.presence_guarded_places.clone_from(&base_places);
        let mut ty = then_hir.ty;
        let mut then_hir = if binding_stmts.is_empty() {
            then_hir
        } else {
            let mut stmts = binding_stmts;
            stmts.push(HirStmt::Expr(then_hir));
            HirExpr {
                kind: HirExprKind::Block(stmts),
                ty,
            }
        };

        // Bindings leave name scope, but the locals stay in `ctx.locals` so the
        // indices already baked into the HIR remain valid.
        self.restore_match_bindings(previous_bindings, ctx);

        let mut else_hir = if let Some(eb) = else_branch {
            if !ctx.presence_guarded_places.is_empty() {
                let mut local_bindings = Vec::new();
                super::super::stmt_lowering::invalidate_presence_guarded_places_in_expr(
                    eb,
                    &mut local_bindings,
                    ctx,
                    false,
                );
            }
            self.expected_target_type = branch_target;
            let expr_res = self.lower_if_arm_expr(eb, join_arms, ctx);
            self.expected_target_type = saved_target;
            let expr = expr_res?;
            super::super::stmt_lowering::record_cleared_places(
                &base_places,
                &ctx.presence_guarded_places,
                &mut cleared_places,
            );
            Some(Box::new(expr))
        } else {
            None
        };
        ctx.presence_guarded_places = base_places;
        super::super::stmt_lowering::apply_cleared_places(&mut ctx.presence_guarded_places, &cleared_places);
        if join_arms {
            if let Some(other) = else_hir.as_mut() {
                self.join_value_arms(&mut then_hir, other, &mut ty, ("the then-arm", "the else-arm"), ctx)?;
            }
        } else {
            ty = TypeId::VOID;
        }

        let if_expr = HirExpr {
            kind: HirExprKind::If {
                condition: Box::new(cond_hir),
                then_branch: Box::new(then_hir),
                else_branch: else_hir,
            },
            ty,
        };

        // The subject store must run before the test, so the whole form becomes a
        // block whose value is the if-expression.
        Ok(HirExpr {
            kind: HirExprKind::Block(vec![store_stmt, HirStmt::Expr(if_expr)]),
            ty,
        })
    }

    /// Lower a lambda expression to HIR
    ///
    /// Captures variables based on capture_all flag:
    /// - true: captures all immutable variables from outer scope
    /// - false: only captures variables explicitly used in body
    ///
    /// Parameters default to I64 type if not explicitly typed.
    /// Result type is taken from the lambda body.
    pub(super) fn lower_lambda(
        &mut self,
        params: &[ast::LambdaParam],
        body: &Expr,
        capture_all: bool,
        explicit_return_type: Option<&ast::Type>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let inferred_param_types: Vec<TypeId> = self
            .expected_target_type
            .and_then(|ty| match self.module.types.get(ty) {
                Some(crate::hir::HirType::Function { params: fn_params, .. }) if fn_params.len() == params.len() => {
                    Some(fn_params.clone())
                }
                _ => None,
            })
            .unwrap_or_default();
        self.lower_lambda_with_param_types(params, body, capture_all, explicit_return_type, ctx, &inferred_param_types)
    }

    /// Unannotated callback parameters receive the collection element types.
    /// Explicit annotations take precedence over the contextual types.
    pub(super) fn lower_lambda_with_param_types(
        &mut self,
        params: &[ast::LambdaParam],
        body: &Expr,
        capture_all: bool,
        explicit_return_type: Option<&ast::Type>,
        ctx: &mut FunctionContext,
        inferred_param_types: &[TypeId],
    ) -> LowerResult<HirExpr> {
        if !std::mem::take(&mut ctx.lowering_val_lambda) && params.iter().any(|p| p.default.is_some()) {
            return Err(LowerError::Unsupported(DEFAULT_LAMBDA_AS_VALUE.to_string()));
        }
        // Track captured variables from outer scope
        let captures: Vec<usize> = if capture_all {
            // Capture all immutable variables from outer scope
            ctx.locals.iter().enumerate().map(|(i, _)| i).collect()
        } else {
            // Analyze body to determine which variables are actually used
            let used_vars = collect_used_identifiers(body);
            ctx.locals
                .iter()
                .enumerate()
                .filter(|(_, local)| used_vars.contains(&local.name))
                .map(|(i, _)| i)
                .collect()
        };

        // Collect parameter names and types
        let param_info: Vec<(String, TypeId)> = params
            .iter()
            .enumerate()
            .map(|(index, p)| {
                let ty = if let Some(ref t) = p.ty {
                    self.resolve_type(t).unwrap_or(TypeId::I64)
                } else if let Some(inferred) = inferred_param_types.get(index).copied() {
                    // An expected fn/callee param type IS available at this
                    // call site (e.g. `array_sort_by`, `.map`/`.filter`/`.any`/`.all`) —
                    // always prefer it, for placeholder params exactly as for
                    // a named unannotated one.
                    inferred
                } else if is_placeholder_lambda_param_name(&p.name) {
                    // Class 3: a placeholder-lambda param (`_`/`_1`/`_2` desugared
                    // to `__p0`/`__p1`/...) with no expected type available
                    // must default to ANY, not I64. Defaulting to I64 made
                    // `_.flag` receiver type "proven scalar", so even the
                    // ANY-safe codegen guard (class 1/2) took the raw `icmp`/
                    // field-access path instead of the dynamic one, and a
                    // non-numeric receiver (e.g. a struct's `.flag` field)
                    // silently mis-executed instead of routing dynamically.
                    TypeId::ANY
                } else {
                    // A NAMED unannotated param with no expected type is an
                    // erased `ANY` too. It used to default to I64, which made
                    // the lambda decode every argument as an integer: a
                    // `val u = \x: x` handed text, a float or a struct (e.g.
                    // `["a", "b"].map(u)`, or any call through a declared
                    // `fn(T) -> T` / `fn(any) -> any` boundary) returned a
                    // garbage integer with no fallback. `ANY` is a tagged
                    // word; the body's operators dispatch on it at run time.
                    TypeId::ANY
                };
                (p.name.clone(), ty)
            })
            .collect();

        let saved_locals_len = ctx.locals.len();
        let saved_local_map = ctx.local_map.clone();
        let mut param_local_indices = Vec::with_capacity(param_info.len());
        // Add lambda parameters to context as locals for body lowering
        for (name, ty) in &param_info {
            let local_index = ctx.add_local(name.clone(), *ty, simple_parser::ast::Mutability::Immutable);
            param_local_indices.push(local_index);
        }

        // Lower the lambda body with access to parameters. Typed params carry
        // their unit identity into the body (SPL-UNIT-002); untyped ones
        // shadow any outer local of the same name. An explicit `-> RetType` on
        // `fn(...) -> RetType:` takes precedence over the contextual fn slot.
        let explicit_ret = explicit_return_type
            .and_then(|t| self.resolve_type(t).ok())
            .filter(|ty| {
                *ty != TypeId::ANY
                    && *ty != TypeId::VOID
                    && *ty != TypeId::NIL
                    && !matches!(self.module.types.get(*ty), Some(HirType::Tuple(v)) if v.is_empty())
            });
        let contextual_ret = self.expected_target_type.and_then(|ty| match self.module.types.get(ty) {
            Some(crate::hir::HirType::Function { ret, .. }) if *ret != TypeId::ANY && *ret != TypeId::VOID => Some(*ret),
            _ => None,
        });
        let lambda_body_expected = explicit_ret.or(contextual_ret);
        let prev_expected = std::mem::replace(&mut self.expected_target_type, lambda_body_expected);
        let prev_lambda_return_expected = std::mem::replace(&mut ctx.lambda_return_expected, Some(lambda_body_expected));
        let prev_lambda_return_declared = std::mem::replace(&mut ctx.lambda_return_declared, explicit_ret.is_some());
        // Isolate presence guards across lambda boundaries: a lambda may run
        // later after outer guards no longer hold, and defining an uninvoked
        // lambda must not invalidate the enclosing function's guards (TODO 1222).
        let saved_presence_guarded = std::mem::take(&mut ctx.presence_guarded);
        let saved_presence_guarded_places = std::mem::take(&mut ctx.presence_guarded_places);
        // Clone-save function-local import tables so nested `fn` bodies inherit
        // enclosing function-local `use` bindings without leaking their own
        // `use` statements back into the enclosing function.
        let saved_local_fn_import_bindings = self.local_fn_import_bindings.clone();
        let saved_local_fn_glob_sources = self.local_fn_glob_sources.clone();
        let saved_local_fn_module_namespaces = self.local_fn_module_namespaces.clone();
        let saved_local_fn_global_scope = self.local_fn_saved_global_scope.take();
        let unit_scope = self.enter_lambda_unit_scope(params, ctx);
        let body_result = if !matches!(body, Expr::DoBlock(_)) {
            if let Some(bdd_stmts) = self.try_lower_bdd_assertion_in_lambda(body, ctx)? {
                Ok(HirExpr {
                    kind: HirExprKind::Block(bdd_stmts),
                    ty: TypeId::NIL,
                })
            } else {
                self.lower_expr(body, ctx)
            }
        } else {
            self.lower_expr(body, ctx)
        };
        Self::leave_lambda_unit_scope(unit_scope, ctx);
        let body_result = body_result.and_then(|expr| match lambda_body_expected {
            Some(expected_ret) => self.lambda_result_value(expr, expected_ret, false, ctx),
            None => Ok(expr),
        });
        self.restore_local_fn_global_scope(body_result.is_ok());
        self.local_fn_saved_global_scope = saved_local_fn_global_scope;
        self.local_fn_import_bindings = saved_local_fn_import_bindings;
        self.local_fn_glob_sources = saved_local_fn_glob_sources;
        self.local_fn_module_namespaces = saved_local_fn_module_namespaces;
        ctx.presence_guarded = saved_presence_guarded;
        ctx.presence_guarded_places = saved_presence_guarded_places;
        ctx.lambda_return_expected = prev_lambda_return_expected;
        ctx.lambda_return_declared = prev_lambda_return_declared;
        self.expected_target_type = prev_expected;
        let body_hir = Box::new(body_result?);
        let mut body_ty = body_hir.ty;
        // When every control-flow path through the lambda body terminates in an
        // explicit `return` (e.g., `if x > 0: return a else: return b`),
        // `lower_do_block` leaves the fall-through type at `NIL` even though
        // control never reaches the end. Derive the lambda's result type from
        // its early returns: the shared type when they agree, or `ANY` so every
        // fn-typed slot judges each early return individually.
        if body_ty == TypeId::NIL && hir_expr_definitely_returns(&body_hir) {
            let early_returns = Self::collect_lambda_early_return_types(&body_hir);
            if !early_returns.is_empty() {
                let first = early_returns[0];
                if early_returns.iter().all(|&t| {
                    let mut visited = std::collections::HashSet::new();
                    self.hir_types_structurally_equal(first, t, &mut visited, 0)
                }) {
                    body_ty = first;
                } else if let Some(expected_ret) = lambda_body_expected {
                    if early_returns.iter().all(|&t| self.lambda_early_return_fits(expected_ret, t)) {
                        body_ty = expected_ret;
                    } else {
                        body_ty = TypeId::ANY;
                    }
                } else {
                    body_ty = TypeId::ANY;
                }
            }
        }

        // `\x: nil` in a slot `fn([f64]) -> f64?`.
        if let Some(slot) = contextual_ret.filter(|_| explicit_ret.is_none()) {
            if body_ty == TypeId::NIL
                && !hir_expr_definitely_returns(&body_hir)
                && Self::collect_lambda_early_return_types(&body_hir).is_empty()
                && self.is_optional_source_type(slot)
            {
                body_ty = slot;
            }
        }

        if let Some(expected_ret) = explicit_ret {
            if body_ty == TypeId::NIL
                && (self.is_optional_source_type(expected_ret) || hir_expr_definitely_returns(&body_hir))
            {
                body_ty = expected_ret;
            } else if body_ty == TypeId::ANY && self.is_optional_source_type(expected_ret) {
                // `Some(x)` and `if cond: Some(x) else: nil` lower with `TypeId::ANY`;
                // preserve the declared `T?` on the lambda's function type so callers
                // unbox `f(x) ?? default` with the payload's real representation.
                body_ty = expected_ret;
            } else if !self.fn_position_is_open(body_ty) && !self.fn_positions_unify(expected_ret, body_ty) {
                ctx.uninferred_locals.retain(|index, _| *index < saved_locals_len);
                ctx.local_map = saved_local_map;
                return Err(LowerError::Unsupported(format!(
                    "{LOWERING_TYPE_ERROR_TAG} type mismatch: lambda return type is declared `{}` but body has type `{}` (result differs); \
                     a function value keeps one signature",
                    self.signature_type_name(expected_ret),
                    self.signature_type_name(body_ty),
                )));
            }
        }

        // Restore the name mapping; lambda-local variables must not leak to
        // the outer function by name. Their SLOTS stay in the table, so every
        // lambda local keeps a function-wide index of its own: truncating here
        // handed the same indices to the parent's later locals and to sibling
        // or nested lambdas, and MIR allocated its own slots (the `for`
        // counter) at the table's end, on top of a lambda local. A `for` in a
        // lambda stored each element into its counter.
        // doc/08_tracking/bug/jit_lambda_loop_return_element_2026-12-03.md
        ctx.uninferred_locals.retain(|index, _| *index < saved_locals_len);
        ctx.local_map = saved_local_map;

        // A lambda IS a function value: its type is `fn(params) -> body`, so a
        // local, tuple/array slot, `Some(..)` payload or if/match arm holding
        // it is function-typed like any other function value (todo 1110).
        let ty = self.module.types.register(HirType::Function {
            params: param_info.iter().map(|(_, ty)| *ty).collect(),
            ret: body_ty,
        });
        if !self.unproven_array_literals.is_empty() {
            let is_unproven_projection = |e: &HirExpr| {
                !self.unproven_array_literals.contains(&e.ty) && self.value_has_unproven_array(e, ctx)
            };
            let mut unproven = is_unproven_projection(&body_hir);
            walk_return_expr(&body_hir, &mut |e| unproven |= e.is_some_and(is_unproven_projection));
            if unproven {
                self.unproven_lambda_results.insert(ty);
            }
        }
        Ok(HirExpr {
            kind: HirExprKind::Lambda {
                params: param_info,
                param_local_indices,
                body: body_hir,
                captures,
            },
            ty,
        })
    }

    /// Lower a zero-argument BDD `before_each` / `after_each` hook lambda so its
    /// body runs through statement-level BDD lowering (`expect`, `fail`, etc.)
    /// rather than expression-only `lower_do_block`, while keeping full closure
    /// capture analysis and lexical isolation identical to `lower_lambda`.
    pub(in crate::hir::lower) fn lower_bdd_hook_lambda(
        &mut self,
        body: &Expr,
        capture_all: bool,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // Capture strictly from live lexical bindings in `ctx.local_map`, NOT
        // dead/shadowed slots remaining in `ctx.locals` from earlier sibling
        // `describe`/`it` blocks or lambdas.
        let mut captures: Vec<usize> = if capture_all {
            ctx.local_map.values().copied().collect()
        } else {
            let used_vars = collect_used_identifiers(body);
            ctx.local_map
                .iter()
                .filter(|(name, _)| used_vars.contains(name.as_str()))
                .map(|(_, &idx)| idx)
                .collect()
        };
        captures.sort_unstable();
        captures.dedup();

        let saved_locals_len = ctx.locals.len();
        let saved_local_map = ctx.local_map.clone();
        let prev_expected = self.expected_target_type.take();
        let prev_value_tail = self.value_tail_match.take();
        let prev_lambda_return_expected = std::mem::replace(&mut ctx.lambda_return_expected, Some(None));
        let prev_lambda_return_declared = std::mem::replace(&mut ctx.lambda_return_declared, false);
        let saved_presence_guarded = std::mem::take(&mut ctx.presence_guarded);
        let saved_presence_guarded_places = std::mem::take(&mut ctx.presence_guarded_places);
        let saved_local_fn_import_bindings = self.local_fn_import_bindings.clone();
        let saved_local_fn_glob_sources = self.local_fn_glob_sources.clone();
        let saved_local_fn_module_namespaces = self.local_fn_module_namespaces.clone();

        let body_result = (|| -> LowerResult<Vec<HirStmt>> {
            let mut stmts = Vec::new();
            if let Expr::DoBlock(body_stmts) = body {
                for stmt in body_stmts {
                    stmts.extend(self.lower_node(stmt, ctx)?);
                }
            } else if let Some(bdd_stmts) = self.try_lower_bdd_statement(body, ctx)? {
                stmts.extend(bdd_stmts);
            } else {
                let expr_hir = self.lower_expr(body, ctx)?;
                stmts.push(HirStmt::Expr(expr_hir));
            }
            Ok(stmts)
        })();

        self.local_fn_import_bindings = saved_local_fn_import_bindings;
        self.local_fn_glob_sources = saved_local_fn_glob_sources;
        self.local_fn_module_namespaces = saved_local_fn_module_namespaces;
        ctx.presence_guarded = saved_presence_guarded;
        ctx.presence_guarded_places = saved_presence_guarded_places;
        ctx.lambda_return_expected = prev_lambda_return_expected;
        ctx.lambda_return_declared = prev_lambda_return_declared;
        self.value_tail_match = prev_value_tail;
        self.expected_target_type = prev_expected;
        ctx.uninferred_locals.retain(|index, _| *index < saved_locals_len);
        ctx.local_map = saved_local_map;

        let stmts = body_result?;
        let body_hir = Box::new(HirExpr {
            kind: HirExprKind::Block(stmts),
            ty: TypeId::NIL,
        });
        let ty = self.module.types.register(HirType::Function {
            params: vec![],
            ret: TypeId::NIL,
        });
        Ok(HirExpr {
            kind: HirExprKind::Lambda {
                params: vec![],
                param_local_indices: vec![],
                body: body_hir,
                captures,
            },
            ty,
        })
    }

    /// Lower a yield expression to HIR
    ///
    /// Used in generator functions.
    /// If no value is provided, yields Nil.
    pub(super) fn lower_yield(&mut self, value: Option<&Expr>, ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        let value_hir = if let Some(v) = value {
            Box::new(self.lower_expr(v, ctx)?)
        } else {
            Box::new(HirExpr {
                kind: HirExprKind::Nil,
                ty: TypeId::NIL,
            })
        };
        let ty = value_hir.ty;
        Ok(HirExpr {
            kind: HirExprKind::Yield(value_hir),
            ty,
        })
    }

    /// Lower `spawn expr` to HIR.
    ///
    /// The body runs on another thread, in a function of its own, so it is
    /// always a closure: its captures carry the caller's values. For a call the
    /// receiver and the arguments are evaluated here, at the spawn, into
    /// `$spawn_<n>` locals that the closure captures; only the call itself runs
    /// on the thread. `spawn \: ..` and `spawn f` call `f` without arguments.
    /// Bug: doc/08_tracking/bug/db/seed_jit_spawn_function_call_illegal_instruction_2026-12-31.sdn
    pub(super) fn lower_spawn(&mut self, expr: &Expr, ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        let mut nodes = Vec::new();
        let body = match expr {
            Expr::Call { callee, args } => Expr::Call {
                callee: callee.clone(),
                args: Self::spawn_args(args, &mut nodes, ctx),
            },
            Expr::MethodCall {
                receiver,
                method,
                args,
                generic_args,
            } => {
                // A module or type name in front of the method is no value.
                let receiver = if expr_root_is_value(receiver, ctx) {
                    Box::new(Self::spawn_value(receiver, &mut nodes, ctx))
                } else {
                    receiver.clone()
                };
                Expr::MethodCall {
                    receiver,
                    method: method.clone(),
                    args: Self::spawn_args(args, &mut nodes, ctx),
                    generic_args: generic_args.clone(),
                }
            }
            Expr::Lambda { params, .. } if params.is_empty() => return self.spawn_closure(expr, ctx),
            Expr::Identifier(name) if self.spawn_target_is_function(name, ctx) => Expr::Call {
                callee: Box::new(expr.clone()),
                args: Vec::new(),
            },
            _ => expr.clone(),
        };
        // The closure takes no type from the place the handle goes to.
        let saved_target = self.expected_target_type.take();
        let lowered = (|| {
            let mut stmts = Vec::new();
            for node in &nodes {
                stmts.extend(self.lower_node(node, ctx)?);
            }
            let closure = self.lower_lambda(&[], &body, false, None, ctx)?;
            self.check_spawn_captures(&closure, ctx)?;
            let spawned = HirExpr {
                kind: HirExprKind::ActorSpawn {
                    body: Box::new(closure),
                },
                ty: TypeId::ANY, // the handle, an actor object
            };
            if stmts.is_empty() {
                return Ok(spawned);
            }
            stmts.push(HirStmt::Expr(spawned));
            Ok(HirExpr {
                kind: HirExprKind::Block(stmts),
                ty: TypeId::ANY,
            })
        })();
        self.expected_target_type = saved_target;
        lowered
    }

    /// `spawn \: ..`: the closure is written out, run it.
    fn spawn_closure(&mut self, closure: &Expr, ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        let saved_target = self.expected_target_type.take();
        let closure = self.lower_expr(closure, ctx);
        self.expected_target_type = saved_target;
        let closure = closure?;
        self.check_spawn_captures(&closure, ctx)?;
        Ok(HirExpr {
            kind: HirExprKind::ActorSpawn {
                body: Box::new(closure),
            },
            ty: TypeId::ANY,
        })
    }

    /// The thread owns copies of what it is given, and the copy is one level
    /// deep: refuse a value whose inner list, dict or struct both sides would
    /// share. A class object is shared by reference, as in every call, so it may
    /// hold plain values, text and such objects only (a channel or a mutex does).
    /// ponytail: refused by static type; a deep copy by type would allow these.
    fn check_spawn_captures(&self, closure: &HirExpr, ctx: &FunctionContext) -> LowerResult<()> {
        let HirExprKind::Lambda { captures, .. } = &closure.kind else {
            return Ok(());
        };
        for &index in captures {
            let local = &ctx.locals[index];
            let is_argument = local.name.starts_with(SPAWN_LOCAL_PREFIX);
            let is_function = matches!(self.module.types.get(local.ty), Some(HirType::Function { .. }));
            let shares = if is_function {
                !ctx.thread_safe_functions.contains(&index)
            } else {
                self.spawn_copy_shares(local.ty, is_argument, &mut HashSet::new())
            };
            if !shares {
                continue;
            }
            let what = if is_argument {
                "an argument or receiver".to_string()
            } else {
                format!("`{}`", local.name)
            };
            let why = if is_function {
                "what the function value captures may be shared with the caller; \
                 write the lambda in the `spawn`, or use a top-level function"
            } else if is_argument {
                "a list, dict, struct or function value inside it (or an `any`) would be shared with the caller; \
                 pass the parts it needs as plain values or text; \
                 give an untyped lambda parameter a type"
            } else {
                "a list, dict, struct or function value inside it (or an `any`) would be shared with the caller; \
                 pass the parts it needs as plain values or text: `val n = self.count` before the `spawn`, \
                 and `n` inside it; give an untyped lambda parameter a type"
            };
            return self.locate_in_function(Err(LowerError::Unsupported(format!(
                "{LOWERING_TYPE_ERROR_TAG} type mismatch: `spawn` cannot copy {what} of type `{}` for the thread: {why}",
                self.signature_type_name(local.ty)
            ))));
        }
        Ok(())
    }

    /// True for a function value that two threads can use at the same time: a
    /// top-level function, or a lambda that captures nothing with a shared part.
    pub(crate) fn is_thread_safe_function(&self, value: &HirExpr, ctx: &FunctionContext) -> bool {
        match &value.kind {
            HirExprKind::Global(name) => self.declared_function_returns.contains_key(name),
            HirExprKind::Local(index) => ctx.thread_safe_functions.contains(index),
            HirExprKind::Lambda { captures, .. } => captures.iter().all(|index| {
                ctx.thread_safe_functions.contains(index)
                    || !self.holds_shared_part(ctx.locals[*index].ty, &mut HashSet::new())
            }),
            _ => false,
        }
    }

    /// True when the copy MIR lowering makes of a captured `ty` shares a part.
    /// `seen`: the types already being looked at, for recursive types.
    fn spawn_copy_shares(&self, ty: TypeId, is_argument: bool, seen: &mut HashSet<TypeId>) -> bool {
        match self.module.types.get(ty) {
            // Nested structs are copied too, lists in them are not.
            Some(HirType::Struct { name, fields, .. }) if self.module.type_is_value_kind(name) == Some(true) => {
                seen.insert(ty)
                    && fields.iter().any(|(_, field)| match self.module.types.get(*field) {
                        Some(HirType::Struct { .. }) => self.spawn_copy_shares(*field, false, seen),
                        _ => self.holds_shared_part(*field, seen),
                    })
            }
            // The structs in a list are copied for an argument only.
            Some(HirType::Array { element, .. }) => match self.module.types.get(*element) {
                Some(HirType::Struct { .. }) if is_argument => self.spawn_copy_shares(*element, false, seen),
                _ => self.holds_shared_part(*element, seen),
            },
            Some(HirType::Dict { key, value }) => {
                self.holds_shared_part(*key, seen) || self.holds_shared_part(*value, seen)
            }
            _ => self.holds_shared_part(ty, seen),
        }
    }

    /// True when a value of type `ty`, copied as one word, can be changed
    /// through the other copy.
    fn holds_shared_part(&self, ty: TypeId, seen: &mut HashSet<TypeId>) -> bool {
        match self.module.types.get(ty) {
            Some(
                HirType::Void
                | HirType::Bool
                | HirType::Char
                | HirType::Int { .. }
                | HirType::Float { .. }
                | HirType::String
                | HirType::Nil
                | HirType::UnitType { .. },
            ) => false,
            // A class object is shared, so all its fields are.
            Some(HirType::Struct { name, fields, .. }) => {
                self.module.type_is_value_kind(name) != Some(false)
                    || (seen.insert(ty) && fields.iter().any(|(_, field)| self.holds_shared_part(*field, seen)))
            }
            // A type inside itself adds no new part.
            Some(HirType::Tuple(_) | HirType::LabeledTuple(_) | HirType::Enum { .. } | HirType::Union { .. })
                if !seen.insert(ty) =>
            {
                false
            }
            Some(HirType::Tuple(items)) => items.iter().any(|item| self.holds_shared_part(*item, seen)),
            Some(HirType::LabeledTuple(items)) => items.iter().any(|(_, item)| self.holds_shared_part(*item, seen)),
            Some(HirType::Enum { variants, .. }) => variants
                .iter()
                .flat_map(|(_, payload)| payload.iter().flatten())
                .any(|item| self.holds_shared_part(*item, seen)),
            Some(HirType::Union { variants }) => variants.iter().any(|item| self.holds_shared_part(*item, seen)),
            Some(HirType::Pointer { inner, .. }) => seen.insert(ty) && self.holds_shared_part(*inner, seen),
            _ => true,
        }
    }

    fn spawn_target_is_function(&self, name: &str, ctx: &FunctionContext) -> bool {
        match ctx.lookup(name) {
            Some(local) => matches!(
                self.module.types.get(ctx.locals[local].ty),
                Some(HirType::Function { params, .. }) if params.is_empty()
            ),
            None => self.declared_function_returns.contains_key(name),
        }
    }

    fn spawn_args(args: &[ast::Argument], nodes: &mut Vec<ast::Node>, ctx: &FunctionContext) -> Vec<ast::Argument> {
        args.iter()
            .map(|arg| {
                let mut arg = arg.clone();
                arg.value = Self::spawn_value(&arg.value, nodes, ctx);
                arg
            })
            .collect()
    }

    /// `value`, evaluated at the spawn into a new local; a literal stays.
    fn spawn_value(value: &Expr, nodes: &mut Vec<ast::Node>, ctx: &FunctionContext) -> Expr {
        match value {
            Expr::Integer(_)
            | Expr::Float(_)
            | Expr::TypedInteger(..)
            | Expr::TypedFloat(..)
            | Expr::String(_)
            | Expr::Bool(_)
            | Expr::Nil
            | Expr::Lambda { .. }
            | Expr::Spread(_) => return value.clone(),
            // These take their type from the parameter.
            Expr::Array(items) if items.is_empty() => return value.clone(),
            Expr::Dict(items) if items.is_empty() => return value.clone(),
            Expr::Identifier(name) if name == "None" => return value.clone(),
            _ => {}
        }
        // `$`: no program can spell this name.
        let name = format!("{SPAWN_LOCAL_PREFIX}{}_{}", ctx.locals.len(), nodes.len());
        nodes.push(ast::Node::Let(ast::LetStmt {
            span: simple_parser::Span::new(0, 0, 0, 0),
            pattern: ast::Pattern::Identifier(name.clone()),
            ty: None,
            value: Some(value.clone()),
            mutability: ast::Mutability::Immutable,
            storage_class: ast::StorageClass::Auto,
            is_ghost: false,
            is_suspend: false,
        }));
        Expr::Identifier(name)
    }

    /// Lower a go expression to HIR
    ///
    /// Forms:
    /// - `go(x, y) \a, b: body` - pass args to params (no capture)
    /// - `go(x, y) \*: body` or `go(x, y) \: body` - capture specified vars or all
    /// - `go \*: body` or `go \: body` - capture all immutables
    pub(super) fn lower_go(
        &mut self,
        args: &[Expr],
        params: &[String],
        body: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let lambda = |params: &[String]| Expr::Lambda {
            params: params
                .iter()
                .map(|name| ast::LambdaParam {
                    name: name.clone(),
                    ty: None,
                    default: None,
                })
                .collect(),
            body: Box::new(body.clone()),
            move_mode: ast::MoveMode::Copy,
            capture_all: false,
            return_type: None,
        };
        if params.is_empty() {
            return self.spawn_closure(&lambda(&[]), ctx);
        }
        self.lower_spawn(
            &Expr::Call {
                callee: Box::new(lambda(params)),
                args: args.iter().map(|arg| ast::Argument::new(None, arg.clone())).collect(),
            },
            ctx,
        )
    }

    /// Lower a match expression to HIR
    ///
    /// Match expressions are lowered to a chain of If-Else expressions.
    /// Each arm becomes an If with:
    /// - Condition: pattern match check (equality for literals, Or for alternations)
    /// - Then: the arm body
    /// - Else: the next arm (or Nil if no more arms)
    pub(super) fn lower_match(
        &mut self,
        subject: &Expr,
        arms: &[MatchArm],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        self.lower_match_with(subject, arms, "expression", ctx)
    }

    /// `form` is `"expression"` or `"statement"`. It names the match form in the
    /// no-arm-matched panic, and only the expression form has its arms joined
    /// (`join_value_arms`). A match used as a statement (value
    /// discarded) fails closed exactly like a value-position one (owner
    /// decision 2026-11-14,
    /// doc/08_tracking/bug/match_statement_no_arm_silent_noop_2026-11-14.md).
    pub(in crate::hir::lower) fn lower_match_with(
        &mut self,
        subject: &Expr,
        arms: &[MatchArm],
        form: &str,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // Lower the subject once and store in a local variable to avoid re-evaluation
        let saved_target = self.expected_target_type.take();
        let subject_hir = match self.lower_subject_for_patterns(subject, arms.iter().map(|a| &a.pattern), false, ctx) {
            Ok(hir) => hir,
            Err(e) => {
                self.expected_target_type = saved_target;
                return Err(e);
            }
        };
        if let Err(e) = self.reject_uninferred(&subject_hir, "a match subject", ctx) {
            self.expected_target_type = saved_target;
            return Err(e);
        }
        let subject_ty = subject_hir.ty;

        // Create a temporary local to hold the subject value
        let subject_idx = ctx.locals.len();
        ctx.add_local("$match_subject".to_string(), subject_ty, Mutability::Immutable);
        self.carry_optional_trait_subject(subject, subject_idx, ctx);

        // Build the chain of If-Else expressions from the arms
        let exhaust_msg = match_exhausted_message(form, arms.first().map(|a| ("first arm", a.span.line)));
        if form == "expression" {
            if let Some(target) = saved_target.filter(|&t| self.should_propagate_branch_target(t)) {
                self.expected_target_type = Some(target);
            }
        } else if saved_target == Some(TypeId::BOOL) {
            self.expected_target_type = Some(TypeId::BOOL);
        }
        let if_chain = self.lower_match_arms(subject_idx, subject_ty, arms, &exhaust_msg, form == "expression", ctx);
        self.expected_target_type = saved_target;
        let if_chain = if_chain?;
        let result_ty = if_chain.ty;

        // Wrap in LetIn to store the subject before evaluating the if-else chain
        Ok(HirExpr {
            kind: HirExprKind::LetIn {
                local_idx: subject_idx,
                value: Box::new(subject_hir),
                body: Box::new(if_chain),
            },
            ty: result_ty,
        })
    }

    /// Lower match arms to a chain of If-Else expressions
    fn lower_match_arms(
        &mut self,
        subject_idx: usize,
        subject_ty: TypeId,
        arms: &[MatchArm],
        exhaust_msg: &str,
        value_position: bool,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        if arms.is_empty() {
            // No arm matched and no wildcard: fail closed at runtime, like the
            // interpreter ("match expression exhausted"). Yielding Nil here let
            // JIT/native code produce garbage for a value-position match whose
            // subject hit no arm. Type stays NIL (bottom), so the join type
            // still comes from the real arms.
            return Ok(match_exhausted_panic(exhaust_msg));
        }

        let arm = &arms[0];
        let remaining_arms = &arms[1..];

        // Only an UNGUARDED wildcard always matches (later arms are dead).
        // `case _ if c:` must fall through to the remaining arms when `c` is
        // false. doc/08_tracking/bug/seed_run_wildcard_arm_guard_ignored_2026-10-10.md
        if matches!(&arm.pattern, Pattern::Wildcard) && arm.guard.is_none() {
            return self.lower_match_arm_body(&arm.body, ctx);
        }

        let arm_target = self.expected_target_type.take();

        // Generate the condition for this pattern
        if let Err(e) = self.check_enum_pattern_arity(&arm.pattern, subject_ty) {
            self.expected_target_type = arm_target;
            return Err(e);
        }
        self.current_pattern_span = Some((arm.span.line, arm.span.column));
        let condition = match self.lower_pattern_condition(subject_idx, subject_ty, &arm.pattern, ctx) {
            Ok(c) => c,
            Err(e) => {
                self.expected_target_type = arm_target;
                return Err(e);
            }
        };

        // Extract pattern bindings and add them to context
        // This needs to happen after pattern condition but before guard/body
        let bindings = self.extract_pattern_bindings(&arm.pattern, subject_ty);
        let previous_bindings = self.register_match_bindings(&arm.pattern, &bindings, ctx);

        // Generate payload extraction statements so enum payload bindings are
        // initialized before a guard or arm body reads them.
        let binding_stmts = self.build_pattern_binding_stmts(&arm.pattern, subject_idx, subject_ty, &bindings, ctx);

        let (final_condition, binding_stmts) =
            match self.lower_match_guard(condition, arm.guard.as_ref(), binding_stmts, ctx) {
                Ok(pair) => pair,
                Err(e) => {
                    self.expected_target_type = arm_target;
                    return Err(e);
                }
            };

        // Lower the arm body with bindings in scope (isolated from sibling arms, TODO 1222).
        let after_guard_places = ctx.presence_guarded_places.clone();
        let mut cleared_in_arm = vec![false; after_guard_places.len()];
        self.expected_target_type = arm_target;
        let then_branch = match self.lower_match_arm_body(&arm.body, ctx) {
            Ok(branch) => branch,
            Err(e) => {
                self.expected_target_type = arm_target;
                return Err(e);
            }
        };
        super::super::stmt_lowering::record_cleared_places(
            &after_guard_places,
            &ctx.presence_guarded_places,
            &mut cleared_in_arm,
        );
        ctx.presence_guarded_places = after_guard_places;
        let then_ty = then_branch.ty;
        let mut then_branch = if binding_stmts.is_empty() {
            then_branch
        } else {
            // Prepend the binding initializations, preserving the arm value as
            // the block result (same shape lower_do_block produces).
            let mut stmts = binding_stmts;
            stmts.push(crate::hir::HirStmt::Expr(then_branch));
            HirExpr {
                kind: HirExprKind::Block(stmts),
                ty: then_ty,
            }
        };

        // Restore context (remove pattern bindings from name scope only)
        // Keep locals in ctx.locals so they get proper indices in the final function.
        // Truncating would cause local_index references in HIR stmts to be out of bounds.
        self.restore_match_bindings(previous_bindings, ctx);

        // Recursively build the else branch from remaining arms, restoring
        // `arm_target` so a call inside an earlier arm cannot wipe it.
        self.expected_target_type = arm_target;
        let else_res = self.lower_match_arms(subject_idx, subject_ty, remaining_arms, exhaust_msg, value_position, ctx);
        self.expected_target_type = arm_target;
        let mut else_branch = else_res?;
        super::super::stmt_lowering::apply_cleared_places(&mut ctx.presence_guarded_places, &cleared_in_arm);
        // Class 5: a BOTTOM arm — a return-only arm, a bare `nil`, or
        // `panic(...)` (which lowers to `rt_panic` typed `TypeId::NIL`) —
        // does not contribute a value to the match join. Using its type as
        // the whole match type used to degrade `Err(_): return Err(...);
        // Ok(value): value` to ANY (arithmetic then re-boxed the otherwise
        // raw i64 before a direct i64 call, 6 -> 48), and separately made
        // `case Err(e): panic(e); case Ok(v): v` report `Nil` instead of
        // `v`'s real type.
        let then_is_bottom = hir_arm_is_bottom(&then_branch);
        // A weak empty `[]`/`{}` arm must not win the join over a concrete
        // sibling (its default element type is not evidence).
        let then_is_weak_vs_concrete = !then_is_bottom
            && hir_value_is_weak_empty(&then_branch)
            && hir_value_is_concrete(&else_branch)
            && else_branch.ty != TypeId::ANY
            && self.weak_arm_matches_sibling(&then_branch, then_ty, else_branch.ty)
            && !ast_stmts_tail_is_array_repeat(&arm.body.statements);
        self.reject_uninferred_join(&then_branch, Some(&else_branch), ctx)?;
        let mut result_ty = if then_is_bottom || then_is_weak_vs_concrete { else_branch.ty } else { then_ty };
        // A statement-form match discards its value: its arms are not joined.
        if value_position {
            let then_label = format!("the arm at line {}", arm.span.line);
            let rest_label = match remaining_arms.first() {
                Some(next) => format!("the arm(s) from line {}", next.span.line),
                None => "the fall-through".to_string(),
            };
            self.join_value_arms(&mut then_branch, &mut else_branch, &mut result_ty, (&then_label, &rest_label), ctx)?;
        }

        Ok(HirExpr {
            kind: HirExprKind::If {
                condition: Box::new(final_condition),
                then_branch: Box::new(then_branch),
                else_branch: Some(Box::new(else_branch)),
            },
            ty: result_ty,
        })
    }

    // UnionWrap stores the member position as the runtime enum id and
    // always uses variant zero. Use the declared order, independent of arm order.
    pub(crate) fn union_member(&self, subject: TypeId, ty: &ast::Type) -> Option<(i64, TypeId)> {
        let HirType::Union { variants } = self.module.types.get(subject)? else {
            return None;
        };
        let ast::Type::Simple(name) = ty else {
            return None;
        };
        let member = self.module.types.lookup(name)?;
        let index = variants.iter().position(|&v| v == member)?;
        Some((index as i64, member))
    }

    pub(crate) fn union_member_test(subject: &HirExpr, index: i64) -> HirExpr {
        // rt_enum_check_variant treats id zero as a wildcard. Here zero
        // denotes the first member, so compare the stored index exactly.
        HirExpr {
            kind: HirExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_enum_id".to_string(),
                        args: vec![subject.clone()],
                    },
                    ty: TypeId::I64,
                }),
                right: Box::new(HirExpr {
                    kind: HirExprKind::Integer(index),
                    ty: TypeId::I64,
                }),
            },
            ty: TypeId::BOOL,
        }
    }

    /// Generate a condition expression for pattern matching
    fn lower_pattern_condition(
        &mut self,
        subject_idx: usize,
        subject_ty: TypeId,
        pattern: &Pattern,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let subject_ref = HirExpr {
            kind: HirExprKind::Local(subject_idx),
            ty: subject_ty,
        };

        match pattern {
            Pattern::Wildcard => {
                // Always matches
                Ok(HirExpr {
                    kind: HirExprKind::Bool(true),
                    ty: TypeId::BOOL,
                })
            }
            Pattern::Identifier(_) => self.lower_pattern_condition_stmt(subject_idx, subject_ty, pattern, ctx),
            Pattern::Literal(lit_expr) => {
                // Compare subject == literal
                let lit_hir = self.lower_expr(lit_expr, ctx)?;

                // `case nil:` tests absence, exactly like `case None:`. As an
                // equality it lowered to text/scalar `==` against nil, which is
                // never true for an absent `text?` (rt_string_eq(nil, nil) == 0),
                // so the arm silently never matched.
                if matches!(lit_hir.kind, HirExprKind::Nil) {
                    if subject_ty == TypeId::ANY {
                        return Ok(self.erased_none_arm_condition(&subject_ref));
                    }
                    // A typed `Q?` holding a user `Q.None`: `case nil:` is read
                    // by the payload variant's name, exactly like `case None:`.
                    // seed_jit_typed_optional_holding_user_none_takes_some_arm_2026-11-27
                    if self.optional_payload_declares_none(subject_ty) {
                        return Ok(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_is_none_variant".to_string(),
                                args: vec![subject_ref],
                            },
                            ty: TypeId::BOOL,
                        });
                    }
                    let diag_file = self.body_diagnostic_file();
                    crate::hir::lower::option_pattern_shape_diag::report_if_never_option_for_type_id(
                        None,
                        "nil",
                        subject_ty,
                        &self.module.types,
                        "expression form",
                        crate::hir::lower::option_pattern_shape_diag::DiagLocation {
                            file: (!diag_file.is_empty()).then_some(std::path::Path::new(&diag_file)),
                            function: self.current_function_name.as_deref(),
                            line: self.current_pattern_span.map(|(line, _)| line),
                            column: self.current_pattern_span.map(|(_, column)| column),
                        },
                    )?;
                    return Ok(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_is_none".to_string(),
                            args: vec![subject_ref],
                        },
                        ty: TypeId::BOOL,
                    });
                }

                self.lower_non_nil_literal_pattern_condition(subject_ref, subject_ty, lit_expr, lit_hir)
            }
            Pattern::Or(patterns) => {
                // Any of the patterns match: p1 || p2 || p3 ...
                if patterns.is_empty() {
                    return Ok(HirExpr {
                        kind: HirExprKind::Bool(false),
                        ty: TypeId::BOOL,
                    });
                }

                let mut result = self.lower_pattern_condition(subject_idx, subject_ty, &patterns[0], ctx)?;
                for p in &patterns[1..] {
                    let p_cond = self.lower_pattern_condition(subject_idx, subject_ty, p, ctx)?;
                    result = HirExpr {
                        kind: HirExprKind::Binary {
                            op: BinOp::Or,
                            left: Box::new(result),
                            right: Box::new(p_cond),
                        },
                        ty: TypeId::BOOL,
                    };
                }
                Ok(result)
            }
            Pattern::Range { start, end, inclusive } => {
                self.lower_range_pattern_condition(subject_ref, subject_ty, start, end, *inclusive, ctx)
            }
            Pattern::Enum { name: pattern_enum, variant, .. } => {
                crate::hir::lower::option_pattern_shape_diag::check_hir_match_pattern_literal_kind(
                    pattern,
                    subject_ty,
                    &self.module.types,
                    self.current_function_name.as_deref(),
                )?;
                // Error by default for both Some/None on non-Option and Ok/Err on
                // provably non-Result (`SIMPLE_DIAG_OPTION_PATTERN_SHAPE` overrides Ok/Err).
                // Expression-form twin of the statement check in
                // hir/lower/stmt_lowering.rs; reached for
                // `val x = match subj: case Some(v)`. See
                // hir/lower/option_pattern_shape_diag.rs.
                let diag_file = self.body_diagnostic_file();
                crate::hir::lower::option_pattern_shape_diag::report_if_never_option_for_type_id(
                    Some(pattern_enum.as_str()),
                    variant,
                    subject_ty,
                    &self.module.types,
                    "expression form",
                    crate::hir::lower::option_pattern_shape_diag::DiagLocation {
                        file: (!diag_file.is_empty()).then_some(std::path::Path::new(&diag_file)),
                        function: self.current_function_name.as_deref(),
                        line: self.current_pattern_span.map(|(line, _)| line),
                        column: self.current_pattern_span.map(|(_, column)| column),
                    },
                )?;
                // Does the subject's own enum type declare this variant name?
                // This must be decided BEFORE the `Some`/`None` fast paths below:
                // a user-defined enum is free to name its variants `Some`/`None`
                // (`enum Opt: Some(x: i64); None`), and for such a subject the
                // optional-shaped `rt_is_some`/`rt_is_none` probes are wrong.
                // `rt_is_some` is "not the nil sentinel", so it returns TRUE for
                // *every* value of a real enum — including `Opt.None` — making
                // `case Some(x)` an irrefutable arm that then bound x = 3 (the
                // nil tag). Only the built-in `T?` optional representation, whose
                // subject type is a Pointer/Option rather than an Enum owning
                // these names, may take the fast paths.
                // EXCEPTION: the BUILTIN `Option<T>` annotation registers as a
                // HirType::Enum named "Option" owning Some/None (see
                // hir/lower/type_resolver.rs instantiate_builtin_generic_enum),
                // but its RUNTIME representation is nil-boxing (`None` lowers to
                // the nil sentinel, `Some(x)` to a boxed optional), not an enum
                // object. Taking the discriminant path for it made the `None`
                // arm unmatched at runtime (nil 0x3 fall-through: has_fvar
                // probe printed `error`; see
                // doc/08_tracking/bug/seed_jit_option_generic_match_none_arm_unmatched_2026-08-16.md),
                // so the optional-shaped fast paths below MUST fire for it.
                // The name alone does NOT identify the builtin: a user may declare
                // `enum Option: Some(i64) / None`, which is an ordinary enum object
                // with an ordinary enum id, and whose `Some`/`None` arms MUST take
                // the discriminant path. Only the builtin is generic — it is
                // registered above with `generic_params: vec!["T"]`, while a
                // user-declared enum clones its own (empty) `generic_params`. Keying
                // on genericity keeps the nil-boxing fast path for `Option<T>` and
                // keeps user enums on the discriminant path. See
                // doc/08_tracking/bug/seed_builtin_option_name_heuristic_breaks_user_option_enum_2026-08-16.md
                let subject_is_builtin_option = matches!(
                    self.module.types.get(subject_ty),
                    Some(HirType::Enum { name, variants, generic_params, .. })
                        if name == "Option"
                            && !generic_params.is_empty()
                            && variants.len() == 2
                            && variants.iter().any(|(n, p)| n == "Some" && p.is_some())
                            && variants.iter().any(|(n, p)| n == "None" && p.is_none())
                );
                let subject_enum_owns_variant = !subject_is_builtin_option
                    && matches!(
                        self.module.types.get(subject_ty),
                        Some(HirType::Enum { variants, .. })
                            if variants.iter().any(|(name, _)| name == variant)
                    );

                // Special handling for None - check both nil and enum None
                if variant == "None" && !subject_enum_owns_variant {
                    // An untyped subject can hold a user enum's own `None`.
                    if subject_ty == TypeId::ANY && matches!(pattern_enum.as_str(), "_" | "Option") {
                        return Ok(self.erased_none_arm_condition(&subject_ref));
                    }
                    // A typed `Q?` holding a user `Q.None`: the interpreter's
                    // bare `None` arm matches the payload variant by NAME, so
                    // the arm needs the stamp-aware `rt_is_none_variant`, not
                    // the nil-sentinel-only `rt_is_none`.
                    // seed_jit_typed_optional_holding_user_none_takes_some_arm_2026-11-27
                    if self.optional_payload_declares_none(subject_ty) {
                        return Ok(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_is_none_variant".to_string(),
                                args: vec![subject_ref],
                            },
                            ty: TypeId::BOOL,
                        });
                    }
                    return Ok(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_is_none".to_string(),
                            args: vec![subject_ref],
                        },
                        ty: TypeId::BOOL,
                    });
                }
                // Special handling for Some - presence AND payload sub-patterns
                // (see `optional_some_condition`).
                if variant == "Some" && !subject_enum_owns_variant {
                    return Ok(self.optional_some_condition(pattern, subject_ty, subject_ref, ctx));
                }

                // Positional class/struct pattern: `case ClassName(a, b, c)` where the
                // parser emits Pattern::Enum{name:"_", variant:"ClassName", ...} because
                // it cannot distinguish enum variants from class names at parse time.
                // When `variant` resolves to a known Struct (class) type the discriminant
                // check must NOT fire — it would call rt_enum_check_discriminant on an
                // object pointer and always return false (silent no-match).
                // The type system already guarantees the object is of that class at the
                // call site, so the CLASS half of the test is always true — but the
                // FIELD half is not, and returning a bare `Bool(true)` here discarded
                // `payload` outright. See `class_pattern_condition`.
                let is_class_pattern = !subject_enum_owns_variant
                    && !self.is_enum_variant_for_pattern(pattern_enum, variant, subject_ty)
                    && self.module.types.lookup(variant.as_str()).map_or(false, |tid| {
                        matches!(self.module.types.get(tid), Some(HirType::Struct { .. }))
                    });
                if is_class_pattern {
                    let payload = match pattern {
                        Pattern::Enum { payload, .. } => payload.as_ref(),
                        _ => None,
                    };
                    let variant = variant.clone();
                    return Ok(self.class_pattern_condition(&subject_ref, &variant, payload, ctx));
                }

                return Ok(self.lower_enum_variant_pattern_condition(
                    pattern,
                    pattern_enum.as_str(),
                    variant,
                    subject_ty,
                    &subject_ref,
                    subject_enum_owns_variant,
                    "hir match arm",
                    ctx,
                ));
            }
            Pattern::MutIdentifier(_) | Pattern::MoveIdentifier(_) | Pattern::Rest => Ok(HirExpr {
                kind: HirExprKind::Bool(true),
                ty: TypeId::BOOL,
            }),
            Pattern::Typed { pattern, ty } => {
                if let Some((index, _)) = self.union_member(subject_ty, ty) {
                    return Ok(Self::union_member_test(&subject_ref, index));
                }
                self.lower_pattern_condition(subject_idx, subject_ty, pattern, ctx)
            }
            // Kept in sync with the statement-form twin
            // `lower_pattern_condition_stmt` (hir/lower/stmt_lowering.rs): match
            // ARMS route through that one, this is the expression form.
            Pattern::Tuple(elements) => {
                Ok(self
                    .sequence_condition(&subject_ref, elements, false, ctx)
                    .unwrap_or(HirExpr {
                        kind: HirExprKind::Bool(true),
                        ty: TypeId::BOOL,
                    }))
            }
            Pattern::Array(elements) => {
                Ok(self
                    .sequence_condition(&subject_ref, elements, true, ctx)
                    .unwrap_or(HirExpr {
                        kind: HirExprKind::Bool(true),
                        ty: TypeId::BOOL,
                    }))
            }
            // Named-field spelling. Same rule as the positional twin above: the
            // class itself is fixed by the type system, the FIELD sub-patterns
            // are not, and this used to be an unconditional `Bool(true)`.
            Pattern::Struct { name, fields } => {
                let name = name.clone();
                let fields = fields.clone();
                Ok(self.named_struct_pattern_condition(&subject_ref, &name, &fields, ctx))
            }
        }
    }

    /// Shared enum-variant arm condition for expression-form and statement-form
    /// pattern lowering. When matching a non-`Option` variant (`Ok`, `Err`,
    /// `E.A`, `A`, ...) against an optional (`T?` / `Option<T>`) or erased
    /// (`ANY`) subject, guard presence (`rt_is_some`) and peel one `Option`
    /// layer (`rt_unwrap_or_self`) before checking the inner enum's identity,
    /// discriminant, and payload sub-patterns.
    ///
    /// Without this peel, a boxed `Some(Err("bad"))` tested against `case Ok(v):`
    /// checked the outer `Option` enum (discriminant 0 == `Some` == `Ok`) with
    /// wildcard/Option enum id, took the `Ok` arm, and then extracted `"bad"` as
    /// `v` (seed_plain_ok_arm_on_optional_result_takes_err_2026-12-31).
    pub(crate) fn lower_enum_variant_pattern_condition(
        &mut self,
        pattern: &Pattern,
        pattern_enum: &str,
        variant: &str,
        subject_ty: TypeId,
        subject_ref: &HirExpr,
        subject_enum_owns_variant: bool,
        site: &'static str,
        ctx: &mut FunctionContext,
    ) -> HirExpr {
        let subject_is_optional = self.slot_is_builtin_option(subject_ty);
        let unwrap_optional_subject = (subject_is_optional || subject_ty == TypeId::ANY)
            && !subject_enum_owns_variant
            && variant != "Some"
            && variant != "None"
            && pattern_enum != "Option";
        let effective_subject_ty = if unwrap_optional_subject {
            if subject_is_optional {
                self.optional_enum_payload_inner(subject_ty)
                    .or_else(|| self.module.types.optional_inner(subject_ty))
                    .unwrap_or(TypeId::ANY)
            } else {
                subject_ty
            }
        } else {
            subject_ty
        };
        let effective_subject_ref = if unwrap_optional_subject {
            HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![subject_ref.clone()],
                },
                ty: effective_subject_ty,
            }
        } else {
            subject_ref.clone()
        };

        // Validate the stable enum identity and the OWNING enum's
        // declared variant index (#6953).
        let expected_disc: i64 =
            self.owner_variant_discriminant(effective_subject_ty, Some(pattern_enum), variant, site);

        let expected_enum_id = if unwrap_optional_subject {
            self.enum_runtime_id_for_slot_pattern(effective_subject_ty, pattern_enum, variant)
        } else {
            self.enum_runtime_id_for_type(effective_subject_ty)
        };
        let expected_val = HirExpr {
            kind: HirExprKind::Integer(expected_disc),
            ty: TypeId::I64,
        };

        let mut tag_test = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_enum_check_variant".to_string(),
                args: vec![
                    effective_subject_ref.clone(),
                    HirExpr {
                        kind: HirExprKind::Integer(expected_enum_id),
                        ty: TypeId::I64,
                    },
                    expected_val,
                ],
            },
            ty: TypeId::BOOL,
        };

        if unwrap_optional_subject {
            let is_present = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_some".to_string(),
                    args: vec![subject_ref.clone()],
                },
                ty: TypeId::BOOL,
            };
            // `expected_enum_id == 0` is both `RESULT_ENUM_ID` and the wildcard
            // id in `rt_enum_check_variant`, so exclude an inner `Option`
            // (`OPTION_ENUM_ID == 1`, e.g. from `Option<Option<T>>`) explicitly
            // so `Some(Some(x))` / `Some(None)` cannot falsely match `Ok`/`Err`.
            if expected_enum_id == 0 {
                let not_inner_option = HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::NotEq,
                        left: Box::new(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_enum_id".to_string(),
                                args: vec![effective_subject_ref.clone()],
                            },
                            ty: TypeId::I64,
                        }),
                        right: Box::new(HirExpr {
                            kind: HirExprKind::Integer(1),
                            ty: TypeId::I64,
                        }),
                    },
                    ty: TypeId::BOOL,
                };
                tag_test = HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(not_inner_option),
                        right: Box::new(tag_test),
                    },
                    ty: TypeId::BOOL,
                };
            }
            tag_test = HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(is_present),
                    right: Box::new(tag_test),
                },
                ty: TypeId::BOOL,
            };
        }

        // Test refutable payload sub-patterns too. Testing only the outer
        // tag made a nested variant sub-pattern irrefutable — see
        // `nested_payload_condition`.
        let nested = match pattern {
            Pattern::Enum {
                payload: Some(payload_patterns),
                name: outer_enum,
                ..
            } => self.nested_payload_condition(
                outer_enum,
                variant,
                effective_subject_ty,
                &effective_subject_ref,
                payload_patterns,
                ctx,
            ),
            _ => None,
        };

        match nested {
            None => tag_test,
            Some(nested_test) => HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(tag_test),
                    right: Box::new(nested_test),
                },
                ty: TypeId::BOOL,
            },
        }
    }

    /// Is `variant` a genuine enum-variant name (as opposed to a class/struct
    /// name that the parser also spells as `Pattern::Enum`)?
    ///
    /// The parser cannot tell `Shape.Circle(..)` from `Point(x, y)` at parse
    /// time, so both arrive as `Pattern::Enum`. Only the former is refutable;
    /// emitting a discriminant check for a struct pattern would test an object
    /// pointer's enum header and never match.
    pub(crate) fn is_real_enum_variant_name(&self, variant: &str) -> bool {
        let resolves_to_struct = self.module.types.lookup(variant).map_or(false, |tid| {
            matches!(self.module.types.get(tid), Some(HirType::Struct { .. }))
        });
        if resolves_to_struct {
            return false;
        }
        self.module.types.iter().any(|(_, ty)| {
            matches!(ty, HirType::Enum { variants, .. }
                if variants.iter().any(|(v, _)| v == variant))
        })
    }

    /// Peel `HirType::Pointer` wrappers (`T?`, `&T`, etc.) from a pattern slot
    /// type so enum/struct/sequence disambiguation sees the underlying type.
    /// True when one of the layers `unwrap_slot_type_id` strips from `ty` is
    /// a source Optional (`T?`), so a value of that type may be nil.
    pub(crate) fn slot_type_is_optional(&self, mut ty: TypeId) -> bool {
        for _ in 0..4 {
            if self.module.types.optional_inner(ty).is_some() {
                return true;
            }
            match self.module.types.get(ty) {
                Some(HirType::Pointer { inner, .. }) => ty = *inner,
                _ => break,
            }
        }
        false
    }

    pub(crate) fn unwrap_slot_type_id(&self, mut ty: TypeId) -> TypeId {
        for _ in 0..4 {
            match self.module.types.get(ty) {
                Some(HirType::Pointer { inner, .. }) => ty = *inner,
                _ => break,
            }
        }
        ty
    }

    /// True if any enum declared in `global_enum_defs` or `module.types`
    /// defines a variant named `variant` (enum wins over struct on collision
    /// when the slot type is unknown/ANY, matching `stmt_lowering.rs` and the
    /// self-hosted `.spl` `not enum_variant_names.has(variant)` guard).
    pub(crate) fn is_known_enum_variant_name(&self, variant: &str) -> bool {
        self.global_enum_defs
            .as_ref()
            .is_some_and(|defs| defs.values().any(|vs| vs.iter().any(|(v, _)| v == variant)))
            || self.module.types.iter().any(|(_, ty)| {
                matches!(ty, HirType::Enum { variants, .. }
                    if variants.iter().any(|(v, _)| v == variant))
            })
    }

    /// Context-aware enum-variant vs positional-struct disambiguator for a
    /// `Pattern::Enum { name, variant, .. }` sitting at a slot of type `slot_ty`.
    ///
    /// Single source of truth across pattern condition and binding lowering:
    /// - A qualified pattern (`enum_name != "_" && !enum_name.is_empty()`, e.g.
    ///   `HirExprKind.Block(lb)`) is always an enum variant, never a positional
    ///   struct pattern, even when another module declares `struct Block`.
    /// - When `slot_ty` (unwrapping `Pointer` for `T?`/refs) is a known
    ///   `HirType::Enum`, an unqualified `Block(lb)` matches that enum's
    ///   variant, never an unrelated struct.
    /// - When `slot_ty` is a known `HirType::Struct`, an unqualified
    ///   `Point(x, y)` is a positional struct pattern.
    /// - When both `enum_name` is unqualified and `slot_ty` is unknown/ANY,
    ///   enum wins on collision (`is_known_enum_variant_name(variant)`), so
    ///   condition and binding lowering agree and closure type degradation
    ///   cannot misclassify an enum variant as a colliding struct.
    pub(crate) fn is_enum_variant_for_pattern(&self, enum_name: &str, variant: &str, slot_ty: TypeId) -> bool {
        if !enum_name.is_empty() && enum_name != "_" {
            return true;
        }
        let resolved_ty = self.unwrap_slot_type_id(slot_ty);
        match self.module.types.get(resolved_ty) {
            Some(HirType::Enum { .. }) => return true,
            Some(HirType::Struct { .. }) => return false,
            _ => {}
        }
        self.is_known_enum_variant_name(variant)
    }

    /// Is `variant` the BUILTIN optional's `Some`/`None` (nil-boxing `T?`
    /// representation), rather than a variant of a user-declared enum?
    /// A user enum may name its variants `Some`/`None`; only the generic
    /// builtin `Option<T>` registration is excluded from that check (same
    /// genericity rule as `lower_pattern_condition`).
    pub(crate) fn is_builtin_optional_variant_name(&self, variant: &str) -> bool {
        if variant != "Some" && variant != "None" {
            return false;
        }
        !self.module.types.iter().any(|(_, ty)| {
            matches!(ty, HirType::Enum { name, variants, generic_params, .. }
                if variants.iter().any(|(v, _)| v == variant)
                    && !(name == "Option" && !generic_params.is_empty()))
        })
    }

    /// Bare-name runtime id of each user enum declaring a `Some` or `None`
    /// variant, with its `Some` discriminant when it has one and whether it
    /// declares `None`.
    /// Such values are not the raw form of an optional, so a bare `Some` arm
    /// over an untyped subject only matches them through their own `Some`
    /// variant, and a bare `None` arm also matches their own `None`. Cached
    /// per type-registry size: it is consulted for every erased `Some`/`None`
    /// arm.
    pub(crate) fn user_option_shaped_enums(&mut self) -> std::sync::Arc<Vec<(i64, Option<i64>, bool)>> {
        let count = self.module.types.type_count();
        if let Some((at, cached)) = &self.user_option_shaped_cache {
            if *at == count {
                return std::sync::Arc::clone(cached);
            }
        }
        let builtin_global_option = self.global_option_is_builtin();
        let mut out: Vec<(i64, Option<i64>, bool)> = Vec::new();
        for (tid, ty) in self.module.types.iter() {
            let HirType::Enum {
                name,
                variants,
                generic_params,
                ..
            } = ty
            else {
                continue;
            };
            // Only the builtin is exempt; a user `enum Option` is an ordinary
            // enum (sharing runtime id 1 with the builtin on the JIT lane).
            if (name == "Option" && (!generic_params.is_empty() || builtin_global_option))
                || !variants.iter().any(|(v, _)| v == "Some" || v == "None")
            {
                continue;
            }
            let id = i64::from(crate::codegen::shared::enum_runtime_type_id(name));
            if out.iter().any(|(seen, _, _)| *seen == id) {
                continue;
            }
            let some_disc = variants
                .iter()
                .any(|(v, _)| v == "Some")
                .then(|| self.owner_variant_discriminant(tid, Some(name.as_str()), "Some", "hir user Some arm"));
            out.push((id, some_disc, variants.iter().any(|(v, _)| v == "None")));
        }
        // Enums seen only through the project-wide table count too.
        if let Some(defs) = self.global_enum_defs.as_ref() {
            for (name, variants) in defs.iter() {
                if super::super::lowerer::global_def_is_builtin_option(name, variants)
                    || !variants.iter().any(|(v, _)| v == "Some" || v == "None")
                {
                    continue;
                }
                let id = i64::from(crate::codegen::shared::enum_runtime_type_id(name));
                if out.iter().any(|(seen, _, _)| *seen == id) {
                    continue;
                }
                let owner = self.module.types.lookup(name).unwrap_or(TypeId::ANY);
                let some_disc = variants
                    .iter()
                    .any(|(v, _)| v == "Some")
                    .then(|| self.owner_variant_discriminant(owner, Some(name.as_str()), "Some", "hir user Some arm"));
                out.push((id, some_disc, variants.iter().any(|(v, _)| v == "None")));
            }
        }
        let out = std::sync::Arc::new(out);
        self.user_option_shaped_cache = Some((count, std::sync::Arc::clone(&out)));
        out
    }

    /// `rt_enum_check_variant(subject, enum_id, disc)`: the one enum-identity
    /// test the native-project lane re-points at the qualified runtime name
    /// (`requalify_enum_check_variant_ids`); a bare `rt_enum_id` compare is not.
    fn erased_check_variant(subject: &HirExpr, enum_id: i64, disc: HirExpr) -> HirExpr {
        HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_enum_check_variant".to_string(),
                args: vec![
                    subject.clone(),
                    HirExpr {
                        kind: HirExprKind::Integer(enum_id),
                        ty: TypeId::I64,
                    },
                    disc,
                ],
            },
            ty: TypeId::BOOL,
        }
    }

    /// `LetIn(id = rt_enum_id(subject), id < 2 ? fast : slow(..))`: raw words
    /// (-1), Result (0) and Option (1) skip the per-enum tests; user enum ids
    /// are always >= 2.
    fn erased_enum_id_split(
        subject: &HirExpr,
        ctx: &mut FunctionContext,
        ty: TypeId,
        fast: HirExpr,
        slow: HirExpr,
    ) -> HirExpr {
        let id_idx = ctx.locals.len();
        ctx.add_local("$some_arm_enum_id".to_string(), TypeId::I64, Mutability::Immutable);
        HirExpr {
            kind: HirExprKind::LetIn {
                local_idx: id_idx,
                value: Box::new(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_enum_id".to_string(),
                        args: vec![subject.clone()],
                    },
                    ty: TypeId::I64,
                }),
                body: Box::new(HirExpr {
                    kind: HirExprKind::If {
                        condition: Box::new(HirExpr {
                            kind: HirExprKind::Binary {
                                op: BinOp::Lt,
                                left: Box::new(HirExpr {
                                    kind: HirExprKind::Local(id_idx),
                                    ty: TypeId::I64,
                                }),
                                right: Box::new(HirExpr {
                                    kind: HirExprKind::Integer(2),
                                    ty: TypeId::I64,
                                }),
                            },
                            ty: TypeId::BOOL,
                        }),
                        then_branch: Box::new(fast),
                        else_branch: Some(Box::new(slow)),
                    },
                    ty,
                }),
            },
            ty,
        }
    }

    /// Arm-test guard for a bare `Some` over an untyped subject: a value of a
    /// user enum declaring `Some`/`None` passes only through its own `Some`
    /// variant. `None` when no such enum is in scope.
    /// seed_jit_any_match_bare_some_arm_takes_user_enum_unit_variant_2026-11-27
    pub(crate) fn erased_some_arm_guard(&mut self, subject: &HirExpr, ctx: &mut FunctionContext) -> Option<HirExpr> {
        let shaped = self.user_option_shaped_enums();
        if shaped.is_empty() {
            return None;
        }
        let disc_idx = ctx.locals.len();
        ctx.add_local("$some_arm_enum_disc".to_string(), TypeId::I64, Mutability::Immutable);
        let disc = || HirExpr {
            kind: HirExprKind::Local(disc_idx),
            ty: TypeId::I64,
        };
        let bin = |op: BinOp, left: HirExpr, right: HirExpr| HirExpr {
            kind: HirExprKind::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
            },
            ty: TypeId::BOOL,
        };
        let mut all_ok: Option<HirExpr> = None;
        for &(enum_id, some_disc, _) in shaped.iter() {
            // Not this enum (the value's own discriminant under E's identity
            // fails), or it is E's `Some` variant.
            let not_e = HirExpr {
                kind: HirExprKind::Unary {
                    op: UnaryOp::Not,
                    operand: Box::new(Self::erased_check_variant(subject, enum_id, disc())),
                },
                ty: TypeId::BOOL,
            };
            let ok = match some_disc {
                None => not_e,
                Some(d) => bin(
                    BinOp::Or,
                    bin(
                        BinOp::Eq,
                        disc(),
                        HirExpr {
                            kind: HirExprKind::Integer(d),
                            ty: TypeId::I64,
                        },
                    ),
                    not_e,
                ),
            };
            all_ok = Some(match all_ok {
                None => ok,
                Some(prev) => bin(BinOp::And, prev, ok),
            });
        }
        let slow = HirExpr {
            kind: HirExprKind::LetIn {
                local_idx: disc_idx,
                value: Box::new(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_enum_discriminant".to_string(),
                        args: vec![subject.clone()],
                    },
                    ty: TypeId::I64,
                }),
                body: Box::new(all_ok?),
            },
            ty: TypeId::BOOL,
        };
        let fast = HirExpr {
            kind: HirExprKind::Bool(true),
            ty: TypeId::BOOL,
        };
        Some(Self::erased_enum_id_split(subject, ctx, TypeId::BOOL, fast, slow))
    }

    /// Binding for a bare `Some(v)` over an untyped subject: the payload of a
    /// user enum's own `Some`, else `rt_unwrap_or_self` (Option payload, or the
    /// raw `T?` word itself).
    pub(crate) fn erased_some_arm_binding(
        &mut self,
        subject: &HirExpr,
        payload_ty: TypeId,
        ctx: &mut FunctionContext,
    ) -> HirExpr {
        let unwrap = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_unwrap_or_self".to_string(),
                args: vec![subject.clone()],
            },
            ty: payload_ty,
        };
        let shaped = self.user_option_shaped_enums();
        let mut chain = unwrap.clone();
        let mut any_some_owner = false;
        for &(enum_id, some_disc, _) in shaped.iter() {
            let Some(d) = some_disc else {
                continue;
            };
            any_some_owner = true;
            chain = HirExpr {
                kind: HirExprKind::If {
                    condition: Box::new(Self::erased_check_variant(
                        subject,
                        enum_id,
                        HirExpr {
                            kind: HirExprKind::Integer(d),
                            ty: TypeId::I64,
                        },
                    )),
                    then_branch: Box::new(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_enum_payload".to_string(),
                            args: vec![subject.clone()],
                        },
                        ty: payload_ty,
                    }),
                    else_branch: Some(Box::new(chain)),
                },
                ty: payload_ty,
            };
        }
        if !any_some_owner {
            return unwrap;
        }
        // A user `enum Option` shares id 1 with the builtin on the JIT lane,
        // so the id split cannot skip its payload read.
        if shaped.iter().any(|&(enum_id, _, _)| enum_id < 2) {
            return chain;
        }
        Self::erased_enum_id_split(subject, ctx, payload_ty, unwrap, chain)
    }

    /// Arm test for a bare `None` over an untyped subject. The interpreter
    /// matches nil, the builtin `None`, and any enum value whose own variant is
    /// named `None`; `rt_is_none` knows only the first two. A user variant
    /// named `None` is stamped at construction (`enum_constructor_symbol` ->
    /// `rt_enum_new_none`), so `rt_is_none_variant` answers all three in one
    /// call with no knowledge of the enum; `Result` and other variants carry no
    /// stamp. A module that sees no `None`-declaring user enum keeps the plain
    /// `rt_is_none`.
    /// seed_jit_any_match_bare_none_arm_misses_user_enum_none_2026-11-27
    pub(crate) fn erased_none_arm_condition(&mut self, subject: &HirExpr) -> HirExpr {
        let shaped = self.user_option_shaped_enums();
        let user_none = shaped.iter().any(|&(enum_id, _, has_none)| enum_id >= 2 && has_none);
        HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: if user_none { "rt_is_none_variant" } else { "rt_is_none" }.to_string(),
                args: vec![subject.clone()],
            },
            ty: TypeId::BOOL,
        }
    }

    /// `true` when `subject_ty` is an optional (`T?` Pointer form, or the
    /// explicit generic `Option<T>` form) whose payload type is a USER enum
    /// declaring a variant named `None`. For such a subject the interpreter
    /// reads flat `None` / `nil` / `Some` arms by the payload's own variant
    /// NAME: a present `Q.None` takes the `None` arm while staying present
    /// for `.?` / `??` / `if val`. The typed-optional arm probes therefore
    /// need the stamp-aware `rt_is_none_variant`, not the nil-sentinel-only
    /// `rt_is_none`. Payloads that are not user enums (or declare no `None`)
    /// can hold no stamped value, so they keep the cheap probe.
    /// seed_jit_typed_optional_holding_user_none_takes_some_arm_2026-11-27
    pub(crate) fn optional_payload_declares_none(&self, subject_ty: TypeId) -> bool {
        let inner = self
            .optional_enum_payload_inner(subject_ty)
            .or_else(|| self.module.types.optional_inner(subject_ty));
        let Some(inner) = inner else {
            return false;
        };
        matches!(
            self.module.types.get(inner),
            Some(HirType::Enum { name, variants, .. })
                if name != "Option" && variants.iter().any(|(n, _)| n == "None")
        )
    }

    /// Arm test for a top-level builtin-optional `case Some(p):`: presence
    /// (`rt_is_some`) AND the refutable payload sub-patterns, read through the
    /// same dual-representation slot as the nested `Ok(Some(..))` path in
    /// `subpattern_condition_typed`. Presence alone made the first
    /// `Some(I8)` arm match `Kind.F32` / `Kind.Wrap(7)` in a `Kind?` slot.
    /// Shared by the statement and expression forms.
    ///
    /// The payload test is emitted only when the subject is statically a
    /// `T?` / `Option<T>` whose payload type is not itself an enum declaring
    /// `Some`/`None`. For an untyped (ANY) subject, or an `Opt?` where `Opt`
    /// owns `Some`, the raw slot would be the user enum itself (e.g.
    /// `Opt.Some(5)`, not `5`) while the binder reads its payload, so those
    /// keep the presence-only test they had before.
    /// optional_enum_some_variant_match_engine_divergence_2026-11-14
    pub(crate) fn optional_some_condition(
        &mut self,
        pattern: &Pattern,
        subject_ty: TypeId,
        subject_ref: HirExpr,
        ctx: &mut FunctionContext,
    ) -> HirExpr {
        let inner_ty = self
            .optional_enum_payload_inner(subject_ty)
            .or_else(|| self.module.types.optional_inner(subject_ty));
        let inner_owns_option_variant = inner_ty.is_some_and(|t| {
            matches!(self.module.types.get(t), Some(HirType::Enum { variants, .. })
                if variants.iter().any(|(n, _)| n == "Some" || n == "None"))
        });
        let deeper = match pattern {
            Pattern::Enum {
                name,
                payload: Some(inner),
                ..
            } if inner_ty.is_some() && !inner_owns_option_variant => {
                self.nested_payload_condition(name, "Some", subject_ty, &subject_ref, inner, ctx)
            }
            _ => None,
        };
        let mut presence = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_is_some".to_string(),
                args: vec![subject_ref.clone()],
            },
            ty: TypeId::BOOL,
        };
        // A typed `Q?` whose payload enum declares `None`: the interpreter
        // reads the flat `Some` arm by the payload variant's name too, so a
        // present `Q.None` must NOT match `Some(...)` (nil-sentinel presence
        // alone routed it to the `Some` arm).
        // seed_jit_typed_optional_holding_user_none_takes_some_arm_2026-11-27
        if self.optional_payload_declares_none(subject_ty) {
            let not_user_none = HirExpr {
                kind: HirExprKind::Unary {
                    op: UnaryOp::Not,
                    operand: Box::new(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_is_none_variant".to_string(),
                            args: vec![subject_ref.clone()],
                        },
                        ty: TypeId::BOOL,
                    }),
                },
                ty: TypeId::BOOL,
            };
            presence = HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(presence),
                    right: Box::new(not_user_none),
                },
                ty: TypeId::BOOL,
            };
        }
        // An untyped subject can hold a user enum that declares `Some`/`None`
        // itself; the interpreter matches such a value only through its own
        // `Some` variant, so `Opt.Nope` must not take the arm.
        if subject_ty == TypeId::ANY {
            if let Some(guard) = self.erased_some_arm_guard(&subject_ref, ctx) {
                presence = HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(presence),
                        right: Box::new(guard),
                    },
                    ty: TypeId::BOOL,
                };
            }
        }
        match deeper {
            None => presence,
            Some(inner_test) => HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(presence),
                    right: Box::new(inner_test),
                },
                ty: TypeId::BOOL,
            },
        }
    }

    /// Build the refutability test for an enum variant pattern's payload
    /// sub-patterns, or `None` when every sub-pattern is irrefutable.
    ///
    /// Historically `lower_pattern_condition` tested only the OUTER variant tag
    /// and discarded `payload`, so a nested variant sub-pattern such as
    /// `Const(MirConstValue.Str(name), _)` was treated as a wildcard: the arm
    /// matched no matter what the inner variant actually was, and the binder
    /// inside it read zero. The tree-walk interpreter recurses correctly
    /// (`interpreter_patterns.rs`), so no interpreter-run spec caught this.
    ///
    /// Scope: fully recursive over variant and literal sub-patterns, at any
    /// nesting depth. Tuple/array/struct sub-patterns in payload position are
    /// still treated as irrefutable and are tracked separately in the bug doc.
    ///
    /// `outer_enum` / `subject_ty` name the enum the variant belongs to (the
    /// pattern's qualifier, `_` when bare, and the subject's static type), so
    /// each payload slot is tested against its DECLARED type — a bare unit
    /// variant in a slot (`case Box(Red):`) is then a variant test. The field
    /// types come from the same `get_enum_variant_field_types_with_hint` call
    /// `collect_pattern_bindings` makes, so the condition and the binder agree
    /// on which bare names are variants rather than bindings.
    pub(crate) fn nested_payload_condition(
        &mut self,
        outer_enum: &str,
        outer_variant: &str,
        subject_ty: TypeId,
        subject_ref: &HirExpr,
        payload_patterns: &[Pattern],
        ctx: &mut FunctionContext,
    ) -> Option<HirExpr> {
        let arity = payload_patterns.len();
        let mut combined: Option<HirExpr> = None;
        let field_types = self.get_enum_variant_field_types_with_hint(outer_enum, outer_variant, subject_ty);

        for (i, p) in payload_patterns.iter().enumerate() {
            let slot_expr = Self::payload_slot_expr(outer_variant, subject_ref, i, arity);
            let slot_ty = field_types
                .as_ref()
                .and_then(|types| types.get(i).copied())
                .unwrap_or(TypeId::ANY);
            let Some(test) = self.subpattern_condition_typed(&slot_expr, slot_ty, p, ctx) else {
                continue;
            };
            combined = Some(match combined {
                None => test,
                Some(prev) => HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(prev),
                        right: Box::new(test),
                    },
                    ty: TypeId::BOOL,
                },
            });
        }

        combined
    }

    /// Expression that extracts payload slot `i` of an enum value.
    ///
    /// Mirrors the extraction in `build_pattern_binding_stmts`: a single-field
    /// variant's payload is the value itself; multi-field variants wrap it in
    /// an array. Condition and binding MUST agree on this shape or an arm is
    /// selected on one slot and bound from another.
    ///
    /// `outer_variant` selects the `Some` dual-representation guard. A `T?` has
    /// TWO runtime forms: a boxed `Some` enum (literal `Some(x)` construction,
    /// `.at()`) and the "raw migration form" — the bare payload, which is what
    /// a natively compiled `T?`-returning function produces. `rt_enum_payload`
    /// answers NIL (the integer 3) for the raw form, so a NON-identifier
    /// sub-pattern under `Some` (`Some((a, b))`, `Some([a, b])`,
    /// `Some(Point(x, y))`) read the nil sentinel and bound 3. The identifier
    /// path in `build_pattern_binding_stmts` already carried this guard; this
    /// is the same runtime branch, hoisted into the slot owner so the
    /// CONDITION side and every sub-pattern binder get it too:
    ///     if rt_enum_id(subj) == OPTION_ENUM_ID: rt_enum_payload(subj) else: subj
    /// `== OPTION_ENUM_ID`, not `>= 0`: the raw form of an `Evt?` IS a user
    /// enum, so `>= 0` unwrapped `Evt.Click(8)` one level too far and the
    /// nested `Some(Evt.Click(x))` binder read nil (same rule as the
    /// identifier binder and `rt_unwrap_or_self`).
    /// See §22 of
    /// doc/08_tracking/bug/option_pattern_accepted_on_non_option_scrutinee_2026-07-27.md.
    pub(crate) fn payload_slot_expr(outer_variant: &str, subject_ref: &HirExpr, i: usize, arity: usize) -> HirExpr {
        let legacy_payload_expr = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_enum_payload".to_string(),
                args: vec![subject_ref.clone()],
            },
            ty: TypeId::ANY,
        };
        let payload_expr = if outer_variant == "Some" && arity == 1 {
            HirExpr {
                kind: HirExprKind::If {
                    condition: Box::new(HirExpr {
                        kind: HirExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(HirExpr {
                                kind: HirExprKind::BuiltinCall {
                                    name: "rt_enum_id".to_string(),
                                    args: vec![subject_ref.clone()],
                                },
                                ty: TypeId::I64,
                            }),
                            right: Box::new(HirExpr {
                                // OPTION_ENUM_ID (runtime value/objects.rs).
                                kind: HirExprKind::Integer(1),
                                ty: TypeId::I64,
                            }),
                        },
                        ty: TypeId::BOOL,
                    }),
                    then_branch: Box::new(legacy_payload_expr),
                    else_branch: Some(Box::new(HirExpr {
                        kind: subject_ref.kind.clone(),
                        ty: TypeId::ANY,
                    })),
                },
                ty: TypeId::ANY,
            }
        } else {
            legacy_payload_expr
        };
        if arity == 1 {
            payload_expr
        } else {
            HirExpr {
                kind: HirExprKind::Index {
                    receiver: Box::new(payload_expr),
                    index: Box::new(HirExpr {
                        kind: HirExprKind::Integer(i as i64),
                        ty: TypeId::I64,
                    }),
                },
                ty: TypeId::ANY,
            }
        }
    }

    /// Refutability test for ONE sub-pattern sitting in an already-extracted
    /// payload slot, or `None` when that sub-pattern is irrefutable.
    ///
    /// `slot` is an expression, not a local, so this recurses to arbitrary
    /// depth: the slot of an inner variant becomes the subject of the next
    /// level down. Descending only one level made
    /// `case C(L2.S(L3.X(n)), tag)` select on `L2.S` alone, so an `L3.Y`
    /// subject took the `L3.X` arm.
    ///
    /// `slot_ty` is the slot's DECLARED static type (`TypeId::ANY` when
    /// unknown). The slot expression itself stays ANY-typed; `slot_ty`
    /// decides whether a bare identifier is a variant test and which enum
    /// owns a variant's discriminant (#6953).
    ///
    /// A bare `Red` in a tuple element / array element / enum payload slot
    /// whose declared type is an enum owning a variant `Red` is a VARIANT
    /// TEST, exactly as a top-level `case Red:` is in
    /// `lower_pattern_condition_stmt`, and as the tree-walk interpreter and the
    /// pure-Simple frontend (`lower_match_pattern_with_union_v1`) decide it.
    /// Treating it as an irrefutable binder made `case (Red, Red):` match every
    /// pair, which made the seed-compiled `hir_types_equal`
    /// (`case (Bool, Bool): true`) answer true for unrelated types.
    /// `collect_pattern_bindings` already excluded such names from the arm's
    /// bindings using the same element/field types, so the two halves agree.
    /// A name that is NOT a variant of the slot's enum (including a variant of
    /// some OTHER enum) stays a binding; pattern names never consult outer
    /// locals, so a same-named local does not turn a variant back into a binder.
    /// Bug: doc/08_tracking/bug/seed_tuple_pattern_bare_fieldless_variant_binds_hir_types_equal_true_2026-11-12.md
    pub(crate) fn subpattern_condition_typed(
        &mut self,
        slot: &HirExpr,
        slot_ty: TypeId,
        pattern: &Pattern,
        ctx: &mut FunctionContext,
    ) -> Option<HirExpr> {
        // Default-off probe. Which of the three match implementations a given
        // engine actually reaches is not inferable from the source: the JIT
        // does not use `interpreter_patterns.rs`, and match ARMS route through
        // the statement-form twin rather than the expression form, so an
        // unconditional print in `lower_pattern_condition`'s `Pattern::Enum`
        // arm emits nothing for a program that trips this code path. Set
        // SIMPLE_DEBUG_PATTERN_LOWER=1 to see this walk fire.
        if std::env::var_os("SIMPLE_DEBUG_PATTERN_LOWER").is_some() {
            eprintln!(
                "[pattern-lower] subpattern_condition kind={}",
                pattern_kind_name(pattern)
            );
        }
        match pattern {
            // A bare unit variant of the slot's declared enum: variant test.
            Pattern::Identifier(name) if self.subject_enum_has_unit_variant(slot_ty, name) => Some(HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_enum_check_variant".to_string(),
                    args: vec![
                        slot.clone(),
                        HirExpr {
                            kind: HirExprKind::Integer(self.enum_runtime_id_for_type(slot_ty)),
                            ty: TypeId::I64,
                        },
                        HirExpr {
                            kind: HirExprKind::Integer(self.owner_variant_discriminant(
                                slot_ty,
                                None,
                                name,
                                "hir nested bare variant",
                            )),
                            ty: TypeId::I64,
                        },
                    ],
                },
                ty: TypeId::BOOL,
            }),
            Pattern::Identifier(name) => self
                .resolve_match_const_pattern(name)
                .map(|(const_sym, const_ty)| self.match_const_eq_expr(slot.clone(), const_sym, const_ty)),
            // Irrefutable: binds or ignores, never rejects.
            Pattern::Wildcard
            | Pattern::MutIdentifier(_)
            | Pattern::MoveIdentifier(_)
            | Pattern::Rest => None,
            Pattern::Typed { pattern, .. } => self.subpattern_condition_typed(slot, slot_ty, pattern, ctx),
            Pattern::Literal(lit_expr) => {
                // `case A(0, y)` must reject `A(9, 7)`. Without this the arm was
                // irrefutable and the first literal arm swallowed every value.
                let lit_hir = self.lower_expr(lit_expr, ctx).ok()?;
                // Nested `nil` literal: absence test, same as the top-level arm.
                if matches!(lit_hir.kind, HirExprKind::Nil) {
                    return Some(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_is_none".to_string(),
                            args: vec![slot.clone()],
                        },
                        ty: TypeId::BOOL,
                    });
                }
                // The slot is ANY-typed (it came out of rt_enum_payload), so the
                // literal's own type is the only usable signal for picking the
                // text comparison over the scalar one.
                let is_string = lit_hir.ty == TypeId::STRING
                    || lit_hir.ty == TypeId::CHAR
                    || matches!(lit_hir.kind, HirExprKind::String(_));
                Some(if is_string {
                    HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_string_eq".to_string(),
                            args: vec![slot.clone(), lit_hir],
                        },
                        ty: TypeId::BOOL,
                    }
                } else {
                    HirExpr {
                        kind: HirExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(slot.clone()),
                            right: Box::new(lit_hir),
                        },
                        ty: TypeId::BOOL,
                    }
                })
            }
            Pattern::Range { start, end, inclusive } => {
                let start_hir = self.lower_expr(start, ctx).ok()?;
                let end_hir = self.lower_expr(end, ctx).ok()?;
                let gte = HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::GtEq,
                        left: Box::new(slot.clone()),
                        right: Box::new(start_hir),
                    },
                    ty: TypeId::BOOL,
                };
                let lte = HirExpr {
                    kind: HirExprKind::Binary {
                        op: if *inclusive { BinOp::LtEq } else { BinOp::Lt },
                        left: Box::new(slot.clone()),
                        right: Box::new(end_hir),
                    },
                    ty: TypeId::BOOL,
                };
                Some(HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(gte),
                        right: Box::new(lte),
                    },
                    ty: TypeId::BOOL,
                })
            }
            Pattern::Or(alternatives) => {
                // An alternative that is itself irrefutable makes the whole
                // `Or` irrefutable — returning a partial OR would reject values
                // the pattern does accept.
                let mut acc: Option<HirExpr> = None;
                for alt in alternatives {
                    let test = self.subpattern_condition_typed(slot, slot_ty, alt, ctx)?;
                    acc = Some(match acc {
                        None => test,
                        Some(prev) => HirExpr {
                            kind: HirExprKind::Binary {
                                op: BinOp::Or,
                                left: Box::new(prev),
                                right: Box::new(test),
                            },
                            ty: TypeId::BOOL,
                        },
                    });
                }
                acc
            }
            Pattern::Enum {
                name, variant, payload, ..
            } => {
                // A struct/class spelling (`Point(x, y)`) also arrives as
                // Pattern::Enum. Emitting a discriminant check for it would
                // read an object pointer's enum header and never match — see
                // `is_real_enum_variant_name`. The struct itself is
                // irrefutable, but a refutable sub-pattern inside it
                // (`P(Point(0, b))`) still has to be tested, by positional
                // field access rather than payload extraction.
                // Nested builtin optional (`Ok(Some(c))`, `Ok(None)`): the slot
                // holds a `T?` in either runtime form (boxed Some or raw
                // payload, nil for absence), so the test is presence/absence,
                // never a discriminant. Without this `Some` fell to the struct
                // path below, became irrefutable, and `Ok(nil)` took the
                // `Ok(Some(c))` arm with `c` unbound.
                // Bug: doc/08_tracking/bug/native_enum_nil_payload_pattern_2026_10_11.md
                // `is_builtin_optional_variant_name` is a MODULE-wide name test:
                // any user enum in the flattened module declaring a `None`/`Some`
                // variant turns it false, and a `Result<Struct?, E>`'s `Ok(None)`
                // then fell to the discriminant test below, which is false on the
                // raw-nil form (match exhausted). The slot's own static type
                // decides first: a builtin-`Option` slot is always presence/absence.
                // Bug: doc/08_tracking/bug/native_build_jit_nested_option_result_match_exhausted_2026-11-27.md
                if self.is_builtin_optional_variant_name(variant)
                    || ((variant == "Some" || variant == "None") && self.slot_is_builtin_option(slot_ty))
                {
                    let probe = if variant == "None" { "rt_is_none" } else { "rt_is_some" };
                    let presence = HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: probe.to_string(),
                            args: vec![slot.clone()],
                        },
                        ty: TypeId::BOOL,
                    };
                    let deeper = payload
                        .as_ref()
                        .filter(|_| variant == "Some")
                        .and_then(|inner| self.nested_payload_condition(name, variant, slot_ty, slot, inner, ctx));
                    return Some(match deeper {
                        None => presence,
                        Some(inner_test) => HirExpr {
                            kind: HirExprKind::Binary {
                                op: BinOp::And,
                                left: Box::new(presence),
                                right: Box::new(inner_test),
                            },
                            ty: TypeId::BOOL,
                        },
                    });
                }
                if !self.is_enum_variant_for_pattern(name, variant, slot_ty) {
                    let owner_check = self.struct_pattern_owner_check(slot, slot_ty, variant);
                    if matches!(owner_check.as_ref().map(|e| &e.kind), Some(HirExprKind::Bool(false))) {
                        return owner_check;
                    }
                    let fields = payload.as_ref()?;
                    let positional: Vec<(usize, &Pattern)> = fields.iter().enumerate().collect();
                    let fields_check = self.struct_fields_condition(slot, variant, &positional, ctx);
                    return Self::combine_bool_and(owner_check, fields_check);
                }
                let expected_disc: i64 =
                    self.owner_variant_discriminant(slot_ty, Some(name.as_str()), variant, "hir nested variant");
                let tag_test = HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_enum_check_variant".to_string(),
                        args: vec![
                            slot.clone(),
                            HirExpr {
                                kind: HirExprKind::Integer(self.enum_runtime_id_for_slot_pattern(slot_ty, name, variant)),
                                ty: TypeId::I64,
                            },
                            HirExpr {
                                kind: HirExprKind::Integer(expected_disc),
                                ty: TypeId::I64,
                            },
                        ],
                    },
                    ty: TypeId::BOOL,
                };
                let deeper = payload
                    .as_ref()
                    .and_then(|inner| self.nested_payload_condition(name, variant, slot_ty, slot, inner, ctx));
                Some(match deeper {
                    None => tag_test,
                    Some(inner_test) => HirExpr {
                        kind: HirExprKind::Binary {
                            op: BinOp::And,
                            left: Box::new(tag_test),
                            right: Box::new(inner_test),
                        },
                        ty: TypeId::BOOL,
                    },
                })
            }
            Pattern::Struct { name, fields } => {
                // Named-field spelling `Point { x: 0, y: b }`. Resolve each
                // named field to its declaration index, then test positionally.
                let owner_check = self.struct_pattern_owner_check(slot, slot_ty, name);
                if matches!(owner_check.as_ref().map(|e| &e.kind), Some(HirExprKind::Bool(false))) {
                    return owner_check;
                }
                let fields_check = (|| {
                    let struct_fields = self.struct_field_list(name)?;
                    let mut positional: Vec<(usize, &Pattern)> = Vec::new();
                    for (field_name, field_pattern) in fields {
                        let idx = struct_fields.iter().position(|(n, _)| n == field_name)?;
                        positional.push((idx, field_pattern));
                    }
                    self.struct_fields_condition(slot, name, &positional, ctx)
                })();
                Self::combine_bool_and(owner_check, fields_check)
            }
            Pattern::Tuple(elements) => self.sequence_condition_typed(slot, slot_ty, elements, false, ctx),
            Pattern::Array(elements) => self.sequence_condition_typed(slot, slot_ty, elements, true, ctx),
        }
    }

    /// `rt_array_len(slot)` as an i64 expression.
    pub(crate) fn array_len_expr(slot: &HirExpr) -> HirExpr {
        HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_array_len".to_string(),
                args: vec![slot.clone()],
            },
            ty: TypeId::I64,
        }
    }

    fn seq_i64_const(value: i64) -> HirExpr {
        HirExpr {
            kind: HirExprKind::Integer(value),
            ty: TypeId::I64,
        }
    }

    /// `(element_expression, sub_pattern)` for every element position of an
    /// array/tuple pattern whose value sits at `slot`.
    ///
    /// This is the SINGLE OWNER of sequence element addressing: both the
    /// refutability test ([`Self::sequence_condition`]) and the binder emission
    /// (`bind_sequence` in hir/lower/stmt_lowering.rs) walk it, so an arm can
    /// never be selected on one element and bound from another.
    ///
    /// `Pattern::Rest` (`...`) splits the walk, mirroring the tree-walk
    /// interpreter in `interpreter_patterns.rs`: leading elements keep their
    /// literal index, trailing elements are addressed from the END as
    /// `rt_array_len(slot) - k`. The parser only ever produces `Pattern::Rest`
    /// inside an ARRAY pattern (`parser_patterns.rs`, `LBracket` arm), so a
    /// rest with trailing elements in a non-array sequence has no addressable
    /// form; that shape returns `None` and leaves the caller at its previous
    /// irrefutable/unbound behaviour rather than inventing an index.
    pub(crate) fn sequence_element_slots<'p>(
        slot: &HirExpr,
        patterns: &'p [Pattern],
        is_array: bool,
    ) -> Option<Vec<(HirExpr, &'p Pattern)>> {
        let index_at = |index: HirExpr| HirExpr {
            kind: HirExprKind::Index {
                receiver: Box::new(slot.clone()),
                index: Box::new(index),
            },
            ty: TypeId::ANY,
        };

        let rest_index = patterns.iter().position(|p| matches!(p, Pattern::Rest));
        let mut out: Vec<(HirExpr, &Pattern)> = Vec::new();
        match rest_index {
            None => {
                for (i, p) in patterns.iter().enumerate() {
                    out.push((index_at(Self::seq_i64_const(i as i64)), p));
                }
            }
            Some(rest_idx) => {
                for (i, p) in patterns[..rest_idx].iter().enumerate() {
                    out.push((index_at(Self::seq_i64_const(i as i64)), p));
                }
                let after = &patterns[rest_idx + 1..];
                if !after.is_empty() && !is_array {
                    return None;
                }
                for (j, p) in after.iter().enumerate() {
                    let from_end = (after.len() - j) as i64;
                    let index = HirExpr {
                        kind: HirExprKind::Binary {
                            op: BinOp::Sub,
                            left: Box::new(Self::array_len_expr(slot)),
                            right: Box::new(Self::seq_i64_const(from_end)),
                        },
                        ty: TypeId::I64,
                    };
                    out.push((index_at(index), p));
                }
            }
        }
        Some(out)
    }

    /// Refutability test for an array/tuple pattern whose value sits at `slot`,
    /// or `None` when every element is irrefutable and no length test applies.
    ///
    /// The length discriminator is ARRAYS ONLY, and that asymmetry is load
    /// bearing:
    ///
    /// * An array's length is a runtime property, so `case [a, b]` must reject
    ///   `[1, 2, 3]`. Without it the first array arm swallowed every array.
    /// * A TUPLE's arity is fixed by its type, so an arity test is always true
    ///   for a well-typed program — and `rt_array_len` returns `-1` on a Tuple
    ///   heap object (the `as_typed_ptr!` tag check fails), so emitting one
    ///   would make every tuple arm fail to match. Tuple patterns take their
    ///   refutability from their ELEMENTS only.
    ///
    /// A length test on its own is NOT a fix for the destructuring gap: it only
    /// moves `[1, 2, 3]` from a `[a, b]` arm to a `[a, b, c]` arm that still
    /// binds zeros. The binders emitted by `bind_sequence` over the same
    /// [`Self::sequence_element_slots`] walk are the other required half.
    pub(crate) fn sequence_condition(
        &mut self,
        slot: &HirExpr,
        patterns: &[Pattern],
        is_array: bool,
        ctx: &mut FunctionContext,
    ) -> Option<HirExpr> {
        self.sequence_condition_typed(slot, slot.ty, patterns, is_array, ctx)
    }

    /// [`Self::sequence_condition`] with the sequence's declared type, so each
    /// element is tested against ITS type (`HirType::Tuple` element `i`, or
    /// the `HirType::Array` element type) — the same resolution
    /// `collect_pattern_bindings` uses for the binders.
    pub(crate) fn sequence_condition_typed(
        &mut self,
        slot: &HirExpr,
        seq_ty: TypeId,
        patterns: &[Pattern],
        is_array: bool,
        ctx: &mut FunctionContext,
    ) -> Option<HirExpr> {
        let opt_inner = self.optional_enum_payload_inner(seq_ty);
        let is_optional = self.slot_type_is_optional(seq_ty) || opt_inner.is_some();
        let resolved_seq_ty = opt_inner
            .map(|t| self.unwrap_slot_type_id(t))
            .unwrap_or_else(|| self.unwrap_slot_type_id(seq_ty));
        let effective_slot = if is_optional || resolved_seq_ty == TypeId::ANY {
            HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![slot.clone()],
                },
                ty: resolved_seq_ty,
            }
        } else {
            slot.clone()
        };
        let slots = Self::sequence_element_slots(&effective_slot, patterns, is_array)?;
        // Tuple slots are only ever leading positions (a tuple rest with
        // trailing elements has no addressable form, see
        // `sequence_element_slots`), so slot `i` is tuple element `i`.
        let element_ty = |i: usize| -> TypeId {
            match self.module.types.get(resolved_seq_ty) {
                Some(HirType::Tuple(types)) if !is_array => types.get(i).copied().unwrap_or(TypeId::ANY),
                Some(HirType::LabeledTuple(fields)) if !is_array => {
                    fields.get(i).map(|(_, ty)| *ty).unwrap_or(TypeId::ANY)
                }
                Some(HirType::Array { element, .. }) if is_array => *element,
                _ => TypeId::ANY,
            }
        };
        let slot_types: Vec<TypeId> = (0..slots.len()).map(element_ty).collect();

        // A sequence pattern matches a sequence of its own length. The test
        // leads the condition, so a pattern of the wrong length never reads
        // an element. Without it a tuple pattern longer than the tuple read
        // past its end: the element came back nil and the arm was taken with
        // nil bindings (`case (a, b, c)` on a 2-tuple printed "three"), and
        // once that read is an error the program stopped where the
        // interpreter takes the next arm.
        //
        // The subject need not be a sequence at all (`case (0, y)` on `5`,
        // the nested `(0, b)` of `((0, b), c)` on `(1, 2)`). A subject
        // declared as a raw scalar cannot match and is never handed to a
        // length reader, which would take its raw word for a handle. Any
        // other subject not declared as the sequence is asked through the
        // type-checked reader `rt_tuple_len` (-1 for a non-tuple) for a tuple
        // pattern; `rt_array_len` is inlined
        // unchecked by the JIT and faults on a non-heap value, so an array
        // pattern rules those out first.
        // Bug: doc/08_tracking/bug/jit_tuple_pattern_no_arity_test_2026-12-03.md
        let has_rest = patterns.iter().any(|p| matches!(p, Pattern::Rest));
        let fixed = patterns.len() - usize::from(has_rest);
        let declared = self.module.types.get(resolved_seq_ty);
        if matches!(
            resolved_seq_ty,
            TypeId::BOOL
                | TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::F32
                | TypeId::F64
                | TypeId::STRING
        ) {
            return Some(HirExpr {
                kind: HirExprKind::Bool(false),
                ty: TypeId::BOOL,
            });
        }
        let op = if has_rest { BinOp::GtEq } else { BinOp::Eq };
        let len_test = |reader: &str| HirExpr {
            kind: HirExprKind::Binary {
                op,
                left: Box::new(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: reader.to_string(),
                        args: vec![effective_slot.clone()],
                    },
                    ty: TypeId::I64,
                }),
                right: Box::new(Self::seq_i64_const(fixed as i64)),
            },
            ty: TypeId::BOOL,
        };
        let mut combined: Option<HirExpr> = if is_array {
            if matches!(declared, Some(HirType::Array { .. })) {
                // Declared an array: the inlined reader, as before.
                Some(len_test("rt_array_len"))
            } else {
                // Not declared an array: only an array matches. A heap
                // value of another type (text, dict, tuple, object, enum,
                // closure) has its own word at the length's offset, which
                // the inlined `rt_array_len` would take for a length, and nil
                // or a scalar is no pointer at all. `rt_value_is_array` (one
                // validated header check, Rust and C runtimes) rules both
                // out before the reader runs. `rt_array_len_safe` cannot
                // replace the pair: it answers 0 for every non-array, so `[]`
                // would match them all.
                let is_array = HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_value_is_array".to_string(),
                        args: vec![effective_slot.clone()],
                    },
                    ty: TypeId::BOOL,
                };
                Some(HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(is_array),
                        right: Box::new(len_test("rt_array_len")),
                    },
                    ty: TypeId::BOOL,
                })
            }
        } else {
            let declared_arity = match declared {
                Some(HirType::Tuple(types)) => Some(types.len()),
                Some(HirType::LabeledTuple(fields)) => Some(fields.len()),
                _ => None,
            };
            // A subject declared as a tuple of this arity needs no test, and
            // one declared as an array never matches. Otherwise only a
            // runtime tuple of this arity matches, as on the interpreter
            // (`match_sequence_pattern` takes `Value::Tuple` only): a
            // length-2 array used to match `case (a, b)` through an
            // `rt_array_len_safe` alternative. `rt_tuple_len` is -1 for an
            // array on the Rust runtime, but the C runtime keeps a tuple as an
            // array flagged TUPLE and answers the length of any array, so the
            // length is followed by `not rt_value_is_array` (false for a
            // flagged tuple in C, for every tuple in Rust).
            // doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 11)
            if declared_arity.is_some_and(|n| if has_rest { n >= fixed } else { n == fixed }) {
                None
            } else if matches!(declared, Some(HirType::Array { .. })) {
                return Some(HirExpr {
                    kind: HirExprKind::Bool(false),
                    ty: TypeId::BOOL,
                });
            } else {
                let not_array = HirExpr {
                    kind: HirExprKind::Unary {
                        op: UnaryOp::Not,
                        operand: Box::new(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_value_is_array".to_string(),
                                args: vec![effective_slot.clone()],
                            },
                            ty: TypeId::BOOL,
                        }),
                    },
                    ty: TypeId::BOOL,
                };
                Some(HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(len_test("rt_tuple_len")),
                        right: Box::new(not_array),
                    },
                    ty: TypeId::BOOL,
                })
            }
        };

        // A subject declared `T?` / `Option<T>` (or `any`) over an array or a
        // tuple may be nil OR a boxed `Option::Some(...)` / `Option::None`.
        // Guard presence with `rt_is_some(slot)` first (and `not rt_value_is_nil`
        // on the unwrapped value for declared optionals, rejecting `Some(nil)`),
        // while `effective_slot` above unwraps `Option::Some` for the length
        // and element checks. A plain array or tuple subject lowers as before.
        if (is_optional
            && matches!(
                declared,
                Some(HirType::Array { .. } | HirType::Tuple(_) | HirType::LabeledTuple(_))
            ))
            || resolved_seq_ty == TypeId::ANY
        {
            let is_some = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_some".to_string(),
                    args: vec![slot.clone()],
                },
                ty: TypeId::BOOL,
            };
            let guard = if is_optional {
                let not_nil = HirExpr {
                    kind: HirExprKind::Unary {
                        op: UnaryOp::Not,
                        operand: Box::new(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_value_is_nil".to_string(),
                                args: vec![effective_slot.clone()],
                            },
                            ty: TypeId::BOOL,
                        }),
                    },
                    ty: TypeId::BOOL,
                };
                HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(is_some),
                        right: Box::new(not_nil),
                    },
                    ty: TypeId::BOOL,
                }
            } else {
                is_some
            };
            combined = Some(match combined {
                None => guard,
                Some(test) => HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(guard),
                        right: Box::new(test),
                    },
                    ty: TypeId::BOOL,
                },
            });
        }

        for ((mut elem_expr, sub), elem_ty) in slots.into_iter().zip(slot_types) {
            if elem_ty != TypeId::ANY {
                elem_expr.ty = elem_ty;
            }
            let Some(test) = self.subpattern_condition_typed(&elem_expr, elem_ty, sub, ctx) else {
                continue;
            };
            combined = Some(match combined {
                None => test,
                Some(prev) => HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(prev),
                        right: Box::new(test),
                    },
                    ty: TypeId::BOOL,
                },
            });
        }
        combined
    }

    /// Declared `(name, type)` field list of the struct/class named `name`.
    pub(crate) fn struct_field_list(&self, name: &str) -> Option<Vec<(String, TypeId)>> {
        let tid = self.module.types.lookup(name)?;
        match self.module.types.get(tid) {
            Some(HirType::Struct { fields, .. }) => Some(fields.clone()),
            _ => None,
        }
    }

    /// Refutability test for the fields of a struct sub-pattern sitting at
    /// `slot`, given `(field_index, sub_pattern)` pairs.
    ///
    /// A struct pattern is itself irrefutable — the type system already fixed
    /// the class — so this returns `None` unless some FIELD is refutable.
    ///
    /// Each field is tested against its DECLARED type, the one
    /// `collect_pattern_bindings` binds with, so a bare unit variant in a field
    /// (`case Holder { c: Red, .. }`, `case Holder(Red, n)`) is a variant test
    /// under the same unit-only slot rule as tuple/array/payload slots.
    /// Bug: doc/08_tracking/bug/seed_struct_field_slot_bare_unit_variant_neither_tested_nor_bound_2026-11-12.md
    pub(crate) fn struct_fields_condition(
        &mut self,
        slot: &HirExpr,
        struct_name: &str,
        positional: &[(usize, &Pattern)],
        ctx: &mut FunctionContext,
    ) -> Option<HirExpr> {
        let struct_ty = self.module.types.lookup(struct_name)?;
        let fields = match self.module.types.get(struct_ty) {
            Some(HirType::Struct { fields, .. }) => fields.clone(),
            _ => return None,
        };
        let mut combined: Option<HirExpr> = None;
        for (field_index, field_pattern) in positional {
            let Some((_, field_ty)) = fields.get(*field_index).cloned() else {
                continue;
            };
            let field_expr = HirExpr {
                kind: HirExprKind::FieldAccess {
                    receiver: Box::new(HirExpr {
                        kind: slot.kind.clone(),
                        ty: struct_ty,
                    }),
                    field_index: *field_index,
                },
                ty: field_ty,
            };
            let Some(test) = self.subpattern_condition_typed(&field_expr, field_ty, field_pattern, ctx) else {
                continue;
            };
            combined = Some(match combined {
                None => test,
                Some(prev) => HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(prev),
                        right: Box::new(test),
                    },
                    ty: TypeId::BOOL,
                },
            });
        }
        combined
    }

    fn combine_bool_and(lhs: Option<HirExpr>, rhs: Option<HirExpr>) -> Option<HirExpr> {
        match (lhs, rhs) {
            (None, other) | (other, None) => other,
            (Some(left), Some(right)) => {
                if matches!(left.kind, HirExprKind::Bool(false)) || matches!(right.kind, HirExprKind::Bool(false)) {
                    return Some(HirExpr {
                        kind: HirExprKind::Bool(false),
                        ty: TypeId::BOOL,
                    });
                }
                Some(HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    ty: TypeId::BOOL,
                })
            }
        }
    }

    /// Owner-identity condition for a struct/class match pattern when the
    /// subject's static type does not already guarantee that exact struct.
    fn struct_pattern_owner_check(&self, slot: &HirExpr, slot_ty: TypeId, struct_name: &str) -> Option<HirExpr> {
        // Fail closed on a colliding bare class/struct name when the current
        // module neither declared nor imported it (`main_noimport_neg`).
        if self.flatten_struct_owners.contains_key(struct_name)
            && super::super::module_lowering::resolve_owned_struct(
                &self.flatten_struct_owners,
                &self.flatten_owner_import_bindings,
                &self.flatten_owner_glob_sources,
                self.current_function_owner.as_deref(),
                struct_name,
            )
            .is_none()
        {
            return Some(HirExpr {
                kind: HirExprKind::Bool(false),
                ty: TypeId::BOOL,
            });
        }
        let struct_ty = self.module.types.lookup(struct_name)?;
        let canonical_name = match self.module.types.get(struct_ty) {
            Some(HirType::Struct { name, .. }) => name.as_str(),
            _ => return None,
        };
        if !self.slot_type_is_optional(slot_ty) && self.unwrap_slot_type_id(slot_ty) == struct_ty {
            return None;
        }
        let expected_id = crate::codegen::shared::struct_runtime_type_id(canonical_name);
        Some(HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_struct_check_type".to_string(),
                args: vec![
                    slot.clone(),
                    HirExpr {
                        kind: HirExprKind::Integer(expected_id),
                        ty: TypeId::I64,
                    },
                ],
            },
            ty: TypeId::BOOL,
        })
    }

    /// Top-level refutability test for the positional class spelling
    /// `case Point(0, y):`.
    ///
    /// Shared by the expression twin ([`Self::lower_pattern_condition`]) and the
    /// statement twin (`lower_pattern_condition_stmt` in
    /// hir/lower/stmt_lowering.rs — the one match ARMS take) so the two cannot
    /// drift.
    ///
    /// When the subject's static type already guarantees this exact struct, the
    /// class half stays `Bool(true)`; when the subject is `any`, optional, or a
    /// different struct, [`Self::struct_pattern_owner_check`] emits a runtime
    /// `rt_struct_check_type` check (or `Bool(false)` on an unimported colliding
    /// name). Field sub-patterns are always checked too.
    pub(crate) fn class_pattern_condition(
        &mut self,
        subject_ref: &HirExpr,
        struct_name: &str,
        payload: Option<&Vec<Pattern>>,
        ctx: &mut FunctionContext,
    ) -> HirExpr {
        let owner_check = self.struct_pattern_owner_check(subject_ref, subject_ref.ty, struct_name);
        if matches!(owner_check.as_ref().map(|e| &e.kind), Some(HirExprKind::Bool(false))) {
            return owner_check.unwrap();
        }
        let tested = payload.and_then(|fields| {
            let positional: Vec<(usize, &Pattern)> = fields.iter().enumerate().collect();
            self.struct_fields_condition(subject_ref, struct_name, &positional, ctx)
        });
        Self::combine_bool_and(owner_check, tested).unwrap_or(HirExpr {
            kind: HirExprKind::Bool(true),
            ty: TypeId::BOOL,
        })
    }

    /// Top-level refutability test for the named-field spelling
    /// `case Point { x: 0, y: b }:` (`Pattern::Struct`), the twin of
    /// [`Self::class_pattern_condition`].
    ///
    /// A field name that does not resolve leaves the field half irrefutable
    /// while preserving any owner-identity check from
    /// [`Self::struct_pattern_owner_check`].
    pub(crate) fn named_struct_pattern_condition(
        &mut self,
        subject_ref: &HirExpr,
        struct_name: &str,
        fields: &[(String, Pattern)],
        ctx: &mut FunctionContext,
    ) -> HirExpr {
        let irrefutable = HirExpr {
            kind: HirExprKind::Bool(true),
            ty: TypeId::BOOL,
        };
        let owner_check = self.struct_pattern_owner_check(subject_ref, subject_ref.ty, struct_name);
        if matches!(owner_check.as_ref().map(|e| &e.kind), Some(HirExprKind::Bool(false))) {
            return owner_check.unwrap();
        }
        let Some(struct_fields) = self.struct_field_list(struct_name) else {
            return owner_check.unwrap_or(irrefutable);
        };
        let mut positional: Vec<(usize, &Pattern)> = Vec::new();
        for (field_name, field_pattern) in fields {
            let Some(idx) = struct_fields.iter().position(|(n, _)| n == field_name) else {
                return owner_check.unwrap_or(irrefutable);
            };
            positional.push((idx, field_pattern));
        }
        let fields_check = self.struct_fields_condition(subject_ref, struct_name, &positional, ctx);
        Self::combine_bool_and(owner_check, fields_check).unwrap_or(irrefutable)
    }

    /// Look up the field types for an enum variant.
    /// Returns None if the enum or variant is not found.
    /// If expected_ty is provided and is an enum type, use it directly.
    pub(crate) fn get_enum_variant_field_types_with_hint(
        &self,
        enum_name: &str,
        variant_name: &str,
        expected_ty: TypeId,
    ) -> Option<Vec<TypeId>> {
        // `T?` resolves to Pointer<T>, while pattern syntax still uses
        // `Some(value)`. Preserve T on the binding instead of searching an
        // unrelated generic Option definition and degrading the payload to ANY.
        if variant_name == "Some" {
            if let Some(HirType::Pointer { inner, .. }) = self.module.types.get(expected_ty) {
                return Some(vec![*inner]);
            }
        }

        // First, try to use the expected type if it's an enum.
        //
        // ROOT FIX (stage2 native enum-dispatch wall, 2026-08-28): unwrap
        // `Pointer` (the `T?` optional representation) for EVERY variant, not
        // just `Some`. An `if val pl = optional_enum:` binding carries the
        // POINTER type, so `match pl: case Variant(x)` used to skip this
        // branch and fall into the wildcard search below, which iterates a
        // HashMap and returns the FIRST enum owning a same-named variant —
        // per-process-random. In the self-hosted compiler closure this typed
        // `patterns` (from `case Tuple(patterns)` over `HirPatternPayload?`)
        // as ANY, so `pat.kind` was index-guessed against an unrelated struct
        // (HirSymbol, `kind` at slot 2) and the compiled stage2 read garbage —
        // the `nested match pattern kind not supported` wall and the
        // add-two-dead-externs heisenbug. Reproduce: probe with an optional
        // enum payload plus a decoy enum sharing the variant name flips
        // pass/fail across identical rebuilds before this fix.
        if expected_ty != TypeId::ANY {
            let mut base_ty = expected_ty;
            for _ in 0..4 {
                if variant_name != "Some" && variant_name != "None" {
                    if let Some(opt_inner) = self.optional_enum_payload_inner(base_ty) {
                        base_ty = opt_inner;
                        continue;
                    }
                }
                match self.module.types.get(base_ty) {
                    Some(HirType::Pointer { inner, .. }) => base_ty = *inner,
                    _ => break,
                }
            }
            if let Some(HirType::Enum {
                name: enum_type_name,
                variants,
                ..
            }) = self.module.types.get(base_ty)
            {
                for (name, fields) in variants {
                    if name == variant_name {
                        return fields.clone();
                    }
                }
            }
        }

        // Handle wildcard enum name "_" - search all enums for the variant.
        //
        // HARDENING (same 2026-08-28 fix): the registry is a HashMap, so
        // "first match" was per-process-random whenever more than one enum
        // owns the variant name (`Tuple` is owned by HirPatternKind,
        // HirPatternPayload, PatternKind, ...). Collect every candidate:
        // when they all agree on the payload field types the answer is safe;
        // when they disagree, pick deterministically (smallest owner name) so
        // an eventual wrong pick is at least stable and diagnosable instead
        // of flipping with unrelated layout changes.
        if enum_name == "_" {
            let mut candidates: Vec<(String, Option<Vec<TypeId>>)> = Vec::new();
            for (_, hir_type) in self.module.types.iter() {
                if let HirType::Enum {
                    name: owner, variants, ..
                } = hir_type
                {
                    for (name, fields) in variants {
                        if name == variant_name {
                            candidates.push((owner.clone(), fields.clone()));
                        }
                    }
                }
            }
            if candidates.is_empty() {
                return None;
            }
            let all_agree = candidates.windows(2).all(|w| w[0].1 == w[1].1);
            if all_agree {
                return candidates.into_iter().next().and_then(|(_, f)| f);
            }
            // GENUINE AMBIGUITY: two or more enums own this variant name with
            // DIFFERENT payload shapes and no expected type disambiguated them.
            // The pick below is deterministic but it is still a GUESS, and a
            // wrong guess here is exactly the defect class this fix repairs.
            // Surface it (gated, default-off) so a recurrence is diagnosable
            // rather than silent; the deterministic order keeps it stable.
            candidates.sort_by(|a, b| a.0.cmp(&b.0));
            if crate::hir::lower::trace_field_get_enabled() {
                let fpath = self
                    .current_file
                    .as_ref()
                    .and_then(|p| p.file_name())
                    .and_then(|n| n.to_str())
                    .unwrap_or("unknown");
                let owners: Vec<&str> = candidates.iter().map(|(o, _)| o.as_str()).collect();
                eprintln!("[ENUM-AMBIG] variant `{variant_name}` owned by {owners:?} with DIFFERING payloads; guessing `{}` in {fpath}", owners[0]);
            }
            return candidates.into_iter().next().and_then(|(_, f)| f);
        }

        // Look up the enum type by name
        let type_id = self.module.types.lookup(enum_name)?;
        let hir_type = self.module.types.get(type_id)?;

        if let HirType::Enum { variants, .. } = hir_type {
            for (name, fields) in variants {
                if name == variant_name {
                    return fields.clone();
                }
            }
        }
        None
    }

    /// Declared payload slot count of `enum_name.variant_name`, only when it is
    /// known WITHOUT guessing: a named enum owner that is not a merged
    /// cross-module union, or a `_` owner resolved through the subject's
    /// static enum type. `None` for Option/Result spellings, positional class
    /// patterns, and anything ambiguous.
    fn declared_enum_variant_arity_strict(
        &self,
        enum_name: &str,
        variant_name: &str,
        expected_ty: TypeId,
    ) -> Option<usize> {
        if matches!(variant_name, "Some" | "None" | "Ok" | "Err") || matches!(enum_name, "Option" | "Result") {
            return None;
        }
        let variants_of = |ty: TypeId| -> Option<Vec<(String, Option<Vec<TypeId>>)>> {
            match self.module.types.get(ty) {
                Some(HirType::Enum { variants, .. }) if !variants.is_empty() => Some(variants.clone()),
                _ => None,
            }
        };
        let variants = if enum_name == "_" || enum_name.is_empty() {
            if expected_ty == TypeId::ANY {
                return None;
            }
            let mut base_ty = expected_ty;
            for _ in 0..4 {
                match self.module.types.get(base_ty) {
                    Some(HirType::Pointer { inner, .. }) => base_ty = *inner,
                    _ => break,
                }
            }
            variants_of(base_ty)?
        } else {
            let bare = enum_name.rsplit(['.', ':']).next().unwrap_or(enum_name);
            if self
                .merged_global_enum_names
                .as_ref()
                .is_some_and(|names| names.contains(bare) || names.contains(enum_name))
            {
                return None;
            }
            variants_of(self.module.types.lookup(enum_name)?)?
        };
        variants
            .iter()
            .find(|(name, _)| name == variant_name)
            .map(|(_, fields)| fields.as_ref().map_or(0, |f| f.len()))
    }

    /// Reject an enum pattern whose payload slot count differs from the
    /// declared variant (no `..` rest). Without this the JIT bound slots by
    /// PREFIX (`St.Let(name, _, _)` against `Let(K, text, i64, i64)` bound
    /// `name` to the `K` value, exit 0). Mirrors the pure HIR check in
    /// `20.hir/hir_lowering/_Expressions/expression_components.spl`.
    /// Bug: seed_stale_arity_enum_pattern_silently_unmatched_2026-12-11.
    pub(crate) fn check_enum_pattern_arity(&self, pattern: &Pattern, expected_ty: TypeId) -> LowerResult<()> {
        match pattern {
            Pattern::Enum {
                name: enum_name,
                variant: variant_name,
                payload: Some(patterns),
            } => {
                let has_rest = patterns.iter().any(|p| matches!(p, Pattern::Rest));
                if !has_rest {
                    if let Some(declared) =
                        self.declared_enum_variant_arity_strict(enum_name, variant_name, expected_ty)
                    {
                        if declared != patterns.len() {
                            return Err(LowerError::Unsupported(format!(
                                "{} enum pattern payload arity differs from declared variant: {}.{} pattern has {} slot(s), declaration has {}",
                                LOWERING_TYPE_ERROR_TAG,
                                enum_name,
                                variant_name,
                                patterns.len(),
                                declared
                            )));
                        }
                    }
                }
                let field_types = self.get_enum_variant_field_types_with_hint(enum_name, variant_name, expected_ty);
                for (i, p) in patterns.iter().enumerate() {
                    let field_ty = field_types
                        .as_ref()
                        .and_then(|types| types.get(i).copied())
                        .unwrap_or(TypeId::ANY);
                    self.check_enum_pattern_arity(p, field_ty)?;
                }
                Ok(())
            }
            Pattern::Tuple(patterns) | Pattern::Array(patterns) => {
                for p in patterns {
                    self.check_enum_pattern_arity(p, TypeId::ANY)?;
                }
                Ok(())
            }
            Pattern::Or(patterns) => {
                for p in patterns {
                    self.check_enum_pattern_arity(p, expected_ty)?;
                }
                Ok(())
            }
            Pattern::Typed { pattern, .. } => self.check_enum_pattern_arity(pattern, expected_ty),
            Pattern::Struct { fields, .. } => {
                for (_, p) in fields {
                    self.check_enum_pattern_arity(p, TypeId::ANY)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Extract variable bindings from a pattern.
    /// Returns a list of (name, type) pairs for variables that should be bound.
    pub fn extract_pattern_bindings(&self, pattern: &Pattern, subject_ty: TypeId) -> Vec<(String, TypeId)> {
        let mut bindings = Vec::new();
        self.collect_pattern_bindings(pattern, subject_ty, false, &mut bindings);
        bindings
    }

    pub(crate) fn subject_enum_has_variant(&self, subject_ty: TypeId, name: &str) -> bool {
        let Some(HirType::Enum {
            name: owner, variants, ..
        }) = self.module.types.get(subject_ty)
        else {
            return false;
        };
        let local_has_variant = variants.iter().any(|(variant, _)| variant == name);
        if local_has_variant || !variants.is_empty() {
            return local_has_variant;
        }

        self.global_enum_defs
            .as_ref()
            .and_then(|defs| defs.get(owner))
            .is_some_and(|summary| {
                summary
                    .iter()
                    .any(|(variant, payload)| variant == name && payload.is_none())
            })
    }

    /// [`Self::subject_enum_has_variant`] restricted to UNIT (payload-less)
    /// variants — the rule for a bare name in a SUB-pattern slot
    /// (`case (Red, _)`, `case Box(Red)`). A bare name that spells a payload
    /// variant there (`case (Int, _)` with `Int(bits)`) is a BINDER, as in the
    /// pure-Simple frontend, whose HIR gate is `enum_unit_pattern_names`
    /// (`expression_components.spl`, `lower_match_pattern_with_union_v1`).
    /// A TOP-LEVEL bare payload-variant arm (`case Clocked:` over
    /// `VhdlProcessKind`) stays a payload-ignoring variant test on both
    /// lanes: pure-Simple re-reads that top-level binder as the variant in
    /// MIR (`expr_dispatch.spl`, bug
    /// match_unqualified_imported_enum_variant_default_arms_2026-10-24), so
    /// the top-level caller keeps the any-variant predicate.
    /// Bug: doc/08_tracking/bug/seed_tuple_pattern_bare_fieldless_variant_binds_hir_types_equal_true_2026-11-12.md
    pub(crate) fn subject_enum_has_unit_variant(&self, subject_ty: TypeId, name: &str) -> bool {
        match self.module.types.get(subject_ty) {
            Some(HirType::Enum { variants, .. }) if !variants.is_empty() => variants
                .iter()
                .any(|(variant, fields)| variant == name && fields.as_ref().is_none_or(|f| f.is_empty())),
            // Empty local list: the global-summary fallback is already unit-only.
            _ => self.subject_enum_has_variant(subject_ty, name),
        }
    }

    /// Is a slot of type `ty` an optional (`T?`) in nil-boxed form? True for the
    /// builtin generic `Option<T>` enum (not a user enum named `Option`) and for
    /// a source-declared `T?` (`optional_inner`; a genuine pointer never gets
    /// Optional semantics). `rt_is_none` checks the enum id, so `T` may itself
    /// be an enum that owns a `None`/`Some` variant.
    pub(crate) fn slot_is_builtin_option(&self, ty: TypeId) -> bool {
        match self.module.types.get(ty) {
            Some(HirType::Enum { name, variants, generic_params, .. }) => {
                name == "Option"
                    && !generic_params.is_empty()
                    && variants.len() == 2
                    && variants.iter().any(|(n, p)| n == "Some" && p.is_some())
                    && variants.iter().any(|(n, p)| n == "None" && p.is_none())
            }
            Some(HirType::Pointer { .. }) => self.module.types.optional_inner(ty).is_some(),
            _ => false,
        }
    }

    /// Stable runtime identity for a statically known enum. Zero keeps the
    /// legacy discriminant-only lane for erased or unresolved user values.
    pub(crate) fn enum_runtime_id_for_type(&self, subject_ty: TypeId) -> i64 {
        match self.module.types.get(subject_ty) {
            Some(HirType::Enum { name, .. }) => i64::from(crate::codegen::shared::enum_runtime_type_id(name)),
            _ => 0,
        }
    }

    /// Enum id for a pattern nested in a payload slot. The slot's static
    /// type wins when it is an enum declaring the variant: a co-compiled
    /// enum is registered under its flattened owner name
    /// (`__spl_flat_<module>__JsValue`) and values carry that id, while the
    /// pattern spells the bare name, whose hash matches no such value
    /// (bug seed_jit_nested_enum_pattern_miss_2026-12-01).
    fn canonical_enum_pattern_owner(&self, enum_name: &str) -> Option<String> {
        if enum_name.is_empty() || enum_name == "_" || matches!(enum_name, "Result" | "Option") {
            return None;
        }
        let type_id = self
            .module
            .types
            .lookup(enum_name)
            .or_else(|| self.resolve_type_alias(enum_name).and_then(|target| self.module.types.lookup(target)))?;
        match self.module.types.get(type_id) {
            Some(HirType::Enum { name, .. }) => Some(name.clone()),
            _ => None,
        }
    }

    fn enum_runtime_id_for_slot_pattern(&self, slot_ty: TypeId, enum_name: &str, variant_name: &str) -> i64 {
        let canonical = self.canonical_enum_pattern_owner(enum_name);
        let owner = canonical.as_deref().unwrap_or(enum_name);
        match self.module.types.get(slot_ty) {
            Some(HirType::Enum { name, variants, .. })
                if variants.iter().any(|(v, _)| v == variant_name)
                    && (owner.is_empty()
                        || owner == "_"
                        || name == owner
                        || (name.starts_with("__spl_flat_") && name.ends_with(&format!("__{owner}")))) =>
            {
                self.enum_runtime_id_for_type(slot_ty)
            }
            _ => self.enum_runtime_id_for_pattern(enum_name, variant_name),
        }
    }

    fn enum_runtime_id_for_pattern(&self, enum_name: &str, variant_name: &str) -> i64 {
        if !enum_name.is_empty() && enum_name != "_" {
            if let Some(canonical) = self.canonical_enum_pattern_owner(enum_name) {
                return i64::from(crate::codegen::shared::enum_runtime_type_id(&canonical));
            }
            return i64::from(crate::codegen::shared::enum_runtime_type_id(enum_name));
        }

        let mut owner: Option<&str> = None;
        for (_, ty) in self.module.types.iter() {
            let HirType::Enum { name, variants, .. } = ty else {
                continue;
            };
            if !variants.iter().any(|(variant, _)| variant == variant_name) {
                continue;
            }
            if owner.is_some_and(|prior| prior != name) {
                return 0;
            }
            owner = Some(name);
        }
        owner.map_or(0, |name| i64::from(crate::codegen::shared::enum_runtime_type_id(name)))
    }

    /// Is a bare `case <name>:` arm provably NOT an intended binding?
    ///
    /// True only when all of the following hold, so that an under-report is the
    /// failure mode rather than a false positive:
    ///
    /// * the subject's static type resolves to `HirType::Enum`,
    /// * that enum's variant list is known and non-empty (an empty list means
    ///   the summary was never populated, not that the enum has no variants),
    /// * `name` is not one of those variants, and
    /// * `name` is spelled as a type/variant/const, i.e. it starts with an
    ///   uppercase letter or is `SCREAMING_SNAKE_CASE`.
    ///
    /// Bug: `doc/08_tracking/bug/case_bare_ident_is_irrefutable_binding_2026-08-01.md`
    ///
    /// Membership tests use `char::is_ascii_uppercase`, never a `>= 'A' && <= 'Z'`
    /// range comparison -- see that bug doc's note on the JIT text-ordering
    /// defect that made range checks on derived text silently false.
    pub(crate) fn bare_case_name_is_certainly_not_a_binding(&self, subject_ty: TypeId, name: &str) -> bool {
        let Some(HirType::Enum { variants, .. }) = self.module.types.get(subject_ty) else {
            return false;
        };
        if variants.is_empty() {
            // Variant list not populated -- we cannot conclude anything.
            return false;
        }
        if variants.iter().any(|(variant, _)| variant == name) {
            return false;
        }
        crate::pattern_case_naming::case_name_is_spelled_like_a_variant(name)
    }

    /// Resolve a bare capitalized/SCREAMING_SNAKE pattern name to an immutable
    /// module-level constant `(symbol, ty)` so `match x: case NET_SEND:` compares
    /// against the constant instead of silently binding `NET_SEND` to every value.
    /// Lowercase names are always bindings.
    /// Bug: `seed_match_arm_named_constant_takes_every_value_2026-12-25`
    pub(crate) fn resolve_match_const_pattern(&self, name: &str) -> Option<(String, TypeId)> {
        if !crate::pattern_case_naming::case_name_is_spelled_like_a_variant(name) {
            return None;
        }
        let symbol = self
            .resolve_flatten_owned_global(name)
            .unwrap_or_else(|| name.to_string());
        if !self.immutable_globals.contains(&symbol) {
            return None;
        }
        if self.imported_function_names.contains(&symbol)
            || self.own_declared_function_names.contains(&symbol)
            || self.global_init_functions.contains_key(&symbol)
        {
            return None;
        }
        // In a flattened unit, do not match a constant from another module that
        // was neither defined in the current module nor imported into it.
        if !self.flatten_all_global_owners.is_empty() && symbol == name {
            if let Some(owners) = self.flatten_all_global_owners.get(name) {
                let current = self.current_function_owner.as_deref();
                let owned_here = owners.iter().any(|owner| owner.as_deref() == current);
                if !owned_here {
                    let importer = current.unwrap_or("<entry>");
                    let imported = self
                        .flatten_owner_import_bindings
                        .get(importer)
                        .is_some_and(|bindings| bindings.contains_key(name));
                    let glob_imported = self
                        .flatten_owner_glob_sources
                        .get(importer)
                        .is_some_and(|sources| {
                            sources.iter().any(|src| {
                                owners.iter().any(|owner| owner.as_deref() == Some(src.as_str()))
                            })
                        });
                    if !imported && !glob_imported {
                        return None;
                    }
                }
            }
        }
        let ty = self.globals.get(&symbol).copied()?;
        if matches!(self.module.types.get(ty), Some(HirType::Function { .. })) {
            return None;
        }
        Some((symbol, ty))
    }

    /// Build `subject == const_sym` for a constant match pattern, using
    /// `rt_string_eq` when either side is text/char (matching `Pattern::Literal`).
    pub(crate) fn match_const_eq_expr(&self, subject_ref: HirExpr, const_sym: String, const_ty: TypeId) -> HirExpr {
        let const_hir = HirExpr {
            kind: HirExprKind::Global(const_sym),
            ty: const_ty,
        };
        let is_string = subject_ref.ty == TypeId::STRING
            || subject_ref.ty == TypeId::CHAR
            || const_ty == TypeId::STRING
            || const_ty == TypeId::CHAR
            || matches!(
                self.module.types.get(subject_ref.ty),
                Some(HirType::String | HirType::Char)
            )
            || matches!(self.module.types.get(const_ty), Some(HirType::String | HirType::Char));
        if is_string {
            HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_string_eq".to_string(),
                    args: vec![subject_ref, const_hir],
                },
                ty: TypeId::BOOL,
            }
        } else {
            HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(subject_ref),
                    right: Box::new(const_hir),
                },
                ty: TypeId::BOOL,
            }
        }
    }

    fn pattern_binding_is_mutable(pattern: &Pattern, name: &str) -> bool {
        match pattern {
            Pattern::MutIdentifier(binding) => binding == name,
            Pattern::Tuple(patterns) | Pattern::Array(patterns) | Pattern::Or(patterns) => patterns
                .iter()
                .any(|pattern| Self::pattern_binding_is_mutable(pattern, name)),
            Pattern::Struct { fields, .. } => fields
                .iter()
                .any(|(_, pattern)| Self::pattern_binding_is_mutable(pattern, name)),
            Pattern::Enum { payload, .. } => payload.as_ref().is_some_and(|patterns| {
                patterns
                    .iter()
                    .any(|pattern| Self::pattern_binding_is_mutable(pattern, name))
            }),
            Pattern::Typed { pattern, .. } => Self::pattern_binding_is_mutable(pattern, name),
            _ => false,
        }
    }

    pub(crate) fn register_match_bindings(
        &self,
        pattern: &Pattern,
        bindings: &[(String, TypeId)],
        ctx: &mut FunctionContext,
    ) -> Vec<(String, Option<usize>)> {
        bindings
            .iter()
            .map(|(name, ty)| {
                let previous = ctx.local_map.get(name).copied();
                let mutability = if Self::pattern_binding_is_mutable(pattern, name) {
                    Mutability::Mutable
                } else {
                    Mutability::Immutable
                };
                ctx.add_local(name.clone(), *ty, mutability);
                (name.clone(), previous)
            })
            .collect()
    }

    pub(crate) fn restore_match_bindings(
        &self,
        previous_bindings: Vec<(String, Option<usize>)>,
        ctx: &mut FunctionContext,
    ) {
        for (name, previous) in previous_bindings {
            if let Some(local_index) = previous {
                ctx.local_map.insert(name, local_index);
            } else {
                ctx.local_map.remove(&name);
            }
        }
    }

    /// Recursively collect bindings from a pattern
    fn collect_pattern_bindings(
        &self,
        pattern: &Pattern,
        expected_ty: TypeId,
        in_slot: bool,
        bindings: &mut Vec<(String, TypeId)>,
    ) {
        match pattern {
            Pattern::Identifier(name) => {
                // Same predicate as the condition walk: top level any variant
                // (`lower_pattern_condition_stmt`), a sub-pattern slot unit
                // variants only (`subpattern_condition_typed`), plus known
                // module constants (`resolve_match_const_pattern`).
                let is_variant = if in_slot {
                    self.subject_enum_has_unit_variant(expected_ty, name)
                } else {
                    self.subject_enum_has_variant(expected_ty, name)
                };
                let is_const = self.resolve_match_const_pattern(name).is_some();
                if !is_variant && !is_const {
                    bindings.push((name.clone(), expected_ty));
                }
            }
            Pattern::MutIdentifier(name) => {
                bindings.push((name.clone(), expected_ty));
            }
            Pattern::Tuple(patterns) => {
                // For tuples, unwrap any optional layer (`T?` / `Option<T>`)
                // and look up element types from the inner Tuple / LabeledTuple.
                let unwrapped_ty = self
                    .optional_enum_payload_inner(expected_ty)
                    .map(|t| self.unwrap_slot_type_id(t))
                    .unwrap_or_else(|| self.unwrap_slot_type_id(expected_ty));
                let resolved_ty = self.module.types.get(unwrapped_ty);
                let element_types = match resolved_ty {
                    Some(HirType::Tuple(types)) => Some(types.clone()),
                    Some(HirType::LabeledTuple(fields)) => {
                        Some(fields.iter().map(|(_, ty)| *ty).collect())
                    }
                    _ => None,
                };

                for (i, p) in patterns.iter().enumerate() {
                    let elem_ty = element_types
                        .as_ref()
                        .and_then(|types| types.get(i).copied())
                        .unwrap_or(TypeId::ANY);
                    self.collect_pattern_bindings(p, elem_ty, true, bindings);
                }
            }
            Pattern::Enum {
                name: enum_name,
                variant: variant_name,
                payload,
            } => {
                // Enum pattern like Some(x) or Int(bits_a, signed_a)
                // Try to look up the actual variant field types
                if let Some(patterns) = payload {
                    // Try to find the enum type and variant to get field types
                    // Use expected_ty as a hint when enum_name is wildcard
                    // Fall back to the STRUCT field list for the positional
                    // class spelling `case Holder([a, b], (c, d))`: the parser
                    // cannot tell it from an enum variant, so it arrives here
                    // as `Pattern::Enum` with a struct name in `variant`, and
                    // the enum lookup answers `None`. Without this fallback
                    // every field sub-pattern was typed ANY, which typed the
                    // ARRAY elements ANY too (the `Pattern::Array` arm below
                    // resolves its element type from `expected_ty`) and left
                    // `bind_sequence` emitting ANY-typed `Let`s over an
                    // ANY-typed local — so `case Holder([a, b], ...)` selected
                    // the right arm and then surfaced `a` as an undecoded
                    // tagged `<value:0x6>` and `b` as `1` on the JIT.
                    // `bind_struct_fields` / `struct_fields_condition` already
                    // resolve the same struct by the same name; this is the
                    // binding-TYPE half of that same resolution.
                    let field_types = self
                        .get_enum_variant_field_types_with_hint(enum_name, variant_name, expected_ty)
                        .or_else(|| {
                            if self.is_enum_variant_for_pattern(enum_name, variant_name, expected_ty) {
                                None
                            } else {
                                self.struct_field_list(variant_name)
                                    .map(|fields| fields.into_iter().map(|(_, ty)| ty).collect())
                            }
                        });

                    for (i, p) in patterns.iter().enumerate() {
                        let field_ty = field_types
                            .as_ref()
                            .and_then(|types| types.get(i).copied())
                            .unwrap_or(TypeId::ANY);
                        if crate::hir::lower::trace_field_get_enabled() {
                            let fpath = self
                                .current_file
                                .as_ref()
                                .and_then(|p| p.file_name())
                                .and_then(|n| n.to_str())
                                .unwrap_or("unknown");
                            eprintln!("[PB] {enum_name}.{variant_name} slot{i} expected_ty={:?} field_ty={:?} ({:?}) in {fpath}", expected_ty, field_ty, self.module.types.get(field_ty), );
                        }
                        self.collect_pattern_bindings(p, field_ty, true, bindings);
                    }
                }
            }
            Pattern::Struct { name, fields } => {
                // Struct pattern like `Point { x, y }`. Resolve each field's
                // DECLARED type by name, for the same reason as the positional
                // spelling above: an ANY-typed binding makes MIR pick generic
                // boxing, which surfaces an i64 as a misformatted value at use
                // sites and mistypes array elements one level down.
                let struct_fields = self.struct_field_list(name);
                for (field_name, field_pattern) in fields {
                    let field_ty = struct_fields
                        .as_ref()
                        .and_then(|f| f.iter().find(|(n, _)| n == field_name))
                        .map(|(_, ty)| *ty)
                        .unwrap_or(TypeId::ANY);
                    self.collect_pattern_bindings(field_pattern, field_ty, true, bindings);
                }
            }
            Pattern::Array(patterns) => {
                // Resolve the declared element type (unwrapping `T?` / `Option<T>`)
                // when the subject is a known array, so the `Let` emitted by
                // `bind_sequence` carries a concrete type instead of ANY.
                let unwrapped_ty = self
                    .optional_enum_payload_inner(expected_ty)
                    .map(|t| self.unwrap_slot_type_id(t))
                    .unwrap_or_else(|| self.unwrap_slot_type_id(expected_ty));
                let element_ty = match self.module.types.get(unwrapped_ty) {
                    Some(HirType::Array { element, .. }) => *element,
                    _ => TypeId::ANY,
                };
                for p in patterns {
                    self.collect_pattern_bindings(p, element_ty, true, bindings);
                }
            }
            Pattern::Or(patterns) => {
                // Or patterns should bind the same variables - just use first pattern
                if let Some(first) = patterns.first() {
                    self.collect_pattern_bindings(first, expected_ty, in_slot, bindings);
                }
            }
            Pattern::Typed { pattern, ty } => {
                let member_ty = self.union_member(expected_ty, ty).map_or(expected_ty, |(_, member)| member);
                self.collect_pattern_bindings(pattern, member_ty, in_slot, bindings);
            }
            // Patterns that don't introduce bindings
            Pattern::Wildcard
            | Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Rest
            | Pattern::MoveIdentifier(_) => {}
        }
    }

    /// Lower a match arm body (block of statements) to a single HIR expression
    fn lower_match_arm_body(&mut self, body: &ast::Block, ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        // If body is empty, return Nil
        if body.statements.is_empty() {
            return Ok(HirExpr {
                kind: HirExprKind::Nil,
                ty: TypeId::NIL,
            });
        }

        // For a single expression statement, just lower that expression
        if body.statements.len() == 1 {
            if let simple_parser::ast::Node::Expression(expr) = &body.statements[0] {
                if !ctx.presence_guarded_places.is_empty() {
                    let mut local_bindings = Vec::new();
                    super::super::stmt_lowering::invalidate_presence_guarded_places_in_expr(
                        expr,
                        &mut local_bindings,
                        ctx,
                        false,
                    );
                }
                return self.lower_expr(expr, ctx);
            }
            if let simple_parser::ast::Node::Return(ret_stmt) = &body.statements[0] {
                if let Some(expr) = &ret_stmt.value {
                    if !ctx.presence_guarded_places.is_empty() {
                        let mut local_bindings = Vec::new();
                        super::super::stmt_lowering::invalidate_presence_guarded_places_in_expr(
                            expr,
                            &mut local_bindings,
                            ctx,
                            false,
                        );
                    }
                }
                // S70 root cause (native-smoke-matrix `match_value_position_return`):
                // an arm body that is a genuine `return <expr>` must stay a real
                // function-level return, not collapse into the arm's *value*.
                // The previous `return self.lower_expr(expr, ctx)` silently
                // discarded the `return` — the enclosing `HirExprKind::If` chain
                // built by `lower_match_arms` for `val r = match n: ...` then
                // stored that value into the match's result temp and fell
                // through to whatever followed the `match` (e.g. `return r + 1`
                // ran even though the arm said `return 7`, yielding 8 instead of
                // 7). Wrapping the return in a one-statement `Block` preserves
                // the terminator: MIR's `HirStmt::Return` handling sets a real
                // `Terminator::Return` on the current block, and
                // `finalize_block_jump`'s existing Unreachable-only guard
                // (mirroring the pure-Simple fix in f10db44f0f4) already stops
                // `lower_if_expr` from clobbering it with a merge-block jump.
                // `ty` still reports the returned expression's type (not NIL)
                // so callers that read the arm's type (e.g. the overall match
                // expression's inferred type) see the same type as before.
                let (value, ty) = self.lower_return_stmt_in_expr_context(ret_stmt, ctx)?;
                return Ok(HirExpr {
                    kind: HirExprKind::Block(vec![crate::hir::HirStmt::Return(value)]),
                    ty,
                });
            }
        }

        // For multiple statements, lower the whole arm body as a value-producing
        // block, exactly like a do-block. The previous hand-rolled loop here
        // dropped every non-final statement: `val x = f()` only registered the
        // local (no `HirStmt::Let`, so no store — the local stayed
        // uninitialized/zero), and side-effecting expression statements before
        // the last one were lowered and discarded. A lambda in the arm's
        // result expression capturing such a `val` then read garbage at
        // runtime (stage4 `CompileContext.create` SIGSEGV, receiver = nil).
        self.lower_do_block(&body.statements, ctx)
    }

    /// Lower a do block expression to HIR
    ///
    /// A do block is a sequence of statements that evaluates to the result
    /// of the last expression. It's essentially an anonymous block expression.
    /// For now, we only support Expression nodes in do blocks.
    pub(super) fn lower_do_block(
        &mut self,
        statements: &[simple_parser::ast::Node],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // If the block is empty, return nil
        if statements.is_empty() {
            return Ok(HirExpr {
                kind: HirExprKind::Nil,
                ty: TypeId::NIL,
            });
        }

        // If there's only one expression statement, lower it directly
        if statements.len() == 1 {
            if let simple_parser::ast::Node::Expression(expr) = &statements[0] {
                if !ctx.presence_guarded_places.is_empty() {
                    let mut local_bindings = Vec::new();
                    super::super::stmt_lowering::invalidate_presence_guarded_places_in_expr(
                        expr,
                        &mut local_bindings,
                        ctx,
                        false,
                    );
                }
                if let Some(bdd_stmts) = self.try_lower_bdd_assertion_in_lambda(expr, ctx)? {
                    return Ok(HirExpr {
                        kind: HirExprKind::Block(bdd_stmts),
                        ty: TypeId::NIL,
                    });
                }
                return self.lower_expr(expr, ctx);
            }
        }

        let saved_target = self.expected_target_type.take();
        let saved_local_map = ctx.local_map.clone();
        let saved_local_fn_imports = self.local_fn_import_bindings.clone();
        let saved_local_fn_globs = self.local_fn_glob_sources.clone();
        let saved_local_fn_namespaces = self.local_fn_module_namespaces.clone();
        let saved_local_fn_global_scope = self.local_fn_saved_global_scope.take();
        let mut block_stmts = Vec::new();
        let mut result_ty = TypeId::NIL;
        let last_index = statements.len() - 1;

        let block_result = (|| -> LowerResult<HirExpr> {
            for (index, stmt) in statements.iter().enumerate() {
                if !ctx.presence_guarded_places.is_empty() {
                    let mut local_bindings = Vec::new();
                    super::super::stmt_lowering::invalidate_presence_guarded_places_in_node(
                        stmt,
                        &mut local_bindings,
                        ctx,
                        false,
                    );
                }
                self.expected_target_type = if index == last_index { saved_target } else { None };
                match stmt {
                    // A tail `if`/`else` STATEMENT is the block's value (MIR
                    // `lower_block_expr` yields it), so the block takes its arms'
                    // value type. Leaving it NIL made an `if` arm like
                    // `if c:\n    if b: f() else: g()\nelse:\n    []` bottom, the
                    // join took `[]`'s default `[i32]`, and every element read was
                    // narrowed to i32 under the JIT (italic font face lost).
                    // doc/08_tracking/bug/jit_if_arm_tail_if_stmt_typed_nil_italic_lost_2026-11-23.md
                    // A tail `match` STATEMENT is the block's value exactly like a tail
                    // `if`: a nested `match` as the only body of an outer match arm
                    // otherwise typed the whole block NIL/ANY, so `files[k].as_str()`
                    // on the bound payload reached codegen with an erased receiver
                    // (CODEGEN-AMBIGUOUS-METHOD).
                    simple_parser::ast::Node::If(_) | simple_parser::ast::Node::Match(_) if index == last_index => {
                        let lowered = self.lower_node(stmt, ctx)?;
                        if let Some(ty) = hir_tail_if_value_type(&lowered) {
                            let (mut types, mut nil) = (Vec::new(), false);
                            hir_tail_arms(&lowered, &mut types, &mut nil);
                            result_ty = self.optional_scalar_join(&types, nil).unwrap_or(ty);
                        }
                        block_stmts.extend(lowered);
                    }
                    simple_parser::ast::Node::Expression(expr) => {
                        if let Some(bdd_stmts) = self.try_lower_bdd_assertion_in_lambda(expr, ctx)? {
                            result_ty = TypeId::NIL;
                            block_stmts.extend(bdd_stmts);
                        } else {
                            let expr = self.lower_expr(expr, ctx)?;
                            result_ty = expr.ty;
                            block_stmts.push(crate::hir::HirStmt::Expr(expr));
                        }
                    }
                    simple_parser::ast::Node::Return(ret_stmt) => {
                        // S70 root cause (native-smoke-matrix `match_value_position_return`):
                        // same class of bug as the single-statement case in
                        // `lower_match_arm_body` above — a `return <expr>` inside a
                        // multi-statement do-block/match-arm body must stay a real
                        // function-level return (`HirStmt::Return`, which MIR turns
                        // into an actual block `Terminator::Return`), not a plain
                        // `HirStmt::Expr` that the enclosing if-chain just treats as
                        // this block's tail value and falls through past.
                        let (value, ty) = self.lower_return_stmt_in_expr_context(ret_stmt, ctx)?;
                        result_ty = ty;
                        block_stmts.push(crate::hir::HirStmt::Return(value));
                    }
                    _ => block_stmts.extend(self.lower_node(stmt, ctx)?),
                }
            }

            Ok(HirExpr {
                kind: HirExprKind::Block(block_stmts),
                ty: result_ty,
            })
        })();
        self.expected_target_type = saved_target;
        ctx.local_map = saved_local_map;
        self.restore_local_fn_global_scope(block_result.is_ok());
        self.local_fn_saved_global_scope = saved_local_fn_global_scope;
        self.local_fn_import_bindings = saved_local_fn_imports;
        self.local_fn_glob_sources = saved_local_fn_globs;
        self.local_fn_module_namespaces = saved_local_fn_namespaces;
        block_result
    }

    /// Lower a `return` statement appearing directly inside an expression
    /// context (`lower_match_arm_body` or `lower_do_block`). When inside a
    /// lambda with a known contextual `fn(...) -> R` slot, propagate `R` into
    /// the returned expression and immediately reject incompatible early
    /// returns with E1003.
    fn lower_return_stmt_in_expr_context(
        &mut self,
        ret_stmt: &ast::ReturnStmt,
        ctx: &mut FunctionContext,
    ) -> LowerResult<(Option<HirExpr>, TypeId)> {
        if let Some(lambda_expected) = ctx.lambda_return_expected {
            let (value, ty) = match &ret_stmt.value {
                Some(expr) => {
                    let prev_expected = std::mem::replace(
                        &mut self.expected_target_type,
                        lambda_expected.filter(|ty| *ty != TypeId::ANY && *ty != TypeId::VOID),
                    );
                    let res = if lambda_expected == Some(TypeId::BOOL) && matches!(expr, Expr::ExistsCheck(_)) {
                        self.lower_condition(expr, ctx)
                    } else {
                        self.lower_expr(expr, ctx)
                    };
                    self.expected_target_type = prev_expected;
                    let lowered = res?;
                    let lowered = match lambda_expected {
                        Some(expected_ret) => self.lambda_result_value(lowered, expected_ret, true, ctx)?,
                        None => lowered,
                    };
                    let ty = lowered.ty;
                    (Some(lowered), ty)
                }
                None => (None, TypeId::NIL),
            };
            if let Some(expected_ret) = lambda_expected {
                self.reject_lambda_early_return_mismatch(expected_ret, ty, Some(ret_stmt.span.line))?;
            }
            return Ok((value, ty));
        }
        match &ret_stmt.value {
            Some(expr) => {
                let prev_expected = std::mem::replace(
                    &mut self.expected_target_type,
                    (ctx.return_type != TypeId::ANY && ctx.return_type != TypeId::VOID).then_some(ctx.return_type),
                );
                let lowered = self.lower_bool_return_expr(expr, ctx);
                self.expected_target_type = prev_expected;
                let lowered = self.narrowed_value_for_slot(lowered?, ctx.return_type, ctx);
                self.reject_array_element_mismatch(ctx.return_type, &lowered, "the return value")
                    .and_then(|()| {
                        self.reject_closure_early_return_mismatch(ctx.return_type, &lowered, "the return value", ctx)
                    })
                    .and_then(|()| self.validate_declared_return_expr(ctx.return_type, &lowered, ctx))
                    .and_then(|()| {
                        if self.guarded_return_place(expr, ctx) {
                            Ok(())
                        } else {
                            self.reject_generic_option_return(&lowered, ctx)
                        }
                    })
                    .and_then(|()| self.reject_out_of_range_return_literal(ctx.return_type, &lowered))
                    .map_err(|error| match error {
                        LowerError::Unsupported(message) => LowerError::Unsupported(format!(
                            "{message} ({}, return at line {})",
                            self.body_diagnostic_file(),
                            ret_stmt.span.line
                        )),
                        other => other,
                    })?;
                let lowered = self.coerce_return_float_value(lowered, ctx.return_type, ctx);
                let ty = lowered.ty;
                Ok((Some(lowered), ty))
            }
            None => Ok((None, TypeId::NIL)),
        }
    }

    /// Desugar a list comprehension `[expr for pat in iterable if cond]` into a
    /// do-block that builds the array and yields it:
    ///
    /// ```text
    /// do:
    ///     var __comp_N = []
    ///     for pat in iterable:
    ///         if cond:            # only when a filter is present
    ///             __comp_N.push(expr)
    ///     __comp_N
    /// ```
    ///
    /// The loop variable lives in the `for` scope so it does not leak; nested
    /// comprehensions get distinct temporaries from a global counter.
    pub(super) fn lower_list_comprehension(
        &mut self,
        expr: &Expr,
        pattern: &Pattern,
        iterable: &Expr,
        condition: Option<&Expr>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static COMP_COUNTER: AtomicUsize = AtomicUsize::new(0);
        let name = format!("__comp_{}", COMP_COUNTER.fetch_add(1, Ordering::Relaxed));
        let span = ast::Span::new(0, 0, 0, 0);

        let push = Expr::MethodCall {
            receiver: Box::new(Expr::Identifier(name.clone())),
            method: "push".to_string(),
            args: vec![ast::Argument {
                name: None,
                value: expr.clone(),
                span,
                label: None,
            }],
            generic_args: vec![],
        };
        let push_stmt = ast::Node::Expression(push);
        let body_stmts = match condition {
            Some(cond) => vec![ast::Node::If(ast::IfStmt {
                span,
                let_pattern: None,
                condition: cond.clone(),
                then_block: ast::Block {
                    span,
                    statements: vec![push_stmt],
                },
                elif_branches: vec![],
                else_block: None,
                is_suspend: false,
            })],
            None => vec![push_stmt],
        };
        let stmts = vec![
            ast::Node::Let(ast::LetStmt {
                span,
                pattern: Pattern::Identifier(name.clone()),
                ty: None,
                value: Some(Expr::Array(vec![])),
                mutability: Mutability::Mutable,
                storage_class: ast::StorageClass::Auto,
                is_ghost: false,
                is_suspend: false,
            }),
            ast::Node::For(ast::ForStmt {
                span,
                pattern: pattern.clone(),
                iterable: iterable.clone(),
                body: ast::Block {
                    span,
                    statements: body_stmts,
                },
                simd_requested: false,
                is_suspend: false,
                invariants: vec![],
                label: None,
            }),
            ast::Node::Expression(Expr::Identifier(name)),
        ];
        self.lower_do_block(&stmts, ctx)
    }

    /// Desugar `{k: v for pat in iter [if cond]}` into:
    ///   `do: var __dict_comp_N = {}; for pat in iter: [if cond:] __dict_comp_N[k] = v; __dict_comp_N`
    ///
    /// Mirrors `lower_list_comprehension` so dict comprehensions lower in HIR
    /// without triggering whole-program interpreter fallback.
    pub(super) fn lower_dict_comprehension(
        &mut self,
        key: &Expr,
        value: &Expr,
        pattern: &Pattern,
        iterable: &Expr,
        condition: Option<&Expr>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static DICT_COMP_COUNTER: AtomicUsize = AtomicUsize::new(0);
        let name = format!("__dict_comp_{}", DICT_COMP_COUNTER.fetch_add(1, Ordering::Relaxed));
        let span = ast::Span::new(0, 0, 0, 0);

        let assign_stmt = ast::Node::Assignment(ast::AssignmentStmt {
            span,
            target: Expr::Index {
                receiver: Box::new(Expr::Identifier(name.clone())),
                index: Box::new(key.clone()),
            },
            op: ast::AssignOp::Assign,
            value: value.clone(),
        });
        let body_stmts = match condition {
            Some(cond) => vec![ast::Node::If(ast::IfStmt {
                span,
                let_pattern: None,
                condition: cond.clone(),
                then_block: ast::Block {
                    span,
                    statements: vec![assign_stmt],
                },
                elif_branches: vec![],
                else_block: None,
                is_suspend: false,
            })],
            None => vec![assign_stmt],
        };
        let stmts = vec![
            ast::Node::Let(ast::LetStmt {
                span,
                pattern: Pattern::Identifier(name.clone()),
                ty: None,
                value: Some(Expr::Dict(vec![])),
                mutability: Mutability::Mutable,
                storage_class: ast::StorageClass::Auto,
                is_ghost: false,
                is_suspend: false,
            }),
            ast::Node::For(ast::ForStmt {
                span,
                pattern: pattern.clone(),
                iterable: iterable.clone(),
                body: ast::Block {
                    span,
                    statements: body_stmts,
                },
                simd_requested: false,
                is_suspend: false,
                invariants: vec![],
                label: None,
            }),
            ast::Node::Expression(Expr::Identifier(name)),
        ];
        self.lower_do_block(&stmts, ctx)
    }

    /// Lower a lexical unsafe block without turning `return` or loop control
    /// into a tail value. The marker remains visible to HIR safety passes.
    pub(super) fn lower_unsafe_block(
        &mut self,
        statements: &[simple_parser::ast::Node],
        capabilities: &[String],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let block = simple_parser::ast::Block {
            statements: statements.to_vec(),
            ..Default::default()
        };
        // Track nesting so `lower_cast` can admit `T? as <numeric>` only here
        // (bug optional_as_cast_yields_zero_2026_11_09). Decrement on BOTH
        // exits so an error inside one unsafe block does not leave the rest
        // of the function treated as unsafe.
        ctx.unsafe_depth += 1;
        let lowered = self.lower_block(&block, ctx);
        ctx.unsafe_depth -= 1;
        let block_stmts = lowered?;
        let result_ty = match block_stmts.last() {
            Some(crate::hir::HirStmt::Expr(expr)) => expr.ty,
            Some(crate::hir::HirStmt::If { .. }) => {
                if let Some(ty) = hir_tail_if_value_type(&block_stmts) {
                    let (mut types, mut nil) = (Vec::new(), false);
                    hir_tail_arms(&block_stmts, &mut types, &mut nil);
                    self.optional_scalar_join(&types, nil).unwrap_or(ty)
                } else {
                    TypeId::NIL
                }
            }
            _ => TypeId::NIL,
        };
        Ok(HirExpr {
            kind: HirExprKind::UnsafeBlock {
                statements: block_stmts,
                capabilities: capabilities.to_vec(),
            },
            ty: result_ty,
        })
    }

    /// Lower a null coalescing expression (expr ?? default) to HIR
    ///
    /// The `??` operator returns the left operand if it's not nil,
    /// otherwise returns the right operand. This is lowered to:
    /// `let subject = expr; if subject != nil then subject else default`
    pub(super) fn lower_coalesce(
        &mut self,
        expr: &Expr,
        default: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let expr_hir = self.lower_optional_subject(expr, ctx)?;
        let default_hir = self.lower_expr(default, ctx)?;

        // Statically non-nullable scalars can NEVER legitimately be nil, and the
        // runtime nil sentinel IS the raw integer 3 (TAG_SPECIAL = 0b011), so
        // emitting a runtime `expr != nil` check on a raw scalar turns the real
        // value 3 into the default (`x.index_of(..) ?? d` returned d when the
        // real answer was 3 — see
        // doc/08_tracking/bug/coalesce_raw_i64_sentinel_collision_2026-08-02.md).
        // For these types `??` is the identity: lower to the left operand
        // directly, no runtime check. STRING/ANY/UNKNOWN and every registered
        // type (incl. `T?`, which resolves to a Pointer TypeId) keep the
        // runtime nil check below.
        // Known caveat (tracked in the plan doc
        // doc/03_plan/compiler/type_system/seed_hirtype_optional_plan.md):
        // `first/last/get` are currently *typed* bare `T` while being
        // genuinely optional — they need an Optional TypeId to take the
        // checked path; that is the root fix this static rule is staged under.
        // The scalar TypeId alone is NOT sufficient evidence of presence, because
        // the method result-type table in `hir/lower/expr/mod.rs` deliberately
        // types several *genuinely optional* accessors as bare `T`
        // (`[T].first/last/get/min/max/pop`, `{K:V}.get/remove`). Trusting the
        // TypeId there made `[].first() ?? -1` and `{}.get(k) ?? -1` return the
        // raw sentinel `3` instead of `-1` — the sentinel leaking out as an
        // integer, which is strictly worse than the bug being fixed. Those
        // accessors therefore keep the runtime nil check.
        //
        // Retyping them to `T?` (`HirType::Pointer`, what `at` already does) is
        // the type-system-level root fix and is tracked in
        // doc/03_plan/compiler/type_system/seed_hirtype_optional_plan.md. It is
        // NOT done here: `at` itself is currently broken in value position on
        // the JIT (`xs.at(0)` prints `<enum@0x..>` and `val a: i64 = xs.at(1)`
        // binds 3200464915713, while `xs.first()` is correct), so moving the
        // widely-used accessors onto that lane today would import a larger
        // defect than it removes.
        let receiver_is_optional_accessor = matches!(
            expr,
            Expr::MethodCall { method, .. }
                if matches!(
                    method.as_str(),
                    "first" | "last" | "get" | "min" | "max" | "pop" | "remove" | "at"
                )
        );
        let statically_non_nullable = !receiver_is_optional_accessor
            && matches!(
                expr_hir.ty,
                TypeId::BOOL
                    | TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::F32
                    | TypeId::F64
                    | TypeId::CHAR
            );
        if std::env::var("SIMPLE_DEBUG_COALESCE").is_ok() {
            eprintln!(
                "[coalesce] operand ty={:?} optional_accessor={} non_nullable={}",
                expr_hir.ty, receiver_is_optional_accessor, statically_non_nullable
            );
        }
        if statically_non_nullable {
            return Ok(expr_hir);
        }

        // Both the presence test and payload extraction must read the same
        // value. Cloning the original HIR expression here duplicates calls
        // (and their effects) on the present branch.
        // Decision 21: `[Result<T, E>].pop()/first()/last()/get()/remove()`
        // yields `Option<Result<T, E>>`, so coalescing tests array-element
        // presence (`rt_is_some`) and preserves a present `Ok`/`Err` element
        // typed `Result<T, E>` rather than unwrapping `Result::Ok`.
        let is_result_array_accessor = (self.is_optional_typed_array_accessor(&expr_hir)
            || matches!(
                &expr_hir.kind,
                HirExprKind::MethodCall {
                    receiver: arr,
                    method,
                    args,
                    ..
                } if matches!(self.module.types.get(arr.ty), Some(HirType::Array { .. }))
                    && args.len() == 1
                    && method == "get"
            ))
            && matches!(
                self.module.types.get(expr_hir.ty),
                Some(HirType::Enum { name, .. }) if name == "Result"
            );
        if is_result_array_accessor {
            let result_ty = expr_hir.ty;
            let (store_subject, subject_ref) = Self::coalesce_subject(expr_hir, ctx);
            let selected = HirExpr {
                kind: HirExprKind::If {
                    condition: Box::new(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_is_some".to_string(),
                            args: vec![subject_ref.clone()],
                        },
                        ty: TypeId::BOOL,
                    }),
                    then_branch: Box::new(subject_ref),
                    else_branch: Some(Box::new(default_hir)),
                },
                ty: result_ty,
            };
            return Ok(HirExpr {
                kind: HirExprKind::Block(vec![store_subject, HirStmt::Expr(selected)]),
                ty: result_ty,
            });
        }

        let mut subject_ty = expr_hir.ty;
        let (store_subject, mut expr_hir) = Self::coalesce_subject(expr_hir, ctx);
        let mut stores = vec![store_subject];

        // `result ?? d` is the `Ok` payload, else `d`. The nil test below is
        // true for every Result, so the whole Result stayed in the slot.
        let ok_payload = match self.module.types.get(subject_ty) {
            Some(HirType::Enum { name, .. }) if name == "Result" => self.result_like_payload_type(subject_ty),
            _ => None,
        };
        // An `Ok(nil)` takes `d` too, so `Result<T?, E> ?? d` with a plain `d` is
        // a `T`: the `T?` of the payload is coalesced in its turn.
        let ok_optional = ok_payload.filter(|ty| self.is_option_type(*ty) && !self.is_option_type(default_hir.ty));
        if let Some(payload_ty) = ok_optional {
            let absent = HirExpr {
                kind: HirExprKind::Nil,
                ty: TypeId::NIL,
            };
            let payload = self.result_or_default(&expr_hir, payload_ty, absent);
            let (store, opened) = Self::coalesce_subject(payload, ctx);
            stores.push(store);
            subject_ty = payload_ty;
            expr_hir = opened;
        } else if let Some(payload_ty) = ok_payload {
            let selected = self.result_or_default(&expr_hir, payload_ty, default_hir);
            stores.push(HirStmt::Expr(selected));
            return Ok(HirExpr {
                kind: HirExprKind::Block(stores),
                ty: payload_ty,
            });
        }

        // Presence check: neither the nil sentinel nor a canonical
        // `Option::None`. A bare `expr != nil` compared the word against the
        // sentinel only, so a canonical None (e.g. `Dict.get` on a miss, which
        // returns a real Option) took the present branch and unwrapped to nil
        // (jit_dict_get_option_presence_in_string_interp_2026-11-03).
        // Only tagged `T?` slots take `rt_is_some` (`!rt_is_none`, i.e.
        // `is_nil()` for every non-enum word); raw scalar / raw-pointer
        // operands keep the sentinel compare, as in `lower_condition`.
        // Explicit `Option<scalar>` enum subject: presence is `rt_is_some`
        // (a real `None` is not the nil sentinel) and the coalesced value is the
        // raw payload scalar (decoded in MIR by name + type).
        let option_scalar_payload = match self.module.types.get(subject_ty) {
            Some(HirType::Enum { name, .. }) if name == "Option" => self
                .result_like_payload_type(subject_ty)
                .filter(|p| {
                    matches!(
                        *p,
                        TypeId::BOOL
                            | TypeId::I8
                            | TypeId::I16
                            | TypeId::I32
                            | TypeId::I64
                            | TypeId::U8
                            | TypeId::U16
                            | TypeId::U32
                            | TypeId::U64
                            | TypeId::F32
                            | TypeId::F64
                    )
                }),
            _ => None,
        };
        let is_tagged_slot = option_scalar_payload.is_some()
            || matches!(
                self.module.types.get(subject_ty),
                Some(HirType::Pointer {
                    kind: PointerKind::Shared | PointerKind::Unique | PointerKind::Weak | PointerKind::Handle,
                    ..
                })
            )
            || matches!(
                self.module.types.get(subject_ty),
                Some(HirType::Enum { name, .. }) if name == "Option"
            );
        let condition = if is_tagged_slot {
            // `Some(nil) ?? d` / `Ok(nil) ?? d` take the default, exactly as the
            // interpreter's `Expr::Coalesce` does: `rt_is_some` alone unwrapped
            // to the raw nil sentinel and printed `3`
            // (seed_jit_dotq_coalesce_parity_2026-11-06). The unwrap here stays
            // typed as the tagged subject so it is compared as a tagged word.
            let is_some = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_some".to_string(),
                    args: vec![expr_hir.clone()],
                },
                ty: TypeId::BOOL,
            };
            let payload_not_nil = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_some".to_string(),
                    args: vec![HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_unwrap_or_self".to_string(),
                            args: vec![expr_hir.clone()],
                        },
                        ty: subject_ty,
                    }],
                },
                ty: TypeId::BOOL,
            };
            HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(is_some),
                    right: Box::new(payload_not_nil),
                },
                ty: TypeId::BOOL,
            }
        } else {
            HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::NotEq,
                    left: Box::new(expr_hir.clone()),
                    right: Box::new(HirExpr {
                        kind: HirExprKind::Nil,
                        ty: TypeId::NIL,
                    }),
                },
                ty: TypeId::BOOL,
            }
        };

        // The result type is the type of the expression (or default if expr could be nil)
        let result_ty = if expr_hir.ty == TypeId::NIL {
            default_hir.ty
        } else {
            expr_hir.ty
        };

        // `a ?? d` over an optional BoxInt-family scalar (`i64?` etc.) yields
        // the RAW inner scalar, not the tagged optional. Typing the result as
        // the `T?` Pointer kept the coalesced value in its tagged form, and
        // every downstream consumer decoded it as a raw word: on the JIT lane
        // `(f() ?? 0)` printed 336 (== 42 << 3, the tagged bits) and
        // `(f() ?? 0) + 1` computed 337 — silently wrong by x8 — while the
        // interpreter printed 42/43. With the result typed as the inner
        // scalar, `lower_builtin_call_expr` (mir) unboxes the then-branch by
        // its name+type, and the raw default on the else-branch needs no
        // boxing, so both edges are raw and agree with the static type.
        // Bug: doc/08_tracking/bug/optional_i64_return_payload_corruption_2026-08-31.md
        let result_ty = self.optional_boxint_scalar_inner(result_ty).unwrap_or(result_ty);
        let result_ty = option_scalar_payload.unwrap_or(result_ty);
        // Same for the non-BoxInt scalars (`bool?`, `f32?`, `f64?`): the
        // coalesced value is the raw inner scalar. Typed as the tagged `T?`,
        // `val b = maybe_bool() ?? false` kept a tagged word and
        // `not b` tested it as a raw non-zero word, so false read as true
        // under the JIT. MIR decodes the then-branch by name + type
        // (lowering_expr_builtin.rs, `rt_unwrap_or_self`).
        let result_ty = match self.module.types.get(result_ty) {
            Some(HirType::Pointer {
                kind: PointerKind::Shared,
                inner,
                ..
            }) if matches!(*inner, TypeId::BOOL | TypeId::F32 | TypeId::F64 | TypeId::U64) => *inner,
            // `text?` coalesces to plain text. Left as the `text?` pointer the
            // receiver was neither `is_string` nor `is_any` in the method
            // result-type tables (hir/lower/expr/mod.rs), so `(o ?? d)
            // .starts_with(p)` printed `nil` and `.len()` answered 1 under
            // the JIT. A STRING value is the tagged heap word itself, so the
            // narrowing changes no representation (rt_unwrap_or_self is not
            // unboxed for STRING in mir lowering_expr_builtin.rs). Bug row:
            // interp_option_unwrapped_text_starts_with_nil_2026_10_19.
            Some(HirType::Pointer {
                kind: PointerKind::Shared,
                inner,
                ..
            }) if *inner == TypeId::STRING && default_hir.ty == TypeId::STRING => TypeId::STRING,
            // The `Option<text>` spelling of the same slot: left as the Option
            // enum, `(o ?? "") == "x"` compared an Optional with a bare text
            // (E1003, seed_option_equality_unwraps_inconsistently_2026-12-09).
            Some(HirType::Enum { name, .. })
                if name == "Option"
                    && default_hir.ty == TypeId::STRING
                    && self.result_like_payload_type(result_ty) == Some(TypeId::STRING) =>
            {
                TypeId::STRING
            }
            // `any?` coalesces to plain `any`: the payload word of an erased
            // optional IS the tagged RuntimeValue an `any` slot holds, and MIR
            // (lowering_expr_builtin.rs, `rt_unwrap_or_self`) only unboxes a
            // scalar-typed result, so no representation changes. Left as the
            // `any?` pointer, `(json_to_number(v) ?? 0) as i64` was still an
            // optional source for `lower_cast` and the recommended narrowing
            // itself was rejected (optional_as_cast_yields_zero_2026_11_09).
            Some(HirType::Pointer {
                kind: PointerKind::Shared,
                inner,
                ..
            }) if *inner == TypeId::ANY => TypeId::ANY,
            // The `Option<A>` / `Option<any>` spelling of `A?` / `any?`:
            // generic parameter `A` erases to `TypeId::ANY`, so `x ?? d` in
            // `fn opt<A>(x: Option<A>, d: A) -> A` must coalesce to `TypeId::ANY`
            // (matching `A?` above) instead of retaining `Option<A>` and
            // failing `reject_generic_option_return` with E1003. Preserve
            // optionality when the default itself is optional or nil.
            // Bug: doc/08_tracking/bug/db/seed_jit_generic_option_coalesce_refused_2026-12-24.sdn
            Some(HirType::Enum { name, .. })
                if name == "Option"
                    && self.result_like_payload_type(result_ty) == Some(TypeId::ANY)
                    && !self.is_option_type(default_hir.ty)
                    && default_hir.ty != TypeId::NIL
                    && !Self::is_option_constructor_ast(default)
                    && !Self::is_erased_option_expr(&default_hir) =>
            {
                TypeId::ANY
            }
            _ => result_ty,
        };

        // Restore the concrete owner for arrays and for structs/enums with a
        // same-owner, nonnullable fallback. The owner is compared by
        // declaration, not by id: one declaration can hold two ids in a large
        // import closure, and comparing ids left `opt ?? T.empty()` optional.
        // Bug: doc/08_tracking/bug/db/
        // seed_coalesce_static_default_stays_optional_2026-12-23.sdn
        // Retaining the optional wrapper
        // loses array element inference, struct callable-field dispatch, and
        // non-optional parameter compatibility. Struct/enum nil/optional
        // fallbacks retain their wrapper. Scalar slots keep the tagged/raw
        // rules above; other references are unchanged.
        let default_matches_owner = |inner: TypeId| -> bool {
            let owner_name = match self.module.types.get(inner) {
                Some(HirType::Struct { name, .. }) => Some(name.as_str()),
                Some(HirType::Enum { name, .. }) if name != "Option" => Some(name.as_str()),
                _ => None,
            };
            let Some(owner_name) = owner_name else { return false };
            self.module.types.same_declared_type(default_hir.ty, inner)
                || (owner_name == "Result"
                    && default_hir.ty == TypeId::ANY
                    && !self.is_option_type(default_hir.ty)
                    && !Self::is_option_constructor_ast(default)
                    && !Self::is_erased_option_expr(&default_hir))
                || (default_hir.ty == TypeId::ANY
                    && self
                        .static_call_return_type_name_parts(default)
                        .is_some_and(|(ret_name, wrapped)| !wrapped && ret_name == owner_name))
        };
        let result_ty = match self.module.types.get(result_ty) {
            Some(HirType::Pointer {
                kind: PointerKind::Shared,
                inner,
                ..
            }) if matches!(self.module.types.get(*inner), Some(HirType::Array { .. } | HirType::Dict { .. }))
                || default_matches_owner(*inner) =>
            {
                *inner
            }
            Some(HirType::Enum { name, .. }) if name == "Option" => {
                match self.optional_enum_payload_inner(result_ty) {
                    Some(inner)
                        if matches!(self.module.types.get(inner), Some(HirType::Array { .. } | HirType::Dict { .. }))
                            || default_matches_owner(inner) =>
                    {
                        inner
                    }
                    _ => result_ty,
                }
            }
            _ => result_ty,
        };

        // Unwrap the then-branch: if expr is Some(x), return x, not Some(x).
        // Use rt_unwrap_or_self which handles both enum and raw values.
        let unwrapped_expr = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_unwrap_or_self".to_string(),
                args: vec![expr_hir],
            },
            ty: result_ty,
        };

        // The then-branch yields a TAGGED RuntimeValue (that is what a `T?` slot
        // holds). A raw scalar literal in the else-branch would leave the `If`
        // producing a tagged word on one edge and a raw one on the other, and
        // the consumer decodes by tag: `n ?? 9` on a nil `i64?` printed
        // `<invalid-heap:0x9>` because `9 & 7 == 1` is TAG_HEAP.
        // Bug: doc/08_tracking/bug/jit_optional_i64_payload_reinterpreted_2026-08-17.md
        let default_hir = self.box_scalar_into_tagged_result(result_ty, default_hir);

        let selected = HirExpr {
            kind: HirExprKind::If {
                condition: Box::new(condition),
                then_branch: Box::new(unwrapped_expr),
                else_branch: Some(Box::new(default_hir)),
            },
            ty: result_ty,
        };
        stores.push(HirStmt::Expr(selected));
        Ok(HirExpr {
            kind: HirExprKind::Block(stores),
            ty: result_ty,
        })
    }

    /// True when an AST expression constructs an Option (`Some(...)`,
    /// `Option.Some(...)`, `Option::Some(...)`, `None`, `Option.None`,
    /// `Option::None`, `nil`), even if HIR erases its static type to `ANY`.
    fn is_option_constructor_ast(expr: &Expr) -> bool {
        match expr {
            Expr::Nil => true,
            Expr::Identifier(name) => name == "None",
            Expr::Path(segments) => {
                segments.len() >= 2
                    && segments[segments.len() - 2] == "Option"
                    && matches!(segments[segments.len() - 1].as_str(), "Some" | "None")
            }
            Expr::FieldAccess { receiver, field } => {
                matches!(receiver.as_ref(), Expr::Identifier(n) if n == "Option")
                    && matches!(field.as_str(), "Some" | "None")
            }
            Expr::Call { callee, .. } => {
                matches!(callee.as_ref(), Expr::Identifier(n) if n == "Some" || n == "None")
                    || Self::is_option_constructor_ast(callee)
            }
            Expr::MethodCall { receiver, method, .. } => {
                matches!(receiver.as_ref(), Expr::Identifier(n) if n == "Option")
                    && matches!(method.as_str(), "Some" | "None")
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                Self::is_option_constructor_ast(then_branch)
                    || else_branch.as_deref().is_some_and(Self::is_option_constructor_ast)
            }
            _ => false,
        }
    }

    /// True when a lowered HIR expression constructs an Option whose static
    /// type may have been erased to `TypeId::ANY`.
    fn is_erased_option_expr(expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Nil => true,
            HirExprKind::Global(name) => matches!(name.as_str(), "None" | "Option::None" | "Option_dot_None"),
            HirExprKind::Call { func, .. } => matches!(
                &func.kind,
                HirExprKind::Global(name)
                    if matches!(
                        name.as_str(),
                        "Some" | "None" | "Option::Some" | "Option::None" | "Option_dot_Some" | "Option_dot_None"
                    )
            ),
            HirExprKind::MethodCall { receiver, method, .. } => {
                matches!(&receiver.kind, HirExprKind::Global(n) if n == "Option")
                    && matches!(method.as_str(), "Some" | "None")
            }
            HirExprKind::LetIn { body, .. } => Self::is_erased_option_expr(body),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => match stmts.last() {
                Some(HirStmt::Expr(e)) => Self::is_erased_option_expr(e),
                _ => false,
            },
            HirExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                Self::is_erased_option_expr(then_branch)
                    || else_branch.as_deref().is_some_and(Self::is_erased_option_expr)
            }
            _ => false,
        }
    }

    /// Evaluates `value` once: its store and the read of the slot.
    fn coalesce_subject(value: HirExpr, ctx: &mut FunctionContext) -> (HirStmt, HirExpr) {
        let (ty, local_index) = (value.ty, ctx.locals.len());
        ctx.add_local("$coalesce_subject".to_string(), ty, Mutability::Immutable);
        let store = HirStmt::Let {
            local_index,
            ty,
            value: Some(value),
        };
        let read = HirExpr {
            kind: HirExprKind::Local(local_index),
            ty,
        };
        (store, read)
    }

    /// `if subject is Ok(p) and p is present: p else: default`. A nil payload
    /// is absence, as in the interpreter's `Expr::Coalesce`.
    fn result_or_default(&self, subject: &HirExpr, payload_ty: TypeId, default: HirExpr) -> HirExpr {
        let call = |name: &str, args: Vec<HirExpr>, ty: TypeId| HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: name.to_string(),
                args,
            },
            ty,
        };
        let int = |value: i64| HirExpr {
            kind: HirExprKind::Integer(value),
            ty: TypeId::I64,
        };
        let ok_disc = self.owner_variant_discriminant(subject.ty, Some("Result"), "Ok", "hir result coalesce");
        let is_ok = call(
            "rt_enum_check_variant",
            vec![
                subject.clone(),
                int(self.enum_runtime_id_for_type(subject.ty)),
                int(ok_disc),
            ],
            TypeId::BOOL,
        );
        let payload = call("rt_enum_payload", vec![subject.clone()], payload_ty);
        let may_be_nil = payload_ty == TypeId::ANY
            || matches!(
                self.module.types.get(payload_ty),
                Some(HirType::Pointer { .. } | HirType::Any)
            )
            || matches!(self.module.types.get(payload_ty), Some(HirType::Enum { name, .. }) if name == "Option");
        let condition = if may_be_nil {
            HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(is_ok),
                    right: Box::new(call("rt_is_some", vec![payload.clone()], TypeId::BOOL)),
                },
                ty: TypeId::BOOL,
            }
        } else {
            is_ok
        };
        let default = self.box_scalar_into_tagged_result(payload_ty, default);
        HirExpr {
            kind: HirExprKind::If {
                condition: Box::new(condition),
                then_branch: Box::new(payload),
                else_branch: Some(Box::new(default)),
            },
            ty: payload_ty,
        }
    }

    /// Optional chaining `recv?.member` / `recv?.member(args)`.
    ///
    /// Contract (syntax_quick_reference.md § Safe Navigation; self-hosted
    /// `optional_chain_desugar` in
    /// src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl):
    /// evaluate `recv` once. A `Result` receiver is `(recv?).member`: an `Err`
    /// returns from the enclosing function. Otherwise, when present (non-nil,
    /// not `None`) yield the member read on its payload (`Some`/`Ok` unwrapped,
    /// any other value is itself) AS-IS, else nil. Never re-wrapped in `Some`.
    /// A receiver of unknown type is decided by its value at run time.
    /// Before this arm existed the lenient catch-all lowered every `?.` to a
    /// bare nil under the JIT.
    pub(super) fn lower_optional_chain(
        &mut self,
        receiver: &Expr,
        member: &str,
        call_args: Option<&[ast::Argument]>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let subject_hir = self.lower_optional_subject(receiver, ctx)?;
        let subject_ty = subject_hir.ty;
        let is_result = matches!(
            self.module.types.get(subject_ty),
            Some(HirType::Enum { name, .. }) if name == "Result"
        );
        // A `Result` that cannot be nil is `?` followed by the member, with the
        // member's own type. The value of a link that navigated (`opt?.m()`, or
        // a local bound to one) is typed `Result` too but can be nil: it takes
        // the by-value path below.
        let never_nil = match receiver {
            Expr::Call { .. } | Expr::MethodCall { .. } => true,
            Expr::OptionalChain { .. } | Expr::OptionalMethodCall { .. } => !Self::is_navigating_link(&subject_hir),
            _ => false,
        };
        if is_result && never_nil {
            let payload = self.lower_try_value(subject_hir, ctx, true)?;
            let (bind_payload, access) = self.lower_chain_member(payload, member, call_args, ctx)?;
            let result_ty = access.ty;
            return Ok(HirExpr {
                kind: HirExprKind::Block(vec![bind_payload, HirStmt::Expr(access)]),
                ty: result_ty,
            });
        }
        // Only a `Result` or a type the lowerer does not know can hold an `Err`.
        let may_hold_err = is_result || self.type_may_hide_result(subject_ty);
        let subject_idx = ctx.locals.len();
        ctx.add_local(format!("$optchain_subject_{}", subject_idx), subject_ty, Mutability::Immutable);
        let subject_ref = HirExpr {
            kind: HirExprKind::Local(subject_idx),
            ty: subject_ty,
        };

        let is_raw_scalar = matches!(
            subject_ty,
            TypeId::BOOL
                | TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::F32
                | TypeId::F64
                | TypeId::CHAR
        );
        // Presence: never the nil sentinel nor the canonical None.
        let condition = if is_raw_scalar {
            HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::NotEq,
                    left: Box::new(subject_ref.clone()),
                    right: Box::new(HirExpr {
                        kind: HirExprKind::Nil,
                        ty: TypeId::NIL,
                    }),
                },
                ty: TypeId::BOOL,
            }
        } else {
            HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_some".to_string(),
                    args: vec![subject_ref.clone()],
                },
                ty: TypeId::BOOL,
            }
        };

        // Payload the member is read on.
        let is_option = matches!(
            self.module.types.get(subject_ty),
            Some(HirType::Enum { name, .. }) if name == "Option"
        );
        let payload_ty = if is_result || is_option {
            self.result_like_payload_type(subject_ty).unwrap_or(TypeId::ANY)
        } else {
            match self.module.types.get(subject_ty) {
                Some(HirType::Pointer { inner, .. }) => *inner,
                _ => subject_ty,
            }
        };
        // `rt_unwrap_or_self` opens an Option only; a value that may be a
        // `Result` needs the reader that opens `Ok` too (nil and `Err` have
        // left by then) and gives any other value back as it is.
        let unwrap_fn = if may_hold_err {
            "rt_unwrap_or_trap"
        } else if is_option && !matches!(self.module.types.get(payload_ty), Some(HirType::Enum { name, .. }) if name == "Result") {
            "rt_enum_payload"
        } else {
            // Also an `Option<Result<T, E>>`: it can hold the `Result` itself,
            // which must not be opened here.
            "rt_unwrap_or_self"
        };
        let payload = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: unwrap_fn.to_string(),
                args: vec![subject_ref.clone()],
            },
            ty: payload_ty,
        };
        let payload = if may_hold_err {
            self.return_err_or(subject_ref, is_result, payload)
        } else {
            payload
        };
        let (bind_payload, access) = self.lower_chain_member(payload, member, call_args, ctx)?;

        // Raw scalars must leave through a tagged slot so the nil edge and the
        // value edge agree (same hazard as `lower_coalesce`'s default).
        let access_ty = access.ty;
        let result_ty = if self.box_scalar_into_tagged_result(TypeId::ANY, access.clone()).ty != access_ty
            || access_ty == TypeId::NIL
        {
            TypeId::ANY
        } else {
            access_ty
        };
        let access = self.box_scalar_into_tagged_result(TypeId::ANY, access);
        let access = if result_ty == TypeId::ANY && access.ty != TypeId::ANY {
            HirExpr { ty: TypeId::ANY, ..access }
        } else {
            access
        };

        let present = HirExpr {
            kind: HirExprKind::Block(vec![bind_payload, HirStmt::Expr(access)]),
            ty: result_ty,
        };
        let selected = HirExpr {
            kind: HirExprKind::If {
                condition: Box::new(condition),
                then_branch: Box::new(present),
                else_branch: Some(Box::new(HirExpr {
                    kind: HirExprKind::Nil,
                    ty: TypeId::NIL,
                })),
            },
            ty: result_ty,
        };
        let store_subject = HirStmt::Let {
            local_index: subject_idx,
            ty: subject_ty,
            value: Some(subject_hir),
        };
        Ok(HirExpr {
            kind: HirExprKind::Block(vec![store_subject, HirStmt::Expr(selected)]),
            ty: result_ty,
        })
    }

    /// Bind the opened receiver of a `?.` link to a local and lower the member
    /// access on it. Returns the binding and the access.
    fn lower_chain_member(
        &mut self,
        payload: HirExpr,
        member: &str,
        call_args: Option<&[ast::Argument]>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<(HirStmt, HirExpr)> {
        let ty = payload.ty;
        let name = format!("$optchain_payload_{}", ctx.locals.len());
        let local_index = ctx.add_local(name.clone(), ty, Mutability::Immutable);
        let bind = HirStmt::Let {
            local_index,
            ty,
            value: Some(payload),
        };
        let receiver = Expr::Identifier(name);
        let access = match call_args {
            Some(args) => self.lower_method_call(&receiver, member, args, ctx)?,
            None => self.lower_field_access(&receiver, member, ctx)?,
        };
        Ok((bind, access))
    }

    /// `if subject is Err: return subject else: payload`, for a subject that is
    /// not nil. The test is the one `?` uses on a subject of unknown type: only
    /// the builtin `Result` counts, never a user enum with an `Err` variant.
    fn return_err_or(&mut self, subject: HirExpr, is_result: bool, payload: HirExpr) -> HirExpr {
        let enum_id = if is_result { self.enum_runtime_id_for_type(subject.ty) } else { 0 };
        let err_disc = self.owner_variant_discriminant(subject.ty, Some("Result"), "Err", "hir ?. on a Result");
        let integer = |value| HirExpr {
            kind: HirExprKind::Integer(value),
            ty: TypeId::I64,
        };
        let ty = payload.ty;
        let returned = HirExpr {
            ty: self.result_err_only_type(subject.ty).unwrap_or(subject.ty),
            ..subject.clone()
        };
        HirExpr {
            kind: HirExprKind::If {
                condition: Box::new(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_try_is_absent".to_string(),
                        args: vec![subject, integer(enum_id), integer(err_disc)],
                    },
                    ty: TypeId::BOOL,
                }),
                then_branch: Box::new(HirExpr {
                    kind: HirExprKind::Block(vec![HirStmt::Return(Some(returned))]),
                    ty,
                }),
                else_branch: Some(Box::new(payload)),
            },
            ty,
        }
    }

    /// Is `expr` a lowered `?.` link that yields nil for an absent receiver?
    fn is_navigating_link(expr: &HirExpr) -> bool {
        let HirExprKind::Block(stmts) = &expr.kind else {
            return false;
        };
        matches!(
            stmts.last(),
            Some(HirStmt::Expr(HirExpr { kind: HirExprKind::If { else_branch: Some(absent), .. }, .. }))
                if matches!(absent.kind, HirExprKind::Nil)
        )
    }

    /// Can a value of static type `ty` be a `Result` the lowerer does not see?
    /// True for `Any`, a union, an unresolved type, and an optional of one of these. An
    /// optional declared as `Result<T, E>?` is not hidden: its payload is the
    /// `Result` itself, and `?.` navigates to it.
    fn type_may_hide_result(&self, ty: TypeId) -> bool {
        if matches!(
            ty,
            TypeId::BOOL
                | TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::F32
                | TypeId::F64
                | TypeId::CHAR
                | TypeId::STRING
                | TypeId::NIL
        ) {
            return false;
        }
        match self.module.types.get(ty) {
            Some(HirType::Any | HirType::Unknown | HirType::Union { .. }) | None => true,
            Some(HirType::Pointer { inner, .. }) => self.type_may_hide_result(*inner),
            Some(HirType::Enum { name, .. }) if name == "Option" => self
                .result_like_payload_type(ty)
                .is_none_or(|payload| self.type_may_hide_result(payload)),
            Some(_) => false,
        }
    }

    /// Box a raw-scalar expression when it must flow out through a slot whose
    /// runtime representation is a tagged `RuntimeValue` (a nullable `T?`, or
    /// `Any`). Returns the expression unchanged in every other case.
    pub(super) fn box_scalar_into_tagged_result(&self, result_ty: TypeId, value: HirExpr) -> HirExpr {
        let tagged_slot =
            result_ty == TypeId::ANY || matches!(self.module.types.get(result_ty), Some(HirType::Pointer { .. }));
        if !tagged_slot {
            return value;
        }
        let boxer = match value.ty {
            TypeId::BOOL => "rt_value_bool",
            TypeId::U64 => "rt_value_u64",
            TypeId::F32 | TypeId::F64 => "rt_value_float",
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 => {
                "rt_value_int"
            }
            _ => return value,
        };
        HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: boxer.to_string(),
                args: vec![value],
            },
            ty: result_ty,
        }
    }

    /// Lower an expression that appears in **condition position** — an
    /// `if`/`elif`/`while`/`assert` test, a contract clause, a match guard, a
    /// ternary test, or an operand of `and`/`or`/`not`.
    ///
    /// The only expression that lowers differently here than in value position
    /// is `expr.?` (`Expr::ExistsCheck`). In value position `.?` yields `T?`
    /// (see `lower_exists_check`), and the nil sentinel is the non-zero integer
    /// `3` (`lower_nil_expr`), so branching directly on that value would make
    /// `if nil_opt.?:` truthy — a silent wrong-branch bug. Condition position
    /// therefore keeps the boolean presence predicate.
    ///
    /// This mirrors what the interpreter already does: it evaluates `.?` to the
    /// value and every condition site funnels through `is_condition_present`
    /// (`interpreter_control.rs`), which special-cases `Expr::ExistsCheck` to
    /// mean "not nil" rather than generic truthiness.
    ///
    /// `and`/`or`/`not` recurse so that `if a.? and b.?:` keeps both operands in
    /// condition position.
    /// Reject a `bool?` / `Option<bool>` used directly as a condition or as an
    /// operand of `and`/`or`/`not` (Decision 9, `E-OPTION-BOOL-COND`).
    /// Bug: optional_bool_condition_is_presence_when_compiled_2026-12-23
    pub(super) fn reject_optional_bool_condition(&self, ty: TypeId, context: &str) -> LowerResult<()> {
        let is_bool_ty = |t: TypeId| t == TypeId::BOOL || matches!(self.module.types.get(t), Some(HirType::Bool));
        let is_opt_bool = self.module.types.optional_inner(ty).is_some_and(is_bool_ty)
            || matches!(
                self.module.types.get(ty),
                Some(HirType::Enum { name, .. })
                    if name == "Option" && self.result_like_payload_type(ty).is_some_and(is_bool_ty)
            );
        if is_opt_bool {
            return Err(LowerError::Unsupported(format!(
                "{} E-OPTION-BOOL-COND: a `bool?` cannot be {context}: \
                 write `x ?? false` for its value, `if val v = x` to bind it, or `x.?` for presence",
                crate::hir::LOWERING_TYPE_ERROR_TAG,
            )));
        }
        Ok(())
    }

    pub(crate) fn lower_condition(&mut self, expr: &Expr, ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        // A bare `.?` test: emit the presence predicate directly.
        if let Expr::ExistsCheck(inner) = expr {
            let inner_hir = self.lower_expr(inner, ctx)?;
            if matches!(
                inner_hir.ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::F32
                    | TypeId::F64
                    | TypeId::BOOL
                    | TypeId::CHAR
            ) {
                // A statically non-optional primitive scalar is always present
                // (including raw 3 == RT_NIL). Evaluate inner for side effects.
                let subject_idx = ctx.locals.len();
                ctx.add_local("$exists_plain_scalar".to_string(), inner_hir.ty, Mutability::Immutable);
                return Ok(HirExpr {
                    kind: HirExprKind::LetIn {
                        local_idx: subject_idx,
                        value: Box::new(inner_hir),
                        body: Box::new(HirExpr {
                            kind: HirExprKind::Bool(true),
                            ty: TypeId::BOOL,
                        }),
                    },
                    ty: TypeId::BOOL,
                });
            }
            return Ok(HirExpr {
                kind: HirExprKind::BuiltinCall {
                    // `rt_is_present`, NOT `rt_is_some`: `.?` is absent for an
                    // empty array/dict/string too, exactly as the interpreter's
                    // `Expr::ExistsCheck` arm decides it. `rt_is_some` made
                    // `while arr.?:` loop forever on a drained array under
                    // native codegen —
                    // doc/08_tracking/bug/native_codegen_dotq_true_on_empty_array_2026-09-13.md
                    name: "rt_is_present".to_string(),
                    args: vec![inner_hir],
                },
                ty: TypeId::BOOL,
            });
        }

        // Everything else goes through the normal dispatcher and is only
        // post-rewritten. Hand-building the `and`/`or`/`not` HIR here instead
        // bypassed whatever `lower_expr` does for those forms and perturbed
        // the JIT's extern set — observed as an "unresolved external symbol
        // 'rt_index_of'" bailout that demoted the whole browser-engine module
        // to the interpreter (8s -> 384s on the showcase style pass).
        let mut lowered = self.lower_expr(expr, ctx)?;
        let is_logical_combinator = match expr {
            Expr::Binary { op, .. } => matches!(op, ast::BinOp::And | ast::BinOp::Or),
            Expr::Unary { op, .. } => matches!(op, ast::UnaryOp::Not),
            _ => false,
        };
        if is_logical_combinator {
            // `if a.? and b.?:` — the operands are conditions too.
            Self::coerce_exists_value_to_bool_in_place(&mut lowered);
            return Ok(lowered);
        }
        self.reject_optional_bool_condition(lowered.ty, "a condition")?;

        // ROOT FIX (JIT branches on the raw slot word, 2026-08-17).
        //
        // A condition whose STATIC type is an optional / reference slot
        // (`T?` resolves to `HirType::Pointer` — see
        // `type_resolver.rs` `Type::Optional`) holds a TAGGED runtime word, not
        // a native boolean. The Cranelift `Terminator::Branch` lowering
        // (`codegen/instr/body.rs`) tests such a word with a bare
        // `icmp_imm(NotEqual, cond, 0)` — no tag decode, no nil check — and the
        // canonical nil sentinel is the NON-ZERO word `3`
        // (`TAG_SPECIAL | SPECIAL_NIL`). So `val n: text? = nil; if n:` took the
        // TRUE branch under the JIT while the interpreter (whose
        // `is_condition_present` decodes the value) took the FALSE branch —
        // a silent wrong-branch divergence with rc=0 on both engines.
        //
        // Fixed HERE rather than in `Terminator::Branch` deliberately: at the
        // Cranelift terminator the condition is an untyped i64 vreg that may
        // equally be a RAW native comparison result, so masking or routing
        // every branch through `rt_value_truthy` there would miscompile every
        // native conditional in the compiler. HIR still has the static type, so
        // only genuinely tagged conditions are rewritten, and the rewrite lands
        // on BOTH engines at once (no new interpreter/JIT skew).
        //
        // CANONICAL SEMANTICS (decided, not silently picked): `if x:` on an
        // optional/reference-typed `x` means PRESENCE — "x is not nil" — the
        // same meaning `x.?` already carries in condition position two dozen
        // lines above. NOTE: they are no longer the SAME predicate -- a bare `.?`
        // uses `rt_is_present` (nil/None or an empty array/dict/string is absent)
        // while this tagged-slot wrap keeps `rt_is_some` (not the nil sentinel).
        // This deliberately does NOT adopt `RuntimeValue::truthy`'s
        // emptiness-aware rule; see the residual note below.
        //
        // RESIDUAL, knowingly left open: `RuntimeValue::truthy`
        // (runtime/src/value/core.rs) and the interpreter's
        // `interpreter/value_impl.rs` disagree independently about `""` and
        // about a boxed `false`, so `val b: bool? = false; if b:` is presence
        // (true) under this rule while a truthiness reading would say false.
        // Unifying those two truthiness tables is a separate change and is NOT
        // attempted here.
        // Narrow deliberately to the managed pointer kinds. `T?` resolves to
        // `Pointer { kind: Shared }` (type_resolver.rs), and Unique/Weak/Handle
        // are managed tagged slots too. RAW pointers (`RawConst`/`RawMut`) and
        // borrows are NOT: they hold an untagged machine address where the old
        // `!= 0` test is the correct null check, and `rt_is_some` would call a
        // null raw pointer "present" (word 0 decodes as TAG_INT 0, not nil).
        // Excluding them keeps this rewrite from regressing raw-pointer code.
        let is_tagged_slot = matches!(
            self.module.types.get(lowered.ty),
            Some(HirType::Pointer {
                kind: PointerKind::Shared | PointerKind::Unique | PointerKind::Weak | PointerKind::Handle,
                ..
            })
        ) || lowered.ty == TypeId::NIL;
        if is_tagged_slot {
            lowered = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_some".to_string(),
                    args: vec![lowered],
                },
                ty: TypeId::BOOL,
            };
        }
        Ok(lowered)
    }

    /// Rewrite an already-lowered value-position `.?` into the boolean
    /// presence predicate, in place, for the implicit-return tail of a
    /// function declared `-> bool`.
    ///
    /// This is the implicit-return counterpart of `lower_bool_return_expr`
    /// (which handles the explicit `return x.?` form before lowering). It
    /// works on HIR rather than re-lowering the AST: a second `lower_expr`
    /// pass over the same subtree re-registers whatever that subtree
    /// references and perturbed the JIT's extern set — observed as a spurious
    /// "unresolved external symbol 'rt_index_of'" bailout that demoted the
    /// whole browser-engine module to the interpreter.
    ///
    /// Recognizes exactly the shape `lower_exists_check` emits —
    /// `LetIn { value, body: If { condition: rt_is_present(Local(idx)), .. } }` —
    /// and replaces it with `rt_is_present(value)`, dropping the now-unused
    /// binding. Recurses through `and`/`or`/`not` so
    /// `fn f() -> bool: a.? and b.?` is covered too.
    pub(crate) fn coerce_exists_value_to_bool_in_place(expr: &mut HirExpr) {
        match &mut expr.kind {
            HirExprKind::Binary { op, left, right } if matches!(op, BinOp::And | BinOp::Or) => {
                Self::coerce_exists_value_to_bool_in_place(left);
                Self::coerce_exists_value_to_bool_in_place(right);
                expr.ty = TypeId::BOOL;
            }
            HirExprKind::Unary { op, operand } if matches!(op, UnaryOp::Not) => {
                Self::coerce_exists_value_to_bool_in_place(operand);
                expr.ty = TypeId::BOOL;
            }
            // An `if`/`match` in tail position is itself the returned value, so
            // each of its arms is in bool-return position too.
            HirExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                Self::coerce_exists_value_to_bool_in_place(then_branch);
                if let Some(else_branch) = else_branch {
                    Self::coerce_exists_value_to_bool_in_place(else_branch);
                }
                expr.ty = TypeId::BOOL;
            }
            HirExprKind::Block(stmts) => {
                Self::coerce_exists_tail_in_place(stmts);
                expr.ty = TypeId::BOOL;
            }
            HirExprKind::LetIn { local_idx, value, body } => {
                let is_exists_shape = match &body.kind {
                    HirExprKind::If { condition, .. } => matches!(
                        &condition.kind,
                        HirExprKind::BuiltinCall { name, args }
                            if name == "rt_is_present"
                                && matches!(
                                    args.first().map(|a| &a.kind),
                                    Some(HirExprKind::Local(idx)) if idx == local_idx
                                )
                    ),
                    _ => false,
                };
                if is_exists_shape {
                    let subject = std::mem::replace(
                        value.as_mut(),
                        HirExpr {
                            kind: HirExprKind::Nil,
                            ty: TypeId::NIL,
                        },
                    );
                    expr.kind = HirExprKind::BuiltinCall {
                        // Same presence rule as `lower_condition` — see there.
                        name: "rt_is_present".to_string(),
                        args: vec![subject],
                    };
                    expr.ty = TypeId::BOOL;
                }
            }
            _ => {}
        }
    }

    /// Walk the **tail position** of a statement list and coerce every `.?`
    /// that ends up being the implicitly returned value.
    ///
    /// The tail of a `-> bool` body is not always a single trailing
    /// `HirStmt::Expr`. A `match` lowers to a chain of `HirStmt::If`, so
    ///
    /// ```text
    /// fn has_suggestion() -> bool:
    ///     match self:
    ///         case UnknownKey(_, _, suggestion): suggestion.?
    ///         case _: false
    /// ```
    ///
    /// leaves the `.?` as the last statement of a nested `then_block`, not of
    /// the function body. Handling only the outermost statement left that form
    /// returning the non-zero nil sentinel — measured on the pristine seed as
    /// `nested nil = true` where a plain-`bool` arm in the same position
    /// correctly returned `false`, so the nested implicit return is a real,
    /// working feature and the `.?` behaviour there was a genuine wrong-branch
    /// bug. Four owned sites use exactly this shape, all inside
    /// `src/compiler/` (`dim_constraints.spl`, `const_keys.spl`,
    /// `backend_types.spl`, `interpreter/pattern.spl`).
    ///
    /// Only `If` recurses. Loop bodies are deliberately excluded: the last
    /// expression of a `while`/`for`/`loop` body is not the function's return
    /// value.
    pub(crate) fn coerce_exists_tail_in_place(stmts: &mut [HirStmt]) {
        match stmts.last_mut() {
            Some(HirStmt::Expr(tail)) => Self::coerce_exists_value_to_bool_in_place(tail),
            Some(HirStmt::If {
                then_block, else_block, ..
            }) => {
                Self::coerce_exists_tail_in_place(then_block);
                if let Some(else_block) = else_block {
                    Self::coerce_exists_tail_in_place(else_block);
                }
            }
            _ => {}
        }
    }

    /// Lower an expression in **bool-return position** — the value of a
    /// `return` in, or the trailing expression of, a function declared
    /// `-> bool`.
    ///
    /// A declared `-> bool` return is a boolean context, so `.?` must produce
    /// the presence predicate here exactly as it does in an `if` test.
    /// Otherwise the `T?` value form escapes through the function boundary and
    /// every caller writing `if has(..):` branches on the non-zero nil
    /// sentinel and takes the wrong branch — the same silent wrong-branch bug
    /// `lower_condition` exists to prevent, just laundered through a return.
    ///
    /// This is not a special case for `.?`: it is the declared return type
    /// being honoured. It also closes the divergence recorded in
    /// `doc/08_tracking/bug/option_predicate_returns_payload_not_bool_2026-07-28.md`
    /// (a `-> bool` function returning `opt.?` silently returning the object).
    ///
    /// Non-bool return types are unaffected and lower normally, so
    /// `fn f() -> T?: x.?` still yields `T?` per spec.
    pub(crate) fn lower_bool_return_expr(&mut self, expr: &Expr, ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        if ctx.return_type == TypeId::BOOL {
            if matches!(expr, Expr::ExistsCheck(_)) {
                return self.lower_condition(expr, ctx);
            }
            let saved = std::mem::replace(&mut self.expected_target_type, Some(TypeId::BOOL));
            let res = self.lower_expr(expr, ctx);
            self.expected_target_type = saved;
            return res;
        }
        self.lower_expr(expr, ctx)
    }

    /// Lower an existence check expression (`expr.?`) in **value position** to HIR.
    ///
    /// `.?` returns `T?` — the payload itself when present, `nil` when absent
    /// (`doc/07_guide/quick_reference/syntax_quick_reference.md`, "Existence
    /// Check (`.?`) — Returns `T?`"). "Present" means non-nil, and for
    /// Option/Result the Some/Ok arm.
    ///
    /// It must NOT collapse to a bare `rt_is_some` bool. That discarded the
    /// payload, so `val u = x.?` bound `true` (integer 1); a following field
    /// access masked the receiver with `~0x7` (`1 & ~7 == 0`), hit the
    /// nil-receiver guard in `codegen/instr/fields.rs` and executed `ud2`
    /// (SIGILL). See
    /// `doc/08_tracking/bug/seed_exists_check_lowers_to_bool_field_access_sigill_2026-07-28.md`
    /// and the native-smoke-matrix item "(14) Option/nil check (x.?)".
    ///
    /// The interpreter (`interpreter/expr.rs`) and the pure-Simple compiler
    /// (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, `ExistsCheck`
    /// arm) already lower it this way; this is the port of that fix to the seed.
    ///
    /// The absent arm emits `HirExprKind::Nil`, which materializes the canonical
    /// nil sentinel `3` (`lower_nil_expr`) — NOT `0`, so `rt_is_none` recognizes
    /// it and an outer `if val v = x.?:` does not treat it as `Some(0)`.
    ///
    /// Condition position (`if x.?:`) does not come through here; it is handled
    /// by `lower_condition`, because branching on the non-zero nil sentinel
    /// would take the true branch for an absent value.
    ///
    /// The subject is bound to a `LetIn` temp so a side-effecting receiver
    /// (`f().?`) is evaluated exactly once — the presence test and the unwrap
    /// both read the temp.
    pub(super) fn lower_exists_check(&mut self, expr: &Expr, ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        if self.expected_target_type == Some(TypeId::BOOL) {
            let saved = self.expected_target_type.take();
            let wrapped = Expr::ExistsCheck(Box::new(expr.clone()));
            let res = self.lower_condition(&wrapped, ctx);
            self.expected_target_type = saved;
            return res;
        }
        let expr_hir = self.lower_expr(expr, ctx)?;
        let subject_ty = expr_hir.ty;
        if matches!(
            subject_ty,
            TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::F32
                | TypeId::F64
                | TypeId::BOOL
                | TypeId::CHAR
        ) {
            return Ok(expr_hir);
        }

        // Result type is the Option/Result payload when the subject carries a
        // declared enum type. Struct-typed optionals often use the "raw
        // migration form" (a bare struct pointer assigned to a `T?` binding
        // without the canonical Some-wrap), in which case the subject type IS
        // already the payload type — keeping it preserves the struct-name
        // provenance a later `v.field` needs to resolve a field index.
        //
        // Raw scalars and `text` cannot stand bare for an `Option`/`Result`
        // `.?` because the absent arm yields `RT_NIL` (`3`): a raw scalar slot
        // would reinterpret `3` as `3` / `1.5e-323` / `true`, and bare
        // `TypeId::STRING` causes `lower_fstring` to skip `rt_value_to_string`.
        // Wrap those payload types as `T?` (`register_optional`) so absent
        // stays tagged `nil` while present stays a tagged payload.
        let is_result_subject = matches!(
            self.module.types.get(subject_ty),
            Some(HirType::Enum { name, .. }) if name == "Result"
        );
        let is_float_optional_subject = match self.module.types.get(subject_ty) {
            Some(HirType::Pointer { inner, .. }) => matches!(*inner, TypeId::F32 | TypeId::F64),
            Some(HirType::Enum { name, variants, .. }) if name == "Option" => variants
                .iter()
                .any(|(v, p)| v == "Some" && matches!(p.as_deref(), Some([TypeId::F32 | TypeId::F64]))),
            _ => false,
        };
        let payload_ty = match self.result_like_payload_type(subject_ty) {
            Some(ty)
                if matches!(
                    ty,
                    TypeId::I8
                        | TypeId::I16
                        | TypeId::I32
                        | TypeId::I64
                        | TypeId::U8
                        | TypeId::U16
                        | TypeId::U32
                        | TypeId::U64
                        | TypeId::F32
                        | TypeId::F64
                        | TypeId::BOOL
                        | TypeId::CHAR
                        | TypeId::STRING
                ) || matches!(self.module.types.get(ty), Some(HirType::String)) =>
            {
                self.module.types.register_optional(ty)
            }
            Some(ty) => ty,
            None if subject_ty == TypeId::NIL => TypeId::ANY,
            None => subject_ty,
        };

        let subject_idx = ctx.locals.len();
        ctx.add_local("$exists_check_subject".to_string(), subject_ty, Mutability::Immutable);

        let condition = HirExpr {
            kind: HirExprKind::BuiltinCall {
                // Presence, not mere non-nil: an empty array/dict/string makes
                // `.?` yield nil in value position too, matching the
                // interpreter. See `lower_condition`.
                name: "rt_is_present".to_string(),
                args: vec![HirExpr {
                    kind: HirExprKind::Local(subject_idx),
                    ty: subject_ty,
                }],
            },
            ty: TypeId::BOOL,
        };
        // `rt_unwrap_or_self` only strips `OPTION_ENUM_ID` (leaving `Result`
        // wrapped) and returns raw IEEE-754 bits for explicit `Some(f64)`.
        // Use `rt_enum_payload` for `Result` and `rt_option_float_tagged` for
        // float optionals so the present arm always yields a tagged value.
        let present_helper = if is_result_subject {
            "rt_enum_payload"
        } else if is_float_optional_subject {
            "rt_option_float_tagged"
        } else {
            "rt_unwrap_or_self"
        };
        let present = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: present_helper.to_string(),
                args: vec![HirExpr {
                    kind: HirExprKind::Local(subject_idx),
                    ty: subject_ty,
                }],
            },
            ty: payload_ty,
        };
        let absent = HirExpr {
            kind: HirExprKind::Nil,
            ty: TypeId::NIL,
        };

        Ok(HirExpr {
            kind: HirExprKind::LetIn {
                local_idx: subject_idx,
                value: Box::new(expr_hir),
                body: Box::new(HirExpr {
                    kind: HirExprKind::If {
                        condition: Box::new(condition),
                        then_branch: Box::new(present),
                        else_branch: Some(Box::new(absent)),
                    },
                    ty: payload_ty,
                }),
            },
            ty: payload_ty,
        })
    }

    /// Lower `value ?? return fallback` to a native branch with a real early return.
    pub(super) fn lower_unwrap_or_return(
        &mut self,
        expr: &Expr,
        default: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // Kept in lock-step with codegen::shared::enum_runtime_type_id.
        const RESULT_ENUM_ID: i64 = 0;

        enum AbsentCheck {
            None,
            Err,
            NoneOrErr,
            Always,
        }

        enum PresentExtract {
            EnumPayload,
            UnwrapOrSelf,
            UnwrapOrValue,
        }

        let inner_hir = self.lower_expr(expr, ctx)?;
        let subject_ty = inner_hir.ty;
        // This is lowered now for validation/dependency collection, but emitted
        // only below the absent branch so evaluation remains lazy at runtime.
        let default_hir = self.lower_expr(default, ctx)?;

        let (check, payload_ty, present_extract) = match self.module.types.get(subject_ty).cloned() {
            Some(HirType::Enum { name, .. }) if name == "Result" => (
                AbsentCheck::Err,
                self.result_like_payload_type(subject_ty).unwrap_or(TypeId::ANY),
                PresentExtract::EnumPayload,
            ),
            Some(HirType::Enum { name, .. }) if name == "Option" => (
                AbsentCheck::None,
                self.result_like_payload_type(subject_ty).unwrap_or(TypeId::ANY),
                PresentExtract::EnumPayload,
            ),
            Some(HirType::Pointer { inner, .. }) => {
                // Nullable scalars unbox through `rt_unwrap_or_self` (matching
                // `lower_coalesce`), preserving concrete narrow/scalar types
                // (`i8`, `i16`, `i32`, `u8`, ...) instead of erasing to `ANY`.
                // `char`/`text` keep the tagged `ANY` path; object-like values
                // keep their concrete type for field/member lookup.
                if matches!(
                    inner,
                    TypeId::BOOL
                        | TypeId::I8
                        | TypeId::I16
                        | TypeId::I32
                        | TypeId::I64
                        | TypeId::U8
                        | TypeId::U16
                        | TypeId::U32
                        | TypeId::U64
                        | TypeId::F32
                        | TypeId::F64
                ) {
                    (AbsentCheck::None, inner, PresentExtract::UnwrapOrSelf)
                } else if matches!(inner, TypeId::CHAR | TypeId::STRING) {
                    (AbsentCheck::None, TypeId::ANY, PresentExtract::UnwrapOrValue)
                } else {
                    (AbsentCheck::None, inner, PresentExtract::UnwrapOrValue)
                }
            }
            Some(HirType::Nil) => (AbsentCheck::Always, TypeId::ANY, PresentExtract::UnwrapOrValue),
            Some(HirType::Any) | None => (AbsentCheck::NoneOrErr, TypeId::ANY, PresentExtract::UnwrapOrValue),
            // The interpreter treats every other value as already present.
            _ => return Ok(inner_hir),
        };

        let subject_idx = ctx.locals.len();
        ctx.add_local(
            "$unwrap_or_return_subject".to_string(),
            subject_ty,
            Mutability::Immutable,
        );
        let subject_ref = HirExpr {
            kind: HirExprKind::Local(subject_idx),
            ty: subject_ty,
        };
        let builtin_check = |name: &str, args: Vec<HirExpr>| HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: name.to_string(),
                args,
            },
            ty: TypeId::BOOL,
        };
        let is_none = || builtin_check("rt_is_none", vec![subject_ref.clone()]);
        let is_result = || HirExpr {
            kind: HirExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_enum_id".to_string(),
                        args: vec![subject_ref.clone()],
                    },
                    ty: TypeId::I64,
                }),
                right: Box::new(HirExpr {
                    kind: HirExprKind::Integer(RESULT_ENUM_ID),
                    ty: TypeId::I64,
                }),
            },
            ty: TypeId::BOOL,
        };
        let is_err = || {
            let err_disc: i64 = simple_runtime::value::hash_variant_discriminant("Err") as i64;
            builtin_check(
                "rt_enum_check_variant",
                vec![
                    subject_ref.clone(),
                    HirExpr {
                        kind: HirExprKind::Integer(RESULT_ENUM_ID),
                        ty: TypeId::I64,
                    },
                    HirExpr {
                        kind: HirExprKind::Integer(err_disc),
                        ty: TypeId::I64,
                    },
                ],
            )
        };
        let is_result_err = || HirExpr {
            kind: HirExprKind::Binary {
                op: BinOp::And,
                left: Box::new(is_result()),
                right: Box::new(is_err()),
            },
            ty: TypeId::BOOL,
        };
        let condition = match check {
            AbsentCheck::None => is_none(),
            AbsentCheck::Err => is_result_err(),
            AbsentCheck::NoneOrErr => HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::Or,
                    left: Box::new(is_none()),
                    right: Box::new(is_result_err()),
                },
                ty: TypeId::BOOL,
            },
            AbsentCheck::Always => HirExpr {
                kind: HirExprKind::Bool(true),
                ty: TypeId::BOOL,
            },
        };

        let early_return = HirExpr {
            kind: HirExprKind::Block(vec![crate::hir::HirStmt::Return(Some(default_hir))]),
            ty: payload_ty,
        };
        let present = match present_extract {
            PresentExtract::EnumPayload => {
                // A statically typed Option/Result has already passed its absent
                // check. Use the typed payload builtin so MIR applies the native
                // scalar unboxing required by `payload_ty`. The generic helper must
                // remain for Any/pointer values because it deliberately preserves
                // arbitrary user enums and raw nullable values unchanged.
                HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_enum_payload".to_string(),
                        args: vec![subject_ref],
                    },
                    ty: payload_ty,
                }
            }
            PresentExtract::UnwrapOrSelf => HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![subject_ref],
                },
                ty: payload_ty,
            },
            PresentExtract::UnwrapOrValue => HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_value".to_string(),
                    args: vec![
                        subject_ref,
                        HirExpr {
                            kind: HirExprKind::Nil,
                            ty: TypeId::NIL,
                        },
                    ],
                },
                ty: payload_ty,
            },
        };

        Ok(HirExpr {
            kind: HirExprKind::LetIn {
                local_idx: subject_idx,
                value: Box::new(inner_hir),
                body: Box::new(HirExpr {
                    kind: HirExprKind::If {
                        condition: Box::new(condition),
                        then_branch: Box::new(early_return),
                        else_branch: Some(Box::new(present)),
                    },
                    ty: payload_ty,
                }),
            },
            ty: payload_ty,
        })
    }

    /// Lower a try expression (expr?) to HIR
    ///
    /// The `?` operator unwraps a Result type:
    /// - If Ok(value), evaluates to the payload
    /// - If Err(error), propagates the error (early return of the whole
    ///   Err-tagged value, unchanged)
    ///
    /// History: this used to lower to a bare `rt_enum_payload(expr)` — no
    /// discriminant test, no branch, no early return — so under the JIT an
    /// `Err` was silently unwrapped as if it were `Ok` and execution fell
    /// through with the ERROR payload bound as the success value. See
    /// `doc/08_tracking/bug/try_operator_early_return_matches_neither_ok_nor_err_2026-08-07.md`.
    ///
    /// Shape emitted now (mirrors `compile_try_unwrap` in
    /// `codegen/instr/result.rs` and the pure-Simple `lower_try_expr` in
    /// `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`):
    ///
    /// ```text
    /// LetIn tmp = <inner> in
    ///   if rt_enum_check_discriminant(tmp, disc("Err")):
    ///       return tmp            // early-return the Err as-is
    ///   else:
    ///       rt_enum_payload(tmp)  // Ok payload
    /// ```
    ///
    /// The subject is bound to a `LetIn` temp so a side-effecting operand
    /// (`f()?`) is evaluated exactly once; the discriminant test, the early
    /// return, and the unwrap all read the temp. The discriminant constant
    /// uses the same hashed-variant-name convention as enum `match` lowering
    /// above (and as `create_enum_value` at construction) — the proven-correct
    /// path, since a hand-written `case Err(e)` always matched.
    ///
    /// `Option`/`T?` takes a separate type-directed path: `rt_is_none` recognizes
    /// both the flat nil sentinel and the canonical boxed `None`, the absent arm
    /// returns that value immediately, and `rt_unwrap_or_self` yields either a
    /// boxed `Some` payload or the already-flat present value. Force unwrap uses
    /// the same payload normalization but deliberately does not propagate.
    /// Guard for the Result half (the spec DSL cannot reach this lowering):
    /// `scripts/check/check-try-operator-error-propagation.shs`.
    pub(super) fn lower_try(
        &mut self,
        inner: &Expr,
        ctx: &mut FunctionContext,
        propagate_absence: bool,
    ) -> LowerResult<HirExpr> {
        // Lower the inner expression once and bind it to a temp.
        let inner_hir = self.lower_expr(inner, ctx)?;
        self.lower_try_value(inner_hir, ctx, propagate_absence)
    }

    /// `lower_try` on an operand that is already lowered.
    fn lower_try_value(
        &mut self,
        inner_hir: HirExpr,
        ctx: &mut FunctionContext,
        propagate_absence: bool,
    ) -> LowerResult<HirExpr> {
        let subject_ty = inner_hir.ty;

        // A NON-nullable raw scalar subject (`"20672".to_i64()` is typed bare
        // `I64`: `to_i64` is total) holds an UNTAGGED word, and cannot be
        // absent. Routing it through `rt_unwrap_or_self` below re-typed that raw
        // word `ANY`, so the next consumer decoded it as tagged and shifted it
        // by the tag width: `val d = "20672".to_i64(); d!` gave 2584 (>>3).
        // Unwrapping a value that cannot be absent is the identity, type kept.
        // Bug: seed_interp_local_to_i64_unwrap_shifts_by_tag_2026_11_09
        if matches!(
            subject_ty,
            TypeId::BOOL
                | TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::F32
                | TypeId::F64
        ) {
            return Ok(inner_hir);
        }

        // A nullable SCALAR (`i64?`, `f64?`, `bool?`, `text?`) is not a
        // Result/Option enum: it lowers to `HirType::Pointer { inner }` and its
        // runtime value is the tagged payload itself, with nil as the absent
        // case. Routing it through `rt_enum_payload` below asked a non-enum for
        // its payload, which answers `rt_core_nil()` — so `x!` on a plainly
        // non-nil `i64? = 42` evaluated to `nil`.
        // Bug: doc/08_tracking/bug/jit_optional_i64_payload_reinterpreted_2026-08-17.md
        // The tagged word IS the payload here (this is the same "bare/flat-
        // nullable payload convention" `rt_unwrap_or_value` already documents),
        // so unwrapping is the identity on the value and only the static type
        // narrows from `T?` to `T`.
        if self.result_like_payload_type(subject_ty).is_none() {
            if let Some(HirType::Pointer { inner: pointee, .. }) = self.module.types.get(subject_ty) {
                let pointee = *pointee;
                if matches!(
                    pointee,
                    TypeId::BOOL
                        | TypeId::I8
                        | TypeId::I16
                        | TypeId::I32
                        | TypeId::I64
                        | TypeId::U8
                        | TypeId::U16
                        | TypeId::U32
                        | TypeId::U64
                        | TypeId::F32
                        | TypeId::F64
                        | TypeId::STRING
                ) {
                    // Type it `ANY`, not `pointee`: the runtime word is still a
                    // TAGGED RuntimeValue, and claiming the raw scalar type here
                    // would make the next consumer read `42 << 3` as a raw int.
                    // `ANY` is what every other tagged-value producer reports.
                    let _ = pointee;
                    // Identity on the VALUE is not the same as returning the
                    // word unchanged. A `T?` STATIC type does not guarantee a
                    // bare runtime word: `Some(x)` lowers to `BuiltinCall
                    // "Some"` (calls.rs:638) and boxes a real Option enum, so
                    // `val b: text? = Some("world"); b!` handed the Option
                    // WRAPPER to the next consumer — `b!.len()` answered -1 and
                    // `"[" + b! + "]"` answered "". That is a silent wrong
                    // answer, and it is what made every MCP CLI tool report
                    // "centralized child storage environment is unavailable":
                    // `_optional_environment` (storage_roots/environment_owner.spl:13)
                    // returns `Some(value)` into `text?`, and the resolver's
                    // `environment.local_app_data! == ""` then compared the
                    // wrapper, not the path.
                    // `rt_unwrap_or_self` is precisely the normalizer for this:
                    // it is the identity on a bare/flat word and on every
                    // non-Option enum, and yields the payload only for the
                    // reserved OPTION_ENUM_ID (runtime/src/value/objects.rs:326).
                    // So a genuinely-flat nullable keeps its previous behaviour
                    // bit for bit, and a boxed `Some(x)` is flattened to `x`.
                    //
                    // `text?` is the exception to "type it ANY": a STRING
                    // value IS the tagged heap word (there is no raw form to
                    // misread), and typing it ANY sent `.starts_with` /
                    // `.ends_with` / `.find` / `.rfind` through the generic
                    // dynamic fallback with no result type, so their RAW
                    // bool/i64 results were never boxed — `true` printed
                    // `nil`, `false` printed `0`, `if b.starts_with(p)` took
                    // the false branch. That broke storage containment
                    // (storage_roots/path_policy.spl is_strict_storage_descendant)
                    // and every MCP caret_* tool. Bug row:
                    // interp_option_unwrapped_text_starts_with_nil_2026_10_19.
                    let payload_ty = if pointee == TypeId::STRING {
                        TypeId::STRING
                    } else {
                        TypeId::ANY
                    };
                    // `!` (no propagation) takes the same nil/None test and
                    // stops with a runtime error where `?` returns early.
                    return Ok(self.lower_option_try_branch(inner_hir, subject_ty, payload_ty, ctx, propagate_absence));
                }

                // Same defect class, class/struct pointee (case B of the
                // class-identity corpus). A nullable CLASS (`CellB?`) is also
                // `HirType::Pointer { inner }` and is NOT a Result/Option enum
                // either: its runtime value is the object reference itself,
                // with nil as the absent case — which is exactly why `m.?`
                // (a nil test) already worked. Routing it through
                // `rt_enum_payload` below asked a plain object pointer for an
                // enum payload; the JIT took whatever word came back as a live
                // reference, and the next field access dereferenced it and
                // SEGV'd the process.
                // Bug: doc/08_tracking/bug/jit_optional_class_unwrap_field_access_segv_2026-08-20.md
                // Unwrapping is the identity on the value; only the static type
                // narrows from `T?` to `T`. Report `pointee` (NOT `ANY` as in
                // the scalar case above): the word is a real object reference,
                // not a tagged scalar, and the concrete type is what lets the
                // following `.field` resolve against the right layout.
                // Same defect class again for a nullable USER ENUM (`Color?`).
                // It is `HirType::Pointer { inner: Enum }`, and the outer
                // `result_like_payload_type(...).is_none()` above has already
                // established it is NOT a Result/Option, so the hashed-"Err"
                // discriminant test below is false for every one of its
                // variants: under the JIT `m!` yielded a word that matched no
                // `case`, and the seed interpreter raised
                // `force unwrap failed: expected Some or Ok, got Color::Green`.
                // Bug: doc/08_tracking/bug/jit_optional_class_unwrap_field_access_segv_2026-08-20.md
                // Identity on the value, narrowing only the static type, exactly
                // as for the struct/class pointee.
                if matches!(
                    self.module.types.get(pointee),
                    Some(HirType::Struct { .. }) | Some(HirType::Enum { .. })
                ) {
                    // Same `Some(x)`-into-`T?` boxing hazard as the scalar case
                    // above, and it is on the same incident path one line down:
                    // `tooling_paths.spl` caches `_tooling_roots = Some(roots)`
                    // (a `StorageRoots?`) and then returns `Ok(_tooling_roots!)`,
                    // so the second call in a request handed the Option wrapper
                    // out typed as `StorageRoots`. `rt_unwrap_or_self` leaves a
                    // real object reference — and every non-Option user enum —
                    // untouched, so the class/enum identity this branch exists
                    // to preserve is preserved.
                    return Ok(self.lower_option_try_branch(inner_hir, subject_ty, pointee, ctx, propagate_absence));
                }

                // Every other nullable pointee (`[T]?`, `{K: V}?`, tuple?, ...)
                // is likewise not a Result/Option enum: its runtime value is the
                // collection handle itself, nil when absent. Falling through to
                // the Err-only path below never early-returned on nil and
                // answered `rt_enum_payload(<array>) == nil` when present, so
                // `val a = f()?` with `f() -> [u8]?` continued past a nil and
                // lost a present array under JIT/native, while `opt_dict!`
                // fell through to `ANY` and lost `Dict<K, V>`'s value type.
                // Same nil-test + normalizer for both `?` and `!`; heap handles
                // keep their concrete type, anything else is `ANY` (a tagged
                // word, as in the scalar case).
                let payload_ty = match self.module.types.get(pointee) {
                    Some(HirType::Array { .. })
                    | Some(HirType::Dict { .. })
                    | Some(HirType::Tuple(_))
                    | Some(HirType::LabeledTuple(_)) => pointee,
                    _ => TypeId::ANY,
                };
                return Ok(self.lower_option_try_branch(inner_hir, subject_ty, payload_ty, ctx, propagate_absence));
            }
        }

        let payload_ty = self.result_like_payload_type(subject_ty).unwrap_or(TypeId::ANY);

        let subject_idx = ctx.locals.len();
        ctx.add_local("$try_subject".to_string(), subject_ty, Mutability::Immutable);
        let subject_ref = HirExpr {
            kind: HirExprKind::Local(subject_idx),
            ty: subject_ty,
        };

        // Class 2: a bare `!` (never `?`, so `propagate_absence` is false)
        // whose subject the compiler could not prove is a Result/Option enum
        // (untyped/ANY, or some other unresolved shape not caught by the
        // Pointer-typed branches above) must NOT take the propagate-style
        // "is-Err -> early return" branch below. At runtime a non-enum value
        // safely fails `rt_enum_check_variant` (answers false), but the
        // else-arm `rt_enum_payload` then asks that NON-enum for its payload
        // and silently answers a bare `nil`, discarding the real value —
        // `x == nil or f(x!)` on a plainly-present `x` evaluated `f(nil)`.
        // `!` never propagates absence, so route it through the same
        // tag-aware normalizer the Pointer-typed branches above already use:
        // identity on a bare/flat word, payload extraction only for the
        // reserved Option tag, and identity on any other (e.g. Result) enum —
        // never a `return`.
        if !propagate_absence && self.result_like_payload_type(subject_ty).is_none() {
            let unwrap_dyn = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![subject_ref.clone()],
                },
                ty: payload_ty,
            };
            let is_none = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_none".to_string(),
                    args: vec![subject_ref],
                },
                ty: TypeId::BOOL,
            };
            return Ok(HirExpr {
                kind: HirExprKind::LetIn {
                    local_idx: subject_idx,
                    value: Box::new(inner_hir),
                    body: Box::new(HirExpr {
                        kind: HirExprKind::If {
                            condition: Box::new(is_none),
                            then_branch: Box::new(Self::force_unwrap_failed()),
                            else_branch: Some(Box::new(unwrap_dyn)),
                        },
                        ty: payload_ty,
                    }),
                },
                ty: payload_ty,
            });
        }

        // The subject's own `Err` index (#6953): a typed user enum may declare
        // `Err` anywhere; an unresolved subject is the builtin Result (1).
        let err_disc: i64 = self.owner_variant_discriminant(subject_ty, None, "Err", "hir ? operator");

        let is_err = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_enum_check_variant".to_string(),
                args: vec![
                    subject_ref.clone(),
                    HirExpr {
                        kind: HirExprKind::Integer(self.enum_runtime_id_for_type(subject_ty)),
                        ty: TypeId::I64,
                    },
                    HirExpr {
                        kind: HirExprKind::Integer(err_disc),
                        ty: TypeId::I64,
                    },
                ],
            },
            ty: TypeId::BOOL,
        };

        // Early return of the whole Err-tagged value. A one-statement Block
        // holding a real `HirStmt::Return` preserves the terminator in
        // expression position — same device as the match-arm return fix above
        // (`finalize_block_jump`'s Unreachable-only guard keeps the enclosing
        // if-merge from clobbering it).
        // Only the `Err` of a `Result` subject leaves here, so the returned
        // value is typed `Result<any, E>`: a closure's early-return check then
        // judges `E` alone (`lambda_early_return_fits`), not the subject's Ok
        // type (`verify(n)?` in a `fn() -> Result<text, text>` closure).
        let returned = HirExpr {
            ty: self.result_err_only_type(subject_ty).unwrap_or(subject_ref.ty),
            ..subject_ref.clone()
        };
        let early_return = HirExpr {
            kind: HirExprKind::Block(vec![crate::hir::HirStmt::Return(Some(returned))]),
            ty: payload_ty,
        };

        // Present Ok/Some payload. A statically Result/Option subject reads it
        // with `rt_enum_payload`. An unresolved subject (`ANY`, an imported
        // Result alias the lowerer did not resolve) may also hold a bare
        // present value, for which `rt_enum_payload` answers nil and execution
        // silently continued; `rt_unwrap_or_trap` gives the Ok/Some payload
        // and the value itself otherwise (None/Err already returned above).
        let unwrap_ok = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: if self.result_like_payload_type(subject_ty).is_some() {
                    "rt_enum_payload"
                } else {
                    "rt_unwrap_or_trap"
                }
                .to_string(),
                args: vec![subject_ref.clone()],
            },
            ty: payload_ty,
        };

        let err_or_payload = HirExpr {
            kind: HirExprKind::If {
                condition: Box::new(is_err),
                then_branch: Box::new(early_return.clone()),
                else_branch: Some(Box::new(unwrap_ok.clone())),
            },
            ty: payload_ty,
        };

        // `?` also propagates absence: nil and `Option.None` return early, as
        // in the interpreter (`interpreter/expr.rs` Expr::Try). Without this an
        // `Option<T>`-typed None, or a nil reaching an `ANY` subject, matched
        // no Err discriminant and execution continued with a nil payload.
        //
        // `rt_try_is_absent(s, id, Err)` is exactly `rt_is_none(s) ||
        // rt_enum_check_variant(s, id, Err)` in one enum lookup, so the Err
        // test is kept (a Result.Err flowing through `ANY` into an Option-typed
        // slot has enum id 0, which the check treats as a wildcard, and must
        // still propagate) while the present path makes one call before the
        // payload read -- the same count as the pre-fix Err-only lowering.
        let is_absent = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_try_is_absent".to_string(),
                args: vec![
                    subject_ref,
                    HirExpr {
                        kind: HirExprKind::Integer(self.enum_runtime_id_for_type(subject_ty)),
                        ty: TypeId::I64,
                    },
                    HirExpr {
                        kind: HirExprKind::Integer(err_disc),
                        ty: TypeId::I64,
                    },
                ],
            },
            ty: TypeId::BOOL,
        };

        // A plain `Result` subject cannot be None, so it keeps the original
        // Err-only lowering (byte-identical to the pre-fix code).
        let is_plain_result = matches!(
            self.module.types.get(subject_ty),
            Some(HirType::Enum { name, .. }) if name == "Result"
        );
        let body = if propagate_absence && !is_plain_result {
            HirExpr {
                kind: HirExprKind::If {
                    condition: Box::new(is_absent),
                    then_branch: Box::new(early_return),
                    else_branch: Some(Box::new(unwrap_ok)),
                },
                ty: payload_ty,
            }
        } else if propagate_absence {
            err_or_payload
        } else {
            // `!`: nil, `None` and `Err` are a runtime error, as in the
            // interpreter (`interpreter/expr.rs` Expr::ForceUnwrap). This used
            // to take the `?` branch above: an `Err` returned early from the
            // enclosing function and a `None` continued with a nil payload.
            HirExpr {
                kind: HirExprKind::If {
                    condition: Box::new(is_absent),
                    then_branch: Box::new(Self::force_unwrap_failed()),
                    else_branch: Some(Box::new(unwrap_ok)),
                },
                ty: payload_ty,
            }
        };

        Ok(HirExpr {
            kind: HirExprKind::LetIn {
                local_idx: subject_idx,
                value: Box::new(inner_hir),
                body: Box::new(body),
            },
            ty: payload_ty,
        })
    }

    /// The diverging arm of a failed `!`: reports through `rt_panic`, the
    /// symbol a user `panic(msg)` lowers to on every lane, and exits 1.
    /// Bug: doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md
    fn force_unwrap_failed() -> HirExpr {
        HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_panic".to_string(),
                args: vec![HirExpr {
                    kind: HirExprKind::String("force unwrap failed: expected Some or Ok".to_string()),
                    ty: TypeId::STRING,
                }],
            },
            ty: TypeId::ANY,
        }
    }

    /// `subject?` / `subject!` on a nullable (non-enum) subject: an absent
    /// value returns early (`propagate_absence`) or is a runtime error (`!`).
    fn lower_option_try_branch(
        &mut self,
        value: HirExpr,
        subject_ty: TypeId,
        payload_ty: TypeId,
        ctx: &mut FunctionContext,
        propagate_absence: bool,
    ) -> HirExpr {
        let subject_idx = ctx.locals.len();
        ctx.add_local("$try_option_subject".to_string(), subject_ty, Mutability::Immutable);
        let subject_ref = HirExpr {
            kind: HirExprKind::Local(subject_idx),
            ty: subject_ty,
        };
        let is_none = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_is_none".to_string(),
                args: vec![subject_ref.clone()],
            },
            ty: TypeId::BOOL,
        };
        let absent = if propagate_absence {
            HirExpr {
                kind: HirExprKind::Block(vec![HirStmt::Return(Some(subject_ref))]),
                ty: payload_ty,
            }
        } else {
            Self::force_unwrap_failed()
        };
        let present = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_unwrap_or_self".to_string(),
                args: vec![HirExpr {
                    kind: HirExprKind::Local(subject_idx),
                    ty: subject_ty,
                }],
            },
            ty: payload_ty,
        };
        HirExpr {
            kind: HirExprKind::LetIn {
                local_idx: subject_idx,
                value: Box::new(value),
                body: Box::new(HirExpr {
                    kind: HirExprKind::If {
                        condition: Box::new(is_none),
                        then_branch: Box::new(absent),
                        else_branch: Some(Box::new(present)),
                    },
                    ty: payload_ty,
                }),
            },
            ty: payload_ty,
        }
    }

    /// Lower a range expression (start..end or start..=end) to HIR
    ///
    /// Ranges are represented as a builtin call that creates a Range object.
    /// The inclusive flag determines whether the end is included.
    pub(super) fn lower_range(
        &mut self,
        start: Option<&Expr>,
        end: Option<&Expr>,
        bound: simple_parser::ast::RangeBound,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // Lower start and end expressions
        let start_hir = if let Some(s) = start {
            self.lower_present_operand(s, ctx)?
        } else {
            HirExpr {
                kind: HirExprKind::Integer(0),
                ty: TypeId::I64,
            }
        };

        let end_hir = if let Some(e) = end {
            self.lower_present_operand(e, ctx)?
        } else {
            // If no end, use a large value (or could return error)
            HirExpr {
                kind: HirExprKind::Integer(i64::MAX),
                ty: TypeId::I64,
            }
        };

        // Check if inclusive
        let inclusive = matches!(bound, simple_parser::ast::RangeBound::Inclusive);

        // Create a Range using a builtin call
        Ok(HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: if inclusive {
                    "rt_range_inclusive".to_string()
                } else {
                    "rt_range".to_string()
                },
                args: vec![start_hir, end_hir],
            },
            ty: TypeId::ANY, // Range type - could be more specific
        })
    }
}

/// True when a field/index/method path starts at a value: a local, `self`, a
/// literal, a call. False for the name of a module or a type.
fn expr_root_is_value(expr: &Expr, ctx: &FunctionContext) -> bool {
    match expr {
        Expr::Identifier(name) => ctx.lookup(name).is_some(),
        Expr::Path(_) => false,
        Expr::FieldAccess { receiver, .. } => expr_root_is_value(receiver, ctx),
        _ => true,
    }
}

/// Collect all identifiers used in an expression tree.
///
/// Walks the expression tree **and every statement form inside blocks**, and
/// collects the variable identifiers that are *free*: referenced without being
/// bound earlier inside the walked body by a `val`/`var`, a `for` binder, an
/// `if let`/`while let` pattern, a match-arm pattern, a `with ... as` name, or a
/// nested lambda parameter. Used for lambda capture optimization.
///
/// History: this walker used to descend only into `Node::Expression` statements
/// and had no `Expr::DoBlock` arm at all, so a `fn(): ...` block body captured
/// nothing and outer locals silently lowered to `0` under the JIT. See
/// `doc/08_tracking/bug/closure_selective_capture_skips_non_expression_statements_2026-07-27.md`.
///
/// Over-capturing is harmless (the filter is only an optimisation);
/// under-capturing is a correctness bug. Shadowing is honoured *sequentially*,
/// so `val x = x` still counts the outer `x` as used by its own initializer.
pub(super) const DEFAULT_LAMBDA_AS_VALUE: &str = "a lambda or nested `fn` with a parameter default is used as a value; \
     native code fills the default only in a direct call of its name";

fn collect_used_identifiers(expr: &Expr) -> HashSet<String> {
    let mut identifiers = HashSet::new();
    let mut bound: Vec<String> = Vec::new();
    collect_identifiers_recursive(expr, &mut bound, &mut identifiers);
    identifiers
}

/// Record `name` as used unless a binder inside the walked body owns it.
fn note_used_identifier(name: &str, bound: &[String], identifiers: &mut HashSet<String>) {
    if !bound.iter().any(|b| b == name) {
        identifiers.insert(name.to_string());
    }
}

/// Add every name a pattern binds to `bound`; literal/range patterns instead
/// *read* their sub-expressions.
fn bind_pattern_identifiers(pattern: &Pattern, bound: &mut Vec<String>, identifiers: &mut HashSet<String>) {
    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) | Pattern::MoveIdentifier(name) => {
            bound.push(name.clone());
        }
        Pattern::Tuple(pats) | Pattern::Array(pats) | Pattern::Or(pats) => {
            for p in pats {
                bind_pattern_identifiers(p, bound, identifiers);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, p) in fields {
                bind_pattern_identifiers(p, bound, identifiers);
            }
        }
        Pattern::Enum {
            payload: Some(pats), ..
        } => {
            for p in pats {
                bind_pattern_identifiers(p, bound, identifiers);
            }
        }
        Pattern::Typed { pattern, .. } => bind_pattern_identifiers(pattern, bound, identifiers),
        Pattern::Literal(e) => collect_identifiers_recursive(e, bound, identifiers),
        Pattern::Range { start, end, .. } => {
            collect_identifiers_recursive(start, bound, identifiers);
            collect_identifiers_recursive(end, bound, identifiers);
        }
        Pattern::Wildcard | Pattern::Rest | Pattern::Enum { payload: None, .. } => {}
    }
}

/// Walk a statement list as a lexical scope: binders introduced inside it are
/// visible to the statements that follow, and dropped at the end of the block.
pub(crate) fn collect_identifiers_block(
    stmts: &[simple_parser::ast::Node],
    bound: &mut Vec<String>,
    identifiers: &mut HashSet<String>,
) {
    let mark = bound.len();
    for stmt in stmts {
        collect_identifiers_stmt(stmt, bound, identifiers);
    }
    bound.truncate(mark);
}

fn collect_identifiers_arms(arms: &[MatchArm], bound: &mut Vec<String>, identifiers: &mut HashSet<String>) {
    for arm in arms {
        let mark = bound.len();
        bind_pattern_identifiers(&arm.pattern, bound, identifiers);
        if let Some(guard) = &arm.guard {
            collect_identifiers_recursive(guard, bound, identifiers);
        }
        collect_identifiers_block(&arm.body.statements, bound, identifiers);
        bound.truncate(mark);
    }
}

fn collect_identifiers_defer(
    body: &simple_parser::ast::DeferBody,
    bound: &mut Vec<String>,
    identifiers: &mut HashSet<String>,
) {
    match body {
        simple_parser::ast::DeferBody::Expr(e) => collect_identifiers_recursive(e, bound, identifiers),
        simple_parser::ast::DeferBody::Block(b) => collect_identifiers_block(&b.statements, bound, identifiers),
    }
}

/// Walk a function body as a lexical scope: parameter defaults are evaluated in
/// the enclosing scope, the parameters themselves shadow it, and both are
/// dropped again at the end. Shared with the entry-script wrapper
/// (`pipeline::native_project::compiler`), which needs the same free-read set
/// for class/impl methods -- those reach this only as bare `FunctionDef`s, never
/// as a `Node::Function`.
pub(crate) fn collect_identifiers_function(
    f: &simple_parser::ast::FunctionDef,
    bound: &mut Vec<String>,
    identifiers: &mut HashSet<String>,
) {
    let mark = bound.len();
    for p in &f.params {
        if let Some(default) = &p.default {
            collect_identifiers_recursive(default, bound, identifiers);
        }
    }
    for p in &f.params {
        bound.push(p.name.clone());
    }
    collect_identifiers_block(&f.body.statements, bound, identifiers);
    bound.truncate(mark);
}

/// Walk a single statement, collecting free reads and registering its binders.
fn collect_identifiers_stmt(
    stmt: &simple_parser::ast::Node,
    bound: &mut Vec<String>,
    identifiers: &mut HashSet<String>,
) {
    use simple_parser::ast::Node;
    match stmt {
        Node::Expression(e) => collect_identifiers_recursive(e, bound, identifiers),
        Node::Let(l) => {
            // Initializer is evaluated BEFORE the binder exists: `val x = x`
            // reads the outer `x`.
            if let Some(v) = &l.value {
                collect_identifiers_recursive(v, bound, identifiers);
            }
            bind_pattern_identifiers(&l.pattern, bound, identifiers);
        }
        Node::Const(c) => {
            collect_identifiers_recursive(&c.value, bound, identifiers);
            bound.push(c.name.clone());
        }
        Node::Static(s) => {
            collect_identifiers_recursive(&s.value, bound, identifiers);
            bound.push(s.name.clone());
        }
        Node::Assignment(a) => {
            // The target counts as a read: compound ops (`x += 1`) read it, and
            // `x.f = v` / `x[i] = v` need the receiver present either way.
            collect_identifiers_recursive(&a.target, bound, identifiers);
            collect_identifiers_recursive(&a.value, bound, identifiers);
        }
        Node::Return(r) => {
            if let Some(v) = &r.value {
                collect_identifiers_recursive(v, bound, identifiers);
            }
        }
        Node::If(i) => {
            let mark = bound.len();
            collect_identifiers_recursive(&i.condition, bound, identifiers);
            if let Some(p) = &i.let_pattern {
                bind_pattern_identifiers(p, bound, identifiers);
            }
            collect_identifiers_block(&i.then_block.statements, bound, identifiers);
            bound.truncate(mark);
            for (pat, cond, blk) in &i.elif_branches {
                let elif_mark = bound.len();
                collect_identifiers_recursive(cond, bound, identifiers);
                if let Some(p) = pat {
                    bind_pattern_identifiers(p, bound, identifiers);
                }
                collect_identifiers_block(&blk.statements, bound, identifiers);
                bound.truncate(elif_mark);
            }
            if let Some(eb) = &i.else_block {
                collect_identifiers_block(&eb.statements, bound, identifiers);
            }
        }
        Node::Match(m) => {
            collect_identifiers_recursive(&m.subject, bound, identifiers);
            collect_identifiers_arms(&m.arms, bound, identifiers);
        }
        Node::For(f) => {
            collect_identifiers_recursive(&f.iterable, bound, identifiers);
            let mark = bound.len();
            bind_pattern_identifiers(&f.pattern, bound, identifiers);
            collect_identifiers_block(&f.body.statements, bound, identifiers);
            bound.truncate(mark);
        }
        Node::While(w) => {
            let mark = bound.len();
            collect_identifiers_recursive(&w.condition, bound, identifiers);
            if let Some(p) = &w.let_pattern {
                bind_pattern_identifiers(p, bound, identifiers);
            }
            collect_identifiers_block(&w.body.statements, bound, identifiers);
            bound.truncate(mark);
        }
        Node::Loop(l) => collect_identifiers_block(&l.body.statements, bound, identifiers),
        Node::Break(b) => {
            if let Some(v) = &b.value {
                collect_identifiers_recursive(v, bound, identifiers);
            }
        }
        Node::Defer(d) => collect_identifiers_defer(&d.body, bound, identifiers),
        Node::ErrDefer(d) => collect_identifiers_defer(&d.body, bound, identifiers),
        Node::Guard(g) => {
            if let Some(c) = &g.condition {
                collect_identifiers_recursive(c, bound, identifiers);
            }
            collect_identifiers_recursive(&g.result, bound, identifiers);
        }
        Node::Assert(a) => collect_identifiers_recursive(&a.condition, bound, identifiers),
        Node::Assume(a) => collect_identifiers_recursive(&a.condition, bound, identifiers),
        Node::Admit(a) => collect_identifiers_recursive(&a.condition, bound, identifiers),
        Node::Calc(c) => {
            for step in &c.steps {
                collect_identifiers_recursive(&step.expr, bound, identifiers);
            }
        }
        Node::Context(c) => {
            collect_identifiers_recursive(&c.context, bound, identifiers);
            collect_identifiers_block(&c.body.statements, bound, identifiers);
        }
        Node::With(w) => {
            collect_identifiers_recursive(&w.resource, bound, identifiers);
            let mark = bound.len();
            if let Some(n) = &w.name {
                bound.push(n.clone());
            }
            collect_identifiers_block(&w.body.statements, bound, identifiers);
            bound.truncate(mark);
        }
        Node::Function(f) => collect_identifiers_function(f, bound, identifiers),
        // Type/module declarations and no-op statements contribute no reads.
        _ => {}
    }
}

/// Recursively walk the expression tree and collect free identifiers.
fn collect_identifiers_recursive(expr: &Expr, bound: &mut Vec<String>, identifiers: &mut HashSet<String>) {
    match expr {
        Expr::MacroInvocation { name, args } => {
            for simple_parser::ast::MacroArg::Expr(arg) in crate::r#macro::macro_value_args(name, args) {
                collect_identifiers_recursive(arg, bound, identifiers);
            }
        }
        Expr::BlockExpr { kind, payload } => {
            crate::blocks::visit_block_free_names(kind, payload, |name| note_used_identifier(name, bound, identifiers));
        }
        Expr::Identifier(name) => {
            note_used_identifier(name, bound, identifiers);
        }
        Expr::Binary { left, right, .. } => {
            collect_identifiers_recursive(left, bound, identifiers);
            collect_identifiers_recursive(right, bound, identifiers);
        }
        Expr::Unary { operand, .. } => {
            collect_identifiers_recursive(operand, bound, identifiers);
        }
        Expr::Call { callee, args } => {
            collect_identifiers_recursive(callee, bound, identifiers);
            for arg in args {
                collect_identifiers_recursive(&arg.value, bound, identifiers);
            }
        }
        Expr::KernelLaunch {
            kernel,
            grid,
            block,
            stream,
            shared,
            args,
        } => {
            collect_identifiers_recursive(kernel, bound, identifiers);
            collect_identifiers_recursive(grid, bound, identifiers);
            collect_identifiers_recursive(block, bound, identifiers);
            if let Some(s) = stream {
                collect_identifiers_recursive(s, bound, identifiers);
            }
            if let Some(sh) = shared {
                collect_identifiers_recursive(sh, bound, identifiers);
            }
            for arg in args {
                collect_identifiers_recursive(&arg.value, bound, identifiers);
            }
        }
        Expr::MethodCall { receiver, args, .. } | Expr::OptionalMethodCall { receiver, args, .. } => {
            collect_identifiers_recursive(receiver, bound, identifiers);
            for arg in args {
                collect_identifiers_recursive(&arg.value, bound, identifiers);
            }
        }
        Expr::FieldAccess { receiver, .. } | Expr::TupleIndex { receiver, .. } => {
            collect_identifiers_recursive(receiver, bound, identifiers);
        }
        Expr::Index { receiver, index } => {
            collect_identifiers_recursive(receiver, bound, identifiers);
            collect_identifiers_recursive(index, bound, identifiers);
        }
        Expr::Slice {
            receiver,
            start,
            end,
            step,
        } => {
            collect_identifiers_recursive(receiver, bound, identifiers);
            for part in [start, end, step].into_iter().flatten() {
                collect_identifiers_recursive(part, bound, identifiers);
            }
        }
        Expr::Tuple(exprs) | Expr::Array(exprs) | Expr::VecLiteral(exprs) => {
            for e in exprs {
                collect_identifiers_recursive(e, bound, identifiers);
            }
        }
        Expr::LabeledTuple(fields) => {
            for field in fields {
                collect_identifiers_recursive(&field.value, bound, identifiers);
            }
        }
        Expr::ArrayRepeat { value, count } => {
            collect_identifiers_recursive(value, bound, identifiers);
            collect_identifiers_recursive(count, bound, identifiers);
        }
        Expr::GenericInst { expr, .. } => {
            collect_identifiers_recursive(expr, bound, identifiers);
        }
        Expr::Dict(entries) => {
            for (k, v) in entries {
                collect_identifiers_recursive(k, bound, identifiers);
                collect_identifiers_recursive(v, bound, identifiers);
            }
        }
        Expr::ListComprehension {
            expr,
            pattern,
            iterable,
            condition,
        } => {
            collect_identifiers_recursive(iterable, bound, identifiers);
            let mark = bound.len();
            bind_pattern_identifiers(pattern, bound, identifiers);
            collect_identifiers_recursive(expr, bound, identifiers);
            if let Some(c) = condition {
                collect_identifiers_recursive(c, bound, identifiers);
            }
            bound.truncate(mark);
        }
        Expr::DictComprehension {
            key,
            value,
            pattern,
            iterable,
            condition,
        } => {
            collect_identifiers_recursive(iterable, bound, identifiers);
            let mark = bound.len();
            bind_pattern_identifiers(pattern, bound, identifiers);
            collect_identifiers_recursive(key, bound, identifiers);
            collect_identifiers_recursive(value, bound, identifiers);
            if let Some(c) = condition {
                collect_identifiers_recursive(c, bound, identifiers);
            }
            bound.truncate(mark);
        }
        Expr::If {
            let_pattern,
            condition,
            then_branch,
            else_branch,
        } => {
            let mark = bound.len();
            collect_identifiers_recursive(condition, bound, identifiers);
            if let Some(p) = let_pattern {
                bind_pattern_identifiers(p, bound, identifiers);
            }
            collect_identifiers_recursive(then_branch, bound, identifiers);
            bound.truncate(mark);
            if let Some(eb) = else_branch {
                collect_identifiers_recursive(eb, bound, identifiers);
            }
        }
        Expr::Lambda { params, body, .. } => {
            // Nested lambda params shadow the outer scope, so they are not free.
            let mark = bound.len();
            for p in params {
                if let Some(default) = &p.default {
                    collect_identifiers_recursive(default, bound, identifiers);
                }
                bound.push(p.name.clone());
            }
            collect_identifiers_recursive(body, bound, identifiers);
            bound.truncate(mark);
        }
        Expr::Go { args, params, body } => {
            for a in args {
                collect_identifiers_recursive(a, bound, identifiers);
            }
            let mark = bound.len();
            for p in params {
                bound.push(p.clone());
            }
            collect_identifiers_recursive(body, bound, identifiers);
            bound.truncate(mark);
        }
        Expr::Cast { expr, .. }
        | Expr::CastOrReturn { expr, .. }
        | Expr::New { expr, .. }
        | Expr::ContractOld(expr)
        | Expr::Await(expr)
        | Expr::Try(expr)
        | Expr::ForceUnwrap(expr)
        | Expr::ExistsCheck(expr)
        | Expr::Spread(expr)
        | Expr::DictSpread(expr)
        | Expr::StructSpread(expr)
        | Expr::OptionalChain { expr, .. } => {
            collect_identifiers_recursive(expr, bound, identifiers);
        }
        Expr::UnwrapOr { expr, default }
        | Expr::UnwrapOrReturn { expr, default }
        | Expr::CastOr { expr, default, .. }
        | Expr::Coalesce { expr, default } => {
            collect_identifiers_recursive(expr, bound, identifiers);
            collect_identifiers_recursive(default, bound, identifiers);
        }
        Expr::UnwrapElse { expr, fallback_fn } | Expr::CastElse { expr, fallback_fn, .. } => {
            collect_identifiers_recursive(expr, bound, identifiers);
            collect_identifiers_recursive(fallback_fn, bound, identifiers);
        }
        Expr::Range { start, end, .. } => {
            for part in [start, end].into_iter().flatten() {
                collect_identifiers_recursive(part, bound, identifiers);
            }
        }
        Expr::FunctionalUpdate { target, args, .. } => {
            collect_identifiers_recursive(target, bound, identifiers);
            for arg in args {
                collect_identifiers_recursive(&arg.value, bound, identifiers);
            }
        }
        Expr::FString { parts, .. } => {
            for part in parts {
                match part {
                    simple_parser::FStringPart::Expr(e) | simple_parser::FStringPart::DebugExpr(e) => {
                        collect_identifiers_recursive(e, bound, identifiers);
                    }
                    _ => {}
                }
            }
        }
        Expr::StructInit { fields, spread, .. } => {
            for (_, value) in fields {
                collect_identifiers_recursive(value, bound, identifiers);
            }
            if let Some(s) = spread {
                collect_identifiers_recursive(s, bound, identifiers);
            }
        }
        Expr::Yield(Some(v)) => {
            collect_identifiers_recursive(v, bound, identifiers);
        }
        Expr::Yield(None) => {}
        Expr::Spawn(inner) => {
            collect_identifiers_recursive(inner, bound, identifiers);
        }
        Expr::Forall {
            pattern,
            range,
            predicate,
        }
        | Expr::Exists {
            pattern,
            range,
            predicate,
        } => {
            collect_identifiers_recursive(range, bound, identifiers);
            let mark = bound.len();
            bind_pattern_identifiers(pattern, bound, identifiers);
            collect_identifiers_recursive(predicate, bound, identifiers);
            bound.truncate(mark);
        }
        Expr::Match { subject, arms } => {
            collect_identifiers_recursive(subject, bound, identifiers);
            collect_identifiers_arms(arms, bound, identifiers);
        }
        Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => {
            collect_identifiers_block(nodes, bound, identifiers);
        }
        // Literals and other expressions that don't contain identifiers
        _ => {}
    }
}

/// Discriminant name of a `Pattern`, for the default-off pattern-lowering probe.
pub(crate) fn pattern_kind_name(pattern: &Pattern) -> &'static str {
    match pattern {
        Pattern::Wildcard => "Wildcard",
        Pattern::Identifier(_) => "Identifier",
        Pattern::MutIdentifier(_) => "MutIdentifier",
        Pattern::MoveIdentifier(_) => "MoveIdentifier",
        Pattern::Literal(_) => "Literal",
        Pattern::Tuple(_) => "Tuple",
        Pattern::Array(_) => "Array",
        Pattern::Struct { .. } => "Struct",
        Pattern::Enum { .. } => "Enum",
        Pattern::Or(_) => "Or",
        Pattern::Typed { .. } => "Typed",
        Pattern::Range { .. } => "Range",
        Pattern::Rest => "Rest",
    }
}

fn push_unique_return(out: &mut Vec<TypeId>, ty: TypeId) {
    if !out.contains(&ty) {
        out.push(ty);
    }
}
fn walk_return_expr(expr: &HirExpr, out: &mut impl FnMut(Option<&HirExpr>)) {
    match &expr.kind {
        // Nested callable/concurrency boundaries own their own returns.
        HirExprKind::Lambda { .. }
        | HirExprKind::ActorSpawn { .. }
        | HirExprKind::GeneratorCreate { .. }
        | HirExprKind::FutureCreate { .. } => {}

        HirExprKind::Integer(_)
        | HirExprKind::Float(_)
        | HirExprKind::String(_)
        | HirExprKind::Bool(_)
        | HirExprKind::Nil
        | HirExprKind::Local(_)
        | HirExprKind::Global(_)
        | HirExprKind::ConstGeneric(_)
        | HirExprKind::ContractResult => {}

        HirExprKind::Unary { operand, .. } => walk_return_expr(operand, out),
        HirExprKind::FieldAccess { receiver, .. } => walk_return_expr(receiver, out),
        HirExprKind::Ref(e)
        | HirExprKind::Deref(e)
        | HirExprKind::PointerNew { value: e, .. }
        | HirExprKind::Cast { expr: e, .. }
        | HirExprKind::Yield(e)
        | HirExprKind::Await(e)
        | HirExprKind::ContractOld(e)
        | HirExprKind::NeighborAccess { array: e, .. } => walk_return_expr(e, out),

        HirExprKind::Binary { left, right, .. } => {
            walk_return_expr(left, out);
            walk_return_expr(right, out);
        }
        HirExprKind::Index { receiver, index } => {
            walk_return_expr(receiver, out);
            walk_return_expr(index, out);
        }
        HirExprKind::ArrayRepeat { value, count } => {
            walk_return_expr(value, out);
            walk_return_expr(count, out);
        }
        HirExprKind::LetIn { value, body, .. } => {
            walk_return_expr(value, out);
            walk_return_expr(body, out);
        }

        HirExprKind::Call { func, args } => {
            walk_return_expr(func, out);
            for arg in args {
                walk_return_expr(arg, out);
            }
        }
        HirExprKind::MethodCall { receiver, args, .. } => {
            walk_return_expr(receiver, out);
            for arg in args {
                walk_return_expr(arg, out);
            }
        }
        HirExprKind::TypeParamStaticCall { args, .. }
        | HirExprKind::BuiltinCall { args, .. }
        | HirExprKind::GpuIntrinsic { args, .. } => {
            for arg in args {
                walk_return_expr(arg, out);
            }
        }
        HirExprKind::Tuple(items) | HirExprKind::Array(items) | HirExprKind::VecLiteral(items) => {
            for item in items {
                walk_return_expr(item, out);
            }
        }
        HirExprKind::StructInit { fields, .. } => {
            for field in fields {
                walk_return_expr(field, out);
            }
        }
        HirExprKind::Dict(pairs) => {
            for (k, v) in pairs {
                walk_return_expr(k, out);
                walk_return_expr(v, out);
            }
        }

        HirExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            walk_return_expr(condition, out);
            walk_return_expr(then_branch, out);
            if let Some(eb) = else_branch {
                walk_return_expr(eb, out);
            }
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            walk_return_stmts(stmts, out);
        }
    }
}
pub(super) fn walk_return_stmts(stmts: &[HirStmt], out: &mut impl FnMut(Option<&HirExpr>)) {
    for stmt in stmts {
        match stmt {
            HirStmt::Return(Some(e)) => {
                out(Some(e));
                walk_return_expr(e, out);
            }
            HirStmt::Return(None) => {
                out(None);
            }
            HirStmt::Let { value: Some(e), .. } | HirStmt::Expr(e) => walk_return_expr(e, out),
            HirStmt::Let { value: None, .. } => {}
            HirStmt::Assign { target, value } => {
                walk_return_expr(target, out);
                walk_return_expr(value, out);
            }
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                walk_return_expr(condition, out);
                walk_return_stmts(then_block, out);
                if let Some(eb) = else_block {
                    walk_return_stmts(eb, out);
                }
            }
            HirStmt::While { condition, body, .. } => {
                walk_return_expr(condition, out);
                walk_return_stmts(body, out);
            }
            HirStmt::For { iterable, body, .. } => {
                walk_return_expr(iterable, out);
                walk_return_stmts(body, out);
            }
            HirStmt::Loop { body, .. } | HirStmt::Defer { body } => walk_return_stmts(body, out),
            HirStmt::Assert { condition, .. }
            | HirStmt::Assume { condition, .. }
            | HirStmt::Admit { condition, .. } => walk_return_expr(condition, out),
            HirStmt::Break
            | HirStmt::Continue
            | HirStmt::ProofHint { .. }
            | HirStmt::Calc { .. }
            | HirStmt::InlineAsm { .. } => {}
        }
    }
}
