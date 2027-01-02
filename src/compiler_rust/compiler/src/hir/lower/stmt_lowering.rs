use simple_parser::{
    self as ast, ast::ContractClause, ast::Expr, ast::MatchStmt, ast::Mutability, ast::Pattern, ast::SkipBody, Node,
};

use super::super::lifetime::{ReferenceOrigin, ScopeKind};
use super::super::types::*;
use super::context::FunctionContext;
use super::error::{LowerError, LowerResult};
use super::lowerer::Lowerer;

/// Runtime id reserved for the canonical `Option` enum -- mirrors
/// `OPTION_ENUM_ID` in `runtime/src/value/objects.rs:259`, which is
/// `pub(crate)` and so cannot be imported here. A user enum never receives this
/// id, which is what lets the `Some(x)` binding tell a boxed `Some` apart from a
/// raw payload that happens to itself be an enum. If the runtime constant moves,
/// this must move with it.
const OPTION_ENUM_ID: i64 = 1;

/// A presence-guard subject or assignment target: a bare local name, or a
/// dotted field place (`self.v`, `x.field`, `a.b.c`) rooted at an identifier.
/// Field places are tracked by key, not by local slot, for the generic E1003
/// path (`presence_guarded_places`, TODO 1222).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::hir::lower) enum PlaceSubject<'a> {
    Name(&'a str),
    Place(String),
}

/// Dotted place key of a field-access chain rooted at an identifier
/// (`self.v`, `x.field`, `a.b.c`); `None` for anything else.
fn field_place_key(expr: &Expr) -> Option<String> {
    match expr {
        Expr::FieldAccess { receiver, field } => match receiver.as_ref() {
            Expr::Identifier(root) => Some(format!("{root}.{field}")),
            inner => Some(format!("{}.{field}", field_place_key(inner)?)),
        },
        _ => None,
    }
}

/// Root identifier of a place/value chain (`self.v[i].f` -> `self`), the
/// receiver whose method calls may reset any field on it.
fn place_root_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Identifier(name) => Some(name.as_str()),
        Expr::FieldAccess { receiver, .. } | Expr::Index { receiver, .. } | Expr::TupleIndex { receiver, .. } => {
            place_root_name(receiver)
        }
        _ => None,
    }
}

/// `nil`, or its spelling `None`: `x != None` proves what `x != nil` does.
fn is_nil_or_none(expr: &Expr) -> bool {
    matches!(expr, Expr::Nil) || matches!(expr, Expr::Identifier(name) if name == "None")
}

/// Subject name of an absence test (`x.is_none()`, `not x.?`, `x == nil`,
/// `nil == x`).
fn absence_guard_subject_expr(expr: &Expr) -> Option<PlaceSubject<'_>> {
    let subject = match expr {
        Expr::MethodCall { receiver, method, args, .. } if method == "is_none" && args.is_empty() => receiver.as_ref(),
        Expr::Unary { op: ast::UnaryOp::Not, operand } => match operand.as_ref() {
            Expr::ExistsCheck(inner) => inner.as_ref(),
            _ => return None,
        },
        Expr::Binary { op: ast::BinOp::Eq, left, right } => match (left.as_ref(), right.as_ref()) {
            (Expr::Identifier(_), nil) if is_nil_or_none(nil) => left.as_ref(),
            (nil, Expr::Identifier(_)) if is_nil_or_none(nil) => right.as_ref(),
            (place @ Expr::FieldAccess { .. }, nil) if is_nil_or_none(nil) => place,
            (nil, place @ Expr::FieldAccess { .. }) if is_nil_or_none(nil) => place,
            _ => return None,
        },
        _ => return None,
    };
    match subject {
        Expr::Identifier(name) => Some(PlaceSubject::Name(name.as_str())),
        other => field_place_key(other).map(PlaceSubject::Place),
    }
}

/// Subject name of a single presence test (`x != nil`, `nil != x`,
/// `x.is_some()`, `x.?`).
fn presence_guard_subject_expr(expr: &Expr) -> Option<PlaceSubject<'_>> {
    let subject = match expr {
        Expr::Binary { op: ast::BinOp::NotEq, left, right } => match (left.as_ref(), right.as_ref()) {
            (Expr::Identifier(name), nil) | (nil, Expr::Identifier(name)) if is_nil_or_none(nil) => {
                return Some(PlaceSubject::Name(name.as_str()));
            }
            (place @ Expr::FieldAccess { .. }, nil) | (nil, place @ Expr::FieldAccess { .. }) if is_nil_or_none(nil) => {
                return field_place_key(place).map(PlaceSubject::Place);
            }
            _ => return None,
        },
        Expr::MethodCall { receiver, method, args, .. } if method == "is_some" && args.is_empty() => receiver.as_ref(),
        Expr::ExistsCheck(inner) => inner.as_ref(),
        _ => return None,
    };
    match subject {
        Expr::Identifier(name) => Some(PlaceSubject::Name(name.as_str())),
        other => field_place_key(other).map(PlaceSubject::Place),
    }
}

fn push_unique_guard<'a>(out: &mut Vec<PlaceSubject<'a>>, subject: PlaceSubject<'a>) {
    if !out.contains(&subject) {
        out.push(subject);
    }
}

/// Subject names proven present when `expr` is FALSE (`x.is_none()`,
/// `not x.?`, `x == nil`, `nil == x`, `not (single presence)`, or disjunctions
/// via `or`: `not (A or B) == (not A) and (not B)`).
pub(in crate::hir::lower) fn collect_absence_guard_subjects<'a>(expr: &'a Expr, out: &mut Vec<PlaceSubject<'a>>) {
    match expr {
        Expr::Binary { op: ast::BinOp::Or, left, right } => {
            collect_absence_guard_subjects(left, out);
            collect_absence_guard_subjects(right, out);
        }
        Expr::Unary { op: ast::UnaryOp::Not, operand } => {
            if let Some(subject) = presence_guard_subject_expr(operand) {
                push_unique_guard(out, subject);
            }
        }
        _ => {
            if let Some(subject) = absence_guard_subject_expr(expr) {
                push_unique_guard(out, subject);
            }
        }
    }
}

/// Subject names proven present by a condition (`x != nil`, `nil != x`,
/// `x.is_some()`, `x.?`, `not (absence)`, or conjunctions via `and`).
pub(in crate::hir::lower) fn collect_presence_guard_subjects<'a>(expr: &'a Expr, out: &mut Vec<PlaceSubject<'a>>) {
    match expr {
        Expr::Binary { op: ast::BinOp::And, left, right } => {
            collect_presence_guard_subjects(left, out);
            collect_presence_guard_subjects(right, out);
        }
        Expr::Unary { op: ast::UnaryOp::Not, operand } => {
            collect_absence_guard_subjects(operand, out);
        }
        _ => {
            if let Some(subject) = presence_guard_subject_expr(expr) {
                push_unique_guard(out, subject);
            }
        }
    }
}

/// Subject name of a statement-level `if x.is_none():` / `if not x.?:` /
/// `if x == nil:` guard with no `elif`/`else` whose body ends by leaving the
/// block.
fn diverging_absence_guard_subject(node: &Node) -> Option<&str> {
    let Node::If(if_stmt) = node else { return None };
    if if_stmt.let_pattern.is_some() || !if_stmt.elif_branches.is_empty() || if_stmt.else_block.is_some() {
        return None;
    }
    if !matches!(
        if_stmt.then_block.statements.last(),
        Some(Node::Return(_) | Node::Break(_) | Node::Continue(_))
    ) {
        return None;
    }
    match absence_guard_subject_expr(&if_stmt.condition) {
        Some(PlaceSubject::Name(name)) => Some(name),
        _ => None,
    }
}

/// A call that never returns: `panic(..)` / `exit(..)` lower to
/// `rt_panic` / `rt_exit` and are prelude-unshadowable
/// (`PRELUDE_UNSHADOWABLE`), so a user function cannot take the name.
fn is_diverging_call(expr: &Expr) -> bool {
    matches!(expr, Expr::Call { callee, .. }
        if matches!(callee.as_ref(), Expr::Identifier(name) if name == "panic" || name == "exit"))
}

/// True when control never falls out of the end of `block`: it ends in
/// `return`/`break`/`continue`, a diverging call, or an `if`/`elif`/`else`
/// (an `else` is required) whose every branch diverges.
fn block_diverges(block: &ast::Block) -> bool {
    match block.statements.last() {
        Some(Node::Return(_) | Node::Break(_) | Node::Continue(_)) => true,
        Some(Node::Expression(expr)) => is_diverging_call(expr),
        Some(Node::If(stmt)) => {
            stmt.else_block.as_ref().is_some_and(block_diverges)
                && block_diverges(&stmt.then_block)
                && stmt.elif_branches.iter().all(|(_, _, body)| block_diverges(body))
        }
        _ => false,
    }
}

/// Subjects proven present for the rest of the enclosing block by a
/// statement-level `if` -- generic E1003 path (`presence_guarded`) only; the
/// payload rebinding keeps `diverging_absence_guard_subject`. Control reaches
/// the next statement only through a branch whose earlier conditions were all
/// false, so every absence test heading a leading run of diverging branches
/// (`if x.is_none(): panic(..)`, `elif y == nil: return d`) proves its
/// subject present. The run stops at the first non-diverging or `elif val`
/// branch.
fn presence_after_if_subjects(node: &Node) -> Vec<PlaceSubject<'_>> {
    let mut out = Vec::new();
    let Node::If(if_stmt) = node else { return out };
    if if_stmt.let_pattern.is_some() || !block_diverges(&if_stmt.then_block) {
        return out;
    }
    collect_absence_guard_subjects(&if_stmt.condition, &mut out);
    for (pattern, condition, body) in &if_stmt.elif_branches {
        if pattern.is_some() || !block_diverges(body) {
            break;
        }
        collect_absence_guard_subjects(condition, &mut out);
    }
    out
}

/// Presence guards of each `elif` body and of the final `else`: a branch runs
/// only when every earlier condition was false, so each earlier absence test
/// proves its subject present there, and an `elif`'s own presence test guards
/// its own body. An `elif val` branch adds nothing for later branches.
type ElifGuards<'a> = (Vec<Vec<PlaceSubject<'a>>>, Vec<PlaceSubject<'a>>);
fn elif_chain_guards<'a>(main: Option<&'a Expr>, branches: &'a [(Option<Pattern>, Expr, ast::Block)]) -> ElifGuards<'a> {
    let mut negated: Vec<PlaceSubject> = Vec::new();
    if let Some(m) = main {
        collect_absence_guard_subjects(m, &mut negated);
    }
    let mut per_branch = Vec::with_capacity(branches.len());
    for (pattern, condition, _) in branches {
        let mut guards = negated.clone();
        if pattern.is_none() {
            collect_presence_guard_subjects(condition, &mut guards);
            collect_absence_guard_subjects(condition, &mut negated);
        }
        per_branch.push(guards);
    }
    (per_branch, negated)
}

/// Places an assignment target writes: a bare name, every name of a tuple or
/// array destructuring target (`(x, (y, z)) = ..`, `[x, y] = ..`), or the
/// dotted key of a field target (`self.v = ..`).
fn assignment_target_names(target: &Expr) -> Vec<PlaceSubject<'_>> {
    let mut out = Vec::new();
    fn walk<'a>(target: &'a Expr, out: &mut Vec<PlaceSubject<'a>>) {
        match target {
            Expr::Identifier(name) => out.push(PlaceSubject::Name(name.as_str())),
            Expr::Tuple(items) | Expr::Array(items) => items.iter().for_each(|item| walk(item, out)),
            Expr::FieldAccess { .. } => {
                if let Some(key) = field_place_key(target) {
                    out.push(PlaceSubject::Place(key));
                }
            }
            _ => {}
        }
    }
    walk(target, &mut out);
    out
}

/// Target names assigned anywhere in `nodes` (nested blocks included).
fn assigned_names(nodes: &[Node]) -> Vec<String> {
    let names = std::cell::RefCell::new(Vec::new());
    let node_probe = |node: &Node| {
        if let Node::Assignment(stmt) = node {
            names.borrow_mut().extend(assignment_target_names(&stmt.target).into_iter().map(|target| match target {
                PlaceSubject::Name(name) => name.to_string(),
                PlaceSubject::Place(key) => key,
            }));
        }
        false
    };
    let probe = super::module_lowering::AstProbe { expr: &|_| false, node: &node_probe };
    nodes.iter().for_each(|node| {
        super::module_lowering::node_any(node, &probe);
    });
    names.into_inner()
}

/// Collects names bound by a pattern so the invalidation walker recognizes
/// locally declared closures and nested bindings inside loops and blocks (TODO 1222).
fn collect_pattern_binding_names(pattern: &Pattern, out: &mut Vec<String>) {
    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) | Pattern::MoveIdentifier(name) => {
            out.push(name.clone());
        }
        Pattern::Tuple(items) | Pattern::Array(items) | Pattern::Or(items) => {
            for item in items {
                collect_pattern_binding_names(item, out);
            }
        }
        Pattern::Typed { pattern, .. } => collect_pattern_binding_names(pattern, out),
        Pattern::Struct { fields, .. } => {
            for (_, field_pat) in fields {
                collect_pattern_binding_names(field_pat, out);
            }
        }
        Pattern::Enum { payload: Some(items), .. } => {
            for item in items {
                collect_pattern_binding_names(item, out);
            }
        }
        _ => {}
    }
}

/// Clears guarded field places rooted at an argument expression passed to a
/// call, method call, or functional update, unwrapping borrow/move prefixes
/// (`&x`, `&mut x`, `move x`) and handling nested field places (`self.inner`).
fn clear_presence_guard_arg(expr: &Expr, ctx: &mut FunctionContext) {
    let mut inner = expr;
    let mut by_mut_ref = false;
    while let Expr::Unary {
        op: op @ (ast::UnaryOp::Ref | ast::UnaryOp::RefMut | ast::UnaryOp::Move),
        operand,
    } = inner
    {
        if matches!(op, ast::UnaryOp::RefMut) {
            by_mut_ref = true;
        }
        inner = operand.as_ref();
    }
    match inner {
        Expr::Identifier(name) => Lowerer::clear_presence_guard_root(name, ctx),
        _ => {
            if let Some(key) = field_place_key(inner) {
                if by_mut_ref {
                    Lowerer::clear_presence_guarded_place_or_root(&key, ctx);
                } else {
                    Lowerer::clear_presence_guard_root(&key, ctx);
                }
            }
        }
    }
}

fn unwrap_generic_inst(mut expr: &Expr) -> &Expr {
    while let Expr::GenericInst { expr: inner, .. } = expr {
        expr = inner.as_ref();
    }
    expr
}

fn is_opaque_or_local_callee(callee: &Expr, local_bindings: &[String], ctx: &FunctionContext) -> bool {
    match unwrap_generic_inst(callee) {
        Expr::Identifier(name) => {
            matches!(name.as_str(), "spawn" | "future")
                || ctx.lookup(name).is_some()
                || local_bindings.iter().any(|b| b == name)
        }
        Expr::Path(_) => false,
        _ => true,
    }
}

fn invalidate_call_like(
    callee: &Expr,
    args: &[&Expr],
    local_bindings: &mut Vec<String>,
    ctx: &mut FunctionContext,
    walk_bodies: bool,
) {
    if is_opaque_or_local_callee(callee, local_bindings, ctx) {
        Lowerer::clear_all_presence_guard_places(ctx);
    } else {
        for arg in args {
            clear_presence_guard_arg(arg, ctx);
        }
    }
    invalidate_presence_guarded_places_in_expr(callee, local_bindings, ctx, walk_bodies);
    for arg in args {
        invalidate_presence_guarded_places_in_expr(arg, local_bindings, ctx, walk_bodies);
    }
}

pub(in crate::hir::lower) fn record_cleared_places(base: &[String], current: &[String], cleared: &mut [bool]) {
    for (idx, was) in base.iter().enumerate() {
        if !was.is_empty() && current.get(idx).is_some_and(String::is_empty) {
            if let Some(flag) = cleared.get_mut(idx) {
                *flag = true;
            }
        }
    }
}

pub(in crate::hir::lower) fn apply_cleared_places(current: &mut [String], cleared: &[bool]) {
    for (idx, &is_cleared) in cleared.iter().enumerate() {
        if is_cleared {
            if let Some(entry) = current.get_mut(idx) {
                entry.clear();
            }
        }
    }
}

/// Drops any `Place(key)` from `subjects` that `condition` itself invalidates
/// (e.g., `if self.v.is_some() and g(): return self.v`). Does not mutate
/// existing entries in `ctx.presence_guarded_places`.
pub(in crate::hir::lower) fn filter_place_subjects_for_condition<'a>(
    condition: &Expr,
    subjects: &mut Vec<PlaceSubject<'a>>,
    ctx: &mut FunctionContext,
) {
    let mut temp_keys = Vec::new();
    for subject in subjects.iter() {
        if let PlaceSubject::Place(key) = subject {
            if !temp_keys.contains(key) {
                temp_keys.push(key.clone());
            }
        }
    }
    if temp_keys.is_empty() {
        return;
    }
    let saved_guarded = ctx.presence_guarded.clone();
    let saved_places = std::mem::replace(&mut ctx.presence_guarded_places, temp_keys);
    let mut local_bindings = Vec::new();
    invalidate_presence_guarded_places_in_expr(condition, &mut local_bindings, ctx, true);
    let surviving_places = std::mem::replace(&mut ctx.presence_guarded_places, saved_places);
    ctx.presence_guarded = saved_guarded;
    subjects.retain(|subject| match subject {
        PlaceSubject::Place(key) => surviving_places.contains(key),
        PlaceSubject::Name(_) => true,
    });
}

/// Walks non-deferred statements and expressions in `stmts` to invalidate any
/// guarded field places (`presence_guarded_places`, TODO 1222) that a call,
/// method call, functional update, or root-receiver mutation may overwrite.
/// Intentionally does NOT descend into `Expr::Lambda` or `Node::Function`
/// bodies because merely defining a closure/nested function does not execute
/// it yet; calling that binding clears guarded places at the call site.
fn invalidate_presence_guarded_places_in_block(
    stmts: &[Node],
    local_bindings: &mut Vec<String>,
    ctx: &mut FunctionContext,
) {
    let saved_len = local_bindings.len();
    for stmt in stmts {
        if ctx.presence_guarded_places.iter().all(|place| place.is_empty()) {
            break;
        }
        invalidate_presence_guarded_places_in_node(stmt, local_bindings, ctx, true);
    }
    local_bindings.truncate(saved_len);
}

pub(in crate::hir::lower) fn invalidate_presence_guarded_places_in_node(
    node: &Node,
    local_bindings: &mut Vec<String>,
    ctx: &mut FunctionContext,
    walk_bodies: bool,
) {
    match node {
        Node::Let(stmt) => {
            if let Some(value) = &stmt.value {
                invalidate_presence_guarded_places_in_expr(value, local_bindings, ctx, walk_bodies);
            }
            collect_pattern_binding_names(&stmt.pattern, local_bindings);
        }
        Node::Function(func) => {
            // Do not walk the body (declaration does not run it), but record
            // the local name so subsequent calls inside the same block/loop
            // recognize it as a local callee.
            local_bindings.push(func.name.clone());
        }
        Node::Assignment(stmt) => {
            if walk_bodies {
                for target in assignment_target_names(&stmt.target) {
                    match target {
                        PlaceSubject::Name(name) => Lowerer::clear_presence_guarded_place_or_root(name, ctx),
                        PlaceSubject::Place(key) => Lowerer::clear_presence_guarded_place_or_root(&key, ctx),
                    }
                }
            }
            invalidate_presence_guarded_places_in_expr(&stmt.target, local_bindings, ctx, walk_bodies);
            invalidate_presence_guarded_places_in_expr(&stmt.value, local_bindings, ctx, walk_bodies);
        }
        Node::Return(stmt) => {
            if let Some(value) = &stmt.value {
                invalidate_presence_guarded_places_in_expr(value, local_bindings, ctx, walk_bodies);
            }
        }
        Node::If(stmt) => {
            invalidate_presence_guarded_places_in_expr(&stmt.condition, local_bindings, ctx, walk_bodies);
            if walk_bodies {
                let saved_len = local_bindings.len();
                if let Some(pattern) = &stmt.let_pattern {
                    collect_pattern_binding_names(pattern, local_bindings);
                }
                invalidate_presence_guarded_places_in_block(&stmt.then_block.statements, local_bindings, ctx);
                local_bindings.truncate(saved_len);
                for (pattern, condition, block) in &stmt.elif_branches {
                    invalidate_presence_guarded_places_in_expr(condition, local_bindings, ctx, true);
                    let saved_len = local_bindings.len();
                    if let Some(pattern) = pattern {
                        collect_pattern_binding_names(pattern, local_bindings);
                    }
                    invalidate_presence_guarded_places_in_block(&block.statements, local_bindings, ctx);
                    local_bindings.truncate(saved_len);
                }
                if let Some(else_block) = &stmt.else_block {
                    invalidate_presence_guarded_places_in_block(&else_block.statements, local_bindings, ctx);
                }
            }
        }
        Node::Match(stmt) => {
            invalidate_presence_guarded_places_in_expr(&stmt.subject, local_bindings, ctx, walk_bodies);
            if walk_bodies {
                for arm in &stmt.arms {
                    let saved_len = local_bindings.len();
                    collect_pattern_binding_names(&arm.pattern, local_bindings);
                    if let Some(guard) = &arm.guard {
                        invalidate_presence_guarded_places_in_expr(guard, local_bindings, ctx, true);
                    }
                    invalidate_presence_guarded_places_in_block(&arm.body.statements, local_bindings, ctx);
                    local_bindings.truncate(saved_len);
                }
            }
        }
        Node::For(stmt) => {
            invalidate_presence_guarded_places_in_expr(&stmt.iterable, local_bindings, ctx, walk_bodies);
            if walk_bodies {
                let saved_len = local_bindings.len();
                collect_pattern_binding_names(&stmt.pattern, local_bindings);
                invalidate_presence_guarded_places_in_block(&stmt.body.statements, local_bindings, ctx);
                local_bindings.truncate(saved_len);
            }
        }
        Node::While(stmt) => {
            invalidate_presence_guarded_places_in_expr(&stmt.condition, local_bindings, ctx, walk_bodies);
            if walk_bodies {
                let saved_len = local_bindings.len();
                if let Some(pattern) = &stmt.let_pattern {
                    collect_pattern_binding_names(pattern, local_bindings);
                }
                invalidate_presence_guarded_places_in_block(&stmt.body.statements, local_bindings, ctx);
                local_bindings.truncate(saved_len);
            }
        }
        Node::Loop(stmt) => {
            if walk_bodies {
                invalidate_presence_guarded_places_in_block(&stmt.body.statements, local_bindings, ctx);
            }
        }
        Node::Expression(expr) => invalidate_presence_guarded_places_in_expr(expr, local_bindings, ctx, walk_bodies),
        Node::Const(stmt) => invalidate_presence_guarded_places_in_expr(&stmt.value, local_bindings, ctx, walk_bodies),
        Node::Static(stmt) => invalidate_presence_guarded_places_in_expr(&stmt.value, local_bindings, ctx, walk_bodies),
        Node::Guard(stmt) => {
            if let Some(condition) = &stmt.condition {
                invalidate_presence_guarded_places_in_expr(condition, local_bindings, ctx, walk_bodies);
            }
            invalidate_presence_guarded_places_in_expr(&stmt.result, local_bindings, ctx, walk_bodies);
        }
        Node::Assert(ast::AssertStmt { condition, .. })
        | Node::Assume(ast::AssumeStmt { condition, .. })
        | Node::Admit(ast::AdmitStmt { condition, .. }) => {
            invalidate_presence_guarded_places_in_expr(condition, local_bindings, ctx, walk_bodies);
        }
        Node::Context(stmt) => {
            invalidate_presence_guarded_places_in_expr(&stmt.context, local_bindings, ctx, walk_bodies);
            if walk_bodies {
                invalidate_presence_guarded_places_in_block(&stmt.body.statements, local_bindings, ctx);
            }
        }
        Node::With(stmt) => {
            // `with self:` invokes `__enter__`/`__exit__` on the resource.
            if let Some(root) = place_root_name(&stmt.resource) {
                Lowerer::clear_presence_guard_root(root, ctx);
            }
            invalidate_presence_guarded_places_in_expr(&stmt.resource, local_bindings, ctx, walk_bodies);
            if walk_bodies {
                invalidate_presence_guarded_places_in_block(&stmt.body.statements, local_bindings, ctx);
            }
        }
        // Deferred definitions (`Node::Defer`, `Node::ErrDefer`, etc.)
        // do not execute at the point of declaration.
        _ => {}
    }
}

pub(in crate::hir::lower) fn invalidate_presence_guarded_places_in_expr(
    expr: &Expr,
    local_bindings: &mut Vec<String>,
    ctx: &mut FunctionContext,
    walk_bodies: bool,
) {
    match expr {
        Expr::Lambda { .. } => {}
        Expr::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            let is_readonly_option_pred = args.is_empty()
                && matches!(method.as_str(), "is_some" | "is_none")
                && matches!(receiver.as_ref(), Expr::FieldAccess { .. });
            if !is_readonly_option_pred {
                if let Some(root) = place_root_name(receiver) {
                    Lowerer::clear_presence_guard_root(root, ctx);
                }
            }
            invalidate_presence_guarded_places_in_expr(receiver, local_bindings, ctx, walk_bodies);
            for arg in args {
                clear_presence_guard_arg(&arg.value, ctx);
                invalidate_presence_guarded_places_in_expr(&arg.value, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::OptionalMethodCall { receiver, args, .. } => {
            if let Some(root) = place_root_name(receiver) {
                Lowerer::clear_presence_guard_root(root, ctx);
            }
            invalidate_presence_guarded_places_in_expr(receiver, local_bindings, ctx, walk_bodies);
            for arg in args {
                clear_presence_guard_arg(&arg.value, ctx);
                invalidate_presence_guarded_places_in_expr(&arg.value, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::FunctionalUpdate { target, args, .. } => {
            if let Some(root) = place_root_name(target) {
                Lowerer::clear_presence_guard_root(root, ctx);
            }
            invalidate_presence_guarded_places_in_expr(target, local_bindings, ctx, walk_bodies);
            for arg in args {
                clear_presence_guard_arg(&arg.value, ctx);
                invalidate_presence_guarded_places_in_expr(&arg.value, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::Call { callee, args } => {
            let arg_exprs: Vec<&Expr> = args.iter().map(|a| &a.value).collect();
            invalidate_call_like(callee, &arg_exprs, local_bindings, ctx, walk_bodies);
        }
        Expr::Binary {
            op: ast::BinOp::PipeForward,
            left,
            right,
        } => {
            invalidate_call_like(right, &[left.as_ref()], local_bindings, ctx, walk_bodies);
        }
        Expr::Binary { left, right, .. } => {
            invalidate_presence_guarded_places_in_expr(left, local_bindings, ctx, walk_bodies);
            invalidate_presence_guarded_places_in_expr(right, local_bindings, ctx, walk_bodies);
        }
        Expr::Unary { operand, .. }
        | Expr::Cast { expr: operand, .. }
        | Expr::CastOrReturn { expr: operand, .. }
        | Expr::OptionalChain { expr: operand, .. }
        | Expr::FieldAccess { receiver: operand, .. }
        | Expr::TupleIndex { receiver: operand, .. }
        | Expr::Try(operand)
        | Expr::ForceUnwrap(operand)
        | Expr::ExistsCheck(operand)
        | Expr::Await(operand)
        | Expr::ContractOld(operand)
        | Expr::New { expr: operand, .. }
        | Expr::Spread(operand)
        | Expr::DictSpread(operand)
        | Expr::StructSpread(operand)
        | Expr::GenericInst { expr: operand, .. } => {
            invalidate_presence_guarded_places_in_expr(operand, local_bindings, ctx, walk_bodies);
        }
        Expr::Index { receiver, index } => {
            invalidate_presence_guarded_places_in_expr(receiver, local_bindings, ctx, walk_bodies);
            invalidate_presence_guarded_places_in_expr(index, local_bindings, ctx, walk_bodies);
        }
        Expr::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            invalidate_presence_guarded_places_in_expr(condition, local_bindings, ctx, walk_bodies);
            if walk_bodies {
                invalidate_presence_guarded_places_in_expr(then_branch, local_bindings, ctx, true);
                if let Some(else_branch) = else_branch {
                    invalidate_presence_guarded_places_in_expr(else_branch, local_bindings, ctx, true);
                }
            }
        }
        Expr::Match { subject, arms } => {
            invalidate_presence_guarded_places_in_expr(subject, local_bindings, ctx, walk_bodies);
            if walk_bodies {
                for arm in arms {
                    let saved_len = local_bindings.len();
                    collect_pattern_binding_names(&arm.pattern, local_bindings);
                    if let Some(guard) = &arm.guard {
                        invalidate_presence_guarded_places_in_expr(guard, local_bindings, ctx, true);
                    }
                    invalidate_presence_guarded_places_in_block(&arm.body.statements, local_bindings, ctx);
                    local_bindings.truncate(saved_len);
                }
            }
        }
        Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => {
            if walk_bodies {
                invalidate_presence_guarded_places_in_block(nodes, local_bindings, ctx);
            }
        }
        Expr::Tuple(exprs) | Expr::Array(exprs) | Expr::VecLiteral(exprs) => {
            for e in exprs {
                invalidate_presence_guarded_places_in_expr(e, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::Dict(pairs) => {
            for (k, v) in pairs {
                invalidate_presence_guarded_places_in_expr(k, local_bindings, ctx, walk_bodies);
                invalidate_presence_guarded_places_in_expr(v, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::ArrayRepeat { value, count } => {
            invalidate_presence_guarded_places_in_expr(value, local_bindings, ctx, walk_bodies);
            invalidate_presence_guarded_places_in_expr(count, local_bindings, ctx, walk_bodies);
        }
        Expr::StructInit { fields, spread, .. } => {
            for (_, v) in fields {
                invalidate_presence_guarded_places_in_expr(v, local_bindings, ctx, walk_bodies);
            }
            if let Some(spread) = spread {
                invalidate_presence_guarded_places_in_expr(spread, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::LabeledTuple(fields) => {
            for field in fields {
                invalidate_presence_guarded_places_in_expr(&field.value, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::Coalesce { expr: lhs, default: rhs }
        | Expr::UnwrapOr { expr: lhs, default: rhs }
        | Expr::UnwrapOrReturn { expr: lhs, default: rhs }
        | Expr::CastOr { expr: lhs, default: rhs, .. } => {
            invalidate_presence_guarded_places_in_expr(lhs, local_bindings, ctx, walk_bodies);
            invalidate_presence_guarded_places_in_expr(rhs, local_bindings, ctx, walk_bodies);
        }
        Expr::UnwrapElse { expr: lhs, fallback_fn } | Expr::CastElse { expr: lhs, fallback_fn, .. } => {
            invalidate_presence_guarded_places_in_expr(lhs, local_bindings, ctx, walk_bodies);
            invalidate_call_like(fallback_fn, &[], local_bindings, ctx, walk_bodies);
        }
        Expr::FString { parts, .. } => {
            for part in parts {
                match part {
                    ast::FStringPart::Literal(_) => {}
                    ast::FStringPart::Expr(e) | ast::FStringPart::DebugExpr(e) => {
                        invalidate_presence_guarded_places_in_expr(e, local_bindings, ctx, walk_bodies);
                    }
                }
            }
        }
        Expr::I18nTemplate { parts, args, .. } => {
            for part in parts {
                match part {
                    ast::FStringPart::Literal(_) => {}
                    ast::FStringPart::Expr(e) | ast::FStringPart::DebugExpr(e) => {
                        invalidate_presence_guarded_places_in_expr(e, local_bindings, ctx, walk_bodies);
                    }
                }
            }
            for (_, e) in args {
                invalidate_presence_guarded_places_in_expr(e, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::Slice {
            receiver,
            start,
            end,
            step,
        } => {
            invalidate_presence_guarded_places_in_expr(receiver, local_bindings, ctx, walk_bodies);
            for part in [start, end, step].into_iter().flatten() {
                invalidate_presence_guarded_places_in_expr(part, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::Range { start, end, .. } => {
            if let Some(start) = start {
                invalidate_presence_guarded_places_in_expr(start, local_bindings, ctx, walk_bodies);
            }
            if let Some(end) = end {
                invalidate_presence_guarded_places_in_expr(end, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::ListComprehension {
            expr,
            iterable,
            condition,
            ..
        } => {
            invalidate_presence_guarded_places_in_expr(iterable, local_bindings, ctx, walk_bodies);
            if let Some(condition) = condition {
                invalidate_presence_guarded_places_in_expr(condition, local_bindings, ctx, walk_bodies);
            }
            invalidate_presence_guarded_places_in_expr(expr, local_bindings, ctx, walk_bodies);
        }
        Expr::DictComprehension {
            key,
            value,
            iterable,
            condition,
            ..
        } => {
            invalidate_presence_guarded_places_in_expr(iterable, local_bindings, ctx, walk_bodies);
            if let Some(condition) = condition {
                invalidate_presence_guarded_places_in_expr(condition, local_bindings, ctx, walk_bodies);
            }
            invalidate_presence_guarded_places_in_expr(key, local_bindings, ctx, walk_bodies);
            invalidate_presence_guarded_places_in_expr(value, local_bindings, ctx, walk_bodies);
        }
        Expr::Yield(value) => {
            if let Some(value) = value {
                invalidate_presence_guarded_places_in_expr(value, local_bindings, ctx, walk_bodies);
            }
        }
        Expr::Spawn(operand) => {
            Lowerer::clear_all_presence_guard_places(ctx);
            invalidate_presence_guarded_places_in_expr(operand, local_bindings, ctx, walk_bodies);
        }
        Expr::Go { args, .. } => {
            Lowerer::clear_all_presence_guard_places(ctx);
            for arg in args {
                invalidate_presence_guarded_places_in_expr(arg, local_bindings, ctx, walk_bodies);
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
            invalidate_presence_guarded_places_in_expr(kernel, local_bindings, ctx, walk_bodies);
            invalidate_presence_guarded_places_in_expr(grid, local_bindings, ctx, walk_bodies);
            invalidate_presence_guarded_places_in_expr(block, local_bindings, ctx, walk_bodies);
            if let Some(s) = stream {
                invalidate_presence_guarded_places_in_expr(s, local_bindings, ctx, walk_bodies);
            }
            if let Some(sh) = shared {
                invalidate_presence_guarded_places_in_expr(sh, local_bindings, ctx, walk_bodies);
            }
            for arg in args {
                invalidate_presence_guarded_places_in_expr(&arg.value, local_bindings, ctx, walk_bodies);
            }
        }
        _ => {}
    }
}

/// True when the value of a statement list -- its last statement, looking
/// through a tail `if`/`elif`/`else` or `match` -- is the bare name itself.
/// Such a block hands the Option on to whatever joins it (`if x.?: x else:
/// other()` as a match-arm or `val` value), so the name is still an Option
/// view there.
fn tail_value_is_name(stmts: &[Node], is_name: &dyn Fn(&Expr) -> bool, slotted: &std::collections::HashSet<usize>) -> bool {
    match stmts.last() {
        // A tail that is the function's typed non-optional return value
        // (`Lowerer::fn_tail_value_names`) is a slot write, not an Option use.
        Some(node @ Node::Expression(expr)) => is_name(expr) && !slotted.contains(&(node as *const Node as usize)),
        Some(Node::If(stmt)) => {
            tail_value_is_name(&stmt.then_block.statements, is_name, slotted)
                || stmt
                    .elif_branches
                    .iter()
                    .any(|(_, _, block)| tail_value_is_name(&block.statements, is_name, slotted))
                || stmt
                    .else_block
                    .as_ref()
                    .is_some_and(|block| tail_value_is_name(&block.statements, is_name, slotted))
        }
        Some(Node::Match(stmt)) => stmt
            .arms
            .iter()
            .any(|arm| tail_value_is_name(&arm.body.statements, is_name, slotted)),
        _ => false,
    }
}

/// Collects the addresses of the bare-name expression statements that are the
/// value of `stmts` -- its last statement, through a tail `if`/`elif`/`else`
/// or `match`. See `Lowerer::fn_tail_value_names`.
pub(super) fn collect_tail_value_names(stmts: &[Node], out: &mut std::collections::HashSet<usize>) {
    collect_tail_exprs_where(stmts, &|expr| matches!(expr, Expr::Identifier(_)), out);
}

/// The same for `a.last()` as the value of a `-> T?` function, also in an arm of
/// an `if` or `match` expression.
pub(super) fn collect_tail_accessor_values(stmts: &[Node], out: &mut std::collections::HashSet<usize>) {
    let wanted = |expr: &Expr| matches!(expr, Expr::MethodCall { .. } | Expr::If { .. } | Expr::Match { .. } | Expr::DoBlock(_));
    collect_tail_exprs_where(stmts, &wanted, out);
}

/// Collects the addresses of every expression statement that is the value of
/// `stmts`, through a tail `if`/`elif`/`else` or `match`. See
/// `Lowerer::fn_generic_return_tails`.
pub(super) fn collect_tail_value_exprs(stmts: &[Node], out: &mut std::collections::HashSet<usize>) {
    collect_tail_exprs_where(stmts, &|_| true, out);
}

fn collect_tail_exprs_where(stmts: &[Node], wanted: &dyn Fn(&Expr) -> bool, out: &mut std::collections::HashSet<usize>) {
    match stmts.last() {
        Some(node @ Node::Expression(expr)) if wanted(expr) => {
            out.insert(node as *const Node as usize);
        }
        Some(Node::If(stmt)) => {
            collect_tail_exprs_where(&stmt.then_block.statements, wanted, out);
            for (_, _, block) in &stmt.elif_branches {
                collect_tail_exprs_where(&block.statements, wanted, out);
            }
            if let Some(block) = &stmt.else_block {
                collect_tail_exprs_where(&block.statements, wanted, out);
            }
        }
        Some(Node::Match(stmt)) => {
            for arm in &stmt.arms {
                collect_tail_exprs_where(&arm.body.statements, wanted, out);
            }
        }
        _ => {}
    }
}

pub(super) fn keeps_option_receiver(method: &str) -> bool {
    matches!(
        method,
        "is_some" | "is_none" | "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "unwrap_or_default"
            | "map" | "and_then" | "or_else" | "or" | "ok_or" | "filter" | "flat_map" | "flatten" | "take" | "replace"
            | "is_ok" | "is_err" | "unwrap_err" | "get_or_insert"
    )
}

/// True when any later statement still uses `name` -- or a bare alias of it
/// (`val a = name`, transitively), which inherits the narrowed type -- as an
/// Option or assigns it, so narrowing to the payload would change that
/// statement's meaning. The tail's own value counts as such a use: narrowing
/// `x` in `if x.?: x else: other()` typed the join as the payload while the
/// sibling arm still produced `T?`
/// (doc/08_tracking/bug/seed_presence_guard_narrows_block_tail_value_2026-12-11.md).
fn tail_keeps_optional_view(name: &str, tail: &[Node], slotted: &std::collections::HashSet<usize>) -> bool {
    let names = std::cell::RefCell::new(vec![name.to_string()]);
    loop {
        let before = names.borrow().len();
        let alias_probe = |node: &Node| {
            if let Node::Let(stmt) = node {
                if let (Pattern::Identifier(alias) | Pattern::MutIdentifier(alias), Some(Expr::Identifier(source))) =
                    (&stmt.pattern, &stmt.value)
                {
                    let mut names = names.borrow_mut();
                    if names.contains(source) && !names.contains(alias) {
                        names.push(alias.clone());
                    }
                }
            }
            false
        };
        let probe = super::module_lowering::AstProbe { expr: &|_| false, node: &alias_probe };
        tail.iter().for_each(|node| {
            super::module_lowering::node_any(node, &probe);
        });
        if names.borrow().len() == before {
            break;
        }
    }
    let names = names.into_inner();
    let is_name = |expr: &Expr| matches!(expr, Expr::Identifier(n) if names.iter().any(|known| known == n));
    let expr_probe = |expr: &Expr| match expr {
        Expr::MethodCall { receiver, method, .. } => is_name(receiver) && keeps_option_receiver(method),
        Expr::OptionalMethodCall { receiver, .. } => is_name(receiver),
        Expr::ExistsCheck(inner) | Expr::Try(inner) | Expr::ForceUnwrap(inner) => is_name(inner),
        Expr::OptionalChain { expr, .. }
        | Expr::Coalesce { expr, .. }
        | Expr::UnwrapOr { expr, .. }
        | Expr::UnwrapElse { expr, .. }
        | Expr::UnwrapOrReturn { expr, .. }
        | Expr::Cast { expr, .. }
        | Expr::CastOr { expr, .. }
        | Expr::CastElse { expr, .. }
        | Expr::CastOrReturn { expr, .. } => is_name(expr),
        Expr::Match { subject, .. } => is_name(subject),
        Expr::Binary { op, left, right } => {
            matches!(op, ast::BinOp::Eq | ast::BinOp::NotEq | ast::BinOp::Is) && (is_name(left) || is_name(right))
        }
        _ => false,
    };
    let pattern_on_name = |condition: &Expr| match condition {
        Expr::ExistsCheck(inner) => is_name(inner),
        other => is_name(other),
    };
    let node_probe = |node: &Node| match node {
        Node::Assignment(stmt) => assignment_target_names(&stmt.target).into_iter().any(|target| {
            let target = match target {
                PlaceSubject::Name(name) => name.to_string(),
                PlaceSubject::Place(key) => key,
            };
            names.iter().any(|known| *known == target)
        }),
        Node::If(stmt) => {
            (stmt.let_pattern.is_some() && pattern_on_name(&stmt.condition))
                || stmt
                    .elif_branches
                    .iter()
                    .any(|(pattern, condition, _)| pattern.is_some() && pattern_on_name(condition))
        }
        Node::While(stmt) => stmt.let_pattern.is_some() && pattern_on_name(&stmt.condition),
        Node::Match(stmt) => is_name(&stmt.subject),
        _ => false,
    };
    if tail_value_is_name(tail, &is_name, slotted) {
        return true;
    }
    let probe = super::module_lowering::AstProbe { expr: &expr_probe, node: &node_probe };
    tail.iter().any(|node| super::module_lowering::node_any(node, &probe))
}

/// `val x = <place>.pop()` (also `first`, `last`): how the binding takes the
/// absent value of an empty array (decision 21).
pub(crate) enum AccessorBinding<'a> {
    /// A place of type `T`: an empty array stops the program at the binding.
    MustExist { receiver: &'a Expr, method: &'a str },
    /// A test form names `x` later in its scope: `x` is `T?`. The addresses of
    /// the identifiers in those tests.
    Tested(Vec<usize>),
}

/// Query interface for whether a syntactic slot accepts an optional
/// (`T?` / `Option<T>`). Shared by HIR lowering and the tree-walk interpreter
/// so Decision 21's optional-place rule agrees across every engine.
pub(crate) trait OptionalPlaceOracle {
    fn return_is_optional(&self) -> bool;
    fn call_param_is_optional(&self, callee: &Expr, arg_idx: usize, arg_name: Option<&str>) -> bool;
    fn method_arg_is_optional(&self, receiver: &Expr, method: &str, arg_idx: usize, arg_name: Option<&str>) -> bool;
    fn struct_field_is_optional(&self, struct_name: &str, field_name: &str) -> bool;
    fn assign_target_is_optional(&self, target: &Expr) -> bool;
    fn assign_target_is_plain_non_optional(&self, target: &Expr) -> bool;
}

pub(crate) fn is_optional_ast_type(ty: &ast::Type) -> bool {
    matches!(ty, ast::Type::Optional(_))
        || matches!(ty, ast::Type::Generic { name, args } if name == "Option" && args.len() == 1)
}

pub(crate) fn collection_element_is_optional_ast_type(ty: &ast::Type) -> bool {
    match ty {
        ast::Type::Array { element, .. } => is_optional_ast_type(element),
        ast::Type::Generic { name, args } if matches!(name.as_str(), "Dict" | "HashMap") && args.len() == 2 => {
            is_optional_ast_type(&args[1])
        }
        ast::Type::Generic { name, args }
            if matches!(name.as_str(), "List" | "Array" | "Vec") && args.len() == 1 =>
        {
            is_optional_ast_type(&args[0])
        }
        _ => false,
    }
}

/// `None` when the statement is no such binding, or its annotation is `T?`
/// or `any`. `tail` is the rest of the block. An annotation always wins.
/// ponytail: a receiver that is no plain place (`f().pop()`) is not checked,
/// because the check reads the receiver once more; lift it with a temporary.
pub(crate) fn accessor_binding<'a>(node: &'a Node, tail: &[Node]) -> Option<AccessorBinding<'a>> {
    accessor_binding_with_oracle(node, &[], tail, false, None)
}

/// Like `accessor_binding`, additionally checking whether every use of the
/// bound name in `tail` flows exclusively into optional (`T?` / `Option<T>`)
/// places (Decision 21 addition:
/// `seed_first_of_named_array_stops_before_optional_place_2026-12-24`).
pub(crate) fn accessor_binding_with_oracle<'a>(
    node: &'a Node,
    prefix: &[Node],
    tail: &[Node],
    tail_is_return: bool,
    oracle: Option<&dyn OptionalPlaceOracle>,
) -> Option<AccessorBinding<'a>> {
    if let Node::Assignment(stmt) = node {
        if stmt.op != ast::AssignOp::Assign {
            return None;
        }
        let Expr::MethodCall {
            receiver, method, args, ..
        } = &stmt.value
        else {
            return None;
        };
        if !args.is_empty() || !matches!(method.as_str(), "pop" | "first" | "last") {
            return None;
        }
        if !matches!(&stmt.target, Expr::Identifier(_) | Expr::FieldAccess { .. }) {
            return None;
        }
        if !is_plain_place(receiver) {
            return None;
        }
        if let Some(oracle) = oracle {
            if !oracle.assign_target_is_plain_non_optional(&stmt.target) {
                return None;
            }
        }
        return Some(AccessorBinding::MustExist {
            receiver: receiver.as_ref(),
            method: method.as_str(),
        });
    }
    let Node::Let(stmt) = node else { return None };
    let Some(Expr::MethodCall { receiver, method, args, .. }) = &stmt.value else { return None };
    if !args.is_empty() || !matches!(method.as_str(), "pop" | "first" | "last") {
        return None;
    }
    let (pattern, annotation) = match &stmt.pattern {
        Pattern::Typed { pattern, ty } => (pattern.as_ref(), Some(ty)),
        other => (other, stmt.ty.as_ref()),
    };
    let (Pattern::Identifier(name) | Pattern::MutIdentifier(name)) = pattern else { return None };
    match annotation {
        Some(ast::Type::Optional(_)) => return None,
        Some(ast::Type::Simple(name)) if matches!(name.as_str(), "any" | "Any") => return None,
        Some(ast::Type::Generic { name, .. }) if name == "Option" => return None,
        Some(_) => {}
        None => {
            let tests = presence_tests(name, tail);
            if !tests.is_empty() {
                return Some(AccessorBinding::Tested(tests));
            }
            if let Some(oracle) = oracle {
                let opt_reads = optional_place_uses(name, prefix, tail, tail_is_return, oracle);
                if !opt_reads.is_empty() {
                    return Some(AccessorBinding::Tested(opt_reads));
                }
            }
        }
    }
    is_plain_place(receiver).then_some(AccessorBinding::MustExist {
        receiver: receiver.as_ref(),
        method: method.as_str(),
    })
}

fn let_binding_name_and_type<'a>(stmt: &'a ast::LetStmt) -> (Option<&'a str>, Option<&'a ast::Type>) {
    let (pattern, annotation) = match &stmt.pattern {
        Pattern::Typed { pattern, ty } => (pattern.as_ref(), Some(ty)),
        other => (other, stmt.ty.as_ref()),
    };
    let name = match pattern {
        Pattern::Identifier(n) | Pattern::MutIdentifier(n) => Some(n.as_str()),
        _ => None,
    };
    (name, annotation)
}

/// Returns the identifier addresses of `name` in `tail` iff `name` is used at
/// least once in `tail` and EVERY use flows directly into a `T?` / `Option<T>`
/// place (return/tail, call/method/struct/enum arg, typed `let`, assignment,
/// array element, push/append/insert, or dict/array index store).
fn optional_place_uses(
    name: &str,
    prefix: &[Node],
    tail: &[Node],
    tail_is_return: bool,
    oracle: &dyn OptionalPlaceOracle,
) -> Vec<usize> {
    struct Walker<'a> {
        name: &'a str,
        oracle: &'a dyn OptionalPlaceOracle,
        local_types: std::collections::HashMap<&'a str, &'a ast::Type>,
        in_lambda: bool,
        optional_reads: Vec<usize>,
        non_optional_use: bool,
    }

    impl<'a> Walker<'a> {
        fn local_target_is_optional(&self, target: &Expr) -> bool {
            match target {
                Expr::Identifier(n) => self.local_types.get(n.as_str()).is_some_and(|t| is_optional_ast_type(t)),
                Expr::Index { receiver, .. } => match receiver.as_ref() {
                    Expr::Identifier(n) => self
                        .local_types
                        .get(n.as_str())
                        .is_some_and(|t| collection_element_is_optional_ast_type(t)),
                    _ => false,
                },
                _ => false,
            }
        }

        fn visit_expr_in_slot(&mut self, expr: &'a Expr, slot_is_opt: bool, elem_slot_is_opt: bool) {
            if self.non_optional_use {
                return;
            }
            if slot_is_opt && matches!(expr, Expr::Identifier(n) if n == self.name) {
                self.optional_reads.push(expr as *const Expr as usize);
                return;
            }
            if elem_slot_is_opt {
                if let Expr::Array(items) = expr {
                    for item in items {
                        self.visit_expr_in_slot(item, true, false);
                    }
                    return;
                }
            }
            if slot_is_opt {
                if let Expr::If {
                    condition,
                    then_branch,
                    else_branch,
                    ..
                } = expr
                {
                    self.visit_expr(condition);
                    self.visit_expr_in_slot(then_branch, true, false);
                    if let Some(el) = else_branch {
                        self.visit_expr_in_slot(el, true, false);
                    }
                    return;
                }
            }
            self.visit_expr(expr);
        }

        fn visit_expr(&mut self, expr: &'a Expr) {
            if self.non_optional_use {
                return;
            }
            match expr {
                Expr::Identifier(n) if n == self.name => {
                    self.non_optional_use = true;
                }
                Expr::Call { callee, args } => {
                    self.visit_expr(callee);
                    for (i, arg) in args.iter().enumerate() {
                        let opt = self.oracle.call_param_is_optional(callee, i, arg.name.as_deref());
                        self.visit_expr_in_slot(&arg.value, opt, false);
                    }
                }
                Expr::MethodCall {
                    receiver, method, args, ..
                } => {
                    self.visit_expr(receiver);
                    for (i, arg) in args.iter().enumerate() {
                        let mut opt = self
                            .oracle
                            .method_arg_is_optional(receiver, method, i, arg.name.as_deref());
                        if !opt
                            && matches!(
                                (method.as_str(), i, args.len()),
                                ("push" | "append", 0, 1) | ("insert", 1, 2)
                            )
                        {
                            if let Expr::Identifier(recv_name) = receiver.as_ref() {
                                if self
                                    .local_types
                                    .get(recv_name.as_str())
                                    .is_some_and(|t| collection_element_is_optional_ast_type(t))
                                {
                                    opt = true;
                                }
                            }
                        }
                        self.visit_expr_in_slot(&arg.value, opt, false);
                    }
                }
                Expr::StructInit { name: sname, fields, spread } => {
                    for (fname, fval) in fields {
                        let opt = self.oracle.struct_field_is_optional(sname, fname);
                        self.visit_expr_in_slot(fval, opt, false);
                    }
                    if let Some(sp) = spread {
                        self.visit_expr(sp);
                    }
                }
                Expr::Binary { left, right, .. } => {
                    self.visit_expr(left);
                    self.visit_expr(right);
                }
                Expr::Unary { operand, .. }
                | Expr::Try(operand)
                | Expr::ForceUnwrap(operand)
                | Expr::ExistsCheck(operand)
                | Expr::Await(operand)
                | Expr::Yield(Some(operand))
                | Expr::Spawn(operand)
                | Expr::Spread(operand)
                | Expr::Cast { expr: operand, .. }
                | Expr::FieldAccess { receiver: operand, .. }
                | Expr::TupleIndex { receiver: operand, .. }
                | Expr::OptionalChain { expr: operand, .. }
                | Expr::GenericInst { expr: operand, .. } => {
                    self.visit_expr(operand);
                }
                Expr::Index { receiver, index } => {
                    self.visit_expr(receiver);
                    self.visit_expr(index);
                }
                Expr::Slice {
                    receiver,
                    start,
                    end,
                    step,
                } => {
                    self.visit_expr(receiver);
                    if let Some(e) = start {
                        self.visit_expr(e);
                    }
                    if let Some(e) = end {
                        self.visit_expr(e);
                    }
                    if let Some(e) = step {
                        self.visit_expr(e);
                    }
                }
                Expr::Array(items) | Expr::Tuple(items) => {
                    for item in items {
                        self.visit_expr(item);
                    }
                }
                Expr::ArrayRepeat { value, count } => {
                    self.visit_expr(value);
                    self.visit_expr(count);
                }
                Expr::Dict(entries) => {
                    for (k, v) in entries {
                        self.visit_expr(k);
                        self.visit_expr(v);
                    }
                }
                Expr::FString { parts, .. } => {
                    for part in parts {
                        if let ast::FStringPart::Expr(e) | ast::FStringPart::DebugExpr(e) = part {
                            self.visit_expr(e);
                        }
                    }
                }
                Expr::Coalesce { expr, default }
                | Expr::UnwrapOr { expr, default }
                | Expr::UnwrapElse { expr, fallback_fn: default }
                | Expr::UnwrapOrReturn { expr, default } => {
                    self.visit_expr(expr);
                    self.visit_expr(default);
                }
                Expr::OptionalMethodCall { receiver, args, .. } => {
                    self.visit_expr(receiver);
                    for a in args {
                        self.visit_expr(&a.value);
                    }
                }
                Expr::If {
                    condition,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    self.visit_expr(condition);
                    self.visit_expr(then_branch);
                    if let Some(el) = else_branch {
                        self.visit_expr(el);
                    }
                }
                Expr::Match { subject, arms } => {
                    self.visit_expr(subject);
                    for arm in arms {
                        if let Some(g) = &arm.guard {
                            self.visit_expr(g);
                        }
                        self.visit_scoped_nodes(&arm.body.statements, false);
                    }
                }
                Expr::DoBlock(nodes) => self.visit_scoped_nodes(nodes, false),
                Expr::Lambda { params, body, .. } => {
                    for default in params.iter().filter_map(|p| p.default.as_ref()) {
                        self.visit_expr(default);
                    }
                    if !params.iter().any(|p| p.name == self.name) {
                        let prev_in_lambda = self.in_lambda;
                        let saved_locals = self.local_types.clone();
                        for p in params {
                            if let Some(ty) = &p.ty {
                                self.local_types.insert(p.name.as_str(), ty);
                            } else {
                                self.local_types.remove(p.name.as_str());
                            }
                        }
                        self.in_lambda = true;
                        self.visit_expr(body);
                        self.in_lambda = prev_in_lambda;
                        self.local_types = saved_locals;
                    }
                }
                Expr::Range { start, end, .. } => {
                    if let Some(e) = start {
                        self.visit_expr(e);
                    }
                    if let Some(e) = end {
                        self.visit_expr(e);
                    }
                }
                _ => {
                    // Fallback: if any nested expression mentions `name` in an
                    // unhandled variant, treat it conservatively as non-optional.
                    let mentions = std::cell::Cell::new(false);
                    let expr_probe = |e: &Expr| {
                        if matches!(e, Expr::Identifier(n) if n == self.name) {
                            mentions.set(true);
                            return true;
                        }
                        false
                    };
                    let node_probe = |_: &Node| false;
                    let probe = super::module_lowering::AstProbe {
                        expr: &expr_probe,
                        node: &node_probe,
                    };
                    super::module_lowering::expr_any(expr, &probe);
                    if mentions.get() {
                        self.non_optional_use = true;
                    }
                }
            }
        }

        fn visit_scoped_nodes(&mut self, nodes: &'a [Node], tail_is_return: bool) {
            let saved = self.local_types.clone();
            self.visit_nodes(nodes, tail_is_return);
            self.local_types = saved;
        }

        fn visit_nodes(&mut self, nodes: &'a [Node], tail_is_return: bool) {
            let last_idx = nodes.len().saturating_sub(1);
            for (idx, node) in nodes.iter().enumerate() {
                if self.non_optional_use {
                    return;
                }
                let is_tail = tail_is_return && idx == last_idx;
                match node {
                    Node::Let(stmt) => {
                        let (binding_name, ty) = let_binding_name_and_type(stmt);
                        let slot_opt = ty.is_some_and(is_optional_ast_type);
                        let elem_opt = ty.is_some_and(collection_element_is_optional_ast_type);
                        if let Some(val) = &stmt.value {
                            self.visit_expr_in_slot(val, slot_opt, elem_opt);
                        }
                        if let Some(bn) = binding_name {
                            if let Some(t) = ty {
                                self.local_types.insert(bn, t);
                            } else {
                                self.local_types.remove(bn);
                            }
                        }
                        if binding_name == Some(self.name) {
                            return;
                        }
                    }
                    Node::Assignment(stmt) => {
                        let opt = matches!(stmt.op, ast::AssignOp::Assign)
                            && (self.oracle.assign_target_is_optional(&stmt.target)
                                || self.local_target_is_optional(&stmt.target));
                        self.visit_expr(&stmt.target);
                        self.visit_expr_in_slot(&stmt.value, opt, false);
                    }
                    Node::Return(ret) => {
                        // A `return` inside a closure returns from the closure,
                        // never from the enclosing function.
                        let ret_opt = !self.in_lambda && self.oracle.return_is_optional();
                        if let Some(val) = &ret.value {
                            self.visit_expr_in_slot(val, ret_opt, false);
                        }
                    }
                    Node::Expression(expr) => {
                        self.visit_expr_in_slot(
                            expr,
                            !self.in_lambda && is_tail && self.oracle.return_is_optional(),
                            false,
                        );
                    }
                    Node::If(if_stmt) => {
                        self.visit_expr(&if_stmt.condition);
                        self.visit_scoped_nodes(&if_stmt.then_block.statements, is_tail);
                        for (_, cond, block) in &if_stmt.elif_branches {
                            self.visit_expr(cond);
                            self.visit_scoped_nodes(&block.statements, is_tail);
                        }
                        if let Some(el) = &if_stmt.else_block {
                            self.visit_scoped_nodes(&el.statements, is_tail);
                        }
                    }
                    Node::Match(m) => {
                        self.visit_expr(&m.subject);
                        for arm in &m.arms {
                            if let Some(g) = &arm.guard {
                                self.visit_expr(g);
                            }
                            self.visit_scoped_nodes(&arm.body.statements, is_tail);
                        }
                    }
                    Node::While(w) => {
                        self.visit_expr(&w.condition);
                        self.visit_scoped_nodes(&w.body.statements, false);
                    }
                    Node::For(f) => {
                        self.visit_expr(&f.iterable);
                        self.visit_scoped_nodes(&f.body.statements, false);
                    }
                    Node::Loop(l) => {
                        self.visit_scoped_nodes(&l.body.statements, false);
                    }
                    other => {
                        let mentions = std::cell::Cell::new(false);
                        let expr_probe = |e: &Expr| {
                            if matches!(e, Expr::Identifier(n) if n == self.name) {
                                mentions.set(true);
                                return true;
                            }
                            false
                        };
                        let node_probe = |_: &Node| false;
                        let probe = super::module_lowering::AstProbe {
                            expr: &expr_probe,
                            node: &node_probe,
                        };
                        super::module_lowering::node_any(other, &probe);
                        if mentions.get() {
                            self.non_optional_use = true;
                        }
                    }
                }
            }
        }
    }

    let mut local_types = std::collections::HashMap::new();
    for node in prefix {
        if let Node::Let(stmt) = node {
            let (bn, ty) = let_binding_name_and_type(stmt);
            if let Some(bn) = bn {
                if let Some(t) = ty {
                    local_types.insert(bn, t);
                } else {
                    local_types.remove(bn);
                }
            }
        }
    }
    let mut walker = Walker {
        name,
        oracle,
        local_types,
        in_lambda: false,
        optional_reads: Vec::new(),
        non_optional_use: false,
    };
    walker.visit_nodes(tail, tail_is_return);
    if walker.non_optional_use {
        Vec::new()
    } else {
        walker.optional_reads
    }
}

struct HirOptionalPlaceOracle<'a> {
    lowerer: &'a Lowerer,
    ctx: &'a FunctionContext,
}

impl<'a> HirOptionalPlaceOracle<'a> {
    fn resolve_ast_place_type(&self, expr: &Expr) -> Option<TypeId> {
        match expr {
            Expr::Identifier(name) => self.ctx.lookup(name).map(|idx| self.ctx.locals[idx].ty),
            Expr::FieldAccess { receiver, field } => {
                let mut recv_ty = self.resolve_ast_place_type(receiver)?;
                if let Some(HirType::Pointer { inner, .. }) = self.lowerer.module.types.get(recv_ty) {
                    recv_ty = *inner;
                }
                match self.lowerer.module.types.get(recv_ty) {
                    Some(HirType::Struct { fields, .. }) => {
                        fields.iter().find(|(n, _)| n == field).map(|(_, ty)| *ty)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn enum_variant_arg_is_optional(&self, enum_name: &str, variant_name: &str, arg_idx: usize) -> bool {
        let Some(ty_id) = self.lowerer.module.types.lookup(enum_name) else {
            return false;
        };
        let Some(HirType::Enum { variants, .. }) = self.lowerer.module.types.get(ty_id) else {
            return false;
        };
        variants
            .iter()
            .find(|(v, _)| v == variant_name)
            .and_then(|(_, payload)| payload.as_ref()?.get(arg_idx))
            .is_some_and(|ty| self.lowerer.is_optional_source_type(*ty))
    }

    fn slot_index(names: Option<&Vec<String>>, arg_idx: usize, arg_name: Option<&str>) -> Option<usize> {
        match arg_name {
            Some(an) => names?.iter().position(|n| n == an),
            None => Some(arg_idx),
        }
    }

    fn method_key_param_is_optional(&self, key: &str, arg_idx: usize, arg_name: Option<&str>) -> bool {
        let Some(slot) = Self::slot_index(self.lowerer.method_param_names.get(key), arg_idx, arg_name) else {
            return false;
        };
        self.lowerer
            .method_param_optional_slots
            .get(key)
            .and_then(|row| row.get(slot))
            .copied()
            .unwrap_or(false)
    }
}

impl OptionalPlaceOracle for HirOptionalPlaceOracle<'_> {
    fn return_is_optional(&self) -> bool {
        self.lowerer.is_optional_source_type(self.ctx.return_type)
    }

    fn struct_field_is_optional(&self, struct_name: &str, field_name: &str) -> bool {
        let Some(ty_id) = self.lowerer.module.types.lookup(struct_name) else {
            return false;
        };
        match self.lowerer.module.types.get(ty_id) {
            Some(HirType::Struct { fields, .. }) => fields
                .iter()
                .find(|(n, _)| n == field_name)
                .is_some_and(|(_, ty)| self.lowerer.is_optional_source_type(*ty)),
            _ => false,
        }
    }

    fn call_param_is_optional(&self, callee: &Expr, arg_idx: usize, arg_name: Option<&str>) -> bool {
        match callee {
            Expr::Identifier(name) => {
                if let Some(slot) = Self::slot_index(self.lowerer.fn_param_names.get(name), arg_idx, arg_name) {
                    if self
                        .lowerer
                        .fn_param_optional_slots
                        .get(name)
                        .and_then(|row| row.get(slot))
                        .copied()
                        .unwrap_or(false)
                    {
                        return true;
                    }
                    if let Some(&fn_ty) = self.lowerer.globals.get(name) {
                        if let Some(HirType::Function { params, .. }) = self.lowerer.module.types.get(fn_ty) {
                            if params.get(slot).is_some_and(|ty| self.lowerer.is_optional_source_type(*ty)) {
                                return true;
                            }
                        }
                    }
                }
                if let Some(ty_id) = self.lowerer.module.types.lookup(name) {
                    if let Some(HirType::Struct { fields, .. }) = self.lowerer.module.types.get(ty_id) {
                        let field_ty = match arg_name {
                            Some(an) => fields.iter().find(|(n, _)| n == an).map(|(_, ty)| *ty),
                            None => fields.get(arg_idx).map(|(_, ty)| *ty),
                        };
                        if field_ty.is_some_and(|ty| self.lowerer.is_optional_source_type(ty)) {
                            return true;
                        }
                    }
                }
                false
            }
            Expr::FieldAccess { receiver, field } => {
                if let Expr::Identifier(owner) = receiver.as_ref() {
                    if self.enum_variant_arg_is_optional(owner, field, arg_idx) {
                        return true;
                    }
                    let key = format!("{owner}.{field}");
                    if self.method_key_param_is_optional(&key, arg_idx, arg_name) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn method_arg_is_optional(&self, receiver: &Expr, method: &str, arg_idx: usize, arg_name: Option<&str>) -> bool {
        if let Expr::Identifier(owner) = receiver {
            if self.enum_variant_arg_is_optional(owner, method, arg_idx) {
                return true;
            }
        }
        if matches!((method, arg_idx), ("push" | "append", 0) | ("insert", 1)) {
            if let Some(ty) = self.resolve_ast_place_type(receiver) {
                if let Some(HirType::Array { element, .. }) = self.lowerer.module.types.get(ty) {
                    if self.lowerer.is_optional_source_type(*element) {
                        return true;
                    }
                }
            }
        }
        let owner_name: Option<String> = match receiver {
            Expr::Identifier(n) if self.ctx.lookup(n).is_none() => Some(n.clone()),
            _ => self.resolve_ast_place_type(receiver).and_then(|mut ty| {
                if let Some(HirType::Pointer { inner, .. }) = self.lowerer.module.types.get(ty) {
                    ty = *inner;
                }
                match self.lowerer.module.types.get(ty) {
                    Some(HirType::Struct { name, .. } | HirType::Enum { name, .. }) => {
                        Some(name.rsplit('.').next().unwrap_or(name).to_string())
                    }
                    _ => None,
                }
            }),
        };
        if let Some(owner) = owner_name {
            let key = format!("{owner}.{method}");
            if self.method_key_param_is_optional(&key, arg_idx, arg_name) {
                return true;
            }
        }
        false
    }

    fn assign_target_is_optional(&self, target: &Expr) -> bool {
        match target {
            Expr::Identifier(_) | Expr::FieldAccess { .. } => self
                .resolve_ast_place_type(target)
                .is_some_and(|ty| self.lowerer.is_optional_source_type(ty)),
            Expr::Index { receiver, .. } => self.resolve_ast_place_type(receiver).is_some_and(|ty| {
                match self.lowerer.module.types.get(ty) {
                    Some(HirType::Array { element, .. }) => self.lowerer.is_optional_source_type(*element),
                    Some(HirType::Dict { value, .. }) => self.lowerer.is_optional_source_type(*value),
                    _ => false,
                }
            }),
            _ => false,
        }
    }

    fn assign_target_is_plain_non_optional(&self, target: &Expr) -> bool {
        match target {
            Expr::Identifier(_) | Expr::FieldAccess { .. } => self
                .resolve_ast_place_type(target)
                .is_some_and(|ty| {
                    !self.lowerer.is_optional_source_type(ty)
                        && !matches!(
                            self.lowerer.module.types.get(ty),
                            None | Some(HirType::Any) | Some(HirType::Nil) | Some(HirType::Void)
                        )
                }),
            _ => false,
        }
    }
}

/// A place that can be read twice: a name, its fields, an index by a name or
/// a literal, or a slice of such a place with plain bounds.
fn is_plain_place(expr: &Expr) -> bool {
    match expr {
        Expr::Identifier(_) => true,
        Expr::FieldAccess { receiver, .. } => is_plain_place(receiver),
        Expr::Index { receiver, index } => {
            is_plain_place(receiver)
                && (matches!(index.as_ref(), Expr::Integer(_))
                    || is_plain_place(index)
                    || is_plain_range(index))
        }
        Expr::Slice {
            receiver,
            start,
            end,
            step,
        } => {
            is_plain_place(receiver)
                && start.as_deref().map_or(true, is_plain_bound)
                && end.as_deref().map_or(true, is_plain_bound)
                && step.as_deref().map_or(true, is_plain_bound)
        }
        _ => false,
    }
}

fn is_plain_range(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Range { start, end, .. }
            if start.as_deref().map_or(true, is_plain_bound)
                && end.as_deref().map_or(true, is_plain_bound)
    )
}

fn is_plain_bound(expr: &Expr) -> bool {
    match expr {
        Expr::Integer(_) => true,
        Expr::Unary {
            op: ast::UnaryOp::Neg,
            operand,
        } => is_plain_bound(operand),
        Expr::Binary { op, left, right } => {
            matches!(op, ast::BinOp::Add | ast::BinOp::Sub | ast::BinOp::Mul)
                && is_plain_bound(left)
                && is_plain_bound(right)
        }
        other => is_plain_place(other),
    }
}

/// The identifiers of the presence tests of `name` in `tail`, closures
/// included, by address. Passing, storing or capturing the name is no test.
fn presence_tests(name: &str, tail: &[Node]) -> Vec<usize> {
    let found = std::cell::RefCell::new(Vec::new());
    let test = |expr: &Expr| {
        if matches!(expr, Expr::Identifier(n) if n == name) {
            found.borrow_mut().push(expr as *const Expr as usize);
        }
    };
    // The probes answer false, so the walk visits every node.
    let expr_probe = |expr: &Expr| {
        match expr {
            Expr::MethodCall { receiver, method, .. }
                if matches!(
                    method.as_str(),
                    "is_some"
                        | "is_none"
                        | "unwrap"
                        | "expect"
                        | "unwrap_or"
                        | "unwrap_or_else"
                        | "unwrap_or_default"
                        | "and_then"
                        | "or_else"
                ) =>
            {
                test(receiver)
            }
            Expr::OptionalMethodCall { receiver, .. } => test(receiver),
            Expr::ExistsCheck(inner) | Expr::Try(inner) | Expr::ForceUnwrap(inner) => test(inner),
            Expr::OptionalChain { expr, .. }
            | Expr::Coalesce { expr, .. }
            | Expr::UnwrapOr { expr, .. }
            | Expr::UnwrapElse { expr, .. }
            | Expr::UnwrapOrReturn { expr, .. } => test(expr),
            Expr::If { let_pattern: Some(_), condition, .. } => test(condition),
            Expr::Match { subject, arms } if arms.iter().any(|arm| is_presence_pattern(&arm.pattern)) => test(subject),
            Expr::Binary { op: ast::BinOp::Eq | ast::BinOp::NotEq | ast::BinOp::Is, left, right } => {
                if is_nil_or_none(right) {
                    test(left);
                }
                if is_nil_or_none(left) {
                    test(right);
                }
            }
            _ => {}
        }
        false
    };
    let node_probe = |node: &Node| {
        match node {
            Node::If(stmt) => {
                if stmt.let_pattern.is_some() {
                    test(&stmt.condition);
                }
                for (pattern, condition, _) in &stmt.elif_branches {
                    if pattern.is_some() {
                        test(condition);
                    }
                }
            }
            Node::While(stmt) if stmt.let_pattern.is_some() => test(&stmt.condition),
            Node::Match(stmt) if stmt.arms.iter().any(|arm| is_presence_pattern(&arm.pattern)) => test(&stmt.subject),
            _ => {}
        }
        false
    };
    let probe = super::module_lowering::AstProbe { expr: &expr_probe, node: &node_probe };
    for node in tail {
        super::module_lowering::node_any(node, &probe);
    }
    found.into_inner()
}

/// `Some(..)`, `None` or `nil`, alone or in an or-pattern.
fn is_presence_pattern(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Enum { variant, .. } => matches!(variant.as_str(), "Some" | "None"),
        Pattern::Identifier(name) => name == "None",
        Pattern::Literal(expr) => is_nil_or_none(expr),
        Pattern::Or(patterns) => patterns.iter().any(is_presence_pattern),
        _ => false,
    }
}

/// Map an augmented-assignment operator to the binary operator it desugars to.
///
/// Returns `None` for a plain `=` and for `~=` — neither carries an arithmetic
/// operator to fold (`~=` is a bare await-assignment).
///
/// The suspension *compound* forms (`~+=`, `~-=`, `~*=`, `~/=`) DO fold, exactly
/// like their plain counterparts. Leaving them out was the sibling half of
/// `jit_struct_field_compound_assign_loads_zero_2026-07-27`: `HirStmt::Assign`
/// has no operator field, so an unfolded `x ~+= v` silently stored a bare `v`
/// on the JIT/native path (measured: `n=5; n ~+= 2` gave 2, exit 0, no
/// diagnostic) while the interpreter was correct.
///
/// Folding here does NOT change await semantics: suspension is a separate axis
/// carried by `assign.op` itself, which this function only reads. The
/// tree-walking interpreter has mapped these four to the same `BinOp`s all
/// along (`interpreter/node_exec.rs`, `exec_augmented_assignment`), where the
/// `is_suspend` await decision is computed independently of `bin_op` — so this
/// makes the JIT match the reference behaviour rather than inventing one.
/// Design A.3.4: assembler directives a raw `asm { }` block may NOT carry
/// because the item attributes (`@section`, `@global`, `@align`) express
/// them. `.code32`/`.code64`, `.option`, `.arch`, `.cfi_*` stay allowed.
/// Returns the offending directive for the E-ASM-DIRECTIVE message.
pub(crate) fn raw_asm_rejected_directive(instructions: &[String]) -> Option<&'static str> {
    const REJECTED: [&str; 8] = [
        ".section", ".global", ".globl", ".type", ".size", ".align", ".p2align", ".balign",
    ];
    for instruction in instructions {
        let text = instruction.trim_start();
        for directive in REJECTED {
            if let Some(rest) = text.strip_prefix(directive) {
                if rest.is_empty() || rest.starts_with(char::is_whitespace) {
                    return Some(directive);
                }
            }
        }
    }
    None
}

/// Design A.4: `clobbers(...)` accepts arch register names plus the pseudo
/// names `memory` and `flags`/`cc`. The list is the union over the targets
/// the seed can emit for (x86_64, aarch64, riscv, arm32); an unknown name is
/// E-ASM-CLOBBER at lowering time.
pub(crate) fn is_known_asm_clobber(name: &str) -> bool {
    match name {
        "memory" | "cc" | "flags" => return true,
        _ => {}
    }
    const X86: [&str; 24] = [
        "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
        "eax", "ebx", "ecx", "edx", "esi", "edi", "ebp", "esp",
    ];
    if X86.contains(&name) {
        return true;
    }
    let bytes = name.as_bytes();
    let numbered = |prefix: u8, max: u32| -> bool {
        bytes.len() >= 2
            && bytes[0] == prefix
            && name[1..].bytes().all(|b| b.is_ascii_digit())
            && name[1..].parse::<u32>().is_ok_and(|n| n <= max)
    };
    // aarch64 x0..x30 / w0..w30 / v0..v31 / q,d,s registers; arm32 r0..r15;
    // riscv x0..x31, f0..f31, a0..a7, t0..t6, s0..s11.
    numbered(b'x', 31)
        || numbered(b'w', 30)
        || numbered(b'v', 31)
        || numbered(b'q', 31)
        || numbered(b'd', 31)
        || numbered(b's', 31)
        || numbered(b'r', 15)
        || numbered(b'f', 31)
        || numbered(b'a', 7)
        || numbered(b't', 6)
        || matches!(name, "lr" | "sp" | "fp" | "pc" | "ra" | "gp" | "tp" | "zero")
        || name.starts_with("xmm")
        || name.starts_with("ymm")
        || name.starts_with("zmm")
        || name.starts_with("st")
}

/// True when evaluating the place twice could repeat user code: an index on
/// the path that is not a local or a literal, or a root under a field/index
/// that is not a variable (a call result). The top-level target itself is
/// never treated as a value to hoist: a zero-argument `MethodCall` target is a
/// property the backend writes back through its receiver.
pub(in crate::hir::lower) fn hir_place_index_has_effects(expr: &HirExpr) -> bool {
    hir_place_effects_at(expr, true)
}

fn hir_index_is_effect_free(index: &HirExpr) -> bool {
    matches!(
        index.kind,
        HirExprKind::Local(_) | HirExprKind::Integer(_) | HirExprKind::String(_) | HirExprKind::Bool(_)
    )
}

fn hir_place_effects_at(expr: &HirExpr, top: bool) -> bool {
    match &expr.kind {
        HirExprKind::FieldAccess { receiver, .. } => hir_place_effects_at(receiver, false),
        HirExprKind::Index { receiver, index } => !hir_index_is_effect_free(index) || hir_place_effects_at(receiver, false),
        HirExprKind::MethodCall { receiver, args, .. } if args.is_empty() => hir_place_effects_at(receiver, false),
        HirExprKind::Local(_) | HirExprKind::Global(_) => false,
        _ => !top,
    }
}

fn hir_expr_is_stable_operand(expr: &HirExpr) -> bool {
    matches!(
        expr.kind,
        HirExprKind::Local(_)
            | HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::String(_)
            | HirExprKind::Bool(_)
            | HirExprKind::Nil
    )
}

/// Rebuild the place with every effectful index (and a non-variable root
/// under a field/index) bound to a temporary, receiver first so outer
/// indexes are evaluated before inner ones.
pub(in crate::hir::lower) fn freeze_hir_place_indices(expr: HirExpr, ctx: &mut FunctionContext, prelude: &mut Vec<HirStmt>) -> HirExpr {
    freeze_hir_place_at(expr, true, ctx, prelude)
}

fn freeze_hir_place_at(expr: HirExpr, top: bool, ctx: &mut FunctionContext, prelude: &mut Vec<HirStmt>) -> HirExpr {
    let ty = expr.ty;
    match expr.kind {
        HirExprKind::FieldAccess { receiver, field_index } => HirExpr {
            ty,
            kind: HirExprKind::FieldAccess {
                receiver: Box::new(freeze_hir_place_at(*receiver, false, ctx, prelude)),
                field_index,
            },
        },
        HirExprKind::Index { receiver, index } => {
            let receiver = freeze_hir_place_at(*receiver, false, ctx, prelude);
            let index = if hir_index_is_effect_free(&index) {
                *index
            } else {
                let index_ty = index.ty;
                let local = ctx.add_local(format!("$aug_idx_{}", ctx.locals.len()), index_ty, Mutability::Immutable);
                prelude.push(HirStmt::Let { local_index: local, ty: index_ty, value: Some(*index) });
                HirExpr { ty: index_ty, kind: HirExprKind::Local(local) }
            };
            HirExpr { ty, kind: HirExprKind::Index { receiver: Box::new(receiver), index: Box::new(index) } }
        }
        HirExprKind::MethodCall {
            receiver,
            method,
            args,
            dispatch,
            generic_args,
        } if args.is_empty() => HirExpr {
            ty,
            kind: HirExprKind::MethodCall {
                receiver: Box::new(freeze_hir_place_at(*receiver, false, ctx, prelude)),
                method,
                args,
                dispatch,
                generic_args,
            },
        },
        HirExprKind::Local(_) | HirExprKind::Global(_) => HirExpr { ty, kind: expr.kind },
        other if top => HirExpr { ty, kind: other },
        other => {
            // A non-variable root (a call result) under a field/index is
            // evaluated once into a temporary that the read and the write use.
            let local = ctx.add_local(format!("$aug_root_{}", ctx.locals.len()), ty, Mutability::Immutable);
            prelude.push(HirStmt::Let { local_index: local, ty, value: Some(HirExpr { ty, kind: other }) });
            HirExpr { ty, kind: HirExprKind::Local(local) }
        }
    }
}

/// The surface (AST) operator of a compound assignment, for statements that
/// are re-expressed as ordinary AST before lowering.
fn compound_assign_ast_binop(op: ast::ast::AssignOp) -> Option<ast::ast::BinOp> {
    match op {
        ast::ast::AssignOp::AddAssign | ast::ast::AssignOp::SuspendAddAssign => Some(ast::ast::BinOp::Add),
        ast::ast::AssignOp::SubAssign | ast::ast::AssignOp::SuspendSubAssign => Some(ast::ast::BinOp::Sub),
        ast::ast::AssignOp::MulAssign | ast::ast::AssignOp::SuspendMulAssign => Some(ast::ast::BinOp::Mul),
        ast::ast::AssignOp::DivAssign | ast::ast::AssignOp::SuspendDivAssign => Some(ast::ast::BinOp::Div),
        ast::ast::AssignOp::ModAssign => Some(ast::ast::BinOp::Mod),
        ast::ast::AssignOp::Assign | ast::ast::AssignOp::SuspendAssign => None,
    }
}

/// A bare variable receiver: naming it twice runs no user code. A dotted
/// path is not accepted, because a segment may itself be a forwarded getter
/// that would then run twice.
fn ast_receiver_is_variable_path(expr: &ast::ast::Expr) -> bool {
    matches!(expr, ast::ast::Expr::Identifier(_))
}

fn compound_assign_binop(op: ast::ast::AssignOp) -> Option<BinOp> {
    match op {
        ast::ast::AssignOp::AddAssign | ast::ast::AssignOp::SuspendAddAssign => Some(BinOp::Add),
        ast::ast::AssignOp::SubAssign | ast::ast::AssignOp::SuspendSubAssign => Some(BinOp::Sub),
        ast::ast::AssignOp::MulAssign | ast::ast::AssignOp::SuspendMulAssign => Some(BinOp::Mul),
        ast::ast::AssignOp::DivAssign | ast::ast::AssignOp::SuspendDivAssign => Some(BinOp::Div),
        ast::ast::AssignOp::ModAssign => Some(BinOp::Mod),
        // `AssignOp::Assign` (`=`) and `AssignOp::SuspendAssign` (`~=`) carry no
        // operator. There is no `~%=` token, so `ModAssign` has no suspend twin.
        ast::ast::AssignOp::Assign | ast::ast::AssignOp::SuspendAssign => None,
    }
}

impl Lowerer {
    /// The DECLARED return type name of a static call `Type.method(...)`, taken
    /// from the whole-program `global_fn_return_types` map.
    ///
    /// Registration-independent on purpose: the map holds parser `Type`s (names),
    /// so this answers even when `module.types.lookup(type_name)` is None — which
    /// is exactly the state `driver_types.spl` is in for `CompilerConfig`. Note
    /// that an unregistered callee type also stops `expr/mod.rs`'s static-call
    /// routing (it is gated on `module.types.lookup(recv_name).is_some()`), so
    /// only the `Expr::Path` form reaches static lowering there; both call shapes
    /// are matched here regardless.
    ///
    /// Returns None unless a row exists. Never falls back to the callee type
    /// name, which would mis-hint any non-factory static (`Foo.parse() -> text`).
    fn static_call_return_type_name(&self, init: &Expr) -> Option<String> {
        let (type_name, method) = match init {
            Expr::Call { callee, .. } => match callee.as_ref() {
                Expr::Path(segments) if segments.len() == 2 => (segments[0].clone(), segments[1].clone()),
                _ => return None,
            },
            Expr::MethodCall { receiver, method, .. } => match receiver.as_ref() {
                Expr::Identifier(name) => (name.clone(), method.clone()),
                _ => return None,
            },
            _ => return None,
        };
        // A local of the same spelling means this is an instance call, not a
        // static one; there is no reliable receiver name to take here.
        if !type_name.starts_with(|c: char| c.is_ascii_uppercase()) {
            return None;
        }
        let declared = self
            .global_fn_return_types
            .as_ref()?
            .get(&format!("{}.{}", type_name, method))?;
        Self::declared_type_struct_name(declared).map(|(name, _)| name)
    }

    /// Preserve only an exact declared trait identity for a local receiver.
    /// This does not change the runtime value or DI/security type-name hints.
    pub(super) fn declared_trait_dispatch(&self, declared: &ast::Type) -> Option<HirTraitDispatch> {
        let name = match declared {
            ast::Type::Simple(name) | ast::Type::Generic { name, .. } => name,
            _ => return None,
        };
        self.trait_declaration_for_current_owner(name)
    }

    /// `x: Trait?` — remember the payload's declared trait on the slot side
    /// map (never on `x` itself, whose own methods are Option methods).
    pub(super) fn record_optional_trait_payload(
        &self, declared: Option<&ast::Type>, local_index: usize, ctx: &mut FunctionContext,
    ) {
        let Some(ast::Type::Optional(inner)) = declared else { return; };
        if let Some(dispatch) = self.declared_trait_dispatch(inner) {
            ctx.optional_trait_payloads.insert(local_index, dispatch);
        }
    }

    /// Unannotated `val x = self.trait_opt` / `val x = other_trait_opt`:
    /// carry the source's optional-trait identity in the side map without
    /// granting `trait_dispatch_owner` to the Option wrapper itself.
    fn record_optional_trait_payload_from_init(
        &self, init: Option<&Expr>, local_index: usize, ctx: &mut FunctionContext,
    ) {
        let dispatch = match init {
            Some(Expr::Identifier(name)) => {
                ctx.lookup(name).and_then(|idx| ctx.optional_trait_payloads.get(&idx)).cloned()
            }
            Some(Expr::FieldAccess { receiver, field }) => {
                match self.receiver_field_declared_type(receiver, field, ctx) {
                    Some((owner, ast::Type::Optional(inner))) => self.declared_trait_dispatch_in_owner(inner, owner),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(dispatch) = dispatch {
            ctx.optional_trait_payloads.insert(local_index, dispatch);
        }
    }

    /// The subject temp inherits only its Optional payload's exact trait
    /// identity. A field uses its authored type, never a method-name guess.
    pub(super) fn carry_optional_trait_subject(&self, subject: &Expr, subject_idx: usize, ctx: &mut FunctionContext) {
        let dispatch = match subject {
            Expr::Identifier(name) => ctx.lookup(name)
                .and_then(|index| ctx.optional_trait_payloads.get(&index)).cloned(),
            Expr::FieldAccess { receiver, field } => {
                match self.receiver_field_declared_type(receiver, field, ctx) {
                    Some((owner, ast::Type::Optional(inner))) => self.declared_trait_dispatch_in_owner(inner, owner),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(dispatch) = dispatch {
            ctx.optional_trait_payloads.insert(subject_idx, dispatch);
        }
    }

    /// Give the PAYLOAD binding of an `Option<Trait>` subject its declared
    /// trait owner so `binding.method()` lowers to vtable dispatch instead of
    /// a bare-name call. `if val x = opt` binds the payload (`allow_identifier`);
    /// in a match arm a bare identifier binds the Option itself, so only
    /// `Some(x)` qualifies there.
    pub(crate) fn bind_optional_trait_payload(
        &self, pattern: &Pattern, subject_idx: usize, allow_identifier: bool, ctx: &mut FunctionContext,
    ) {
        let Some(dispatch) = ctx.optional_trait_payloads.get(&subject_idx).cloned() else { return; };
        let name = match pattern {
            Pattern::Identifier(name) | Pattern::MutIdentifier(name) if allow_identifier => name,
            Pattern::Enum { variant, payload: Some(payload), .. } if variant == "Some" && payload.len() == 1 => {
                match &payload[0] {
                    Pattern::Identifier(name) | Pattern::MutIdentifier(name) => name,
                    _ => return,
                }
            }
            _ => return,
        };
        if let Some(local) = ctx.lookup(name).and_then(|index| ctx.locals.get_mut(index)) {
            local.trait_dispatch_owner = Some(dispatch);
        }
    }

    pub(super) fn declared_trait_dispatch_in_owner(&self, declared: &ast::Type, owner: &str) -> Option<HirTraitDispatch> {
        let name = match declared {
            ast::Type::Simple(name) | ast::Type::Generic { name, .. } => name,
            _ => return None,
        };
        self.trait_declaration_for_owner(name, owner)
    }

    fn trait_declaration_for_owner(&self, authored_name: &str, owner: &str) -> Option<HirTraitDispatch> {
        let declared_in = |owner: &str, name: &str| {
            self.trait_declared_owners.get(std::path::Path::new(owner)).and_then(|traits| traits.get(name)).cloned()
        };
        if let Some(found) = declared_in(owner, authored_name) { return Some(found); }
        let (source_owner, source_name) = self.flatten_owner_import_bindings.get(owner)?.get(authored_name)?;
        declared_in(source_owner, source_name)
    }

    pub(super) fn trait_declaration_for_current_owner(&self, authored_name: &str) -> Option<HirTraitDispatch> {
        if let Some(owner) = self.current_function_owner.as_deref() {
            if let Some(found) = self.trait_declaration_for_owner(authored_name, owner) { return Some(found); }
        }
        self.trait_declaration_in_file(authored_name, self.current_file.as_deref())
    }

    pub(super) fn trait_declaration_in_file(&self, authored_name: &str, file: Option<&std::path::Path>) -> Option<HirTraitDispatch> {
        let owner = file.map(crate::interpreter::normalize_path_key)
            .unwrap_or_else(|| std::path::PathBuf::from("<local-module>"));
        self.trait_declared_owners.get(&owner)?.get(authored_name).cloned()
    }

    fn declared_local_trait_owner(
        &self, annotation: Option<&ast::Type>, init: Option<&Expr>, ctx: &FunctionContext,
    ) -> Option<HirTraitDispatch> {
        if let Some(annotation) = annotation {
            return self.declared_trait_dispatch(annotation);
        }
        let key = match init? {
            Expr::Call { callee, .. } => match callee.as_ref() {
                Expr::Identifier(name) if ctx.lookup(name).is_none() => name.clone(),
                Expr::Path(parts) => parts.join("."),
                _ => return None,
            },
            Expr::MethodCall { receiver, method, .. } => match receiver.as_ref() {
                Expr::Identifier(name) if ctx.lookup(name).is_none() => format!("{}.{}", name, method),
                _ => return None,
            },
            // `val s = base.field` where `field` is declared with a trait
            // type: the same owner a direct `base.field.m()` call gets.
            Expr::FieldAccess { receiver, field } => return self.trait_field_dispatch(receiver, field, ctx),
            _ => return None,
        };
        // A local declaration (including a None tombstone) wins over an alias.
        // Unknown global-return strings lack owner identity and are not trusted.
        self.declared_function_returns.get(&key).or_else(|| {
            self.resolve_import_alias(&key).and_then(|resolved| self.declared_function_returns.get(resolved))
        }).cloned().flatten()
    }

    /// Like `static_call_return_type_name`, also reports return wrappers.
    /// Wrapped returns contribute a name only, never a bare payload TypeId.
    pub(super) fn static_call_return_type_name_parts(&self, init: &Expr) -> Option<(String, bool)> {
        let (type_name, method) = match init {
            Expr::Call { callee, .. } => match callee.as_ref() {
                Expr::Path(segments) if segments.len() == 2 => (segments[0].clone(), segments[1].clone()),
                _ => return None,
            },
            Expr::MethodCall { receiver, method, .. } => match receiver.as_ref() {
                Expr::Identifier(name) => (name.clone(), method.clone()),
                _ => return None,
            },
            _ => return None,
        };
        if !type_name.starts_with(|c: char| c.is_ascii_uppercase()) {
            return None;
        }
        let declared = self
            .global_fn_return_types
            .as_ref()?
            .get(&format!("{}.{}", type_name, method))?;
        Self::declared_type_struct_name(declared)
    }

    /// The struct NAME a declared return type names, looking through the
    /// wrappers that carry a payload of that type.
    ///
    /// `Type::Optional` had no arm here and fell to `_ => None`, so EVERY
    /// `static fn ... -> T?` constructor silently lost its name. That is the
    /// whole `FileFingerprint.from_file(path) -> FileFingerprint?` family: the
    /// `val object_fp = FileFingerprint.from_file(...)` binding recorded no
    /// `static_call_type_hints` row, so the later `if val fp = object_fp:`
    /// binding had no name to inherit either, and `fp.size` reached
    /// `get_field_info(TypeId::ANY, "size")`. That function's LOCAL-BEST scan
    /// picks the SMALLEST index among every struct in `module.types` declaring
    /// the name and returns Ok, so no receiver-aware fallback and no trace ever
    /// ran. Measured in the 834-unit Stage 2 closure (2026-09-13):
    /// `[FIELD-TRACE] ANY/size -> LOCAL-BEST idx=0 count=7 in
    /// driver_aot_native_output.spl` — byte offset 0 instead of 24, returning
    /// the struct's `path` text POINTER (34363944961 = 0x8_0010_2001) where a
    /// 632-byte file size belonged. 15 structs in the tree declare `size` as
    /// their FIRST field, so the decoy only enters `module.types` once the
    /// closure is big enough — which is exactly why the 3-unit and 58-unit
    /// reproducers pass and only the full closure fails.
    /// doc/08_tracking/bug/stage2_sanity_native_capsule_receipt_content_mismatch_2026-09-13.md
    ///
    /// Unwrapping is limited to payload-preserving wrappers (`T?`, `mut T`,
    /// pointers): each names exactly one underlying struct, so the name is the
    /// receiver's own and never a guess. Tuples, unions, arrays and functions
    /// stay `None` — they name no single struct.
    pub(crate) fn declared_type_struct_name(declared: &ast::Type) -> Option<(String, bool)> {
        match declared {
            ast::Type::Simple(name) | ast::Type::Generic { name, .. } => {
                (!name.is_empty()).then(|| (name.clone(), false))
            }
            ast::Type::Optional(inner) | ast::Type::Capability { inner, .. } | ast::Type::Pointer { inner, .. } => {
                Self::declared_type_struct_name(inner).map(|(name, _)| (name, true))
            }
            _ => None,
        }
    }

    /// Lower a list of contract clauses to HIR contract clauses
    fn lower_contract_clauses(
        &mut self,
        clauses: &[ContractClause],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Vec<HirContractClause>> {
        let mut result = Vec::new();
        for clause in clauses {
            let condition = self.lower_condition(&clause.condition, ctx)?;
            result.push(HirContractClause {
                condition,
                message: clause.message.clone(),
            });
        }
        Ok(result)
    }

    /// Check if an AST expression is a move expression
    fn is_move_expr(expr: &ast::Expr) -> bool {
        matches!(
            expr,
            ast::Expr::Unary {
                op: ast::UnaryOp::Move,
                ..
            }
        )
    }

    pub(super) fn lower_block(&mut self, block: &ast::Block, ctx: &mut FunctionContext) -> LowerResult<Vec<HirStmt>> {
        // A block is a lexical name scope. Keep allocated local slots (HIR
        // statements already refer to their indices), but restore the visible
        // name-to-slot bindings after lowering so a local declared in one
        // match/if arm cannot shadow an outer function or import in later
        // code.
        let saved_local_map = ctx.local_map.clone();
        let saved_local_fn_imports = self.local_fn_import_bindings.clone();
        let saved_local_fn_globs = self.local_fn_glob_sources.clone();
        let saved_local_fn_namespaces = self.local_fn_module_namespaces.clone();
        let saved_local_fn_global_scope = self.local_fn_saved_global_scope.take();
        // Enter block scope for lifetime tracking
        let span = block.statements.first().and_then(|n| match n {
            Node::Let(l) => Some(l.span),
            Node::Assignment(a) => Some(a.span),
            Node::Return(r) => Some(r.span),
            _ => None,
        });
        self.lifetime_context.enter_scope(ScopeKind::Block, span);

        let guarded_depth = ctx.presence_guarded.len();
        let guarded_places_depth = ctx.presence_guarded_places.len();
        let block_is_tail = ctx.in_tail_block;
        let block_res = (|| -> LowerResult<Vec<HirStmt>> {
        let mut stmts = Vec::new();
        // `(position, view slot)` of each narrowing done after an absence
        // guard: its view `let` goes there once the tail is known to use it.
        let mut views = Vec::new();
        // Owner of the next statement, named by a statement-owner marker
        // (only present in a JIT-synthesized entry `main`, before an imported
        // module's top-level statement). jit_imported_toplevel_statement_reads_entry_import_binding_2026-12-16.
        let mut statement_owner: Option<String> = None;
        for (index, node) in block.statements.iter().enumerate() {
            if let Some(owner) = crate::interpreter::flatten_statement_owner_marker(node) {
                statement_owner = Some(owner.to_string());
                continue;
            }
            // A call, closure invocation, method call, or functional update can
            // reset guarded field places (TODO 1222). Runs before the statement
            // is lowered, mirroring the assignment clear. Compound bodies are
            // NOT pre-walked here because inner blocks run through `lower_block`
            // and sibling branches isolate their own clears.
            if !ctx.presence_guarded_places.is_empty() {
                let mut local_bindings = Vec::new();
                invalidate_presence_guarded_places_in_node(node, &mut local_bindings, ctx, false);
            }
            let oracle = HirOptionalPlaceOracle { lowerer: self, ctx };
            let binding = accessor_binding_with_oracle(
                node,
                &block.statements[..index],
                &block.statements[index + 1..],
                block_is_tail,
                Some(&oracle),
            );
            match (&binding, node) {
                (Some(AccessorBinding::MustExist { receiver, method }), _) => {
                    stmts.extend(self.lower_empty_accessor_check(receiver, method, ctx)?);
                }
                (Some(AccessorBinding::Tested(reads)), Node::Let(stmt)) => {
                    ctx.tested_accessor_lets.insert(stmt as *const ast::LetStmt as usize);
                    ctx.tested_accessor_reads.extend(reads);
                }
                _ => {}
            }
            let is_last = index + 1 == block.statements.len();
            ctx.in_tail_block = block_is_tail
                && is_last
                && matches!(
                    node,
                    Node::If(_) | Node::Match(_) | Node::Expression(Expr::If { .. } | Expr::Match { .. })
                );
            let tail_has_target_type = block_is_tail
                && is_last
                && matches!(node, Node::Expression(_))
                && (matches!(ctx.return_type, TypeId::F32 | TypeId::F64)
                    || matches!(
                        self.option_payload(ctx.return_type)
                            .or_else(|| self.optional_enum_payload_inner(ctx.return_type)),
                        Some(TypeId::F32 | TypeId::F64)
                    )
                    || matches!(
                        self.module.types.get(ctx.return_type),
                        Some(HirType::Array { element, .. }) if self.is_optional_source_type(*element)
                    ));
            let prev_tail_expected = if tail_has_target_type {
                Some(std::mem::replace(&mut self.expected_target_type, Some(ctx.return_type)))
            } else {
                None
            };
            let lowered = match statement_owner.take() {
                Some(owner) => self.lower_node_as_owner(node, owner, ctx),
                None => self.lower_node(node, ctx),
            };
            if let Some(prev) = prev_tail_expected {
                self.expected_target_type = prev;
            }
            ctx.in_tail_block = block_is_tail;
            stmts.extend(lowered?);
            // `val alias = subject` of a presence-guarded local proves `alias`
            // present too (immutable copy of the same value): `if active.is_none():
            // .. else: val cuda = active; self.backend = cuda` must not E1003.
            if let Node::Let(stmt) = node {
                if let (Pattern::Identifier(alias), Some(Expr::Identifier(source)), ast::Mutability::Immutable) =
                    (&stmt.pattern, &stmt.value, &stmt.mutability)
                {
                    if let (Some(src), Some(dst)) = (ctx.lookup(source), ctx.lookup(alias)) {
                        if ctx.presence_guarded.contains(&src) && !ctx.presence_guarded.contains(&dst) {
                            ctx.presence_guarded.push(dst);
                        }
                    }
                }
            }
            let guards = presence_after_if_subjects(node);
            if !guards.is_empty() {
                // A name the `if` itself reassigns (in any branch) is not proven.
                let assigned = assigned_names(std::slice::from_ref(node));
                let mut added_places = false;
                for subject in guards {
                    match subject {
                        PlaceSubject::Name(name) => {
                            if let Some(local) = ctx.lookup(name).filter(|_| !assigned.iter().any(|a| a == name)) {
                                ctx.presence_guarded.push(local);
                            }
                        }
                        PlaceSubject::Place(key) => {
                            let reassigned = assigned
                                .iter()
                                .any(|a| *a == key || key.starts_with(&format!("{a}.")));
                            if !reassigned && !ctx.presence_guarded_places.contains(&key) {
                                ctx.presence_guarded_places.push(key);
                                added_places = true;
                            }
                        }
                    }
                }
                if added_places {
                    if let Node::If(if_stmt) = node {
                        let mut local_bindings = Vec::new();
                        invalidate_presence_guarded_places_in_expr(
                            &if_stmt.condition,
                            &mut local_bindings,
                            ctx,
                            true,
                        );
                        for (pattern, condition, body) in &if_stmt.elif_branches {
                            invalidate_presence_guarded_places_in_expr(condition, &mut local_bindings, ctx, true);
                            if pattern.is_some() || !block_diverges(body) {
                                let saved_len = local_bindings.len();
                                if let Some(pat) = pattern {
                                    collect_pattern_binding_names(pat, &mut local_bindings);
                                }
                                invalidate_presence_guarded_places_in_block(
                                    &body.statements,
                                    &mut local_bindings,
                                    ctx,
                                );
                                local_bindings.truncate(saved_len);
                            }
                        }
                        if let Some(else_block) = &if_stmt.else_block {
                            if !block_diverges(else_block) {
                                invalidate_presence_guarded_places_in_block(
                                    &else_block.statements,
                                    &mut local_bindings,
                                    ctx,
                                );
                            }
                        }
                    }
                }
            }
            if let Some((stmt, view_idx)) = self.narrow_after_absence_guard(node, &block.statements[index + 1..], ctx) {
                stmts.push(stmt);
                views.push((stmts.len(), view_idx));
            }
        }
        for (position, view_idx) in views.into_iter().rev() {
            if let Some(stmt) = Self::narrowed_view_let(view_idx, ctx) {
                stmts.insert(position, stmt);
            }
        }
        Ok(stmts)
        })();

        ctx.presence_guarded.truncate(guarded_depth);
        ctx.presence_guarded_places.truncate(guarded_places_depth);
        // Exit block scope
        self.lifetime_context.exit_scope();
        ctx.local_map = saved_local_map;
        self.restore_local_fn_global_scope(block_res.is_ok());
        self.local_fn_saved_global_scope = saved_local_fn_global_scope;
        self.local_fn_import_bindings = saved_local_fn_imports;
        self.local_fn_glob_sources = saved_local_fn_globs;
        self.local_fn_module_namespaces = saved_local_fn_namespaces;

        block_res
    }

    /// Lower `node` as code of module `owner`: names and type names resolve
    /// through that owner, as in a function the module declared. Both are
    /// restored afterwards, also on error.
    pub(in crate::hir::lower) fn lower_node_as_owner(&mut self, node: &Node, owner: String, ctx: &mut FunctionContext) -> LowerResult<Vec<HirStmt>> {
        let previous_owner = std::mem::replace(&mut self.current_function_owner, Some(owner));
        let previous_scope = self.enter_flatten_struct_scope();
        let result = self.lower_node(node, ctx);
        self.module.types.replace_scope_aliases(previous_scope);
        self.current_function_owner = previous_owner;
        result
    }

    /// `let <view>: T? = rt_unwrap_or_self(<subject>)` for a narrowed name
    /// whose `T?` view is used as a value; `None` when nothing uses it.
    fn narrowed_view_let(view_idx: usize, ctx: &FunctionContext) -> Option<HirStmt> {
        if ctx.narrowed_view_uses.get(&view_idx).copied().unwrap_or(0) == 0 {
            return None;
        }
        let narrowed_idx = *ctx.narrowed_view_payloads.get(&view_idx)?;
        let &(_, subject_idx) = ctx.narrowed_option_views.get(&narrowed_idx)?;
        let subject_ty = ctx.locals[subject_idx].ty;
        Some(HirStmt::Let {
            local_index: view_idx,
            ty: subject_ty,
            value: Some(HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![HirExpr {
                        kind: HirExprKind::Local(subject_idx),
                        ty: subject_ty,
                    }],
                },
                ty: subject_ty,
            }),
        })
    }

    /// Returns the payload shadow's `let` and the slot of its `T?` view.
    fn narrow_optional_local(&mut self, name: &str, tail: &[Node], ctx: &mut FunctionContext) -> Option<(HirStmt, usize)> {
        let subject_idx = ctx.lookup(name)?;
        let (subject_ty, mutability) = ctx.locals.get(subject_idx).map(|local| (local.ty, local.mutability))?;
        let trait_dispatch = ctx.optional_trait_payloads.get(&subject_idx).cloned();
        let payload_ty = if trait_dispatch.is_some() {
            TypeId::ANY
        } else {
            // A tuple payload (`(i64, i64)?`) is a heap tuple behind the
            // Option box like a struct, so it narrows the same way; without
            // it `return l` from `-> (i64, i64)` handed over the box.
            let inner = self
                .optional_reference_payload_inner(subject_ty)
                .or_else(|| self.optional_enum_payload_inner(subject_ty))
                .or_else(|| {
                    self.module
                        .types
                        .optional_inner(subject_ty)
                        .filter(|inner| matches!(self.module.types.get(*inner), Some(HirType::Tuple(_))))
                })?;
            match self.module.types.get(inner) {
                Some(HirType::Struct { .. } | HirType::Tuple(_)) => inner,
                Some(HirType::Enum { name, .. }) if name != "Option" => inner,
                _ => return None,
            }
        };
        if tail_keeps_optional_view(name, tail, &self.fn_tail_value_names) {
            return None;
        }
        let narrowed_idx = ctx.add_local(name.to_string(), payload_ty, mutability);
        // The `T?` view of the narrowed name (see `narrowed_value_use`). It is
        // not bound to a name; `$` keeps it out of the unguarded-assign check.
        let view_idx = ctx.add_local(format!("${name}.option_view"), subject_ty, Mutability::Immutable);
        if let Some(dispatch) = trait_dispatch {
            ctx.optional_trait_payloads.insert(view_idx, dispatch.clone());
            ctx.locals[narrowed_idx].trait_dispatch_owner = Some(dispatch);
        }
        ctx.narrowed_option_views.insert(narrowed_idx, (view_idx, subject_idx));
        ctx.narrowed_view_payloads.insert(view_idx, narrowed_idx);
        let narrowed_let = HirStmt::Let {
            local_index: narrowed_idx,
            ty: payload_ty,
            value: Some(HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![HirExpr {
                        kind: HirExprKind::Local(subject_idx),
                        ty: subject_ty,
                    }],
                },
                ty: payload_ty,
            }),
        };
        Some((narrowed_let, view_idx))
    }

    /// Runtime stop when an untyped/erased `xs.last()` / `first()` / `pop()`
    /// yields an absent element (`nil` / `None`) into a plain non-optional
    /// declared place (bug seed_absent_element_into_plain_place_does_not_stop_2026-12-24).
    fn guard_absent_accessor_into_plain(
        &self,
        value: HirExpr,
        rhs_ast: &Expr,
        slot_ty: TypeId,
        ctx: &mut FunctionContext,
    ) -> HirExpr {
        let Expr::MethodCall { method, args, .. } = rhs_ast else {
            return value;
        };
        if !args.is_empty() || !matches!(method.as_str(), "last" | "first" | "pop") {
            return value;
        }
        if self.is_optional_source_type(slot_ty)
            || matches!(
                self.module.types.get(slot_ty),
                None | Some(HirType::Any) | Some(HirType::Nil) | Some(HirType::Void) | Some(HirType::Bool)
            )
        {
            return value;
        }
        if !matches!(value.ty, TypeId::ANY | TypeId::NIL) {
            return value;
        }
        let val_ty = value.ty;
        let tmp_idx = ctx.add_local("$accessor_elem".to_string(), TypeId::ANY, Mutability::Immutable);
        let tmp_read = HirExpr {
            kind: HirExprKind::Local(tmp_idx),
            ty: TypeId::ANY,
        };
        let is_none = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_is_none".to_string(),
                args: vec![tmp_read.clone()],
            },
            ty: TypeId::BOOL,
        };
        let panic_stmt = HirStmt::If {
            condition: is_none,
            then_block: vec![HirStmt::Expr(HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_panic".to_string(),
                    args: vec![HirExpr {
                        kind: HirExprKind::String(format!("{method}: element is None")),
                        ty: TypeId::STRING,
                    }],
                },
                ty: TypeId::NIL,
            })],
            else_block: None,
            span: None,
        };
        HirExpr {
            kind: HirExprKind::LetIn {
                local_idx: tmp_idx,
                value: Box::new(value),
                body: Box::new(HirExpr {
                    kind: HirExprKind::Block(vec![
                        panic_stmt,
                        HirStmt::Expr(HirExpr {
                            kind: HirExprKind::Local(tmp_idx),
                            ty: val_ty,
                        }),
                    ]),
                    ty: val_ty,
                }),
            },
            ty: val_ty,
        }
    }

    /// Whether a place on a variable goes through a built-in unwrap (`o!.n`,
    /// `h.r.unwrap().n`, `list[i]!.n`): `None` when it is no such place, else
    /// its index expressions that are neither a name nor a literal, outer first.
    fn unwrap_place_indices<'e>(&mut self, place: &'e Expr, ctx: &FunctionContext) -> Option<Vec<&'e Expr>> {
        let mut indices = Vec::new();
        let mut unwraps = false;
        let mut place = place;
        loop {
            match place {
                Expr::Identifier(_) => break,
                Expr::FieldAccess { receiver, .. } => place = receiver,
                Expr::Index { receiver, index } => {
                    if !matches!(index.as_ref(), Expr::Identifier(_) | Expr::Integer(_) | Expr::String(_)) {
                        indices.push(index.as_ref());
                    }
                    place = receiver;
                }
                Expr::ForceUnwrap(inner) => {
                    unwraps = true;
                    place = inner;
                }
                Expr::MethodCall { receiver, method, args, .. } if method == "unwrap" && args.is_empty() => {
                    // A type's own `unwrap()` is user code and makes a new value.
                    let ty = self.infer_type(receiver, ctx).ok()?;
                    if self.has_declared_user_method(ty, "unwrap") {
                        return None;
                    }
                    unwraps = true;
                    place = receiver;
                }
                _ => return None,
            }
        }
        indices.reverse();
        unwraps.then_some(indices)
    }

    /// `list[next()].unwrap().n += v`: the right side and then each computed
    /// index go into a temporary, so that what is left is a place that can be
    /// read and written without one. `None` for every other assignment.
    /// Bug: seed_interpreter_loses_change_through_unwrap_of_list_entry_2026-12-26.
    fn lower_unwrap_place_compound_assign(
        &mut self,
        assign: &ast::ast::AssignmentStmt,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<Vec<HirStmt>>> {
        let computed: Vec<Expr> = match self.unwrap_place_indices(&assign.target, ctx) {
            Some(indices) if !indices.is_empty() => indices.into_iter().cloned().collect(),
            _ => return Ok(None),
        };
        let mut stmts = Vec::new();
        let mut hoist = |this: &mut Self, value: &Expr, ctx: &mut FunctionContext| -> LowerResult<Expr> {
            let value = this.lower_expr(value, ctx)?;
            let (ty, name) = (value.ty, format!("$aug_place_{}", ctx.locals.len()));
            let local_index = ctx.add_local(name.clone(), ty, Mutability::Immutable);
            stmts.push(HirStmt::Let { local_index, ty, value: Some(value) });
            Ok(Expr::Identifier(name))
        };
        let mut plain = assign.clone();
        if !matches!(plain.value, Expr::Integer(_) | Expr::Float(_) | Expr::String(_)) {
            plain.value = hoist(self, &assign.value, ctx)?;
        }
        let mut names = Vec::new();
        for index in &computed {
            names.push(hoist(self, index, ctx)?);
        }
        let mut place = &mut plain.target;
        loop {
            match place {
                Expr::FieldAccess { receiver, .. } | Expr::MethodCall { receiver, .. } => place = receiver,
                Expr::ForceUnwrap(inner) => place = inner,
                Expr::Index { receiver, index } => {
                    if !matches!(index.as_ref(), Expr::Identifier(_) | Expr::Integer(_) | Expr::String(_)) {
                        **index = names.pop().expect("one name for each computed index");
                    }
                    place = receiver;
                }
                _ => break,
            }
        }
        stmts.extend(self.lower_node(&Node::Assignment(plain), ctx)?);
        Ok(Some(stmts))
    }

    /// An operand that must be present: an operand of arithmetic or an ordering
    /// comparison, a range bound, an index. `a.pop()` (also `first`, `last`)
    /// there stops on an empty array, as at a plain binding (decision 21); its
    /// absent word would otherwise be read as a number.
    /// Bug: seed_empty_accessor_reads_zero_and_index_pop_refused_2026-12-24.
    pub(in crate::hir::lower) fn lower_present_operand(
        &mut self,
        operand: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let check = match operand {
            Expr::MethodCall { receiver, method, args, .. }
                if args.is_empty()
                    && matches!(method.as_str(), "pop" | "first" | "last")
                    && is_plain_place(receiver) =>
            {
                self.lower_empty_accessor_check(receiver, method, ctx)?
            }
            _ => None,
        };
        let value = self.lower_expr(operand, ctx)?;
        let Some(check) = check else { return Ok(value) };
        let ty = value.ty;
        Ok(HirExpr {
            kind: HirExprKind::Block(vec![check, HirStmt::Expr(value)]),
            ty,
        })
    }

    /// `if a.len() == 0: panic("pop on empty array")` before a binding that
    /// takes the element as a `T`.
    fn lower_empty_accessor_check(
        &mut self,
        receiver: &Expr,
        method: &str,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirStmt>> {
        // A receiver that is no value (a type or module name) is reported, or
        // dispatched, by the binding itself.
        let Ok(array) = self.lower_expr(receiver, ctx) else { return Ok(None) };
        if !matches!(self.module.types.get(array.ty), Some(HirType::Array { .. })) {
            return Ok(None);
        }
        let len = HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(array),
                method: "len".to_string(),
                args: vec![],
                dispatch: DispatchMode::Dynamic,
                generic_args: vec![],
            },
            ty: TypeId::I64,
        };
        let zero = HirExpr {
            kind: HirExprKind::Integer(0),
            ty: TypeId::I64,
        };
        let message = HirExpr {
            kind: HirExprKind::String(format!("{method} on empty array")),
            ty: TypeId::STRING,
        };
        Ok(Some(HirStmt::If {
            condition: HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(len),
                    right: Box::new(zero),
                },
                ty: TypeId::BOOL,
            },
            then_block: vec![HirStmt::Expr(HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_panic".to_string(),
                    args: vec![message],
                },
                ty: TypeId::NIL,
            })],
            else_block: None,
            span: None,
        }))
    }

    fn lower_guarded_block(
        &mut self,
        block: &ast::Block,
        guard_names: &[PlaceSubject],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Vec<HirStmt>> {
        if guard_names.is_empty() {
            return self.lower_block(block, ctx);
        }
        let saved_local_map = ctx.local_map.clone();
        let guarded_depth = ctx.presence_guarded.len();
        let guarded_places_depth = ctx.presence_guarded_places.len();
        let mut prefix = Vec::new();
        let mut views = Vec::new();
        for subject in guard_names {
            match subject {
                PlaceSubject::Name(name) => {
                    if let Some(subject) = ctx.lookup(name) {
                        ctx.presence_guarded.push(subject);
                    }
                    if let Some((stmt, view_idx)) = self.narrow_optional_local(name, &block.statements, ctx) {
                        prefix.push(stmt);
                        views.push(view_idx);
                    }
                }
                PlaceSubject::Place(key) => {
                    if !ctx.presence_guarded_places.contains(key) {
                        ctx.presence_guarded_places.push(key.clone());
                    }
                }
            }
        }
        let stmts = self.lower_block(block, ctx);
        ctx.presence_guarded.truncate(guarded_depth);
        ctx.presence_guarded_places.truncate(guarded_places_depth);
        let mut stmts = stmts?;
        ctx.local_map = saved_local_map;
        prefix.extend(views.into_iter().filter_map(|view_idx| Self::narrowed_view_let(view_idx, ctx)));
        if prefix.is_empty() {
            return Ok(stmts);
        }
        prefix.append(&mut stmts);
        Ok(prefix)
    }

    /// Lower `block` with `guards` (already-resolved locals) recorded in
    /// `presence_guarded` only -- no payload rebinding, so the concrete
    /// struct/enum narrowing and `E-OPTION-UNGUARDED-ASSIGN` are unchanged.
    /// `place_guards` are dotted field-place keys recorded in
    /// `presence_guarded_places` (TODO 1222).
    fn lower_presence_only_block(
        &mut self,
        block: &ast::Block,
        guards: &[usize],
        place_guards: &[String],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Vec<HirStmt>> {
        let guarded_depth = ctx.presence_guarded.len();
        let guarded_places_depth = ctx.presence_guarded_places.len();
        ctx.presence_guarded.extend_from_slice(guards);
        ctx.presence_guarded_places.extend(place_guards.iter().cloned());
        let stmts = self.lower_block(block, ctx);
        ctx.presence_guarded.truncate(guarded_depth);
        ctx.presence_guarded_places.truncate(guarded_places_depth);
        stmts
    }

    /// Resolve guard subjects before a branch's own bindings can shadow a
    /// name: bare names to local slots, field places to their dotted keys.
    fn resolve_guard_subjects(subjects: &[PlaceSubject], ctx: &FunctionContext) -> (Vec<usize>, Vec<String>) {
        let mut locals = Vec::new();
        let mut places = Vec::new();
        for subject in subjects {
            match subject {
                PlaceSubject::Name(name) => {
                    if let Some(idx) = ctx.lookup(name) {
                        locals.push(idx);
                    }
                }
                PlaceSubject::Place(key) => places.push(key.clone()),
            }
        }
        (locals, places)
    }

    /// An assignment to `name` (or to the dotted field place it names) ends
    /// every presence guard on it. Entries are overwritten, not removed, so
    /// the enclosing regions' truncate depths stay valid; the invalidation
    /// outlives the assigning block.
    fn clear_presence_guard(name: &str, ctx: &mut FunctionContext) {
        if let Some(idx) = ctx.lookup(name) {
            for entry in ctx.presence_guarded.iter_mut().filter(|entry| **entry == idx) {
                *entry = usize::MAX;
            }
            // Reassigning a root local (`h = other_holder`) invalidates every
            // guarded field place under it (`h.v`). TODO 1222.
            Self::clear_presence_guard_root(name, ctx);
        } else {
            for entry in ctx.presence_guarded_places.iter_mut().filter(|entry| entry.as_str() == name) {
                entry.clear();
            }
            // Reassigning a nested field place (`self.inner = other`) or module
            // global (`H = other`) invalidates guarded places under it. TODO 1222.
            Self::clear_presence_guard_root(name, ctx);
        }
    }

    /// A method call on `root` can reset any of its fields, so every guarded
    /// field place under the root ends at the call (TODO 1222). Entries are
    /// overwritten, not removed, so the enclosing regions' truncate depths
    /// stay valid.
    fn clear_presence_guard_root(root: &str, ctx: &mut FunctionContext) {
        let prefix = format!("{root}.");
        for entry in ctx.presence_guarded_places.iter_mut() {
            if entry.starts_with(&prefix) {
                entry.clear();
            }
        }
    }

    /// Clears an exact guarded field place (if present) and every guarded field
    /// place rooted under `place_or_root` without mutating `ctx.presence_guarded`.
    pub(in crate::hir::lower) fn clear_presence_guarded_place_or_root(place_or_root: &str, ctx: &mut FunctionContext) {
        for entry in ctx
            .presence_guarded_places
            .iter_mut()
            .filter(|entry| entry.as_str() == place_or_root)
        {
            entry.clear();
        }
        Self::clear_presence_guard_root(place_or_root, ctx);
    }

    /// An opaque or closure call may mutate any captured receiver's field, so
    /// every guarded field place ends at the call (TODO 1222). Entries are
    /// overwritten, not removed, so enclosing regions' truncate depths stay valid.
    fn clear_all_presence_guard_places(ctx: &mut FunctionContext) {
        for entry in ctx.presence_guarded_places.iter_mut() {
            entry.clear();
        }
    }

    /// A loop body runs again after its own later statements, so a name it
    /// assigns anywhere — or a field place invalidated by a call in its body —
    /// is not proven present by a guard from before the loop.
    fn clear_presence_guards_assigned_in(body: &ast::Block, pattern: Option<&Pattern>, ctx: &mut FunctionContext) {
        for name in assigned_names(&body.statements) {
            Self::clear_presence_guard(&name, ctx);
        }
        if !ctx.presence_guarded_places.is_empty() {
            let mut local_bindings = Vec::new();
            if let Some(pat) = pattern {
                collect_pattern_binding_names(pat, &mut local_bindings);
            }
            invalidate_presence_guarded_places_in_block(&body.statements, &mut local_bindings, ctx);
        }
    }

    /// Reject `slot = opt` where `opt` is an unnarrowed immutable `T?` local
    /// (`T` is a struct, non-Option enum, or trait) and `slot` is a non-optional
    /// struct, non-Option enum, or trait slot. Mirrors
    /// `E-OPTION-UNGUARDED-ASSIGN` in `src/compiler/30.types/type_infer/inference_control.spl`
    /// (#907 item 1).
    fn check_unguarded_option_assign(
        &self,
        assign_target: &ast::ast::Expr,
        target: &HirExpr,
        value: &HirExpr,
        line: usize,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        let HirExprKind::Local(val_idx) = value.kind else {
            return Ok(());
        };
        let Some(val_local) = ctx.locals.get(val_idx) else {
            return Ok(());
        };
        if val_local.mutability != Mutability::Immutable || val_local.name.starts_with('$') {
            return Ok(());
        }
        // Presence-guarded (`if x.is_none(): .. else: slot = x`, elif chains,
        // or an immutable alias of a guarded local): proven present, same rule
        // as `reject_generic_option_return`.
        if ctx.presence_guarded.contains(&val_idx) {
            return Ok(());
        }
        let val_name = if let Some(dispatch) = ctx.optional_trait_payloads.get(&val_idx) {
            format!("{}?", dispatch.info.name)
        } else if let Some(inner) = self
            .optional_reference_payload_inner(value.ty)
            .or_else(|| self.optional_enum_payload_inner(value.ty))
        {
            match self.module.types.get(inner) {
                Some(HirType::Struct { name, .. }) => format!("{name}?"),
                Some(HirType::Enum { name, .. }) if name != "Option" => format!("{name}?"),
                _ => return Ok(()),
            }
        } else {
            return Ok(());
        };

        let named_type_name = |ty: TypeId| -> Option<String> {
            match self.module.types.get(ty) {
                Some(HirType::Struct { name, .. }) => Some(name.clone()),
                Some(HirType::Enum { name, .. }) if name != "Option" => Some(name.clone()),
                _ => None,
            }
        };

        let target_name = if let HirExprKind::Local(t_idx) = target.kind {
            if ctx.optional_trait_payloads.contains_key(&t_idx) {
                None
            } else if let Some(dispatch) = ctx.locals.get(t_idx).and_then(|l| l.trait_dispatch_owner.as_ref()) {
                Some(dispatch.info.name.clone())
            } else {
                named_type_name(target.ty)
            }
        } else if let ast::ast::Expr::FieldAccess { receiver, field } = assign_target {
            if let Some((owner, declared)) = self.receiver_field_declared_type(receiver, field, ctx) {
                if matches!(declared, ast::Type::Optional(_)) {
                    None
                } else if let Some(dispatch) = self.declared_trait_dispatch_in_owner(declared, owner) {
                    Some(dispatch.info.name.clone())
                } else {
                    named_type_name(target.ty)
                }
            } else {
                named_type_name(target.ty)
            }
        } else {
            named_type_name(target.ty)
        };

        let Some(target_name) = target_name else {
            return Ok(());
        };
        Err(LowerError::Unsupported(format!(
            "{} E-OPTION-UNGUARDED-ASSIGN: optional value of type `{val_name}` assigned to the non-optional type `{target_name}` without a presence guard; check `!= nil` / `.is_none()` first or call `.unwrap()` ({}, line {line})",
            super::error::LOWERING_TYPE_ERROR_TAG,
            self.body_diagnostic_file(),
        )))
    }

    /// The generic-E1003 acceptance for a returned expression that names a
    /// guarded field place (`if self.v.?: return self.v`): the place key is
    /// tracked in `presence_guarded_places` (TODO 1222). Checked on the AST
    /// expression because a lowered field access no longer carries its name.
    pub(in crate::hir::lower) fn guarded_return_place(&self, expr: &Expr, ctx: &FunctionContext) -> bool {
        field_place_key(expr).is_some_and(|key| ctx.presence_guarded_places.iter().any(|place| *place == key))
    }

    /// A `T?` returned from a function declared `-> T`, `T` a generic
    /// parameter. `T` erases to `any`, which every type is compatible with, so
    /// `validate_declared_return_type` never sees the optional-into-payload
    /// conversion that it rejects for a concrete `-> i64`. An optional is
    /// used as its payload only when explicitly unwrapped (`.unwrap()`,
    /// `?? d`, `if val`/`match`) or presence-guarded (`if x.?:`, `elif x.?:`,
    /// `while x.?:`, or after a diverging `if x.is_none(): return ..`/`panic(..)`)
    /// and not reassigned since. Field places (`self.v`) guard the same way
    /// (TODO 1222): the guard ends at an assignment to the place or at any
    /// method call on its root receiver, which can reset the field.
    pub(super) fn reject_generic_option_return(&self, value: &HirExpr, ctx: &FunctionContext) -> LowerResult<()> {
        if self.fn_generic_return_tails.is_none() || ctx.unsafe_depth != 0 || !self.is_option_type(value.ty) {
            return Ok(());
        }
        if let HirExprKind::Local(idx) = value.kind {
            if ctx.presence_guarded.contains(&idx) || ctx.narrowed_view_payloads.contains_key(&idx) {
                return Ok(());
            }
        }
        let func = self.current_function_name.clone().unwrap_or_default();
        Err(LowerError::Unsupported(format!(
            "{} type mismatch: `{func}` is declared to return its generic parameter but returns an optional (`T?`); \
             unwrap it (`.unwrap()`, `?? <default>`, `if val v = ..`), guard it (`if x.?:`), or declare `-> T?`",
            super::error::LOWERING_TYPE_ERROR_TAG,
        )))
    }

    /// `if x.is_none(): return` (or `if not x.?:` / `if x == nil:`) with no
    /// `elif`/`else` and a then-block that ends in `return`/`break`/`continue`
    /// proves `x` present for the rest of the enclosing block. Rebind `x`
    /// there to its unwrapped struct/enum/trait payload so a struct- or
    /// trait-typed slot receives the object and not the Option word. The
    /// rebinding is skipped when the tail still treats `x` as an Option or
    /// reassigns it.
    fn narrow_after_absence_guard(
        &mut self,
        node: &Node,
        tail: &[Node],
        ctx: &mut FunctionContext,
    ) -> Option<(HirStmt, usize)> {
        let name = diverging_absence_guard_subject(node)?;
        self.narrow_optional_local(name, tail, ctx)
    }

    fn lower_elif_chain(
        &mut self,
        branches: &[(Option<Pattern>, Expr, ast::Block)],
        mut else_block: Option<Vec<HirStmt>>,
        branch_guards: &[Vec<PlaceSubject<'_>>],
        mut branch_isolation: Option<(&[String], &[Vec<String>], &mut [bool])>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<Vec<HirStmt>>> {
        for (index, (pattern, condition, body)) in branches.iter().enumerate().rev() {
            if let Some((_, start_states, _)) = branch_isolation.as_ref() {
                ctx.presence_guarded_places.clone_from(&start_states[index]);
            }
            // Resolved before the branch's own bindings can shadow a name.
            let (guards, place_guards) =
                Self::resolve_guard_subjects(branch_guards.get(index).map_or(&[][..], |g| &g[..]), ctx);
            if let Some(pattern) = pattern {
                // `elif val v = expr.?:` has the same ExistsCheck-unwrap
                // requirement as the main `if val v = expr.?:` path above (S70
                // root cause for native-smoke-matrix `option_nil_check`) — see
                // the comment on the `Node::If` let_pattern branch.
                let was_exists_check = matches!(condition, Expr::ExistsCheck(_));
                let condition_expr = match condition {
                    Expr::ExistsCheck(inner) => inner.as_ref(),
                    other => other,
                };
                let subject = self.lower_subject_for_patterns(condition_expr, [pattern], true, ctx)?;
                let subject_ty = subject.ty;
                self.validate_result_presence_binding(subject_ty, pattern, condition)?;
                let subject_idx = ctx.locals.len();
                ctx.add_local("$if_let_subject_elif".to_string(), subject_ty, Mutability::Immutable);
                self.carry_optional_trait_subject(condition_expr, subject_idx, ctx);
                let store = HirStmt::Let {
                    local_index: subject_idx,
                    ty: subject_ty,
                    value: Some(subject),
                };
                let condition =
                    self.if_let_pattern_condition(subject_idx, subject_ty, pattern, was_exists_check, ctx)?;
                let bindings = self.extract_pattern_bindings(pattern, subject_ty);
                let mutability = if matches!(pattern, Pattern::MutIdentifier(_)) {
                    Mutability::Mutable
                } else {
                    Mutability::Immutable
                };
                let previous_bindings: Vec<_> = bindings
                    .iter()
                    .map(|(name, _)| (name.clone(), ctx.lookup(name)))
                    .collect();
                for (name, ty) in &bindings {
                    ctx.add_local(name.clone(), *ty, mutability);
                }
                self.propagate_pattern_binding_type_name_hint(condition_expr, &bindings, ctx);
                let mut then_block = self.build_if_let_binding_stmts(pattern, subject_idx, subject_ty, &bindings, ctx);
                then_block.extend(self.lower_presence_only_block(body, &guards, &place_guards, ctx)?);
                for (name, previous) in previous_bindings {
                    ctx.restore_name_binding(&name, previous);
                }
                else_block = Some(vec![
                    store,
                    HirStmt::If {
                        condition,
                        then_block,
                        else_block,
                        // `elif val` branches carry no span of their own in the AST
                        // (see the enclosing `if_stmt.span` uses below).
                        span: None,
                    },
                ]);
            } else {
                let condition = self.lower_condition(condition, ctx)?;
                let then_block = self.lower_presence_only_block(body, &guards, &place_guards, ctx)?;
                else_block = Some(vec![HirStmt::If {
                    condition,
                    then_block,
                    else_block,
                    span: None,
                }]);
            }
            if let Some((base_places, _, cleared_places)) = branch_isolation.as_mut() {
                record_cleared_places(base_places, &ctx.presence_guarded_places, cleared_places);
            }
        }
        Ok(else_block)
    }

    pub(super) fn lower_node(&mut self, node: &Node, ctx: &mut FunctionContext) -> LowerResult<Vec<HirStmt>> {
        let defaults: Option<(&String, Vec<Option<Expr>>)> = match node {
            Node::Let(ast::LetStmt {
                pattern: Pattern::Identifier(name),
                value: Some(Expr::Lambda { params, .. }),
                mutability: Mutability::Immutable,
                ..
            }) if params.iter().any(|p| p.default.is_some()) => {
                Some((name, params.iter().map(|p| p.default.clone()).collect()))
            }
            _ => None,
        };
        ctx.lowering_val_lambda = defaults.is_some();
        let statements = self.lower_node_inner(node, ctx)?;
        ctx.lowering_val_lambda = false;
        if let Some((name, defaults)) = defaults {
            if let Some(slot) = ctx.lookup(name) {
                ctx.closure_param_defaults.insert(slot, defaults);
                ctx.default_lambda_slots.insert(slot);
            }
        }
        Ok(statements)
    }

    fn lower_node_inner(&mut self, node: &Node, ctx: &mut FunctionContext) -> LowerResult<Vec<HirStmt>> {
        if let Some(span) = node.span() {
            self.current_stmt_line = Some(span.line);
        }
        match node {
            Node::Let(let_stmt) => {
                if let Some(message) = crate::impl_duplicate_check::let_literal_mismatch(let_stmt) {
                    return Err(LowerError::Unsupported(message));
                }
                // Check for tuple/array pattern destructuring: val (a, b) = expr / val [p, q] = expr
                // Also handle Pattern::Typed wrapping a sequence pattern
                let inner_pattern = match &let_stmt.pattern {
                    Pattern::Typed { pattern, .. } => pattern.as_ref(),
                    p => p,
                };
                if let Pattern::Tuple(patterns) | Pattern::Array(patterns) = inner_pattern {
                    return self.lower_tuple_destructuring(patterns, let_stmt, ctx);
                }

                // Extract type annotation from either let_stmt.ty OR Pattern::Typed
                // BEFORE lowering the value so generic calls like `iter.collect()`
                // can infer their target container type from `let x: List<i64> = ...`.
                let pattern_type = Self::extract_pattern_type(&let_stmt.pattern);
                let explicit_target_ty = if let Some(t) = &let_stmt.ty {
                    self.resolve_type(t).ok()
                } else if let Some(pt) = pattern_type {
                    self.resolve_type(pt).ok()
                } else {
                    None
                };

                // Todo 1121: an unannotated lambda local whose uses in this
                // function all agree on one concrete signature lowers its
                // lambda with that signature as the expected type.
                let inferred_lambda_ty = if explicit_target_ty.is_none() && matches!(let_stmt.value, Some(Expr::Lambda { .. })) {
                    ctx.inferred_lambda_sigs.get(&(let_stmt as *const ast::LetStmt as usize)).copied()
                } else {
                    None
                };

                // Lower the value first (if present) to get the actual TypeId
                // This avoids the issue where infer_type and lower_expr create
                // different TypeIds for the same type (e.g., array types)
                let mut value = if let Some(v) = &let_stmt.value {
                    let prev_expected = std::mem::replace(
                        &mut self.expected_target_type,
                        explicit_target_ty
                            .or(inferred_lambda_ty)
                            .filter(|ty| *ty != TypeId::ANY && *ty != TypeId::VOID),
                    );
                    let lowered = self.lower_expr(v, ctx);
                    self.expected_target_type = prev_expected;
                    // `val a = x` under a presence guard binds the payload
                    // (the alias inherits the narrowing); `val a: T? = x`
                    // keeps the Option.
                    let val = match explicit_target_ty {
                        Some(slot) if self.is_optional_source_type(slot) => {
                            let val = self.narrowed_value_for_slot(lowered?, slot, ctx);
                            self.coerce_numeric_for_float_slot(val, slot)
                        }
                        _ => {
                            let value = Self::narrowed_payload_read(lowered?, ctx);
                            if ctx.tested_accessor_lets.contains(&(let_stmt as *const ast::LetStmt as usize)) {
                                self.array_accessor_as_optional(value)
                            } else if let Some(slot) = explicit_target_ty {
                                let value = self.narrowed_value_for_slot(value, slot, ctx);
                                let value = self.coerce_numeric_for_float_slot(value, slot);
                                self.guard_absent_accessor_into_plain(value, v, slot, ctx)
                            } else {
                                value
                            }
                        }
                    };
                    Some(val)
                } else {
                    None
                };
                if matches!(inner_pattern, Pattern::Wildcard) {
                    return Ok(value.map(HirStmt::Expr).into_iter().collect());
                }

                // Use explicit type annotation if provided, otherwise use the
                // type from the lowered value to ensure TypeId consistency
                let has_explicit_type = let_stmt.ty.is_some() || pattern_type.is_some();
                if !has_explicit_type {
                    if let (Some(sig), Some(v)) = (inferred_lambda_ty, value.as_mut()) {
                        // Validate the lowered result before retagging it with
                        // the signature inferred from later assignments.
                        self.check_callable_slot_evidence(sig, v.ty, v, ctx)?;
                        if self.unify_fn_types(sig, v.ty).is_none() {
                            let name = Self::extract_pattern_name(&let_stmt.pattern).unwrap_or_default();
                            return Err(LowerError::Unsupported(format!(
                                "{} type mismatch: unannotated lambda `{name}` infers `{}` from its uses in this function, but its body has type `{}`; give the local its function type (`var {name}: fn(..) -> .. = ..`)",
                                super::error::LOWERING_TYPE_ERROR_TAG,
                                self.signature_type_name(sig),
                                self.signature_type_name(v.ty)
                            )));
                        }
                        v.ty = sig;
                    }
                }
                let mut ty = if let Some(t) = &let_stmt.ty {
                    // Type on the let statement itself
                    self.resolve_type(t)?
                } else if let Some(pt) = pattern_type {
                    // Type annotation on the pattern (var x: T = v)
                    self.resolve_type(pt)?
                } else if let Some(ref v) = value {
                    self.global_fn_value_type(v).unwrap_or(v.ty)
                } else if self.lenient_types {
                    TypeId::ANY
                } else {
                    return Err(LowerError::CannotInferType);
                };
                if has_explicit_type {
                    if let Some(v) = value.as_ref() {
                        let slot = format!(
                            "binding `{}`",
                            Self::extract_pattern_name(&let_stmt.pattern).unwrap_or_default()
                        );
                        self.reject_callable_for_enum_slot(ty, v, &slot)?;
                        self.reject_scalar_for_struct_slot(ty, v, &slot, Some(ctx))?;
                        self.reject_float_join_for_int_slot(ty, v, &slot, ctx)?;
                        self.reject_out_of_range_literal(ty, v, &slot)?;
                        self.reject_array_element_mismatch_at(ty, v, &slot, let_stmt.span.line)?;
                        self.reject_closure_early_return_mismatch(ty, v, &slot, ctx)?;
                    }
                }

                let name = Self::extract_pattern_name(&let_stmt.pattern).unwrap_or_else(|| {
                    if self.lenient_types {
                        // In lenient mode, generate a dummy name for complex patterns (e.g., Wildcard)
                        format!("_discard_{}", ctx.locals.len())
                    } else {
                        String::new()
                    }
                });
                if name.is_empty() {
                    return Err(LowerError::LetBindingFailed {
                        pattern: format!("{:?}", let_stmt.pattern),
                    });
                }

                // Keep an authored `Result<T, E>` annotation available to
                // property projection.  On the Windows bootstrap path a
                // generic local can arrive at expression lowering as i64;
                // using the annotation here prevents `value.ok` / `value.err`
                // from being mis-routed through struct-field lowering.
                let result_projection_type = if let Some(ast::Type::Generic { name: family, args }) =
                    let_stmt.ty.as_ref().or(pattern_type)
                {
                    if family == "Result" && args.len() == 2 {
                        if let (Ok(ok_ty), Ok(err_ty)) = (self.resolve_type(&args[0]), self.resolve_type(&args[1])) {
                            Some((ok_ty, err_ty))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };

                let is_untyped_empty_array_binding = !has_explicit_type
                    && value
                        .as_ref()
                        .is_some_and(|expr| matches!(&expr.kind, HirExprKind::Array(items) if items.is_empty()));
                if is_untyped_empty_array_binding {
                    let any_array_ty = self.module.types.register(HirType::Array {
                        element: TypeId::ANY,
                        size: Some(0),
                    });
                    if let Some(expr) = value.as_mut() {
                        expr.ty = any_array_ty;
                    }
                    ty = any_array_ty;
                }

                // W1003: Check for mutable binding with shared pointer type.
                //
                // Gate on the SYNTACTIC annotation, not the resolved TypeId:
                // `resolve_type` represents `T?` (Optional) as
                // `HirType::Pointer { kind: Shared }` purely as a nullable-pointer
                // representation, so `is_shared_pointer` cannot tell `*T` from `T?`.
                // Without this gate every `var x: T? = nil` — the idiomatic
                // "search loop assigns Some(hit)" form — was rejected as a
                // shared-pointer rebinding, which is not what W1003 means and
                // aborted HIR lowering for the whole module. The rule still
                // fires for genuine `var x: *T`.
                let annotated_optional = let_stmt
                    .ty
                    .as_ref()
                    .or(pattern_type)
                    .is_some_and(|t| matches!(t, ast::Type::Optional(_)));
                let tested_accessor = ctx.tested_accessor_lets.contains(&(let_stmt as *const ast::LetStmt as usize));
                if !annotated_optional && !tested_accessor {
                    self.check_mutable_shared_binding(&name, ty, let_stmt.mutability, let_stmt.span);
                }

                // W1002: Check for implicit unique pointer copy (unless explicit move)
                if let Some(ref v) = value {
                    // Check if the original AST expression is a move expression
                    let is_explicit_move = if let Some(ast_value) = &let_stmt.value {
                        Self::is_move_expr(ast_value)
                    } else {
                        false
                    };
                    self.check_unique_copy(v, let_stmt.span, is_explicit_move);
                }

                // Register variable with lifetime context for tracking
                let current_lifetime = self.lifetime_context.current_lifetime();
                let origin = ReferenceOrigin::Local {
                    name: name.clone(),
                    scope: current_lifetime,
                };
                self.lifetime_context.register_variable(&name, origin);

                // When the binding's TypeId erased to ANY, recover the AUTHORED
                // return type NAME of an initializing static call. This is the
                // registration-INDEPENDENT counterpart to the parameter hint
                // (`LocalVar::type_name_hint`): `expr/access.rs` resolves an
                // ANY receiver on an ambiguous field BY NAME through the
                // whole-program `global_struct_defs`, so a name is enough and no
                // TypeId ever has to resolve. `var compiler_config =
                // CompilerConfig.from_env()` in `CompileContext.create` was
                // reading `mcdc_owner_bytes` at MirLowering's index 26 (0xd0,
                // 96 bytes past a 112-byte object) instead of CompilerConfig's
                // index 10 (0x50) for exactly this reason.
                //
                // The name comes from the callee's DECLARED return type, never
                // from the callee type name itself: `Foo.parse() -> text` must
                // NOT hint "Foo". No declared row means no hint — never a guess.
                // When the authored return type is a type this module HAS
                // registered, upgrade the binding's TypeId outright instead of
                // stopping at the name hint. The name hint has exactly one
                // consumer — `expr/access.rs`'s ambiguous-FIELD recovery — so on
                // its own it leaves the local at ANY, and an ANY receiver makes
                // MIR emit a BARE `MethodCallStatic{"find"}` whose name
                // codegen's `is_bare_builtin_collection_method` heuristic routes
                // to the builtin `rt_find` before any user-method resolution.
                // That reads a type header class instances do not carry and
                // traps the riscv64 guest.
                //
                // This reproduces exactly what annotating the local
                // (`var reg: DispatchRegistry = DispatchRegistry.new_for_test()`)
                // was measured to do in the bug record's controlled experiment:
                // the local becomes a real TypeId and BOTH `reg.find(...)` and
                // `reg.register(...)` lower qualified. Riding the existing
                // TypeId path rather than teaching method-call lowering a second
                // name-hint mechanism.
                //
                // Gated on `ty == TypeId::ANY`, so an authored type is never
                // overridden: the only bindings affected are ones that were
                // already erased. The name hint is still recorded when lookup
                // finds nothing, preserving the registration-independent
                // field-access recovery for unregistered cross-module types.
                //
                // doc/08_tracking/bug/riscv64_erased_receiver_routes_class_method_to_rt_find_2026-08-31.md
                if ty == TypeId::ANY {
                    if let Some(init) = &let_stmt.value {
                        if let Some((hint, wrapped)) = self.static_call_return_type_name_parts(init) {
                            // A WRAPPED return (`-> T?`) contributes the name
                            // only: the value is an optional, so upgrading the
                            // local's TypeId to bare `T` would make every field
                            // read address the payload's slots through the
                            // wrapper. Unwrapped `-> T` keeps the existing
                            // TypeId upgrade.
                            match self.module.types.lookup(&hint) {
                                Some(resolved) if !wrapped && resolved != TypeId::ANY => ty = resolved,
                                _ => {
                                    ctx.static_call_type_hints.insert(name.clone(), hint);
                                }
                            }
                        }
                    }
                }
                let trait_dispatch_owner = self.declared_local_trait_owner(
                    let_stmt.ty.as_ref().or(pattern_type), let_stmt.value.as_ref(), ctx,
                );
                let unit_kind = match (&let_stmt.ty, &let_stmt.value) {
                    (Some(t), _) => Self::simple_type_name(t).and_then(|n| self.unit_kind_of_type_name(&n)),
                    (None, Some(init)) => match self.unit_kind_of_expr(init, ctx) {
                        super::type_registration::UnitKind::Unit(u) => Some(Some(u)),
                        super::type_registration::UnitKind::Raw => Some(None),
                        super::type_registration::UnitKind::Unknown => None,
                    },
                    _ => None,
                };
                let type_name = match (&let_stmt.ty, &let_stmt.value) {
                    _ if unit_kind.is_some() => None,
                    (Some(t), _) => Self::simple_type_name(t),
                    (None, Some(init)) => self.type_name_of_expr(init, ctx),
                    _ => None,
                };
                let lambda_sig = match (&let_stmt.ty, &let_stmt.value) {
                    (None, Some(Expr::Lambda { params, body, .. })) => Some(self.lambda_unit_sig(params, body, ctx)),
                    _ => None,
                };
                ctx.bind_local_unit_facts(&name, unit_kind, type_name, lambda_sig);
                let is_user_val = !let_stmt.mutability.is_mutable() && !name.starts_with('$') && !name.starts_with("__");
                let local_index = ctx.add_local(name, ty, let_stmt.mutability);
                if ctx.tested_accessor_lets.contains(&(let_stmt as *const ast::LetStmt as usize)) {
                    ctx.tested_accessor_locals.insert(local_index);
                }
                if is_user_val {
                    // `val r = @address(a) @volatile var: u32` names a device
                    // register: `r = 1` writes to it.
                    let device = matches!(let_stmt.value, Some(Expr::VolatileAccess { mutable: true, .. }));
                    if value.is_some() && !device {
                        ctx.initialized_val_locals.insert(local_index);
                    }
                }
                if value.as_ref().is_some_and(|v| self.value_has_unproven_array(v, ctx)) {
                    ctx.unproven_value_locals.insert(local_index);
                }
                if !has_explicit_type && value.as_ref().is_some_and(|v| self.is_erased_runtime_value_expr(v, Some(ctx))) {
                    ctx.erased_runtime_value_locals.insert(local_index);
                }
                if !let_stmt.mutability.is_mutable() {
                    if let (Some(owner), Some(init)) = (self.unannotated_fn_value_owner.get(&ty), value.as_ref()) {
                        if Self::stable_named_function(init, owner, ctx) {
                            ctx.stable_named_fn_locals.insert(local_index);
                        }
                    }
                }
                if has_explicit_type && matches!(self.module.types.get(ty), Some(HirType::Function { .. })) {
                    if let Some(init) = value.as_ref() {
                        let target = HirExpr { ty, kind: HirExprKind::Local(local_index) };
                        self.reject_scalar_into_function_local(&target, init, ctx)?;
                    }
                }
                if let_stmt.ty.is_none() && pattern_type.is_none() {
                    self.bind_uninferred_local(local_index, value.as_ref(), ctx);
                }
                ctx.locals[local_index].trait_dispatch_owner = trait_dispatch_owner;
                // Record closure early-return types on every local bound to a
                // closure (immutable or mutable), propagating through aliases
                // so later fn-slot writes and call-argument checks judge every
                // early `return` against the slot's declared result type.
                if let Some(early_returns) = value
                    .as_ref()
                    .map(|v| self.closure_early_return_types(v, ctx))
                    .filter(|rets| !rets.is_empty())
                {
                    ctx.fn_local_early_returns.insert(local_index, early_returns);
                }
                // An immutable local bound to a lambda, or to another such
                // local, is known to hold a lambda closure (todo 1110).
                if matches!(let_stmt.mutability, ast::Mutability::Immutable) {
                    if let Some(v) = value.as_ref() {
                        if let Some(sig) = self.lambda_closure_signature(v, ctx) {
                            let origin = match v.kind {
                                HirExprKind::Local(src) => {
                                    let orig = ctx.canonical_fn_local(src);
                                    ctx.fn_local_origins.insert(local_index, orig);
                                    orig
                                }
                                _ => local_index,
                            };
                            ctx.fn_local_resolved_sigs.entry(origin).or_insert(sig);
                            if origin == local_index {
                                if let HirExprKind::Lambda { params, .. } = &v.kind {
                                    ctx.fn_local_param_names.insert(origin, params.iter().map(|(name, _)| name.clone()).collect());
                                }
                                if let Some(proof) = self.lambda_array_proof(v, ctx) {
                                    ctx.fn_local_array_proofs.insert(local_index, proof);
                                }
                            }
                            // Scanned only for the rare closure whose result
                            // holds an array literal.
                            if self.fn_result_holds_array_literal(sig) && self.closure_result_is_tail_only(v, ctx) {
                                ctx.fn_locals_literal_tail_only.insert(origin);
                            }
                        }
                    }
                }
                self.record_optional_trait_payload(let_stmt.ty.as_ref().or(pattern_type), local_index, ctx);
                if let_stmt.ty.is_none() && pattern_type.is_none() {
                    self.record_optional_trait_payload_from_init(let_stmt.value.as_ref(), local_index, ctx);
                }
                if let Some(result_payload_types) = result_projection_type {
                    ctx.result_projection_types.insert(local_index, result_payload_types);
                }
                if matches!(let_stmt.mutability, ast::Mutability::Immutable)
                    && matches!(let_stmt.value, Some(Expr::ExistsCheck(_)))
                {
                    ctx.exists_check_locals.insert(local_index);
                }
                if is_untyped_empty_array_binding {
                    self.untyped_empty_array_locals.insert(local_index);
                } else if !has_explicit_type
                    && matches!(
                        self.module.types.get(ty),
                        Some(HirType::Array { element, .. }) if *element == TypeId::I64
                    )
                {
                    self.undeclared_i64_array_locals.insert(local_index);
                }

                // An explicitly annotated numeric binding whose initializer
                // lowers to a DIFFERENT numeric type used to reach the backend
                // as a bare store of the initializer's value: the JIT slot then
                // read back 0 (`val m: i64 = 7.9` printed 0, and the
                // renderer's `var ix0: i64 = min_x` rasterized with a zeroed
                // origin), while the interpreter coerced at the binding. Reuse
                // the explicit `as` cast so both engines honour the annotation
                // identically: truncate toward zero and narrow to the declared
                // width, exactly like `x as T` in both engines.
                // Bug: engine_specs_spec_runner_interpreter_divergence_2026-09-16 (shape 4).
                if has_explicit_type
                    && value
                        .as_ref()
                        .is_some_and(|v| v.ty != ty && Self::is_numeric_type_id(v.ty) && Self::is_numeric_type_id(ty))
                {
                    let init = value.take().expect("checked above");
                    value = Some(HirExpr {
                        kind: HirExprKind::Cast {
                            expr: Box::new(init),
                            target: ty,
                        },
                        ty,
                    });
                }

                if let_stmt.mutability == Mutability::Immutable
                    && value.as_ref().is_some_and(|value| self.is_thread_safe_function(value, ctx))
                {
                    ctx.thread_safe_functions.insert(local_index);
                }
                Ok(vec![HirStmt::Let { local_index, ty, value }])
            }

            Node::Assignment(assign) => {
                if compound_assign_binop(assign.op).is_some() {
                    if let Some(stmts) = self.lower_unwrap_place_compound_assign(assign, ctx)? {
                        return Ok(stmts);
                    }
                }
                // A local named `vec` must win over the SIMD literal form:
                // the parser reads `vec[...]` as Expr::VecLiteral without
                // scope knowledge, so `vec[i] = x` reached MIR as a
                // VecLiteral lvalue and failed with "complex lvalue".
                // When a single-element literal's `vec` is bound, rewrite
                // the target to an ordinary index assignment.
                // Bug: local_named_vec_makes_index_assignment_a_vec_literal_lvalue_2026-09-05
                let vec_index_target;
                let assign_target = if let ast::ast::Expr::VecLiteral(elements) = &assign.target {
                    if elements.len() == 1
                        && (ctx.lookup("vec").is_some() || self.globals.contains_key("vec"))
                    {
                        vec_index_target = ast::ast::Expr::Index {
                            receiver: Box::new(ast::ast::Expr::Identifier("vec".to_string())),
                            index: Box::new(elements[0].clone()),
                        };
                        &vec_index_target
                    } else {
                        &assign.target
                    }
                } else {
                    &assign.target
                };
                // MUST run BEFORE lowering the target: lowering a bare, unbound
                // identifier in assignment position is exactly what mints the
                // fresh local that shadows the receiver's field and swallows the
                // write. Checking afterwards would inspect the already-created
                // local and see nothing wrong.
                for target in assignment_target_names(assign_target) {
                    match target {
                        PlaceSubject::Name(name) => Self::clear_presence_guard(name, ctx),
                        PlaceSubject::Place(key) => Self::clear_presence_guard(&key, ctx),
                    }
                }
                if let ast::ast::Expr::Identifier(name) = assign_target {
                    self.check_implicit_self_field_assignment(name, ctx)?;
                    self.check_ambiguous_private_global(name, ctx)?;
                    self.check_unlisted_selective_global(name, ctx)?;
                    self.ensure_local_use_unflattened_global_materialized(name);

                    // Implicit local declaration: a PLAIN `n = 5` whose target is a
                    // bare identifier bound to nothing — not a local, not a module
                    // global, not a callable, not an import alias, not an `@extern` —
                    // declares a fresh function-scoped mutable local, matching the
                    // interpreter's semantics. Without this, the target fell through
                    // `lower_identifier`'s lenient fallback to `Global(name)`, the
                    // store became a GlobalStore to an undeclared symbol, and every
                    // later READ failed codegen with `GlobalLoad: unresolved
                    // identifier` — silently de-JITing the whole module (bug:
                    // jit_cannot_compile_print_int_2026-08-18, whose real scope is
                    // ALL bare-assignment locals, not print). Compound assignment
                    // (`n += 1`) reads the target first, so an unknown name there
                    // stays an error path, not a minting site.
                    if compound_assign_binop(assign.op).is_none()
                        && !name.starts_with('@')
                        && ctx.lookup(name).is_none()
                        && self.resolve_flatten_owned_global(name).is_none()
                        && self.resolve_import_alias(name).is_none()
                        && self.named_callable_value_type(name).is_none()
                        && !self.globals.contains_key(name.as_str())
                        && self.promote_glob_private_global(name)?.is_none()
                    {
                        let value = self.lower_expr(&assign.value, ctx)?;
                        let ty = value.ty;
                        let current_lifetime = self.lifetime_context.current_lifetime();
                        let origin = ReferenceOrigin::Local {
                            name: name.clone(),
                            scope: current_lifetime,
                        };
                        self.lifetime_context.register_variable(name, origin);
                        let local_index = ctx.add_local(name.clone(), ty, Mutability::Mutable);
                        return Ok(vec![HirStmt::Let {
                            local_index,
                            ty,
                            value: Some(value),
                        }]);
                    }
                }

                if let ast::ast::Expr::FieldAccess { receiver, field } = assign_target {
                    if let super::type_registration::UnitKind::Unit(unit_name) =
                        self.unit_kind_of_expr(receiver, ctx)
                    {
                        return Err(LowerError::Unsupported(format!(
                            "[W-UNIT-WRITE] cannot write field `{field}` of unit/newtype `{unit_name}` in place (a write in place skips constraint checks); store a new value, `p = {unit_name}(...)`"
                        )));
                    }
                    if field == "value" && !self.record_unit_scalars.is_empty() {
                        if let Ok(recv_hir) = self.lower_expr(receiver, ctx) {
                            if Self::is_scalar_type(self.module.types.get(recv_hir.ty)) {
                                return Err(LowerError::Unsupported(
                                    "[W-UNIT-WRITE] cannot write field `value` of unit/newtype in place (a write in place skips constraint checks); store a new value, `p = T(...)`".to_string(),
                                ));
                            }
                        }
                    }
                    if compound_assign_binop(assign.op).is_none() {
                        if let Some(setter) = self.setter_forward_name(receiver, field, ctx) {
                            let call = ast::ast::Expr::MethodCall {
                                receiver: receiver.clone(),
                                method: setter,
                                args: vec![ast::ast::Argument::new(None, assign.value.clone())],
                                generic_args: vec![],
                            };
                            return Ok(vec![HirStmt::Expr(self.lower_expr(&call, ctx)?)]);
                        }
                    } else if let Some(op) = compound_assign_ast_binop(assign.op) {
                        // `recv.prop op= v` through a getter/setter pair: the
                        // RHS into a temporary first, then one getter read and
                        // one setter write (owner contract 2026-11-06). Only a
                        // bare variable receiver qualifies, so naming it twice
                        // evaluates nothing twice; the read re-uses the
                        // ordinary get_/is_ forwarding of `recv.prop`.
                        // Bug: doc/08_tracking/bug/compound_assign_through_property_setter_fails_seed_2026-11-06.md
                        if ast_receiver_is_variable_path(receiver) {
                            if let Some(setter) = self.setter_forward_name(receiver, field, ctx) {
                                let value = self.lower_expr(&assign.value, ctx)?;
                                let rhs_ty = value.ty;
                                let rhs_name = format!("$aug_rhs_{}", ctx.locals.len());
                                let rhs_local = ctx.add_local(rhs_name.clone(), rhs_ty, Mutability::Immutable);
                                let mut stmts =
                                    vec![HirStmt::Let { local_index: rhs_local, ty: rhs_ty, value: Some(value) }];
                                let combined = ast::ast::Expr::Binary {
                                    op,
                                    left: Box::new(assign_target.clone()),
                                    right: Box::new(ast::ast::Expr::Identifier(rhs_name)),
                                };
                                let call = ast::ast::Expr::MethodCall {
                                    receiver: receiver.clone(),
                                    method: setter,
                                    args: vec![ast::ast::Argument::new(None, combined)],
                                    generic_args: vec![],
                                };
                                stmts.push(HirStmt::Expr(self.lower_expr(&call, ctx)?));
                                return Ok(stmts);
                            }
                        }
                    }
                }

                if !ctx.tested_accessor_locals.is_empty() {
                    // A write names the place, not its value.
                    ctx.tested_accessor_reads.insert(assign_target as *const Expr as usize);
                }
                let target = self.lower_expr(assign_target, ctx)?;
                if let HirExprKind::Local(local_index) = target.kind {
                    if ctx.initialized_val_locals.contains(&local_index) {
                        self.locate_in_function(Err(LowerError::Unsupported(format!(
                            "{}: cannot assign to const '{}'",
                            crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                            ctx.locals[local_index].name
                        ))))?;
                    }
                } else if let HirExprKind::Global(ref global_name) = target.kind {
                    if self.immutable_globals.contains(global_name) {
                        if self
                            .current_function_name
                            .as_deref()
                            .is_some_and(|name| name.starts_with("__module_init_"))
                        {
                            // Freestanding / SimpleOS module-global init synthesizes
                            // `__module_init_*` functions that assign runtime initializers
                            // into module `val`/`const`/immutable `static` slots.
                            self.module.dynamic_init_globals.insert(global_name.clone());
                        } else {
                            self.locate_in_function(Err(LowerError::Unsupported(format!(
                                "{}: cannot assign to const '{}'",
                                crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                                global_name
                            ))))?;
                        }
                    }
                }
                // A lambda (or a `>>` composition) written into a
                // function-typed local takes its parameter and result types
                // from the local, as a `let` with an annotation does (todo 1110).
                let fn_target = matches!(target.kind, HirExprKind::Local(_))
                    && matches!(self.module.types.get(target.ty), Some(HirType::Function { .. }));
                // (An operand lambda of `>>` / `<<` would itself pick up the
                // slot's type, which is only right for the inner one: keep
                // those as they are.)
                let takes_slot_type = match &assign.value {
                    ast::ast::Expr::Lambda { .. } => true,
                    ast::ast::Expr::Binary {
                        op: ast::ast::BinOp::ShiftRight | ast::ast::BinOp::ShiftLeft | ast::ast::BinOp::Compose,
                        left,
                        right,
                    } => {
                        !matches!(**left, ast::ast::Expr::Lambda { .. })
                            && !matches!(**right, ast::ast::Expr::Lambda { .. })
                    }
                    _ => false,
                };
                let array_literal = matches!(assign.value, Expr::Array(_) | Expr::ArrayRepeat { .. })
                    && matches!(self.module.types.get(target.ty), Some(HirType::Array { .. }));
                let optional_array_target = compound_assign_binop(assign.op).is_none()
                    && matches!(
                        self.module.types.get(target.ty),
                        Some(HirType::Array { element, .. }) if self.is_optional_source_type(*element)
                    );
                let expected = ((fn_target && takes_slot_type) || array_literal || optional_array_target).then_some(target.ty);
                let value = match expected {
                    Some(fn_ty) => {
                        let prev_expected = std::mem::replace(&mut self.expected_target_type, Some(fn_ty));
                        let lowered = self.lower_expr(&assign.value, ctx);
                        self.expected_target_type = prev_expected;
                        lowered?
                    }
                    // `flag = opt.?` or `flag = if c: opt.? else: false` on a
                    // `bool` place stores the presence test, not the `T?` value
                    // whose nil word 3 reads back as true.
                    None if target.ty == TypeId::BOOL && compound_assign_binop(assign.op).is_none() => {
                        if matches!(assign.value, Expr::ExistsCheck(_)) {
                            self.lower_condition(&assign.value, ctx)?
                        } else {
                            let prev_expected = std::mem::replace(&mut self.expected_target_type, Some(TypeId::BOOL));
                            let lowered = self.lower_expr(&assign.value, ctx);
                            self.expected_target_type = prev_expected;
                            lowered?
                        }
                    }
                    None if compound_assign_binop(assign.op).is_none()
                        && (matches!(target.ty, TypeId::F32 | TypeId::F64)
                            || matches!(
                                self.option_payload(target.ty)
                                    .or_else(|| self.optional_enum_payload_inner(target.ty)),
                                Some(TypeId::F32 | TypeId::F64)
                            )
                            || match self.module.types.get(target.ty) {
                                Some(HirType::Dict { value, .. }) => {
                                    matches!(*value, TypeId::F32 | TypeId::F64)
                                        || matches!(
                                            self.option_payload(*value)
                                                .or_else(|| self.optional_enum_payload_inner(*value)),
                                            Some(TypeId::F32 | TypeId::F64)
                                        )
                                }
                                Some(HirType::Tuple(elems)) => elems.iter().any(|e| {
                                    matches!(*e, TypeId::F32 | TypeId::F64)
                                        || matches!(
                                            self.option_payload(*e)
                                                .or_else(|| self.optional_enum_payload_inner(*e)),
                                            Some(TypeId::F32 | TypeId::F64)
                                        )
                                }),
                                _ => false,
                            }) =>
                    {
                        let prev_expected = std::mem::replace(&mut self.expected_target_type, Some(target.ty));
                        let lowered = self.lower_expr(&assign.value, ctx);
                        self.expected_target_type = prev_expected;
                        lowered?
                    }
                    None => self.lower_expr(&assign.value, ctx)?,
                };
                let value = if self.is_optional_source_type(target.ty) {
                    self.narrowed_value_for_slot(value, target.ty, ctx)
                } else {
                    Self::narrowed_payload_read(value, ctx)
                };
                let value = if compound_assign_binop(assign.op).is_none() {
                    let value = self.narrowed_value_for_slot(value, target.ty, ctx);
                    let value = self.coerce_numeric_for_float_slot(value, target.ty);
                    let value = self.guard_absent_accessor_into_plain(value, &assign.value, target.ty, ctx);
                    self.coerce_array_store(&target, value, ctx)?
                } else {
                    value
                };
                self.reject_float_join_for_int_slot(target.ty, &value, "the assignment target", ctx)?;
                // A compound assignment's right operand is not the stored
                // value (`x -= 200` on an i8 holding 100 stores -100).
                if compound_assign_binop(assign.op).is_none() {
                    self.reject_out_of_range_literal(target.ty, &value, "the assignment target")?;
                    self.reject_scalar_for_struct_slot(target.ty, &value, "the assignment target", Some(ctx))?;
                }
                let value = if compound_assign_binop(assign.op).is_none()
                    && ((matches!(value.ty, TypeId::F32 | TypeId::F64)
                        && Self::is_numeric_type_id(target.ty)
                        && !matches!(target.ty, TypeId::F32 | TypeId::F64))
                        || (matches!(target.kind, HirExprKind::Index { .. })
                            && matches!(
                                target.ty,
                                TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::U8 | TypeId::U16 | TypeId::U32
                            )
                            && value.ty != target.ty
                            && Self::is_numeric_type_id(value.ty)))
                {
                    HirExpr {
                        kind: HirExprKind::Cast {
                            expr: Box::new(value),
                            target: target.ty,
                        },
                        ty: target.ty,
                    }
                } else {
                    value
                };
                self.reject_scalar_into_function_local(&target, &value, ctx)?;
                if let HirExprKind::Local(index) = target.kind {
                    if self.value_has_unproven_array(&value, ctx) {
                        ctx.unproven_value_locals.insert(index);
                    }
                    if compound_assign_binop(assign.op).is_none()
                        && self.is_erased_runtime_value_expr(&value, Some(ctx))
                    {
                        ctx.erased_runtime_value_locals.insert(index);
                    } else {
                        ctx.erased_runtime_value_locals.remove(&index);
                    }
                }
                // Field/index fn-typed slots also reject closures with
                // incompatible early returns; local targets are already checked
                // above and record any reassigned closure's early returns.
                if !matches!(target.kind, HirExprKind::Local(_)) {
                    self.reject_closure_early_return_mismatch(target.ty, &value, "the assignment target", ctx)?;
                } else if let HirExprKind::Local(idx) = target.kind {
                    let early_returns = self.closure_early_return_types(&value, ctx);
                    if !early_returns.is_empty() {
                        let entry = ctx.fn_local_early_returns.entry(idx).or_default();
                        for ret_ty in early_returns {
                            if !entry.contains(&ret_ty) {
                                entry.push(ret_ty);
                            }
                        }
                    }
                }
                // An untyped `var w = []` has no declared element type yet:
                // its default element is not a word-array declaration.
                let untyped_empty = matches!(target.kind, HirExprKind::Local(i) if self.untyped_empty_array_locals.contains(&i));
                if !untyped_empty {
                    self.reject_array_element_mismatch_at(target.ty, &value, "the assignment target", assign.span.line)?;
                }
                if compound_assign_binop(assign.op).is_none() {
                    self.check_unguarded_option_assign(assign_target, &target, &value, assign.span.line, ctx)?;
                }

                // E1052: Check for self mutation in immutable fn method
                self.check_self_mutation_in_fn_method(&target, ctx)?;

                // W1001: Check for shared pointer mutation
                self.check_shared_mutation(&target, assign.span);

                // W1006: Check for mutation without proper capability
                let has_mut = self.expr_has_mut_capability(&target, ctx);
                self.check_mutation_capability(&target, assign.span, has_mut);

                // E2006: Check for storage escape (assigning short-lived ref to longer-lived location)
                // If target is a field access and value is a local reference, check lifetimes
                if let HirExprKind::FieldAccess { receiver, .. } = &target.kind {
                    if self.is_reference_type(value.ty) {
                        // Get target's lifetime (from receiver)
                        if let HirExprKind::Local(target_idx) = &receiver.kind {
                            if let Some(target_local) = ctx.get_local(*target_idx) {
                                let target_origin =
                                    self.lifetime_context.get_variable_origin(&target_local.name).cloned();

                                // Get value's lifetime
                                if let HirExprKind::Local(value_idx) = &value.kind {
                                    if let Some(value_local) = ctx.get_local(*value_idx) {
                                        let value_origin =
                                            self.lifetime_context.get_variable_origin(&value_local.name).cloned();

                                        if let (Some(t_origin), Some(v_origin)) = (target_origin, value_origin) {
                                            let target_lt = t_origin.lifetime();
                                            let value_lt = v_origin.lifetime();
                                            // Check if value lifetime is shorter than target
                                            self.lifetime_context.check_storage(value_lt, target_lt, assign.span);
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if let HirExprKind::Local(target_idx) = &target.kind {
                    // E2001: Check for escaping reference (assigning a short-lived
                    // reference to a longer-lived local).
                    //
                    // The E2006 check above only fires when the assignment target is a
                    // field access. A plain `outer = inner` across scopes is the same
                    // lifetime relation with the same consequence, and nothing caught
                    // it: `check_escape` had no production caller at all, so
                    // `LifetimeViolation::EscapingReference` was unconstructible outside
                    // its own unit test even though every consumer downstream already
                    // renders it.
                    if self.is_reference_type(value.ty) {
                        if let HirExprKind::Local(value_idx) = &value.kind {
                            let target_origin = ctx
                                .get_local(*target_idx)
                                .and_then(|local| self.lifetime_context.get_variable_origin(&local.name).cloned());
                            let value_origin = ctx
                                .get_local(*value_idx)
                                .and_then(|local| self.lifetime_context.get_variable_origin(&local.name).cloned());

                            if let (Some(t_origin), Some(v_origin)) = (target_origin, value_origin) {
                                let target_lt = t_origin.lifetime();
                                let value_lt = v_origin.lifetime();
                                self.lifetime_context
                                    .check_escape(value_lt, target_lt, v_origin, assign.span);
                            }
                        }
                    }
                }

                // Augmented assignment (`x += v`, `x -= v`, ...) must be desugared to
                // `x = x <op> v`. HirStmt::Assign carries no operator, so without this
                // the operator was silently DROPPED and `x += v` stored a bare `v`
                // (bug: jit_struct_field_compound_assign_loads_zero_2026-07-27). The
                // tree-walking interpreter has its own path and was unaffected, which is
                // why no spec ever caught it.
                //
                // Applied after the checks above so every existing diagnostic still sees
                // the user-written right-hand side rather than the synthesized binary op.
                // Evaluation order contract (owner decision 2026-11-06, data plan
                // W2a): RHS first, then the place once, then one read and one
                // write. A non-trivial RHS is hoisted into a temporary first;
                // when the place's root or an index on its path may run user
                // code, those are hoisted too (outer to inner) so the read and
                // the write reuse them instead of re-evaluating the place.
                let mut prelude: Vec<HirStmt> = Vec::new();
                let (target, value) = match compound_assign_binop(assign.op) {
                    Some(op) => {
                        let value = if hir_expr_is_stable_operand(&value) {
                            value
                        } else {
                            let rhs_ty = value.ty;
                            let rhs_local = ctx.add_local(
                                format!("$aug_rhs_{}", ctx.locals.len()),
                                rhs_ty,
                                Mutability::Immutable,
                            );
                            prelude.push(HirStmt::Let { local_index: rhs_local, ty: rhs_ty, value: Some(value) });
                            HirExpr { ty: rhs_ty, kind: HirExprKind::Local(rhs_local) }
                        };
                        // A temporary for an unwrapped struct holds a copy, and
                        // the write would be lost with it.
                        let target = if hir_place_index_has_effects(&target)
                            && self.unwrap_place_indices(&assign.target, ctx).is_none()
                        {
                            freeze_hir_place_indices(target, ctx, &mut prelude)
                        } else {
                            target
                        };
                        // `x op v` with a numeric `x` and an `any` `v` is a
                        // TAGGED value (MIR dispatches it through `rt_any_*`),
                        // so it is typed `any`, exactly as the written-out
                        // `x = x op v` is. Typing it as the slot made the
                        // store skip the decode and keep `v << 3` arithmetic
                        // (doc/08_tracking/bug/compiled_compound_add_assign_untyped_rhs_tagged_2026-12-09.md).
                        let combined_ty = if Self::numeric_op_any_right_is_any(target.ty, value.ty) {
                            TypeId::ANY
                        } else {
                            target.ty
                        };
                        let combined = HirExpr {
                            ty: combined_ty,
                            kind: HirExprKind::Binary {
                                op,
                                left: Box::new(target.clone()),
                                right: Box::new(value),
                            },
                        };
                        (target, combined)
                    }
                    None => (target, value),
                };

                prelude.push(HirStmt::Assign { target, value });
                Ok(prelude)
            }

            Node::Return(ret) => {
                // Inside a lambda body, `return` returns from the lambda — NOT
                // the enclosing function. Use `lambda_return_expected` (when a
                // contextual `fn(...) -> R` slot is known) rather than
                // `ctx.return_type`, and immediately reject incompatible early
                // returns with E1003.
                if let Some(lambda_expected) = ctx.lambda_return_expected {
                    let value = if let Some(v) = &ret.value {
                        let prev_expected = std::mem::replace(
                            &mut self.expected_target_type,
                            lambda_expected.filter(|ty| *ty != TypeId::ANY && *ty != TypeId::VOID),
                        );
                        let expr = if lambda_expected == Some(TypeId::BOOL) && matches!(v, Expr::ExistsCheck(_)) {
                            self.lower_condition(v, ctx)
                        } else {
                            self.lower_expr(v, ctx)
                        };
                        self.expected_target_type = prev_expected;
                        let expr = expr?;
                        let expr = match lambda_expected {
                            Some(expected_ret) => self.lambda_result_value(expr, expected_ret, true, ctx)?,
                            None => expr,
                        };
                        if let Some(expected_ret) = lambda_expected {
                            self.reject_lambda_early_return_mismatch(expected_ret, expr.ty, Some(ret.span.line))?;
                        }
                        Some(expr)
                    } else {
                        if let Some(expected_ret) = lambda_expected {
                            self.reject_lambda_early_return_mismatch(expected_ret, TypeId::NIL, Some(ret.span.line))?;
                        }
                        None
                    };
                    return Ok(vec![HirStmt::Return(value)]);
                }
                let value = if let Some(v) = &ret.value {
                    // `fn has(..) -> bool: return opt.?` is bool-return
                    // position: the declared return type demands the presence
                    // predicate, not the T? payload. Without this, the value
                    // form escapes through the function boundary and every
                    // `if has(..):` caller branches on the non-zero nil
                    // sentinel -- the same silent wrong-branch bug
                    // `lower_condition` prevents at direct condition sites,
                    // just laundered through a return. 42 owned `-> bool`
                    // functions in this repo return a bare `.?`.
                    let prev_expected = std::mem::replace(
                        &mut self.expected_target_type,
                        (ctx.return_type != TypeId::ANY && ctx.return_type != TypeId::VOID).then_some(ctx.return_type),
                    );
                    let expr = self.lower_bool_return_expr(v, ctx);
                    self.expected_target_type = prev_expected;
                    let expr = self.narrowed_value_for_slot(expr?, ctx.return_type, ctx);
                    // The verdict names the function; name the DEFINING module
                    // too (`body_diagnostic_file`): imported modules lower
                    // under the entry file's path, so a bare line number
                    // pointed at the wrong file.
                    // seed_lowering_error_names_entry_file_not_defining_module_2026-11-26
                    self.reject_array_element_mismatch(ctx.return_type, &expr, "the return value")
                        .and_then(|()| self.reject_closure_early_return_mismatch(ctx.return_type, &expr, "the return value", ctx))
                        .and_then(|()| self.validate_declared_return_expr(ctx.return_type, &expr, ctx))
                        .and_then(|()| {
                            if self.guarded_return_place(v, ctx) {
                                Ok(())
                            } else {
                                self.reject_generic_option_return(&expr, ctx)
                            }
                        })
                        .and_then(|()| self.reject_out_of_range_return_literal(ctx.return_type, &expr))
                        .map_err(|error| match error {
                            LowerError::Unsupported(message) => LowerError::Unsupported(format!(
                                "{message} ({}, return at line {})",
                                self.body_diagnostic_file(),
                                ret.span.line
                            )),
                            other => other,
                        })?;

                    // Check for returning local reference (E2005)
                    // If the return expression is a variable reference, check its origin
                    if let HirExprKind::Local(idx) = &expr.kind {
                        if let Some(local) = ctx.get_local(*idx) {
                            // Clone the origin to avoid borrow checker issues
                            let origin = self.lifetime_context.get_variable_origin(&local.name).cloned();
                            if let Some(origin) = origin {
                                // Check if this is a reference type being returned
                                if self.is_reference_type(expr.ty) {
                                    self.lifetime_context.check_return(&origin, ret.span);
                                }
                            }
                        }
                    }

                    let expr = self.coerce_return_float_value(expr, ctx.return_type, ctx);
                    Some(expr)
                } else {
                    None
                };
                Ok(vec![HirStmt::Return(value)])
            }

            Node::If(if_stmt) => {
                if let Some(pattern) = &if_stmt.let_pattern {
                    // if val Some(x) = expr: / if var Ok(v) = expr:
                    // Lower as pattern match (same mechanism as match arms)

                    // 1. Lower subject (the condition expr is the value to match).
                    // `if val v = expr.?:` parses `expr.?` as `Expr::ExistsCheck`
                    // (a standalone presence-check operator that normally yields a
                    // bool). Combined with a `val` binding the intent is "bind v to
                    // the unwrapped value of expr if present" — the same idiom as
                    // the bare `if val v = expr:` form. Unwrap one ExistsCheck layer
                    // here so the subject is `expr` itself (Option-typed), not the
                    // bool presence check; otherwise `v` gets bound to the
                    // ExistsCheck's bool result instead of the unwrapped value
                    // (S70 root cause for native-smoke-matrix `option_nil_check`:
                    // `if val v = x.?: return v` returned 1 (true, boxed) instead
                    // of the unwrapped 7).
                    let was_exists_check = matches!(&if_stmt.condition, Expr::ExistsCheck(_));
                    let condition_expr = match &if_stmt.condition {
                        Expr::ExistsCheck(inner) => inner.as_ref(),
                        other => other,
                    };
                    let subject_hir = self.lower_subject_for_patterns(condition_expr, if_stmt.let_pattern.iter(), true, ctx)?;
                    let subject_ty = subject_hir.ty;
                    self.validate_result_presence_binding(subject_ty, pattern, &if_stmt.condition)?;

                    // 2. Create temp local for subject value
                    let subject_idx = ctx.locals.len();
                    ctx.add_local("$if_let_subject".to_string(), subject_ty, Mutability::Immutable);
                    self.carry_optional_trait_subject(condition_expr, subject_idx, ctx);

                    let store_stmt = HirStmt::Let {
                        local_index: subject_idx,
                        ty: subject_ty,
                        value: Some(subject_hir),
                    };

                    // 3. Generate pattern condition (rt_is_some for Some, rt_is_present for `.?`, etc.)
                    self.current_pattern_span = Some((if_stmt.span.line, if_stmt.span.column));
                    let condition =
                        self.if_let_pattern_condition(subject_idx, subject_ty, pattern, was_exists_check, ctx)?;

                    // 4. Extract + register bindings
                    let bindings = self.extract_pattern_bindings(pattern, subject_ty);
                    let is_mut = if_stmt
                        .let_pattern
                        .as_ref()
                        .is_some_and(|p| matches!(p, Pattern::MutIdentifier(_)));
                    let mutability = if is_mut {
                        Mutability::Mutable
                    } else {
                        Mutability::Immutable
                    };
                    let previous_bindings: Vec<_> = bindings
                        .iter()
                        .map(|(name, _)| (name.clone(), ctx.lookup(name)))
                        .collect();
                    for (name, ty) in &bindings {
                        ctx.add_local(name.clone(), *ty, mutability);
                    }
                    self.propagate_pattern_binding_type_name_hint(condition_expr, &bindings, ctx);

                    // 5. Generate payload extraction stmts through the same owner
                    // used by match arms, including multi-field array typing.
                    let binding_stmts =
                        self.build_if_let_binding_stmts(pattern, subject_idx, subject_ty, &bindings, ctx);

                    // 6. Lower then_block with bindings in scope (isolated from sibling arms)
                    let base_places = ctx.presence_guarded_places.clone();
                    let mut cleared_places = vec![false; base_places.len()];
                    let mut then_block = Vec::new();
                    then_block.extend(binding_stmts);
                    then_block.extend(self.lower_block(&if_stmt.then_block, ctx)?);
                    record_cleared_places(&base_places, &ctx.presence_guarded_places, &mut cleared_places);

                    // 7. Clean up bindings from scope
                    for (name, previous) in previous_bindings {
                        ctx.restore_name_binding(&name, previous);
                    }

                    // 8. Evaluate elif conditions in forward order, then lower else/elif arms
                    // from post-condition state so sibling bodies never poison each other.
                    self.current_pattern_span = Some((if_stmt.span.line, if_stmt.span.column));
                    let (mut elif_guards, _) = elif_chain_guards(None, &if_stmt.elif_branches);
                    let mut elif_start_states = Vec::with_capacity(if_stmt.elif_branches.len());
                    let mut cleared_elif_place_keys: Vec<String> = Vec::new();
                    let saved_guarded = ctx.presence_guarded.clone();
                    ctx.presence_guarded_places.clone_from(&base_places);
                    for (idx, (pattern, cond, _)) in if_stmt.elif_branches.iter().enumerate() {
                        let mut reproved = Vec::new();
                        let mut absent_in_cond = Vec::new();
                        if pattern.is_none() {
                            collect_presence_guard_subjects(cond, &mut reproved);
                            collect_absence_guard_subjects(cond, &mut absent_in_cond);
                        }
                        let temp_depth = ctx.presence_guarded_places.len();
                        let mut checked_keys = Vec::new();
                        if let Some(guards) = elif_guards.get(idx) {
                            for subject in guards {
                                if let PlaceSubject::Place(key) = subject {
                                    if !cleared_elif_place_keys.contains(key) || reproved.contains(subject) {
                                        if !ctx.presence_guarded_places.contains(key) {
                                            ctx.presence_guarded_places.push(key.clone());
                                        }
                                        if !checked_keys.contains(key) {
                                            checked_keys.push(key.clone());
                                        }
                                    }
                                }
                            }
                        }
                        for subject in &absent_in_cond {
                            if let PlaceSubject::Place(key) = subject {
                                if !ctx.presence_guarded_places.contains(key) {
                                    ctx.presence_guarded_places.push(key.clone());
                                }
                                if !checked_keys.contains(key) {
                                    checked_keys.push(key.clone());
                                }
                            }
                        }
                        let mut cleared_this_cond = Vec::new();
                        if !ctx.presence_guarded_places.is_empty() {
                            let mut local_bindings = Vec::new();
                            invalidate_presence_guarded_places_in_expr(cond, &mut local_bindings, ctx, true);
                            record_cleared_places(&base_places, &ctx.presence_guarded_places, &mut cleared_places);
                            for key in checked_keys {
                                if !ctx.presence_guarded_places.contains(&key) {
                                    cleared_this_cond.push(key.clone());
                                    if !cleared_elif_place_keys.contains(&key) {
                                        cleared_elif_place_keys.push(key);
                                    }
                                }
                            }
                        }
                        ctx.presence_guarded_places.truncate(temp_depth);
                        if !cleared_elif_place_keys.is_empty() {
                            if let Some(guards) = elif_guards.get_mut(idx) {
                                guards.retain(|subject| match subject {
                                    PlaceSubject::Place(k) => {
                                        if cleared_this_cond.contains(k) {
                                            false
                                        } else if cleared_elif_place_keys.contains(k) {
                                            reproved.contains(subject)
                                        } else {
                                            true
                                        }
                                    }
                                    PlaceSubject::Name(_) => true,
                                });
                            }
                        }
                        elif_start_states.push(ctx.presence_guarded_places.clone());
                    }
                    ctx.presence_guarded = saved_guarded;
                    let else_start_state = ctx.presence_guarded_places.clone();

                    let else_block = if let Some(eb) = &if_stmt.else_block {
                        ctx.presence_guarded_places.clone_from(&else_start_state);
                        let block = self.lower_block(eb, ctx)?;
                        record_cleared_places(&base_places, &ctx.presence_guarded_places, &mut cleared_places);
                        Some(block)
                    } else {
                        None
                    };

                    // `elif val` branches carry no span of their own in the AST
                    // (`elif_branches` is `(Option<Pattern>, Expr, Block)`), so the
                    // enclosing `if` statement is the finest location available.
                    let else_block = self.lower_elif_chain(
                        &if_stmt.elif_branches,
                        else_block,
                        &elif_guards,
                        Some((&base_places, &elif_start_states, &mut cleared_places)),
                        ctx,
                    )?;
                    ctx.presence_guarded_places = base_places;
                    apply_cleared_places(&mut ctx.presence_guarded_places, &cleared_places);

                    let mut result = vec![store_stmt];
                    result.push(HirStmt::If {
                        condition,
                        then_block,
                        else_block,
                        span: Some((if_stmt.span.line as u32, if_stmt.span.column as u32)),
                    });
                    Ok(result)
                } else {
                    // Regular if (no pattern): isolate sibling branch clears (TODO 1222).
                    let condition = self.lower_condition(&if_stmt.condition, ctx)?;
                    let base_places = ctx.presence_guarded_places.clone();
                    let mut cleared_places = vec![false; base_places.len()];
                    let mut then_guards = Vec::new();
                    collect_presence_guard_subjects(&if_stmt.condition, &mut then_guards);
                    filter_place_subjects_for_condition(&if_stmt.condition, &mut then_guards, ctx);
                    let then_block = self.lower_guarded_block(&if_stmt.then_block, &then_guards, ctx)?;
                    record_cleared_places(&base_places, &ctx.presence_guarded_places, &mut cleared_places);

                    let (mut elif_guards, mut chain_else_guards) =
                        elif_chain_guards(Some(&if_stmt.condition), &if_stmt.elif_branches);
                    let mut elif_start_states = Vec::with_capacity(if_stmt.elif_branches.len());
                    let mut cleared_elif_place_keys: Vec<String> = Vec::new();
                    let mut main_absent = Vec::new();
                    collect_absence_guard_subjects(&if_stmt.condition, &mut main_absent);
                    let mut main_absent_surviving = main_absent.clone();
                    filter_place_subjects_for_condition(&if_stmt.condition, &mut main_absent_surviving, ctx);
                    for subject in &main_absent {
                        if let PlaceSubject::Place(key) = subject {
                            if !main_absent_surviving.contains(subject) && !cleared_elif_place_keys.contains(key) {
                                cleared_elif_place_keys.push(key.clone());
                            }
                        }
                    }
                    let saved_guarded = ctx.presence_guarded.clone();
                    ctx.presence_guarded_places.clone_from(&base_places);
                    for (idx, (pattern, cond, _)) in if_stmt.elif_branches.iter().enumerate() {
                        let mut reproved = Vec::new();
                        let mut absent_in_cond = Vec::new();
                        if pattern.is_none() {
                            collect_presence_guard_subjects(cond, &mut reproved);
                            collect_absence_guard_subjects(cond, &mut absent_in_cond);
                        }
                        let temp_depth = ctx.presence_guarded_places.len();
                        let mut checked_keys = Vec::new();
                        if let Some(guards) = elif_guards.get(idx) {
                            for subject in guards {
                                if let PlaceSubject::Place(key) = subject {
                                    if !cleared_elif_place_keys.contains(key) || reproved.contains(subject) {
                                        if !ctx.presence_guarded_places.contains(key) {
                                            ctx.presence_guarded_places.push(key.clone());
                                        }
                                        if !checked_keys.contains(key) {
                                            checked_keys.push(key.clone());
                                        }
                                    }
                                }
                            }
                        }
                        for subject in &absent_in_cond {
                            if let PlaceSubject::Place(key) = subject {
                                if !ctx.presence_guarded_places.contains(key) {
                                    ctx.presence_guarded_places.push(key.clone());
                                }
                                if !checked_keys.contains(key) {
                                    checked_keys.push(key.clone());
                                }
                            }
                        }
                        let mut cleared_this_cond = Vec::new();
                        if !ctx.presence_guarded_places.is_empty() {
                            let mut local_bindings = Vec::new();
                            invalidate_presence_guarded_places_in_expr(cond, &mut local_bindings, ctx, true);
                            record_cleared_places(&base_places, &ctx.presence_guarded_places, &mut cleared_places);
                            for key in checked_keys {
                                if !ctx.presence_guarded_places.contains(&key) {
                                    cleared_this_cond.push(key.clone());
                                    if !cleared_elif_place_keys.contains(&key) {
                                        cleared_elif_place_keys.push(key);
                                    }
                                }
                            }
                        }
                        ctx.presence_guarded_places.truncate(temp_depth);
                        if !cleared_elif_place_keys.is_empty() {
                            if let Some(guards) = elif_guards.get_mut(idx) {
                                guards.retain(|subject| match subject {
                                    PlaceSubject::Place(k) => {
                                        if cleared_this_cond.contains(k) {
                                            false
                                        } else if cleared_elif_place_keys.contains(k) {
                                            reproved.contains(subject)
                                        } else {
                                            true
                                        }
                                    }
                                    PlaceSubject::Name(_) => true,
                                });
                            }
                        }
                        elif_start_states.push(ctx.presence_guarded_places.clone());
                    }
                    ctx.presence_guarded = saved_guarded;
                    filter_place_subjects_for_condition(&if_stmt.condition, &mut chain_else_guards, ctx);
                    if !cleared_elif_place_keys.is_empty() {
                        chain_else_guards.retain(|subject| {
                            !matches!(subject, PlaceSubject::Place(k) if cleared_elif_place_keys.contains(k))
                        });
                    }
                    let else_start_state = ctx.presence_guarded_places.clone();

                    let else_block = if let Some(eb) = &if_stmt.else_block {
                        ctx.presence_guarded_places.clone_from(&else_start_state);
                        let block = if if_stmt.elif_branches.is_empty() {
                            let mut else_guards = Vec::new();
                            collect_absence_guard_subjects(&if_stmt.condition, &mut else_guards);
                            filter_place_subjects_for_condition(&if_stmt.condition, &mut else_guards, ctx);
                            self.lower_guarded_block(eb, &else_guards, ctx)?
                        } else {
                            // Generic E1003 path only: no payload rebinding after an `elif`.
                            let (guards, place_guards) = Self::resolve_guard_subjects(&chain_else_guards, ctx);
                            self.lower_presence_only_block(eb, &guards, &place_guards, ctx)?
                        };
                        record_cleared_places(&base_places, &ctx.presence_guarded_places, &mut cleared_places);
                        Some(block)
                    } else {
                        None
                    };

                    // `elif val` branches carry no span of their own in the AST
                    // (`elif_branches` is `(Option<Pattern>, Expr, Block)`), so the
                    // enclosing `if` statement is the finest location available.
                    self.current_pattern_span = Some((if_stmt.span.line, if_stmt.span.column));
                    let else_block = self.lower_elif_chain(
                        &if_stmt.elif_branches,
                        else_block,
                        &elif_guards,
                        Some((&base_places, &elif_start_states, &mut cleared_places)),
                        ctx,
                    )?;
                    ctx.presence_guarded_places = base_places;
                    apply_cleared_places(&mut ctx.presence_guarded_places, &cleared_places);

                    Ok(vec![HirStmt::If {
                        condition,
                        then_block,
                        else_block,
                        span: Some((if_stmt.span.line as u32, if_stmt.span.column as u32)),
                    }])
                }
            }

            Node::While(while_stmt) => {
                Self::clear_presence_guards_assigned_in(&while_stmt.body, while_stmt.let_pattern.as_ref(), ctx);
                if let Some(pattern) = &while_stmt.let_pattern {
                    // `while val Some(w) = expr:` / `while var Ok(v) = expr:`
                    //
                    // Until 2026-08-01 this arm lowered ONLY `while_stmt.condition`
                    // and silently DROPPED `let_pattern`: the Option-typed subject was
                    // fed straight to `lower_condition` (a boxed Option is truthy, so
                    // the loop was always entered — even for a `None` first value) and
                    // no payload extraction was ever emitted, so the body ran with the
                    // binding reading 0. Measured on the 6-form family probe at base
                    // `05231d6c69f`: every `while val`/`while var` form answered
                    // `sum=0` under the JIT where the interpreter answered the
                    // hand-computed value. See
                    // doc/08_tracking/bug/option_pattern_accepted_on_non_option_scrutinee_2026-07-27.md
                    // §10 / §16.
                    //
                    // Desugar to the same shape the pure-Simple parser already
                    // produces for this form (`parse_while_stmt` in
                    // src/compiler/10.frontend/core/parser_stmts.spl), so the subject
                    // is re-evaluated on every iteration:
                    //
                    //     loop:
                    //         val $while_let_subject = EXPR
                    //         if <pattern matches>:
                    //             <payload bindings>
                    //             BODY
                    //         else:
                    //             break
                    //
                    // `HirStmt::Loop` + `If` + `Break` are used rather than
                    // `HirStmt::While` because the subject `Let` has to run *inside*
                    // the loop, before the test, and a `While` condition is a single
                    // expression with no room for a preceding statement.
                    if !while_stmt.invariants.is_empty() {
                        // `HirStmt::Loop` carries no invariants slot, and lowering to
                        // it would silently drop them. No site in the tree combines
                        // the two forms; refuse loudly rather than lose the contract.
                        return Err(LowerError::Unsupported(
                            "loop invariants are not supported on a `while val <pattern> = ...` loop".to_string(),
                        ));
                    }

                    // `while val v = expr.?:` needs the same one-layer ExistsCheck
                    // unwrap as the `if val` form — see the `Node::If` branch above.
                    let was_exists_check = matches!(&while_stmt.condition, Expr::ExistsCheck(_));
                    let condition_expr = match &while_stmt.condition {
                        Expr::ExistsCheck(inner) => inner.as_ref(),
                        other => other,
                    };
                    let subject_hir = self.lower_subject_for_patterns(condition_expr, while_stmt.let_pattern.iter(), true, ctx)?;
                    let subject_ty = subject_hir.ty;
                    self.validate_result_presence_binding(subject_ty, pattern, &while_stmt.condition)?;

                    let subject_idx = ctx.locals.len();
                    ctx.add_local("$while_let_subject".to_string(), subject_ty, Mutability::Immutable);
                    self.carry_optional_trait_subject(condition_expr, subject_idx, ctx);
                    let store_stmt = HirStmt::Let {
                        local_index: subject_idx,
                        ty: subject_ty,
                        value: Some(subject_hir),
                    };

                    self.current_pattern_span = Some((while_stmt.span.line, while_stmt.span.column));
                    let condition =
                        self.if_let_pattern_condition(subject_idx, subject_ty, pattern, was_exists_check, ctx)?;

                    let bindings = self.extract_pattern_bindings(pattern, subject_ty);
                    let mutability = if matches!(pattern, Pattern::MutIdentifier(_)) {
                        Mutability::Mutable
                    } else {
                        Mutability::Immutable
                    };
                    let previous_bindings: Vec<_> = bindings
                        .iter()
                        .map(|(name, _)| (name.clone(), ctx.lookup(name)))
                        .collect();
                    for (name, ty) in &bindings {
                        ctx.add_local(name.clone(), *ty, mutability);
                    }
                    self.propagate_pattern_binding_type_name_hint(condition_expr, &bindings, ctx);

                    let mut then_block =
                        self.build_if_let_binding_stmts(pattern, subject_idx, subject_ty, &bindings, ctx);
                    then_block.extend(self.lower_block(&while_stmt.body, ctx)?);

                    for (name, previous) in previous_bindings {
                        ctx.restore_name_binding(&name, previous);
                    }

                    return Ok(vec![HirStmt::Loop {
                        body: vec![
                            store_stmt,
                            HirStmt::If {
                                condition,
                                then_block,
                                else_block: Some(vec![HirStmt::Break]),
                                span: Some((while_stmt.span.line as u32, while_stmt.span.column as u32)),
                            },
                        ],
                        simd_requested: while_stmt.simd_requested,
                    }]);
                }

                let condition = self.lower_condition(&while_stmt.condition, ctx)?;
                // The condition is re-tested before every iteration, so its
                // presence subjects are guarded in the body (up to an assignment).
                let mut while_guards = Vec::new();
                collect_presence_guard_subjects(&while_stmt.condition, &mut while_guards);
                filter_place_subjects_for_condition(&while_stmt.condition, &mut while_guards, ctx);
                let (while_guards, while_place_guards) = Self::resolve_guard_subjects(&while_guards, ctx);
                let body = self.lower_presence_only_block(&while_stmt.body, &while_guards, &while_place_guards, ctx)?;
                let invariants = self.lower_contract_clauses(&while_stmt.invariants, ctx)?;
                Ok(vec![HirStmt::While {
                    condition,
                    body,
                    simd_requested: while_stmt.simd_requested,
                    invariants,
                    span: Some((while_stmt.span.line as u32, while_stmt.span.column as u32)),
                }])
            }

            Node::For(for_stmt) => {
                Self::clear_presence_guards_assigned_in(&for_stmt.body, Some(&for_stmt.pattern), ctx);
                let iterable = self.lower_expr(&for_stmt.iterable, ctx)?;

                // Infer the element type from the iterable type
                // Handles: Arrays [T] → T, Strings → u8, Tuples → common type
                // Ranges and custom iterators fallback to i64
                let element_ty = self.module.types.get_iterable_element(iterable.ty).unwrap_or_else(|| {
                    // For range BuiltinCalls (rt_range / rt_range_inclusive),
                    // the element type is the integer type of the start/end args.
                    // Without this, loop vars get TypeId::ANY, which skips BoxInt
                    // in rt_value_to_string lowering, producing <value:0xN> in native.
                    if let crate::hir::HirExprKind::BuiltinCall { ref name, ref args } = iterable.kind {
                        if name == "rt_range" || name == "rt_range_inclusive" {
                            if let Some(start) = args.first() {
                                match start.ty {
                                    crate::hir::TypeId::I8
                                    | crate::hir::TypeId::I16
                                    | crate::hir::TypeId::I32
                                    | crate::hir::TypeId::I64
                                    | crate::hir::TypeId::U8
                                    | crate::hir::TypeId::U16
                                    | crate::hir::TypeId::U32
                                    | crate::hir::TypeId::U64 => return start.ty,
                                    _ => {}
                                }
                            }
                            return crate::hir::TypeId::I64;
                        }
                    }
                    crate::hir::TypeId::ANY
                });

                // Check if this is a tuple/array pattern for destructuring
                if let Pattern::Tuple(patterns) | Pattern::Array(patterns) = &for_stmt.pattern {
                    // Sequence destructuring in for loop: for (x, y) in items: / for [x, y] in items:
                    // Lower to: for __tuple_temp in items: { val x = __tuple_temp[0]; val y = __tuple_temp[1]; ... }
                    let temp_name = "__for_tuple_temp".to_string();
                    let temp_shadowed = ctx.lookup(&temp_name);
                    let temp_idx = ctx.add_local(temp_name.clone(), element_ty, Mutability::Immutable);
                    // Every name this pattern destructures is scoped to the loop,
                    // same as the scalar case below. Collected here and restored
                    // after the body is lowered. Nested loops reusing a name are
                    // why the temp itself is saved too.
                    let mut destructured_shadowed: Vec<(String, Option<usize>)> = Vec::new();

                    // Create let bindings for each sequence element (nested
                    // tuple/array patterns recurse through their own temps)
                    let mut destructure_stmts = Vec::new();
                    self.bind_sequence_destructure(
                        temp_idx,
                        element_ty,
                        patterns,
                        Mutability::Immutable,
                        ctx,
                        &mut destructure_stmts,
                        &mut destructured_shadowed,
                    )?;

                    // Lower the body with destructured variables in scope
                    let mut body = self.lower_block(&for_stmt.body, ctx)?;

                    // Prepend destructure statements to body
                    let mut new_body = destructure_stmts;
                    new_body.append(&mut body);

                    let invariants = self.lower_contract_clauses(&for_stmt.invariants, ctx)?;

                    // Restore every name this loop bound, now that the body and
                    // invariants (which may reference them) are lowered.
                    // Reverse order: a nested temp name can be bound twice.
                    for (name, shadowed) in destructured_shadowed.into_iter().rev() {
                        ctx.restore_name_binding(&name, shadowed);
                    }
                    ctx.restore_name_binding(&temp_name, temp_shadowed);

                    Ok(vec![HirStmt::For {
                        pattern: temp_name,
                        pattern_local: Some(temp_idx),
                        iterable,
                        body: new_body,
                        simd_requested: for_stmt.simd_requested,
                        invariants,
                    }])
                } else {
                    // Simple pattern (single identifier)
                    let pattern = Self::extract_pattern_name(&for_stmt.pattern).unwrap_or_else(|| "item".to_string());

                    // The loop variable is SCOPED TO THE LOOP: snapshot any outer
                    // binding of this name, and restore it once the body is
                    // lowered. `add_local` overwrites `local_map` unconditionally
                    // (there is no scope stack), so without this a `for x in ...`
                    // permanently rebound an enclosing `x` — every later mention
                    // resolved to the loop's slot, which is why
                    // `val x = 100; for x in [1,2,3]: pass; print x` printed 3 on
                    // the compiled lane.
                    // doc/08_tracking/bug/for_loop_variable_leaks_into_enclosing_scope_2026-08-04.md
                    let shadowed = ctx.lookup(&pattern);

                    // Add the loop variable to the context BEFORE lowering the body
                    let pattern_idx = ctx.add_local(pattern.clone(), element_ty, Mutability::Immutable);

                    let body = self.lower_block(&for_stmt.body, ctx)?;
                    let invariants = self.lower_contract_clauses(&for_stmt.invariants, ctx)?;

                    // Restored AFTER the body and the invariants — both may
                    // legitimately reference the loop variable.
                    ctx.restore_name_binding(&pattern, shadowed);
                    Ok(vec![HirStmt::For {
                        pattern,
                        pattern_local: Some(pattern_idx),
                        iterable,
                        body,
                        simd_requested: for_stmt.simd_requested,
                        invariants,
                    }])
                }
            }

            Node::Loop(loop_stmt) => {
                Self::clear_presence_guards_assigned_in(&loop_stmt.body, None, ctx);
                let body = self.lower_block(&loop_stmt.body, ctx)?;
                Ok(vec![HirStmt::Loop {
                    body,
                    simd_requested: loop_stmt.simd_requested,
                }])
            }

            Node::Break(_) => Ok(vec![HirStmt::Break]),
            Node::Continue(_) => Ok(vec![HirStmt::Continue]),

            Node::Assert(assert_stmt) => {
                let condition = self.lower_condition(&assert_stmt.condition, ctx)?;
                Ok(vec![HirStmt::Assert {
                    condition,
                    message: assert_stmt.message.clone(),
                    span: Some((assert_stmt.span.line as u32, assert_stmt.span.column as u32)),
                }])
            }

            Node::Assume(assume_stmt) => {
                let condition = self.lower_condition(&assume_stmt.condition, ctx)?;
                Ok(vec![HirStmt::Assume {
                    condition,
                    message: assume_stmt.message.clone(),
                    span: Some((assume_stmt.span.line as u32, assume_stmt.span.column as u32)),
                }])
            }

            Node::Admit(admit_stmt) => {
                let condition = self.lower_condition(&admit_stmt.condition, ctx)?;
                Ok(vec![HirStmt::Admit {
                    condition,
                    message: admit_stmt.message.clone(),
                }])
            }

            Node::ProofHint(proof_hint_stmt) => {
                // VER-020: Proof hint for Lean
                // At runtime, this is erased (no-op)
                // In verification mode, it provides tactic hints to Lean
                Ok(vec![HirStmt::ProofHint {
                    hint: proof_hint_stmt.hint.clone(),
                }])
            }

            Node::Calc(calc_stmt) => {
                // VER-021: Calculational proof block for Lean
                // At runtime, this is erased (no-op)
                // In verification mode, it generates a Lean calc proof
                let mut steps = Vec::new();
                for step in &calc_stmt.steps {
                    let expr = self.lower_expr(&step.expr, ctx)?;
                    steps.push(crate::hir::types::HirCalcStep {
                        expr,
                        justification: step.justification.clone(),
                    });
                }
                Ok(vec![HirStmt::Calc { steps }])
            }

            Node::Expression(expr) => {
                // The lexer intentionally treats assert( as a callable spelling.
                // Unshadowed statement calls use the existing assertion owner;
                // never emit a bare C call that can bind libc's __assert.
                if let Expr::Call { callee, args } = expr {
                    if matches!(callee.as_ref(), Expr::Identifier(name) if name == "assert")
                        && ctx.lookup("assert").is_none()
                        && self.resolve_import_alias("assert").is_none()
                        && self.named_callable_value_type("assert").is_none()
                        && !self.globals.contains_key("assert")
                        && (1..=2).contains(&args.len())
                        && args.iter().all(|arg| arg.name.is_none())
                    {
                        // `assert(COND[, MSG])`: the pure-Simple front end
                        // desugars this to `__assert(cond[, msg])`
                        // (parser_stmts.spl). `HirStmt::Assert.message` is a
                        // plain string, so only a literal (or the literal parts
                        // of an f-string, as `parse_string_message` does for the
                        // keyword form) is carried; any other message expression
                        // is dropped from the native diagnostic exactly as the
                        // pure-Simple C backend drops it (cg_expr.spl,
                        // `spl_assert` takes only the condition). The condition
                        // is still checked either way.
                        let condition = self.lower_condition(&args[0].value, ctx)?;
                        let message = args.get(1).and_then(|arg| match &arg.value {
                            Expr::String(text) | Expr::TypedString(text, _) => Some(text.clone()),
                            Expr::FString { parts, .. } => Some(
                                parts
                                    .iter()
                                    .filter_map(|part| match part {
                                        simple_parser::ast::FStringPart::Literal(text) => Some(text.as_str()),
                                        _ => None,
                                    })
                                    .collect::<String>(),
                            ),
                            _ => None,
                        });
                        return Ok(vec![HirStmt::Assert {
                            condition,
                            message,
                            span: None,
                        }]);
                    }
                }
                // A docstring is dropped, unless it is the value tail of a
                // `-> text` function (marked in `lower_function`).
                if matches!(expr, Expr::String(_) | Expr::TypedString(_, _))
                    && self.value_tail_match != Some(node as *const Node as usize)
                {
                    return Ok(vec![]);
                }
                if let Some(stmts) = self.try_lower_host_gpu_lane_statement(expr, ctx)? {
                    return Ok(stmts);
                }
                // Intercept BDD/SPipe calls at statement level so we can emit
                // start/body/end sequences (describe, it, expect, etc.)
                if let Some(stmts) = self.try_lower_bdd_statement(expr, ctx)? {
                    return Ok(stmts);
                }
                // Functional update `x->m(args)` is `x = x.m(args)` (or `x.m(args)`
                // alone when `m` returns unit/nil or mutates an array via push/append).
                if let Expr::FunctionalUpdate { target, method, args } = expr {
                    let (stmts, _) = self.lower_functional_update_parts(target, method, args, ctx)?;
                    return Ok(stmts);
                }
                // A match in statement position fails closed when no arm
                // matches, exactly like a value-position one (owner decision
                // 2026-11-14). The implicit tail of a non-void function IS the
                // return value, so its failure is reported as the expression form.
                let hir_expr = if let Expr::Match { subject, arms } = expr {
                    let is_value_tail = self.value_tail_match == Some(node as *const Node as usize);
                    let form = if is_value_tail { "expression" } else { "statement" };
                    self.lower_match_with(subject, arms, form, ctx)?
                } else if let Expr::If {
                    let_pattern,
                    condition,
                    then_branch,
                    else_branch,
                } = expr
                {
                    let enclosing_wants_value = match ctx.lambda_return_expected {
                        Some(expected_opt) => {
                            expected_opt.is_some_and(|ty| ty != TypeId::VOID && ty != TypeId::NIL)
                        }
                        None => ctx.has_declared_value_return,
                    };
                    let is_value_tail = self.value_tail_match == Some(node as *const Node as usize)
                        || (ctx.in_tail_block && enclosing_wants_value);
                    self.lower_if_with(
                        let_pattern.as_ref(),
                        condition,
                        then_branch,
                        else_branch.as_deref(),
                        is_value_tail,
                        ctx,
                    )?
                } else {
                    self.lower_expr(expr, ctx)?
                };
                // The function's implicit return value: a narrowed name goes
                // into the declared return slot as its payload.
                let hir_expr = if self.fn_tail_value_names.contains(&(node as *const Node as usize)) {
                    self.narrowed_value_for_slot(hir_expr, ctx.return_type, ctx)
                } else {
                    hir_expr
                };
                if self
                    .fn_generic_return_tails
                    .as_ref()
                    .is_some_and(|tails| tails.contains(&(node as *const Node as usize)))
                {
                    if !self.guarded_return_place(expr, ctx) {
                        self.reject_generic_option_return(&hir_expr, ctx).map_err(|error| match error {
                            LowerError::Unsupported(message) => LowerError::Unsupported(format!(
                                "{message} ({}, function at line {})",
                                self.body_diagnostic_file(),
                                self.current_function_line.unwrap_or(0)
                            )),
                            other => other,
                        })?;
                    }
                }
                Ok(vec![HirStmt::Expr(hir_expr)])
            }

            Node::Match(match_stmt) => {
                // Lower match statement to a chain of If-Else statements
                let is_value_tail = self.value_tail_match == Some(node as *const Node as usize);
                self.lower_match_stmt(match_stmt, is_value_tail, ctx)
            }

            Node::Pass(_) => {
                // Pass is a no-op statement, returns empty statement list
                Ok(vec![])
            }

            Node::Skip(skip_stmt) => {
                // Skip can be standalone (no-op) or block form (for test framework)
                match &skip_stmt.body {
                    SkipBody::Standalone => {
                        // Standalone skip is a no-op
                        Ok(vec![])
                    }
                    SkipBody::Block(block) => {
                        // Block form: lower the block contents
                        // This is used by the test framework to mark skipped test bodies
                        self.lower_block(block, ctx)
                    }
                }
            }

            // A `fn` declared inside another function body is lowered as a local
            // closure binding -- `val <name> = \<params>: <body>` -- and handed
            // straight back to the `Node::Let` arm above.
            //
            // It used to answer `Ok(vec![])`, dropping the definition entirely.
            // That is not a silent wrong answer, because the call site then
            // lowers to an unresolved external symbol and the JIT drops the
            // WHOLE module to the interpreter -- but it costs ~100-1000x on
            // every module that contains one, and on the native lane (which has
            // no interpreter to fall back to) it is a link error.
            //
            // Measured on the deployed seed before this change: a non-capturing
            // nested fn, a capturing one, and a recursive one each answered
            // `unresolved external symbol '<name>'`; the sibling shapes written
            // as lambdas (`val f = \n: n + k`) compiled and ran, including
            // capture of an enclosing local, a direct call, and being passed as
            // a value. So the closure path already carries everything a nested
            // fn needs -- it was only ever the AST shape that was unhandled.
            //
            // The one exception is SELF-RECURSION, and it is a correctness
            // guard rather than a missing feature: HIR closures have no letrec,
            // so inside the converted body the fn's own name is unbound. It
            // would either fail to resolve or -- worse -- silently resolve to a
            // module-level function of the same name and compile a call to the
            // WRONG body. A recursive nested fn therefore keeps the old
            // behaviour and falls back to the interpreter, which handles it
            // correctly. That gap is the same one that makes a recursive
            // *lambda* fail outright on both engines; it is tracked separately.
            //
            // Mutual recursion needs no guard: lowering `a`'s body hits `b`,
            // which is unbound, so the module falls back exactly as it does
            // today and the interpreter runs the original AST.
            //
            // Bug: doc/08_tracking/bug/
            //      nested_fn_in_spec_block_loses_captured_local_2026-08-04.md
            Node::Function(f) => {
                let mut bound: Vec<String> = Vec::new();
                let mut free_reads = std::collections::HashSet::new();
                super::expr::control::collect_identifiers_function(f, &mut bound, &mut free_reads);
                if free_reads.contains(&f.name) {
                    return Ok(vec![]);
                }

                let lambda = Expr::Lambda {
                    params: f
                        .params
                        .iter()
                        .map(|p| ast::LambdaParam {
                            name: p.name.clone(),
                            ty: p.ty.clone(),
                            default: p.default.clone(),
                        })
                        .collect(),
                    body: Box::new(Expr::DoBlock(f.body.statements.clone())),
                    move_mode: ast::MoveMode::Copy,
                    capture_all: false,
                    return_type: None,
                };
                // Bind the closure at its DECLARED signature when the fn is
                // fully annotated, so the closure's parameter types are the
                // declared ones rather than the erased `ANY` of an unannotated
                // lambda. (Before todo 1110 a lambda was typed as its BODY type
                // and a call to an unannotated binding from INSIDE another
                // nested fn got an `ANY` call boundary that the JIT closure ABI
                // refused -- dropping the whole module to the interpreter.) Partially
                // annotated, generic or variadic fns keep the untyped binding.
                // Bug: doc/08_tracking/bug/jit_lowering_clamp_f_engine_color_2026-07-02.md
                let declared_fn_ty = match &f.return_type {
                    Some(ret)
                        if f.generic_params.is_empty()
                            && f.params.iter().all(|p| p.ty.is_some() && !p.variadic) =>
                    {
                        Some(ast::Type::Function {
                            params: f.params.iter().filter_map(|p| p.ty.clone()).collect(),
                            ret: Some(Box::new(ret.clone())),
                        })
                    }
                    _ => None,
                };
                let binding = ast::LetStmt {
                    span: f.span,
                    pattern: Pattern::Identifier(f.name.clone()),
                    ty: declared_fn_ty,
                    value: Some(lambda),
                    mutability: Mutability::Immutable,
                    storage_class: ast::StorageClass::Auto,
                    is_ghost: false,
                    is_suspend: false,
                };
                let statements = self.lower_node(&Node::Let(binding), ctx)?;
                if let Some(slot) = ctx.lookup(&f.name) {
                    ctx.nested_fn_param_names
                        .insert(slot, f.params.iter().map(|p| p.name.clone()).collect());
                    if !f.generic_params.is_empty() {
                        ctx.generic_function_slots.insert(slot);
                    }
                }
                Ok(statements)
            }

            // Module-level imports are resolved in module_pass.rs. Function-scope
            // imports still need to materialize their symbols before subsequent
            // statements are lowered, then emit no runtime statement.
            Node::UseStmt(use_stmt) => {
                self.snapshot_local_fn_global_scope();
                self.load_imported_types_checked(&use_stmt.path, &use_stmt.target)?;
                self.record_local_fn_use_bindings(&use_stmt.path, &use_stmt.target);
                Ok(vec![])
            }
            Node::MultiUse(_)
            | Node::CommonUseStmt(_)
            | Node::ExportUseStmt(_)
            | Node::StructuredExportStmt(_)
            | Node::AutoImportStmt(_)
            | Node::FriendDecl(_)
            | Node::InternalExportDecl(_)
            | Node::LayerDecl(_) => Ok(vec![]),

            // Guard statement: ? condition -> result
            // Desugars to: if condition: return result
            Node::Guard(guard_stmt) => {
                let result_hir = self.lower_expr(&guard_stmt.result, ctx)?;

                match &guard_stmt.condition {
                    Some(cond) => {
                        // ? condition -> result
                        let cond_hir = self.lower_condition(cond, ctx)?;
                        Ok(vec![HirStmt::If {
                            condition: cond_hir,
                            then_block: vec![HirStmt::Return(Some(result_hir))],
                            else_block: None,
                            span: Some((guard_stmt.span.line as u32, guard_stmt.span.column as u32)),
                        }])
                    }
                    None => {
                        // ? else -> result (unconditional early return)
                        Ok(vec![HirStmt::Return(Some(result_hir))])
                    }
                }
            }

            // Defer statement: defer: body or defer expr
            // Note: Full implementation requires scope tracking for LIFO execution at exit points.
            // For now, we add the HIR variant and will implement full codegen in Phase 2.
            Node::Defer(defer_stmt) => {
                let body_stmts = match &defer_stmt.body {
                    simple_parser::ast::DeferBody::Expr(e) => {
                        vec![HirStmt::Expr(self.lower_expr(e, ctx)?)]
                    }
                    simple_parser::ast::DeferBody::Block(b) => self.lower_block(b, ctx)?,
                };
                Ok(vec![HirStmt::Defer { body: body_stmts }])
            }

            Node::ErrDefer(errdefer_stmt) => {
                let body_stmts = match &errdefer_stmt.body {
                    simple_parser::ast::DeferBody::Expr(e) => {
                        vec![HirStmt::Expr(self.lower_expr(e, ctx)?)]
                    }
                    simple_parser::ast::DeferBody::Block(b) => self.lower_block(b, ctx)?,
                };
                // Reuse HirStmt::Defer for now — errdefer semantics (error-conditional)
                // will be distinguished in MIR lowering phase.
                Ok(vec![HirStmt::Defer { body: body_stmts }])
            }

            // With statement: with resource as name: body
            // Desugars to: __enter__/__exit__ protocol
            Node::With(with_stmt) => {
                let resource_hir = self.lower_expr(&with_stmt.resource, ctx)?;
                let resource_ty = resource_hir.ty;

                // Create temp for resource
                let temp_idx = ctx.locals.len();
                ctx.add_local("$with_resource".to_string(), resource_ty, Mutability::Immutable);

                // Call __enter__. Peel nested Pointer layers and fall back to
                // resource_ty when unknown or VOID.
                let mut enter_owner = resource_ty;
                while let Some(HirType::Pointer { inner, .. }) = self.module.types.get(enter_owner) {
                    enter_owner = *inner;
                }
                let enter_ty = match self.module.types.get(enter_owner) {
                    Some(HirType::Struct { name, .. } | HirType::Enum { name, .. }) => {
                        let bare = name.rsplit('.').next().unwrap_or(name);
                        self.method_return_types
                            .get(&format!("{name}.__enter__"))
                            .or_else(|| self.method_return_types.get(&format!("{bare}.__enter__")))
                            .copied()
                            .filter(|&ty| ty != TypeId::VOID)
                            .unwrap_or(resource_ty)
                    }
                    _ => {
                        let looked_up = self.method_return_type_marking_guess(enter_owner, "__enter__");
                        if looked_up == TypeId::ANY || looked_up == TypeId::VOID {
                            resource_ty
                        } else {
                            looked_up
                        }
                    }
                };
                let enter_call = HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(HirExpr {
                            kind: HirExprKind::Local(temp_idx),
                            ty: resource_ty,
                        }),
                        method: "__enter__".to_string(),
                        args: vec![],
                        dispatch: DispatchMode::Dynamic,
                        generic_args: vec![],
                    },
                    ty: enter_ty,
                };

                let mut stmts = vec![HirStmt::Let {
                    local_index: temp_idx,
                    ty: resource_ty,
                    value: Some(resource_hir),
                }];

                // Optional binding: with resource as name
                if let Some(name) = &with_stmt.name {
                    let name_idx = ctx.locals.len();
                    ctx.add_local(name.clone(), enter_ty, Mutability::Immutable);
                    stmts.push(HirStmt::Let {
                        local_index: name_idx,
                        ty: enter_ty,
                        value: Some(enter_call),
                    });
                } else {
                    // No binding, just call __enter__ for side effects
                    stmts.push(HirStmt::Expr(enter_call));
                }

                // Lower body
                let mut body_stmts = self.lower_block(&with_stmt.body, ctx)?;

                // Call __exit__(None) - pass None for exception (no exception handling yet)
                let exit_call = HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(HirExpr {
                            kind: HirExprKind::Local(temp_idx),
                            ty: resource_ty,
                        }),
                        method: "__exit__".to_string(),
                        args: vec![HirExpr {
                            kind: HirExprKind::Nil,
                            ty: TypeId::NIL,
                        }],
                        dispatch: DispatchMode::Dynamic,
                        generic_args: vec![],
                    },
                    ty: TypeId::VOID,
                };
                body_stmts.push(HirStmt::Expr(exit_call));

                stmts.extend(body_stmts);
                Ok(stmts)
            }

            Node::InlineAsm(asm_stmt) => {
                // `asm match` target arms are still not lowered here (the arm
                // selection needs the build target, which HIR lowering does not
                // see). Operand-bound blocks ARE lowered now: until 2026-08-28
                // they were silently dropped, so every `csrr {r}, sstatus`
                // style site compiled to `return 0` (see
                // doc/03_plan/os/hal/asm_to_simple_migration_plan.md, 1.1).
                if !asm_stmt.target_match.is_empty() {
                    if std::env::var("SIMPLE_DEBUG_ASM").as_deref() == Ok("1") {
                        eprintln!("[asm] skipping target-matched asm block at {:?}", asm_stmt.span);
                    }
                    return Ok(vec![]);
                }
                // Design A.3.4: a raw block (no operand constraints) must not
                // carry directives the item attributes express (`.section`,
                // `.global`, `.type`, `.size`, `.align`) — letting them through
                // would silently split a function across sections.
                if asm_stmt.constraints.is_empty() {
                    if let Some(directive) = raw_asm_rejected_directive(&asm_stmt.instructions) {
                        return Err(LowerError::Unsupported(format!(
                            "E-ASM-DIRECTIVE: `{directive}` is not allowed inside a raw asm block; \
                             use @section/@global/@align on the item instead"
                        )));
                    }
                }
                use simple_parser::ast::AsmConstraintKind;
                let dialect = crate::hir::AsmDialect::from_options(
                    asm_stmt.constraints.iter().filter_map(|constraint| {
                        match &constraint.kind {
                            AsmConstraintKind::Options(options) => Some(options.iter().map(String::as_str)),
                            _ => None,
                        }
                    }).flatten(),
                ).map_err(LowerError::Unsupported)?;
                let mut operands = Vec::new();
                let mut clobbers: Vec<String> = asm_stmt.clobbers.clone();
                for c in &asm_stmt.constraints {
                    let kind = match &c.kind {
                        AsmConstraintKind::In => crate::hir::HirAsmOperandKind::In,
                        AsmConstraintKind::Out | AsmConstraintKind::LateOut => crate::hir::HirAsmOperandKind::Out,
                        AsmConstraintKind::InOut => crate::hir::HirAsmOperandKind::InOut,
                        AsmConstraintKind::Clobber => {
                            if let Some(reg) = &c.reg_class {
                                clobbers.push(reg.clone());
                            }
                            continue;
                        }
                        // Dialect options were retained above. Other options and
                        // clobber_abi have no codegen support yet; the
                        // block still lowers with a `memory` clobber, which is
                        // the conservative side.
                        AsmConstraintKind::ClobberAbi(_) | AsmConstraintKind::Options(_) => continue,
                    };
                    let Some(operand_expr) = &c.operand else { continue };
                    let expr = self.lower_expr(operand_expr, ctx)?;
                    operands.push(crate::hir::HirAsmOperand {
                        name: c.name.clone(),
                        kind,
                        reg: c.reg_class.clone().unwrap_or_else(|| "reg".to_string()),
                        expr,
                    });
                }
                // Design A.4: an unknown clobber name would be emitted into
                // the LLVM constraint string verbatim and fail deep inside the
                // assembler; reject it here with a source-level error.
                for clobber in &clobbers {
                    if !is_known_asm_clobber(clobber) {
                        return Err(LowerError::Unsupported(format!(
                            "E-ASM-CLOBBER: unknown clobber name `{clobber}` in clobbers(...)"
                        )));
                    }
                }
                Ok(vec![HirStmt::InlineAsm {
                    dialect,
                    instructions: asm_stmt.instructions.clone(),
                    volatile: asm_stmt.volatile,
                    operands,
                    clobbers,
                }])
            }

            // Context statement: context obj: body
            // Requires expression-level context tracking - mark as unsupported for native codegen
            // Unsupported in LENIENT mode too: the lenient catch-all below is
            // `_ => Ok(vec![])`, which silently DELETED the whole block, so a
            // `context obj:` body inside a function never ran on the JIT/native
            // path (test/feature/usage/classes_spec.spl). Failing here makes the
            // caller fall back to the interpreter, which implements it.
            Node::Context(_) => Err(LowerError::Unsupported(
                "Context statements require interpreter mode. Native codegen support is planned.".to_string(),
            )),

            Node::Extern(e) => {
                let ret_ty = self.resolve_type_opt(&e.return_type)?;
                self.globals.insert(e.name.clone(), ret_ty);
                self.method_return_types.insert(e.name.clone(), ret_ty);
                self.extern_fn_names.insert(e.name.clone());
                // Same param-type recording as the module-level pass — see
                // `HirModule::extern_param_types`.
                let param_types = e
                    .params
                    .iter()
                    .map(|p| self.resolve_type_opt(&p.ty))
                    .collect::<Result<Vec<_>, _>>()?;
                let fn_params: Vec<TypeId> = e
                    .params
                    .iter()
                    .map(|p| self.signature_param_type(p.ty.as_ref()))
                    .collect();
                let fn_ty = self.module.types.register(HirType::Function {
                    params: fn_params,
                    ret: ret_ty,
                });
                self.declared_function_value_types.insert(e.name.clone(), fn_ty);
                self.module
                    .record_extern_system_abi(&e.name, &e.attributes, &param_types, ret_ty);
                self.module.extern_param_types.insert(e.name.clone(), param_types);
                self.register_extern_link_alias(e, None);
                Ok(vec![])
            }

            Node::ExternClass(ec) => {
                let type_id = self.module.types.register_named(
                    ec.name.clone(),
                    crate::hir::types::HirType::ExternClass { name: ec.name.clone() },
                );
                self.globals.insert(ec.name.clone(), type_id);
                Ok(vec![])
            }

            // Type definitions that legitimately appear inside function bodies
            // in spec/test code (e.g. `class Point:` defined inside an `it`
            // block). These are hoisted to module scope by
            // `nested_def_hoist::module_with_hoisted_defs` before HIR lowering
            // begins, so by the time we reach the body the definition is
            // already registered. Emit no statement here.
            Node::Class(_)
            | Node::Struct(_)
            | Node::Enum(_)
            | Node::Trait(_)
            | Node::Impl(_)
            | Node::Mixin(_)
            | Node::TypeAlias(_)
            | Node::Extern(_)
            | Node::ExternClass(_)
            | Node::ClassAlias(_) => Ok(vec![]),

            // Other module-level definitions that have no in-body lowering.
            Node::Function(_)
            | Node::InterfaceBinding(_)
            | Node::Actor(_)
            | Node::FunctionAlias(_)
            | Node::Const(_)
            | Node::Static(_)
            | Node::LeanBlock(_)
            | Node::Macro(_)
            | Node::Unit(_)
            | Node::UnitFamily(_)
            | Node::CompoundUnit(_)
            | Node::HandlePool(_)
            | Node::LiteralFunction(_)
            | Node::ModDecl(_)
            | Node::RequiresCapabilities(_)
            | Node::FriendDecl(_)
            | Node::InternalExportDecl(_)
            | Node::LayerDecl(_)
            | Node::AopAdvice(_)
            | Node::DiBinding(_)
            | Node::ArchitectureRule(_)
            | Node::MockDecl(_)
                if !self.lenient_types =>
            {
                Err(LowerError::Unsupported(format!(
                    "Definition type {:?} cannot appear as a statement in function body",
                    node
                )))
            }

            Node::Bitfield(bf) => {
                self.register_bitfield(bf)?;
                Ok(vec![])
            }

            // In lenient mode, skip unsupported/definition nodes as no-ops
            _ => Ok(vec![]),
        }
    }

    /// Lower a match statement to a chain of If-Else statements
    fn lower_match_stmt(
        &mut self,
        match_stmt: &MatchStmt,
        value_tail: bool,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Vec<HirStmt>> {
        // Lower the subject expression once
        let subject_hir = self.lower_subject_for_patterns(&match_stmt.subject, match_stmt.arms.iter().map(|a| &a.pattern), false, ctx)?;
        self.reject_uninferred(&subject_hir, "a match subject", ctx)?;
        let subject_ty = subject_hir.ty;

        // Create a temporary local to hold the subject value
        let subject_idx = ctx.locals.len();
        ctx.add_local("$match_subject".to_string(), subject_ty, Mutability::Immutable);
        self.carry_optional_trait_subject(&match_stmt.subject, subject_idx, ctx);

        // Store the subject value
        let store_stmt = HirStmt::Let {
            local_index: subject_idx,
            ty: subject_ty,
            value: Some(subject_hir),
        };

        // Build the chain of If-Else statements from the arms
        // No arm matched and no unguarded wildcard: the chain ends in an
        // `rt_panic` (owner decision 2026-11-14). For the implicit tail of a
        // non-void function the match value IS the return value, so the panic
        // is reported as the expression form and typed as the declared return:
        // the tail merge type and `validate_implicit_return_type` then see the
        // real arms' type.
        let (form, exhaust_ty) = if value_tail {
            ("expression", ctx.return_type)
        } else {
            ("statement", TypeId::NIL)
        };
        let exhaust_msg = super::expr::control::match_exhausted_message(form, Some(("match", match_stmt.span.line)));
        let if_chain =
            self.lower_match_arms_stmt(subject_idx, subject_ty, &match_stmt.arms, &exhaust_msg, exhaust_ty, ctx)?;

        let mut result = vec![store_stmt];
        result.extend(if_chain);
        Ok(result)
    }

    /// Build payload-extraction `Let` statements for enum pattern bindings in a
    /// match arm. Shared by statement-position (`lower_match_arms_stmt`) and
    /// expression-position (`lower_match_arms`) match lowering — the latter
    /// previously emitted NO extraction, leaving payload bindings nil in
    /// compiled code. Or-patterns (`case Copy(x) | Move(x)`) are normalized to
    /// their first alternative: every alternative must bind the same names,
    /// the same invariant `collect_pattern_bindings` relies on.
    /// Bind an optional-control-flow identifier to its payload while accepting
    /// both canonical boxed Option values and the raw migration form.
    /// Match-arm identifiers intentionally continue to bind their full subject
    /// through `build_pattern_binding_stmts` below.
    /// Carry the SUBJECT's authored struct name onto pattern bindings whose
    /// TypeId erased to ANY.
    ///
    /// `if val fp = object_fp:` registers `fp` with `ctx.add_local(name, ty, ..)`
    /// — a TypeId and nothing else. When that TypeId is ANY (the payload type was
    /// lost cross-unit), the binding carries NO name at all: not a
    /// `type_name_hint` (that is set only for parameters) and no
    /// `static_call_type_hints` row (that is keyed by the SUBJECT's name,
    /// `object_fp`, never the binding's). So every later receiver-aware recovery
    /// — `expr/access.rs`'s ambiguous-field guard and its by-name fallbacks —
    /// asks `try_resolve_receiver_struct_name_from_expr(fp)`, gets None, and
    /// declines. `get_field_info(TypeId::ANY, field)` then reaches its LOCAL-BEST
    /// scan, which picks the SMALLEST index among every struct in `module.types`
    /// that declares the name, and returns Ok — so no fallback and no trace ever
    /// runs.
    ///
    /// Measured consequence (2026-09-13): in the 834-unit Stage 2 closure,
    /// `fp.size` on a `FileFingerprint` (`size` at index 3) lowered to
    /// `[FIELD-TRACE] ANY/size -> LOCAL-BEST idx=0 count=7`, i.e. byte offset 0,
    /// and returned the struct's `path` text POINTER instead of the file size —
    /// 34363944961 (0x8_0010_2001) for a 632-byte object. 15 structs in the tree
    /// declare `size` as their FIRST field (FileStat, GcObjectHeader, TypeLayout,
    /// BlockHeader, ...), so the decoy only enters `module.types` once the
    /// closure is large enough — which is exactly why 3-unit and 58-unit
    /// reproducers pass and only the full closure fails.
    /// doc/08_tracking/bug/stage2_sanity_native_capsule_receipt_content_mismatch_2026-09-13.md
    ///
    /// Recording the name into `static_call_type_hints` reuses the EXISTING
    /// consumer (`expr/access.rs`'s Identifier arm) rather than adding a second
    /// mechanism. Purely additive and fail-soft: a hint that names nothing simply
    /// fails the subsequent lookup and leaves today's behaviour untouched. Only
    /// bindings already erased to ANY are touched, so an authored type is never
    /// overridden.
    fn propagate_pattern_binding_type_name_hint(
        &mut self,
        subject_expr: &Expr,
        bindings: &[(String, TypeId)],
        ctx: &mut FunctionContext,
    ) {
        if !bindings.iter().any(|(_, ty)| *ty == TypeId::ANY) {
            return;
        }
        let Some(struct_name) = self.try_resolve_receiver_struct_name_from_expr(subject_expr, ctx) else {
            return;
        };
        for (name, ty) in bindings {
            if *ty == TypeId::ANY {
                ctx.static_call_type_hints.insert(name.clone(), struct_name.clone());
            }
        }
    }

    pub(crate) fn build_if_let_binding_stmts(
        &mut self,
        pattern: &Pattern,
        subject_idx: usize,
        subject_ty: TypeId,
        bindings: &[(String, TypeId)],
        ctx: &mut FunctionContext,
    ) -> Vec<HirStmt> {
        self.bind_optional_trait_payload(pattern, subject_idx, true, ctx);
        if let Pattern::Identifier(name) | Pattern::MutIdentifier(name) = pattern {
            let mut binding_stmts = Vec::new();
            if bindings.iter().any(|(binding, _)| binding == name) {
                let Some(&local_index) = ctx.local_map.get(name) else {
                    return binding_stmts;
                };
                // `if val n = optional:` binds the PAYLOAD. When the subject is
                // an optional over a BoxInt-family scalar (`i64?` etc.), type
                // the binding as the raw inner scalar so the name-keyed unbox
                // in mir `lower_builtin_call_expr` fires; typed `subject_ty`
                // (the tagged Pointer) the binding stayed a tagged word and
                // `n + 1` computed on the shifted bits (337 instead of 43 on
                // the JIT lane, silently). The local's declared type must
                // agree, or the raw value would be stored into a tagged slot.
                // Bug: doc/08_tracking/bug/optional_i64_return_payload_corruption_2026-08-31.md
                //
                // The subject may carry EITHER optional representation: the
                // `T?` Pointer form (`register_optional`), or the generic-enum
                // form `HirType::Enum { name: "Option", .. }` that an explicit
                // `Option<T>` annotation on a local, class field or return
                // type resolves to (`instantiate_builtin_generic_enum`). Both
                // hold the same runtime value, so the binding must be typed
                // as the payload in both cases. Only the Pointer form was
                // handled, so `if val c = lt` with `val lt: Option<Class>`
                // kept `c` typed as the Option enum: a field read on it was
                // a wild load (SEGV rc=139), a method call dispatched to
                // `Option.<method>` (not found), and a scalar payload stayed
                // a tagged word (`c + 1` printed `<invalid-heap:0x29>`).
                // Bug: seed_if_val_typed_option_class_binds_option_or_segv_2026-11-03 (bug_db.sdn);
                // spec test/01_unit/language/if_val_typed_option_class_unwrap_spec.spl
                let binding_ty = self.optional_boxint_scalar_inner(subject_ty).unwrap_or_else(|| {
                    match self.module.types.get(subject_ty) {
                        // Bool and u64 payloads use their dedicated tagged
                        // representations, not BoxInt; decode them by inner type.
                        Some(HirType::Pointer {
                            kind: PointerKind::Shared,
                            inner,
                            ..
                        }) if matches!(*inner, TypeId::BOOL | TypeId::U64 | TypeId::F32 | TypeId::F64) => *inner,
                        // An erased `any?` (the type of a generic `T?` return
                        // whose `T` is uninferred, e.g. `Channel.try_recv()`)
                        // binds plain `any`, as `lower_coalesce` types
                        // `any? ?? d`: the payload word IS the tagged
                        // RuntimeValue an `any` slot holds and MIR does not
                        // unbox an `any`-typed `rt_unwrap_or_self`, so no
                        // representation changes. Left as `any?`, the binding
                        // was still an optional source for `lower_cast`, so
                        // `if val m = ch.try_recv(): m as i64` — the narrowing
                        // ERR-01 itself recommends — was rejected.
                        // Bug: doc/08_tracking/bug/if_val_binding_from_generic_optional_stays_optional_err01_2026-11-13.md
                        _ if self.module.types.optional_inner(subject_ty) == Some(TypeId::ANY) => TypeId::ANY,
                        _ => self
                            .optional_reference_payload_inner(subject_ty)
                            .or_else(|| self.optional_enum_payload_inner(subject_ty))
                            .unwrap_or(subject_ty),
                    }
                });
                if binding_ty != subject_ty {
                    if let Some(local) = ctx.locals.get_mut(local_index) {
                        local.ty = binding_ty;
                    }
                }
                binding_stmts.push(HirStmt::Let {
                    local_index,
                    ty: binding_ty,
                    value: Some(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_unwrap_or_self".to_string(),
                            args: vec![HirExpr {
                                kind: HirExprKind::Local(subject_idx),
                                ty: subject_ty,
                            }],
                        },
                        ty: binding_ty,
                    }),
                });
            }
            return binding_stmts;
        }
        self.build_pattern_binding_stmts(pattern, subject_idx, subject_ty, bindings, ctx)
    }

    /// Narrow only a guarded, explicitly declared Optional whose payload is
    /// represented as an array, string, struct, or enum value. Raw pointers
    /// can have the same HIR shape but are not source-level `T?` values.
    fn optional_reference_payload_inner(&self, subject_ty: TypeId) -> Option<TypeId> {
        let inner = self.module.types.optional_inner(subject_ty)?;
        match self.module.types.get(inner) {
            Some(HirType::Array { .. } | HirType::Dict { .. } | HirType::String | HirType::Struct { .. } | HirType::Enum { .. }) => {
                Some(inner)
            }
            _ => None,
        }
    }

    /// Payload type of the generic-enum optional form `Option<T>`
    /// (`HirType::Enum { name: "Option", variants: [Some(T), None] }`), the
    /// representation an explicit `Option<T>` annotation resolves to. Applies
    /// the same payload policy as the `T?` Pointer form — BoxInt-family
    /// scalars, `bool`, `f32`, `f64`, `u64` and reference payloads
    /// (array/text/struct/enum) are bound as the raw inner (MIR decodes the
    /// tagged word by name + type); anything else (an unresolved
    /// `Option<ANY>`) keeps the subject type so the value is not retyped on a
    /// guess. `None` for any subject that is not this Option form.
    pub(crate) fn optional_enum_payload_inner(&self, subject_ty: TypeId) -> Option<TypeId> {
        let Some(HirType::Enum { name, variants, .. }) = self.module.types.get(subject_ty) else {
            return None;
        };
        if name.as_str() != "Option" {
            return None;
        }
        let inner = variants.iter().find_map(|(variant, payload)| match (variant.as_str(), payload) {
            ("Some", Some(payload)) if payload.len() == 1 => Some(payload[0]),
            _ => None,
        })?;
        if inner == TypeId::ANY {
            return None;
        }
        if matches!(
            inner,
            TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::BOOL
                | TypeId::F32
                | TypeId::F64
                | TypeId::U64
        ) {
            return Some(inner);
        }
        match self.module.types.get(inner) {
            Some(HirType::Array { .. } | HirType::Dict { .. } | HirType::String | HirType::Struct { .. } | HirType::Enum { .. }) => {
                Some(inner)
            }
            _ => None,
        }
    }

    pub(crate) fn build_pattern_binding_stmts(
        &mut self,
        arm_pattern: &Pattern,
        subject_idx: usize,
        subject_ty: TypeId,
        bindings: &[(String, TypeId)],
        ctx: &mut FunctionContext,
    ) -> Vec<HirStmt> {
        self.bind_optional_trait_payload(arm_pattern, subject_idx, false, ctx);
        // An or-pattern whose alternatives destructure a payload must bind per
        // alternative. Binding from the FIRST alternative only (the previous
        // behaviour) emitted that alternative's extraction shape for every
        // alternative: `case Array(inner, _) | Optional(inner):` read the
        // one-field `Optional` payload -- which IS the inner value -- through
        // `rt_tuple_get(payload, 0)`, so the runtime rejected the non-array
        // handle and `inner` became nil (native stage-2 CLI, MIR pre-scan of
        // `env_get_opt -> text?`, 0xC0000005). `bind_subpattern` already
        // guards each alternative's bindings by its own discriminant test and
        // derives the extraction from that alternative's arity.
        if let Pattern::Or(alternatives) = arm_pattern {
            let destructures = alternatives.iter().any(|alt| {
                matches!(
                    alt,
                    Pattern::Enum { payload: Some(_), .. }
                        | Pattern::Tuple(_)
                        | Pattern::Array(_)
                        | Pattern::Struct { .. }
                )
            });
            if destructures {
                let mut arms: Vec<(Option<HirExpr>, Vec<HirStmt>)> = Vec::new();
                for alt in alternatives {
                    let cond = match self.lower_pattern_condition_stmt(subject_idx, subject_ty, alt, ctx) {
                        Ok(HirExpr {
                            kind: HirExprKind::Bool(true),
                            ..
                        }) => None,
                        Ok(c) => Some(c),
                        Err(_) => Some(HirExpr {
                            kind: HirExprKind::Bool(false),
                            ty: TypeId::BOOL,
                        }),
                    };
                    let alt_out = self.build_pattern_binding_stmts(alt, subject_idx, subject_ty, bindings, ctx);
                    let irrefutable = cond.is_none();
                    arms.push((cond, alt_out));
                    if irrefutable {
                        break;
                    }
                }
                if arms.iter().all(|(_, stmts)| stmts.is_empty()) {
                    return Vec::new();
                }
                let mut chain: Option<Vec<HirStmt>> = None;
                for (cond, alt_out) in arms.into_iter().rev() {
                    chain = Some(match cond {
                        None => alt_out,
                        Some(condition) => vec![HirStmt::If {
                            condition,
                            then_block: alt_out,
                            else_block: chain,
                            span: None,
                        }],
                    });
                }
                return chain.unwrap_or_default();
            }
        }
        let binding_pattern: &Pattern = match arm_pattern {
            Pattern::Or(alternatives) => alternatives.first().unwrap_or(arm_pattern),
            other => other,
        };
        let mut binding_stmts = Vec::new();
        if let Pattern::Typed { pattern, ty } = binding_pattern {
            if let Some((_, member_ty)) = self.union_member(subject_ty, ty) {
                let payload = HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_enum_payload".to_string(),
                        args: vec![HirExpr {
                            kind: HirExprKind::Local(subject_idx),
                            ty: subject_ty,
                        }],
                    },
                    ty: member_ty,
                };
                let types = bindings.iter().cloned().collect();
                self.bind_subpattern(&payload, pattern, &types, ctx, &mut binding_stmts);
                return binding_stmts;
            }
        }
        if let Pattern::Identifier(name) | Pattern::MutIdentifier(name) = binding_pattern {
            if bindings.iter().any(|(binding, _)| binding == name) {
                let Some(&local_index) = ctx.local_map.get(name) else {
                    return binding_stmts;
                };
                binding_stmts.push(HirStmt::Let {
                    local_index,
                    ty: subject_ty,
                    value: Some(HirExpr {
                        kind: HirExprKind::Local(subject_idx),
                        ty: subject_ty,
                    }),
                });
            }
            return binding_stmts;
        }
        // Top-level array/tuple destructuring: `case [a, b]:` / `case (a, b):`.
        // These had no binder emission at all before — the arm was selected and
        // then read every name off the zeroed stack. The matching refutability
        // half lives in `lower_pattern_condition_stmt` below.
        if let Pattern::Tuple(elements) | Pattern::Array(elements) = binding_pattern {
            let is_array = matches!(binding_pattern, Pattern::Array(_));
            let binding_type_map: std::collections::HashMap<String, TypeId> = bindings.iter().cloned().collect();
            let subject_ref = HirExpr {
                kind: HirExprKind::Local(subject_idx),
                ty: subject_ty,
            };
            self.bind_sequence(
                &subject_ref,
                elements,
                is_array,
                &binding_type_map,
                ctx,
                &mut binding_stmts,
            );
            return binding_stmts;
        }
        // Top-level named-field struct destructuring: `case Point { x: 0, y: b }:`.
        // This had no binder arm at all, so the arm was selected (the condition
        // half, `named_struct_pattern_condition`, is correct) and then every
        // name was read off the zeroed stack — `b` came back 0 on the JIT while
        // the tree-walk interpreter, which recurses in `interpreter_patterns.rs`,
        // answered correctly. Same shape as the Tuple/Array gap above.
        //
        // Resolve each field NAME to its declaration index and bind positionally,
        // exactly as `bind_subpattern`'s `Pattern::Struct` arm does for the
        // nested position and as `named_struct_pattern_condition` does for the
        // refutability half.
        if let Pattern::Struct { name, fields } = binding_pattern {
            let Some(struct_fields) = self.struct_field_list(name) else {
                return binding_stmts;
            };
            let mut positional: Vec<(usize, &Pattern)> = Vec::new();
            for (field_name, field_pattern) in fields {
                let Some(idx) = struct_fields.iter().position(|(n, _)| n == field_name) else {
                    return binding_stmts;
                };
                positional.push((idx, field_pattern));
            }
            let binding_type_map: std::collections::HashMap<String, TypeId> = bindings.iter().cloned().collect();
            let subject_ref = HirExpr {
                kind: HirExprKind::Local(subject_idx),
                ty: subject_ty,
            };
            let struct_name = name.clone();
            self.bind_struct_fields(
                &subject_ref,
                &struct_name,
                &positional,
                &binding_type_map,
                ctx,
                &mut binding_stmts,
            );
            return binding_stmts;
        }
        if let Pattern::Enum {
            payload: Some(payload_patterns),
            variant: enum_variant,
            name: enum_name,
            ..
        } = binding_pattern
        {
            // Build a map from binding name to its resolved type
            // (computed by extract_pattern_bindings using enum variant field types)
            let binding_type_map: std::collections::HashMap<String, TypeId> = bindings.iter().cloned().collect();
            // Multi-field enum payloads are represented by a runtime array. Keep
            // that representation in HIR so MIR uses rt_array_get with a raw
            // integer index instead of the opaque rt_index_get dispatcher.
            let payload_array_ty = (payload_patterns.len() > 1).then(|| {
                self.module.types.register(HirType::Array {
                    element: TypeId::ANY,
                    size: Some(payload_patterns.len()),
                })
            });

            // Detect positional class/struct pattern: Pattern::Enum{name:"_", variant:"ClassName"}
            // over a class instance. The parser emits class-name patterns this way because it
            // cannot distinguish enum variants from class names at parse time.
            // For these, we use FieldAccess (positional field index) instead of rt_enum_payload.
            //
            // This heuristic must only fire for the *unqualified* form (`name == "_"`).
            // A qualified pattern like `EnumType.Variant(pe)` carries the real enum type
            // name and is unambiguously an enum variant — even when the variant name
            // happens to collide with a struct/class type of the same name (e.g.
            // `enum StmtKind: Expr(Expr)` matched as `case StmtKind.Expr(pe)`). Without
            // this guard, the variant-name lookup below finds the struct `Expr` and
            // mis-lowers the payload binding as a struct FieldAccess at offset 0 (reading
            // the enum header) instead of `rt_enum_payload`, producing a corrupt payload
            // pointer that SIGSEGVs on first field access. See
            // doc/08_tracking/bug/stage4_codegen_compact_form_hazards_2026-07-02.md.
            // ... and the heuristic must not fire when the pattern is a genuine
            // ENUM arm whose variant name merely collides with a struct type
            // elsewhere in the closure (e.g. `struct Enum` in parser_types.spl
            // vs `case Enum(enum_, variant, payload)` over a `PatternKind`
            // subject). The .spl self-hosted lowering guards this with
            // `not enum_variant_names.has(variant)`; mirror that here.
            // Precedence: a subject KNOWN to be an enum always takes the enum
            // path; a subject KNOWN to be a struct keeps the positional-struct
            // path; an unknown/ANY subject falls back to the variant-name test
            // so closure type degradation cannot re-trigger the miscompile.
            let struct_reinterpret_ok = !self.is_enum_variant_for_pattern(enum_name, enum_variant, subject_ty);
            let class_struct_fields: Option<Vec<(String, TypeId)>> = if struct_reinterpret_ok {
                self.module.types.lookup(enum_variant.as_str()).and_then(|tid| {
                    if let Some(HirType::Struct { fields, .. }) = self.module.types.get(tid) {
                        Some(fields.clone())
                    } else {
                        None
                    }
                })
            } else {
                None
            };

            // Top-level positional class pattern (`case Wrap2(Point(0, b), n):`).
            // The per-slot loop below is written for ENUM payload extraction and
            // has exactly one class-aware branch — the `Identifier` one. Every
            // other sub-pattern kind fell into an `rt_enum_payload`-based branch,
            // which answers the nil sentinel for a plain struct pointer, so a
            // NESTED struct/array/tuple field of a top-level class pattern was
            // bound from nil: `runtime error: field access on nil receiver`,
            // SIGILL, core dumped — not a wrong answer, a crash.
            //
            // `bind_struct_fields` is the field-offset walk that is already the
            // single owner of this addressing everywhere else (nested payload
            // slots, array elements, tuple elements), it recurses through
            // `bind_subpattern` for non-identifier fields, and it applies the
            // same `local.ty` patching as the inline `Identifier` branch. Its
            // `already_bound` guard makes the delegation idempotent. Routing the
            // whole payload through it also keeps the binder addressing
            // identical to `class_pattern_condition`'s test addressing, so an
            // arm cannot be selected on one field and bound from another.
            if class_struct_fields.is_some() {
                let positional: Vec<(usize, &Pattern)> = payload_patterns.iter().enumerate().collect();
                let struct_name = enum_variant.clone();
                self.bind_struct_fields(
                    &HirExpr {
                        kind: HirExprKind::Local(subject_idx),
                        ty: subject_ty,
                    },
                    &struct_name,
                    &positional,
                    &binding_type_map,
                    ctx,
                    &mut binding_stmts,
                );
                return binding_stmts;
            }

            let subject_is_optional = self.slot_is_builtin_option(subject_ty);
            let peel_optional_subject = (subject_is_optional || subject_ty == TypeId::ANY)
                && enum_variant != "Some"
                && enum_variant != "None"
                && enum_name != "Option";
            let peeled_subject_ty = if subject_is_optional {
                self.optional_enum_payload_inner(subject_ty)
                    .or_else(|| self.module.types.optional_inner(subject_ty))
                    .unwrap_or(TypeId::ANY)
            } else {
                subject_ty
            };
            let peeled_subject_ref = if peel_optional_subject {
                HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_unwrap_or_self".to_string(),
                        args: vec![HirExpr {
                            kind: HirExprKind::Local(subject_idx),
                            ty: subject_ty,
                        }],
                    },
                    ty: peeled_subject_ty,
                }
            } else {
                HirExpr {
                    kind: HirExprKind::Local(subject_idx),
                    ty: subject_ty,
                }
            };

            for (i, p) in payload_patterns.iter().enumerate() {
                if let Pattern::Identifier(name) | Pattern::MutIdentifier(name) = p {
                    if let Some(local_idx) = ctx.local_map.get(name) {
                        let local_idx = *local_idx;
                        // Use the binding's resolved type (from enum variant definition)
                        // instead of ANY, so MIR lowering can insert proper unboxing
                        let binding_ty = binding_type_map.get(name).copied().unwrap_or(TypeId::ANY);
                        // The local slot is allocated while pattern bindings are
                        // collected, before generic enum fields have necessarily
                        // been resolved.  MIR treats the slot's declared type as
                        // authoritative (not only HirStmt::Let.ty), so leaving it
                        // as ANY re-boxes an already-unboxed Result<i64> payload:
                        // `6` is stored as the tagged word `48` and later used as
                        // an ordinary integer.  Keep the slot and initializer in
                        // agreement, as the struct/optional binder paths do.
                        if binding_ty != TypeId::ANY {
                            if let Some(local) = ctx.locals.get_mut(local_idx) {
                                local.ty = binding_ty;
                            }
                        }
                        if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
                            eprintln!(
                                "[HIR-PAT-BIND] {}({}) subject_ty={:?} ({:?}) binding_ty={:?} ({:?})",
                                enum_variant,
                                name,
                                subject_ty,
                                self.module.types.get(subject_ty),
                                binding_ty,
                                self.module.types.get(binding_ty)
                            );
                        }

                        // Enum variant payload extraction. The positional
                        // class/struct spelling never reaches here: it is claimed
                        // by the `bind_struct_fields` delegation above, which owns
                        // the FieldAccess byte-offset form and the `local.ty`
                        // patching that goes with it. Keeping a second copy of
                        // that form here is what let the two drift.
                        let value = {
                            // Extract payload from enum subject, then bind to locals.
                            // For multi-field variants, `rt_enum_payload` returns the
                            // wrapper *array* (heap pointer) — its type is opaque (ANY),
                            // not `binding_ty`. Otherwise `lower_builtin_call_expr` would
                            // see the binding's scalar type, apply `UnboxInt` to the
                            // heap pointer, and produce garbage. See
                            // doc/08_tracking/bug/enum_field_i64_zero_destructure_2026-04-28.md.
                            //
                            // `Some` needs dual-representation handling: `T?`
                            // optionals are either a boxed Some enum (literal
                            // `Some(x)` construction) or the "raw migration form"
                            // — the bare payload, which is what natively compiled
                            // `T?`-returning functions produce. `rt_enum_payload`
                            // returns NIL (TAG_SPECIAL = 3) for any non-enum
                            // value, so every `Some(x)` binding over a raw
                            // optional read the nil sentinel (match arms bound
                            // x = 3). The two forms also need DIFFERENT
                            // post-processing (boxed int payloads are BoxInt'd
                            // and rely on the name-keyed UnboxInt in
                            // `lower_builtin_call_expr`; raw values must pass
                            // through untouched), so the discrimination must be
                            // a runtime branch, not a different builtin:
                            //   if rt_enum_id(subj) == OPTION_ENUM_ID: rt_enum_payload(subj)
                            //   else: subj
                            //
                            // The test is `== OPTION_ENUM_ID`, NOT the `>= 0` it
                            // used to be. `>= 0` only asks "is the subject SOME
                            // enum", which is ambiguous exactly when the
                            // optional's payload type is ITSELF an enum: a raw
                            // `SdnValue?` holding `SdnValue.Dict(d)` is a real
                            // enum, so `>= 0` took the boxed branch and asked
                            // `rt_enum_payload` for the SdnValue's OWN payload --
                            // unwrapping one level too far and binding `d`
                            // instead of the SdnValue. Nothing crashed; the
                            // binding simply became the wrong value, so later
                            // reads answered as if the data were absent.
                            // `rt_unwrap_or_self` (runtime value/objects.rs:318)
                            // already guards the identical hazard with the
                            // identical rule and states the identical reason;
                            // this makes the match lowering agree with it. Bug:
                            // doc/08_tracking/bug/jit_option_of_enum_payload_double_unwrap_2026-08-24.md
                            // The then-branch is the byte-identical legacy path
                            // (same builtin, same expr type, same unboxing); the
                            // else-branch reinterprets the raw payload as the
                            // binding type. See
                            // doc/08_tracking/bug/native_optional_tuple_payload_extraction_broken_2026-07-29.md.
                            let payload_expr_ty = payload_array_ty.unwrap_or(binding_ty);
                            let legacy_payload_expr = HirExpr {
                                kind: HirExprKind::BuiltinCall {
                                    name: "rt_enum_payload".to_string(),
                                    args: vec![HirExpr {
                                        kind: HirExprKind::Local(subject_idx),
                                        ty: subject_ty,
                                    }],
                                },
                                ty: payload_expr_ty,
                            };
                            // The dual-representation `Some` handling (boxed
                            // Option enum vs the raw `T?` migration form) is only
                            // valid when the subject IS an optional. A USER enum
                            // with a variant merely NAMED `Some` (e.g.
                            // `enum Opt: Some(i64) | None`) is a plain enum:
                            // `rt_enum_id != OPTION_ENUM_ID`, so the branch below
                            // took `rt_unwrap_or_self`, which hands back the whole
                            // enum word for a non-optional, and the payload slot
                            // was filled with a tagged enum pointer read as a raw
                            // scalar (garbage, varying per run, no diagnostic).
                            // Gate on the subject type so user enums keep the plain
                            // `rt_enum_payload` extraction the other variants use.
                            // Interpreter lane was always correct; this is the
                            // compiled HIR/MIR/JIT path. See doc/08_tracking/bug/
                            // elif_val_pattern_in_if_expression_fails_to_bind_2026-08-19.md
                            // An erased (`any`) subject can hold a raw `T?` too
                            // (`"12".parse_int()` passed to an untyped parameter),
                            // where `rt_enum_payload` answered nil.
                            // `rt_unwrap_or_self` is the whole Option-id test in
                            // one call: payload for an Option enum, the word
                            // itself for the raw form. A user enum declaring
                            // `Some` reaches here only through that variant (the
                            // arm test checks it), so it binds its own payload.
                            // parse_family_strips_option_jit_native_2026-08-02,
                            // seed_jit_any_match_bare_some_arm_takes_user_enum_unit_variant_2026-11-27
                            let erased_option_some = subject_ty == TypeId::ANY
                                && enum_variant == "Some"
                                && payload_patterns.len() == 1
                                && matches!(enum_name.as_str(), "_" | "Option");
                            let payload_expr = if erased_option_some {
                                let subject = HirExpr {
                                    kind: HirExprKind::Local(subject_idx),
                                    ty: subject_ty,
                                };
                                self.erased_some_arm_binding(&subject, payload_expr_ty, ctx)
                            } else if enum_variant == "Some"
                                && payload_patterns.len() == 1
                                && subject_is_optional
                                && matches!(payload_expr_ty, TypeId::F32 | TypeId::F64)
                            {
                                // A float Option payload is raw bits OR a boxed
                                // float (generic/untyped producers); MIR's
                                // float `rt_unwrap_or_self` reader tells them
                                // apart. seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27
                                HirExpr {
                                    kind: HirExprKind::BuiltinCall {
                                        name: "rt_unwrap_or_self".to_string(),
                                        args: vec![HirExpr {
                                            kind: HirExprKind::Local(subject_idx),
                                            ty: subject_ty,
                                        }],
                                    },
                                    ty: payload_expr_ty,
                                }
                            } else if enum_variant == "Some" && payload_patterns.len() == 1 && subject_is_optional {
                                HirExpr {
                                    kind: HirExprKind::If {
                                        condition: Box::new(HirExpr {
                                            kind: HirExprKind::Binary {
                                                op: BinOp::Eq,
                                                left: Box::new(HirExpr {
                                                    kind: HirExprKind::BuiltinCall {
                                                        name: "rt_enum_id".to_string(),
                                                        args: vec![HirExpr {
                                                            kind: HirExprKind::Local(subject_idx),
                                                            ty: subject_ty,
                                                        }],
                                                    },
                                                    ty: TypeId::I64,
                                                }),
                                                right: Box::new(HirExpr {
                                                    kind: HirExprKind::Integer(OPTION_ENUM_ID),
                                                    ty: TypeId::I64,
                                                }),
                                            },
                                            ty: TypeId::BOOL,
                                        }),
                                        then_branch: Box::new(legacy_payload_expr),
                                        // Raw-form optional: the subject word IS the
                                        // payload, but a primitive `T?` is carried as
                                        // a TAGGED word (`BoxInt` on return). Read it
                                        // through `rt_unwrap_or_self` so the
                                        // name-keyed `UnboxInt` fires for a scalar
                                        // binding, exactly like plain `if val x = o`.
                                        // A bare `Local` read bound the tagged word
                                        // (`Some(a)` of 7 read back as 56). Bug:
                                        // doc/08_tracking/bug/jit_some_pattern_payload_shifted_left_3_2026-09-13.md
                                        else_branch: Some(Box::new(HirExpr {
                                            kind: HirExprKind::BuiltinCall {
                                                name: "rt_unwrap_or_self".to_string(),
                                                args: vec![HirExpr {
                                                    kind: HirExprKind::Local(subject_idx),
                                                    ty: subject_ty,
                                                }],
                                            },
                                            ty: payload_expr_ty,
                                        })),
                                    },
                                    ty: payload_expr_ty,
                                }
                            } else if peel_optional_subject {
                                // User-enum or Result variant pattern over an
                                // optional (or erased ANY) subject
                                // (`match <Evt?>: case Evt.Click(x)`,
                                // `match <Result?>: case Ok(v)`).
                                // The arm test looks through one Option box via
                                // `rt_unwrap_or_self`, so peel one Option layer
                                // here too before `rt_enum_payload` (`rt_unwrap_or_self`
                                // leaves raw forms, Result, and user enums
                                // untouched). The peeled value is typed as the
                                // optional's inner payload so no scalar unbox
                                // fires on the enum pointer.
                                HirExpr {
                                    kind: HirExprKind::BuiltinCall {
                                        name: "rt_enum_payload".to_string(),
                                        args: vec![peeled_subject_ref.clone()],
                                    },
                                    ty: payload_expr_ty,
                                }
                            } else {
                                legacy_payload_expr
                            };

                            if payload_patterns.len() == 1 {
                                payload_expr
                            } else {
                                // Multi-field: index into tuple payload
                                HirExpr {
                                    kind: HirExprKind::Index {
                                        receiver: Box::new(payload_expr),
                                        index: Box::new(HirExpr {
                                            kind: HirExprKind::Integer(i as i64),
                                            ty: TypeId::I64,
                                        }),
                                    },
                                    ty: binding_ty,
                                }
                            }
                        };

                        binding_stmts.push(HirStmt::Let {
                            local_index: local_idx,
                            ty: binding_ty,
                            value: Some(value),
                        });
                    }
                } else if let Pattern::Enum {
                    name: nested_enum_name,
                    variant: nested_variant_name,
                    payload: Some(nested_patterns),
                } = p
                {
                    // Nested struct pattern inside an enum payload:
                    // `case Shape.Circle(Point(x, y)):`. The parser cannot
                    // distinguish an enum-variant pattern from a struct
                    // pattern written with call syntax at parse time, so
                    // `Point(x, y)` parses as `Pattern::Enum { name: "_",
                    // variant: "Point", payload: Some([Identifier("x"),
                    // Identifier("y")]) }` (see parser_patterns.rs) — the same
                    // ambiguity already handled for *top-level* arm patterns
                    // via `class_struct_fields` above. Until now this nested
                    // position had no handling at all — only the plain
                    // `Identifier`/`MutIdentifier` case above emitted a
                    // binding statement. `collect_pattern_bindings` DOES
                    // recurse into nested `Pattern::Enum` payload patterns and
                    // registers locals for `x`/`y`, but with no initializer
                    // emitted here those locals kept whatever zeroed value
                    // was already on the stack — the arm was selected
                    // correctly but bound `x = 0, y = 0`. See
                    // doc/08_tracking/bug/seed_interp_nested_struct_pattern_in_enum_payload_binds_zeros_2026-07-16.md.
                    let nested_slot_ty = self
                        .get_enum_variant_field_types_with_hint(enum_name, enum_variant, subject_ty)
                        .and_then(|types| types.get(i).copied())
                        .unwrap_or(TypeId::ANY);
                    let nested_is_enum_variant =
                        self.is_enum_variant_for_pattern(nested_enum_name, nested_variant_name, nested_slot_ty);
                    let struct_info = (!nested_is_enum_variant
                        && (nested_enum_name.is_empty() || nested_enum_name == "_"))
                        .then(|| self.module.types.lookup(nested_variant_name))
                        .flatten()
                        .and_then(|tid| match self.module.types.get(tid) {
                            Some(HirType::Struct { fields, .. }) => Some((tid, fields.clone())),
                            _ => None,
                        });
                    if let Some((struct_ty, struct_fields)) = struct_info {
                        // Extract this payload slot (same rt_enum_payload
                        // call as the Identifier case above, indexed into the
                        // multi-field wrapper array when the outer variant
                        // carries more than one payload item), but typed as
                        // the nested struct so FieldAccess below reads the
                        // struct's own sequential 8-byte-per-field layout
                        // instead of being (un)boxed as a scalar.
                        // Same Some-vs-raw dual-representation rule as the
                        // Identifier extraction path above: a raw-form optional
                        // holds the struct pointer directly, a boxed Some holds
                        // it in the enum payload slot. Struct pointers need no
                        // unboxing, so both arms are plain value reads.
                        let nested_payload_ty = if payload_patterns.len() == 1 {
                            struct_ty
                        } else {
                            payload_array_ty.unwrap_or(TypeId::ANY)
                        };
                        let nested_legacy_expr = HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_enum_payload".to_string(),
                                args: vec![peeled_subject_ref.clone()],
                            },
                            ty: nested_payload_ty,
                        };
                        let base_payload_expr = if enum_variant == "Some" && payload_patterns.len() == 1 {
                            HirExpr {
                                kind: HirExprKind::If {
                                    condition: Box::new(HirExpr {
                                        kind: HirExprKind::Binary {
                                            op: BinOp::GtEq,
                                            left: Box::new(HirExpr {
                                                kind: HirExprKind::BuiltinCall {
                                                    name: "rt_enum_id".to_string(),
                                                    args: vec![HirExpr {
                                                        kind: HirExprKind::Local(subject_idx),
                                                        ty: subject_ty,
                                                    }],
                                                },
                                                ty: TypeId::I64,
                                            }),
                                            right: Box::new(HirExpr {
                                                kind: HirExprKind::Integer(0),
                                                ty: TypeId::I64,
                                            }),
                                        },
                                        ty: TypeId::BOOL,
                                    }),
                                    then_branch: Box::new(nested_legacy_expr),
                                    else_branch: Some(Box::new(HirExpr {
                                        kind: HirExprKind::Local(subject_idx),
                                        ty: nested_payload_ty,
                                    })),
                                },
                                ty: nested_payload_ty,
                            }
                        } else {
                            nested_legacy_expr
                        };
                        let struct_payload_expr = if payload_patterns.len() == 1 {
                            base_payload_expr
                        } else {
                            HirExpr {
                                kind: HirExprKind::Index {
                                    receiver: Box::new(base_payload_expr),
                                    index: Box::new(HirExpr {
                                        kind: HirExprKind::Integer(i as i64),
                                        ty: TypeId::I64,
                                    }),
                                },
                                ty: struct_ty,
                            }
                        };

                        // Struct fields are matched positionally (`Point(x, y)`
                        // binds x -> field 0, y -> field 1 in declaration
                        // order) — the parser discards field names even for
                        // the named-field spelling `Point(x: a, y: b)`, so
                        // there is no name to look up here, only position.
                        for (field_index, field_pattern) in nested_patterns.iter().enumerate() {
                            let (Pattern::Identifier(bound_name) | Pattern::MutIdentifier(bound_name)) = field_pattern
                            else {
                                continue;
                            };
                            let Some(&local_idx) = ctx.local_map.get(bound_name) else {
                                continue;
                            };
                            let Some(&(_, field_ty)) = struct_fields.get(field_index) else {
                                continue;
                            };
                            if field_ty != TypeId::ANY {
                                if let Some(local) = ctx.locals.get_mut(local_idx) {
                                    local.ty = field_ty;
                                }
                            }
                            let value = HirExpr {
                                kind: HirExprKind::FieldAccess {
                                    receiver: Box::new(struct_payload_expr.clone()),
                                    field_index,
                                },
                                ty: field_ty,
                            };
                            binding_stmts.push(HirStmt::Let {
                                local_index: local_idx,
                                ty: field_ty,
                                value: Some(value),
                            });
                        }
                    } else if nested_is_enum_variant
                        || self.is_builtin_optional_variant_name(nested_variant_name)
                    {
                        // Nested ENUM-variant pattern inside an enum payload:
                        // `case Const(MirConstValue.Str(name), _):`. The branch
                        // above only ever handled a nested *struct* pattern
                        // (`struct_info`); a genuine nested variant fell out of
                        // the `if let Some(..)` and emitted no initializer at
                        // all, so `collect_pattern_bindings`' pre-registered
                        // local kept whatever zero was on the stack — the
                        // "never binds" half of the defect. (The "always
                        // matches" half is fixed in `nested_payload_condition`
                        // in hir/lower/expr/control.rs.)
                        // Slot `i` of the outer variant, from the shared owner
                        // `payload_slot_expr` (single-field variants carry the
                        // value directly, multi-field wrap in an array) so the
                        // `Some` raw-vs-boxed guard applies here too.
                        let mut slot_expr =
                            Self::payload_slot_expr(enum_variant, &peeled_subject_ref, i, payload_patterns.len());
                        if nested_slot_ty != TypeId::ANY {
                            slot_expr.ty = nested_slot_ty;
                        }
                        // Walk the inner variant's own payload. Recursive, so a
                        // binder at depth 3+ (`C(L2.S(L3.X(n)), tag)`) is
                        // emitted too; the previous non-recursive loop bound
                        // only `Identifier` sub-patterns exactly one level in,
                        // leaving `n` at its stack zero.
                        self.bind_nested_payload(
                            nested_enum_name,
                            nested_variant_name,
                            &slot_expr,
                            nested_patterns,
                            &binding_type_map,
                            ctx,
                            &mut binding_stmts,
                        );
                    }
                } else {
                    // Every other sub-pattern kind in payload position —
                    // notably a TUPLE (`case Pair((0, b)):`) or an ARRAY
                    // (`case Items([a, b]):`). Before this branch existed the
                    // loop handled only `Identifier` and nested `Enum`, so an
                    // array/tuple sub-pattern fell through and emitted no
                    // initializer: `collect_pattern_bindings` had already
                    // registered locals for `a`/`b`, and they kept their stack
                    // zeros. Once `sequence_condition` started emitting the
                    // length discriminator this became visible as the exact
                    // half-fix signature the bug doc warns about — the RIGHT
                    // arm selected, answering 100 instead of 106.
                    //
                    // The slot comes from `payload_slot_expr`, the same owner
                    // the condition side (`nested_payload_condition`) walks, so
                    // the arm cannot be selected on one slot and bound from
                    // another.
                    let slot_expr =
                        Self::payload_slot_expr(enum_variant, &peeled_subject_ref, i, payload_patterns.len());
                    let slot_expr = self.or_pattern_payload_slot(
                        slot_expr,
                        enum_name,
                        enum_variant,
                        peeled_subject_ref.ty,
                        i,
                        p,
                    );
                    self.bind_subpattern(&slot_expr, p, &binding_type_map, ctx, &mut binding_stmts);
                }
            }
        }
        binding_stmts
    }

    /// Emit `Let` bindings for the payload sub-patterns of the enum value
    /// produced by `enum_expr`, recursing through nested variant patterns.
    ///
    /// `enum_expr` is an expression rather than a local index precisely so this
    /// can descend: the extracted slot of one level becomes the enum value of
    /// the next. The condition side mirrors this walk in
    /// `subpattern_condition` (hir/lower/expr/control.rs) and the two must
    /// agree on slot extraction, or an arm is selected on one slot and bound
    /// from another.
    pub(crate) fn bind_nested_payload(
        &mut self,
        enum_name: &str,
        variant: &str,
        enum_expr: &HirExpr,
        payload_patterns: &[Pattern],
        binding_type_map: &std::collections::HashMap<String, TypeId>,
        ctx: &mut FunctionContext,
        out: &mut Vec<HirStmt>,
    ) {
        // Slot addressing is delegated to `payload_slot_expr`, the SAME owner
        // the condition side walks, so this level cannot be tested at one slot
        // and bound from another — and so the `Some` raw-vs-boxed guard applies
        // at every nesting depth, not just the top one.
        let arity = payload_patterns.len();
        for (j, sub) in payload_patterns.iter().enumerate() {
            let slot = Self::payload_slot_expr(variant, enum_expr, j, arity);
            let slot = self.or_pattern_payload_slot(slot, enum_name, variant, enum_expr.ty, j, sub);
            self.bind_subpattern(&slot, sub, binding_type_map, ctx, out);
        }
    }

    /// #6953: a payload slot expression is ANY-typed. Sub-patterns that need
    /// the declared field type for per-alternative guards, enum-vs-struct
    /// disambiguation, or sequence element typing receive the variant's
    /// DECLARED field type -- the type `nested_payload_condition` tests the
    /// same slot with. Other sub-pattern kinds keep the ANY slot they always
    /// had.
    fn or_pattern_payload_slot(
        &self,
        slot: HirExpr,
        enum_name: &str,
        variant: &str,
        owner_ty: TypeId,
        index: usize,
        sub: &Pattern,
    ) -> HirExpr {
        if !matches!(
            sub,
            Pattern::Or(_)
                | Pattern::Enum { .. }
                | Pattern::Typed { .. }
                | Pattern::Tuple(_)
                | Pattern::Array(_)
        ) {
            return slot;
        }
        let ty = self
            .get_enum_variant_field_types_with_hint(enum_name, variant, owner_ty)
            .and_then(|types| types.get(index).copied())
            .unwrap_or(TypeId::ANY);
        HirExpr { ty, ..slot }
    }

    /// Emit the `Let` bindings for ONE sub-pattern whose value sits at `slot`.
    ///
    /// The single owner of binder construction for sub-pattern positions: enum
    /// payload slots, array elements and tuple elements all route here, so the
    /// forms cannot drift apart the way array/tuple destructuring already did.
    /// `Pattern::Tuple` / `Pattern::Array` previously had NO binder emission
    /// anywhere — `collect_pattern_bindings` registered locals for `a`/`b` in
    /// `case [a, b]:` but nothing ever initialised them, so the arm was selected
    /// and then read both names off the zeroed stack (`1 + 2` answered `0`).
    ///
    /// The refutability side of the same walk is
    /// `subpattern_condition` / `sequence_condition` in
    /// hir/lower/expr/control.rs, and the two share
    /// `sequence_element_slots` so an element can never be tested at one index
    /// and bound from another.
    pub(crate) fn bind_subpattern(
        &mut self,
        slot: &HirExpr,
        pattern: &Pattern,
        binding_type_map: &std::collections::HashMap<String, TypeId>,
        ctx: &mut FunctionContext,
        out: &mut Vec<HirStmt>,
    ) {
        // Default-off probe, twin of the one in `subpattern_condition`
        // (hir/lower/expr/control.rs). Which lowering site a given surface form
        // reaches is not inferable from the source — the JIT statement form,
        // the JIT expression form and the tree-walk interpreter are three
        // different implementations — so an instrumented run is the only proof
        // that a change to this walk is on the path under test. Same switch:
        // SIMPLE_DEBUG_PATTERN_LOWER=1.
        if std::env::var_os("SIMPLE_DEBUG_PATTERN_LOWER").is_some() {
            eprintln!(
                "[pattern-lower] bind_subpattern kind={}",
                crate::hir::lower::expr::control::pattern_kind_name(pattern)
            );
        }
        match pattern {
            Pattern::Identifier(bound_name) | Pattern::MutIdentifier(bound_name) => {
                // Only names this arm actually binds. A bare unit variant
                // (`case (Red, x):`) is excluded from the arm's bindings by
                // `collect_pattern_bindings` and tested by
                // `subpattern_condition_typed`; without this guard an OUTER
                // local that happens to share the variant's name was found in
                // `local_map` and overwritten with the slot value. Same rule
                // as the top-level identifier binder in
                // `build_pattern_binding_stmts`.
                if !binding_type_map.contains_key(bound_name) {
                    return;
                }
                let Some(&local_idx) = ctx.local_map.get(bound_name) else {
                    return;
                };
                let bound_ty = binding_type_map.get(bound_name).copied().unwrap_or(TypeId::ANY);
                out.push(HirStmt::Let {
                    local_index: local_idx,
                    ty: bound_ty,
                    value: Some(HirExpr {
                        kind: slot.kind.clone(),
                        ty: bound_ty,
                    }),
                });
            }
            Pattern::Typed { pattern, .. } => {
                self.bind_subpattern(slot, pattern, binding_type_map, ctx, out);
            }
            Pattern::Enum {
                name,
                variant,
                payload: Some(inner_patterns),
            } if self.is_enum_variant_for_pattern(name, variant, slot.ty)
                || self.is_builtin_optional_variant_name(variant)
                || ((variant == "Some" || variant == "None") && self.slot_is_builtin_option(slot.ty)) =>
            {
                self.bind_nested_payload(name, variant, slot, inner_patterns, binding_type_map, ctx, out);
            }
            // Positional struct spelling `Point(x, y)`. The parser cannot tell
            // it from an enum-variant pattern, so it also arrives as
            // `Pattern::Enum { name: "_" | "", .. }`; qualified enum patterns
            // (`name != "_" && !name.is_empty()`) are always enum variants and
            // never fall here.
            Pattern::Enum {
                name,
                variant,
                payload: Some(fields),
            } if name.is_empty() || name == "_" => {
                let positional: Vec<(usize, &Pattern)> = fields.iter().enumerate().collect();
                self.bind_struct_fields(slot, &variant.clone(), &positional, binding_type_map, ctx, out);
            }
            // Named-field struct spelling `Point { x: a, y: b }`. Resolve each
            // field name to its declaration index, then bind positionally —
            // the same resolution `subpattern_condition` does for the
            // refutability half.
            Pattern::Struct { name, fields } => {
                let Some(struct_fields) = self.struct_field_list(name) else {
                    return;
                };
                let mut positional: Vec<(usize, &Pattern)> = Vec::new();
                for (field_name, field_pattern) in fields {
                    let Some(idx) = struct_fields.iter().position(|(n, _)| n == field_name) else {
                        return;
                    };
                    positional.push((idx, field_pattern));
                }
                self.bind_struct_fields(slot, &name.clone(), &positional, binding_type_map, ctx, out);
            }
            Pattern::Tuple(elements) => {
                self.bind_sequence(slot, elements, false, binding_type_map, ctx, out);
            }
            Pattern::Array(elements) => {
                self.bind_sequence(slot, elements, true, binding_type_map, ctx, out);
            }
            // `case Shape.Boxed(Inner.A(n) | Inner.B(n)):` — an OR sub-pattern
            // whose alternatives bind the same names from DIFFERENT structural
            // positions. This arm used to fall into `_ => {}`, so the arm was
            // selected (the condition side handles `Or` in
            // `subpattern_condition`) and then `n` was read off the zeroed
            // stack — the same "tested here, bound nowhere" shape as the
            // tuple/array gap documented above.
            //
            // Which alternative matched is only known at runtime, so the
            // binders cannot be emitted unconditionally: each alternative's
            // bindings are guarded by that alternative's own condition, tried
            // in source order. An irrefutable alternative (condition `None`)
            // binds in the trailing `else` and ends the chain — nothing after
            // it is reachable.
            Pattern::Or(alternatives) => {
                let mut arms: Vec<(Option<HirExpr>, Vec<HirStmt>)> = Vec::new();
                for alt in alternatives {
                    // Typed by the slot's own type, as the arm test is: an
                    // erased type resolves `Copy(d)` by name only (#6953).
                    let cond = self.subpattern_condition_typed(slot, slot.ty, alt, ctx);
                    let mut alt_out: Vec<HirStmt> = Vec::new();
                    self.bind_subpattern(slot, alt, binding_type_map, ctx, &mut alt_out);
                    let irrefutable = cond.is_none();
                    arms.push((cond, alt_out));
                    if irrefutable {
                        break;
                    }
                }
                // Nothing to bind at all: emit no control flow.
                if arms.iter().all(|(_, stmts)| stmts.is_empty()) {
                    return;
                }
                // Fold from the back so earlier alternatives take priority.
                let mut chain: Option<Vec<HirStmt>> = None;
                for (cond, alt_out) in arms.into_iter().rev() {
                    chain = Some(match cond {
                        // Irrefutable alternative: bind unguarded.
                        None => alt_out,
                        Some(condition) => vec![HirStmt::If {
                            condition,
                            then_block: alt_out,
                            else_block: chain,
                            span: None,
                        }],
                    });
                }
                if let Some(stmts) = chain {
                    out.extend(stmts);
                }
            }
            // Wildcard / Rest / literals / ranges bind nothing.
            _ => {}
        }
    }

    /// Emit the `Let` bindings for the fields of a STRUCT sub-pattern whose
    /// value sits at `slot`, given `(field_index, sub_pattern)` pairs.
    ///
    /// The binder twin of `struct_fields_condition` (hir/lower/expr/control.rs)
    /// and deliberately identical in addressing: `FieldAccess { field_index }`
    /// over a receiver retyped to the struct, which lowers to a byte-offset
    /// load at `field_index * 8`. A struct sub-pattern nested inside an ARRAY
    /// or TUPLE element (`case Items([Point(a, b)])`) had no binder anywhere —
    /// the condition side tested it correctly, the arm was selected, and `a`/`b`
    /// were read off the zeroed stack.
    ///
    /// # Why this cannot double-emit
    ///
    /// The earlier scope note on `5ce2f653a49` was that adding struct binding
    /// here "would double-emit", because `build_pattern_binding_stmts` already
    /// serves two struct positions of its own (`class_struct_fields` for a
    /// TOP-LEVEL `case Point(x, y)`, `struct_info` for a struct sitting
    /// DIRECTLY in an enum payload slot). Two independent reasons it cannot:
    ///
    /// 1. Reachability. `build_pattern_binding_stmts` intercepts both of those
    ///    positions *before* any `bind_subpattern` call — the top-level struct
    ///    returns from the `Pattern::Enum` block, and a payload-position struct
    ///    is claimed by the `else if let Pattern::Enum { payload: Some(..) }`
    ///    arm, whose `else` is the only branch that calls `bind_subpattern`. So
    ///    a struct pattern reaches here only from a sequence element or a
    ///    deeper nested-payload walk, which neither of those paths visits.
    /// 2. A structural guard, not an argument: a local that already has a
    ///    `Let` in `out` is skipped. Whatever the caller graph does later, the
    ///    same binding can be emitted at most once per arm.
    fn bind_struct_fields(
        &mut self,
        slot: &HirExpr,
        struct_name: &str,
        positional: &[(usize, &Pattern)],
        binding_type_map: &std::collections::HashMap<String, TypeId>,
        ctx: &mut FunctionContext,
        out: &mut Vec<HirStmt>,
    ) {
        let Some(struct_ty) = self.module.types.lookup(struct_name) else {
            return;
        };
        let fields = match self.module.types.get(struct_ty) {
            Some(HirType::Struct { fields, .. }) => fields.clone(),
            // Not a struct after all (an enum variant name that
            // `is_real_enum_variant_name` could not confirm, say). Emitting
            // nothing keeps the previous behaviour rather than inventing a
            // field layout.
            _ => return,
        };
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
            // A field may itself be a nested struct/tuple/array/variant
            // pattern, so recurse through the single sub-pattern owner rather
            // than handling only `Identifier` here.
            if let Pattern::Identifier(bound_name) | Pattern::MutIdentifier(bound_name) = field_pattern {
                let Some(&local_idx) = ctx.local_map.get(bound_name.as_str()) else {
                    continue;
                };
                if Self::already_bound(out, local_idx) {
                    continue;
                }
                // `extract_pattern_bindings` registers struct-field binders as
                // ANY (it resolves enum variant field types only), and MIR
                // reads `local.ty`, not `HirStmt::Let.ty` — so the local has to
                // be patched to the concrete field type or the Store is ANY and
                // the value is mis-formatted at runtime. Same rule as the
                // `class_struct_fields` path in `build_pattern_binding_stmts`.
                if field_ty != TypeId::ANY {
                    if let Some(local) = ctx.locals.get_mut(local_idx) {
                        local.ty = field_ty;
                    }
                }
                out.push(HirStmt::Let {
                    local_index: local_idx,
                    ty: field_ty,
                    value: Some(field_expr),
                });
            } else {
                self.bind_subpattern(&field_expr, field_pattern, binding_type_map, ctx, out);
            }
        }
    }

    /// Does `out` already carry a `Let` for `local_index`? The structural half
    /// of the no-double-emit guarantee on [`Self::bind_struct_fields`].
    fn already_bound(out: &[HirStmt], local_index: usize) -> bool {
        out.iter()
            .any(|stmt| matches!(stmt, HirStmt::Let { local_index: idx, .. } if *idx == local_index))
    }

    /// Emit binders for every element of an array/tuple pattern at `slot`,
    /// walking the same element addressing as the refutability test.
    pub(crate) fn bind_sequence(
        &mut self,
        slot: &HirExpr,
        patterns: &[Pattern],
        is_array: bool,
        binding_type_map: &std::collections::HashMap<String, TypeId>,
        ctx: &mut FunctionContext,
        out: &mut Vec<HirStmt>,
    ) {
        let opt_inner = self.optional_enum_payload_inner(slot.ty);
        let is_optional = self.slot_type_is_optional(slot.ty) || opt_inner.is_some();
        let resolved_seq_ty = opt_inner
            .map(|t| self.unwrap_slot_type_id(t))
            .unwrap_or_else(|| self.unwrap_slot_type_id(slot.ty));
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
        let Some(slots) = Self::sequence_element_slots(&effective_slot, patterns, is_array) else {
            return;
        };
        let slot_types: Vec<TypeId> = (0..slots.len())
            .map(|i| match self.module.types.get(resolved_seq_ty) {
                Some(HirType::Tuple(types)) if !is_array => types.get(i).copied().unwrap_or(TypeId::ANY),
                Some(HirType::LabeledTuple(fields)) if !is_array => {
                    fields.get(i).map(|(_, ty)| *ty).unwrap_or(TypeId::ANY)
                }
                Some(HirType::Array { element, .. }) if is_array => *element,
                _ => TypeId::ANY,
            })
            .collect();
        for ((mut elem_expr, sub), ty) in slots.into_iter().zip(slot_types) {
            if ty != TypeId::ANY {
                elem_expr.ty = ty;
            }
            self.bind_subpattern(&elem_expr, sub, binding_type_map, ctx, out);
        }
    }

    pub(crate) fn lower_match_guard(
        &mut self,
        condition: HirExpr,
        guard: Option<&Expr>,
        mut binding_stmts: Vec<HirStmt>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<(HirExpr, Vec<HirStmt>)> {
        let Some(guard) = guard else {
            return Ok((condition, binding_stmts));
        };
        if !ctx.presence_guarded_places.is_empty() {
            let mut local_bindings = Vec::new();
            invalidate_presence_guarded_places_in_expr(guard, &mut local_bindings, ctx, false);
        }
        let guard_hir = self.lower_condition(guard, ctx)?;
        if binding_stmts.is_empty() {
            return Ok((
                HirExpr {
                    kind: HirExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(condition),
                        right: Box::new(guard_hir),
                    },
                    ty: TypeId::BOOL,
                },
                binding_stmts,
            ));
        }

        binding_stmts.push(HirStmt::Expr(guard_hir));
        let guarded_condition = HirExpr {
            kind: HirExprKind::If {
                condition: Box::new(condition),
                then_branch: Box::new(HirExpr {
                    kind: HirExprKind::Block(binding_stmts),
                    ty: TypeId::BOOL,
                }),
                else_branch: Some(Box::new(HirExpr {
                    kind: HirExprKind::Bool(false),
                    ty: TypeId::BOOL,
                })),
            },
            ty: TypeId::BOOL,
        };
        Ok((guarded_condition, Vec::new()))
    }

    /// Lower match arms to a chain of If-Else statements
    fn lower_match_arms_stmt(
        &mut self,
        subject_idx: usize,
        subject_ty: TypeId,
        arms: &[ast::MatchArm],
        exhaust_msg: &str,
        exhaust_ty: TypeId,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Vec<HirStmt>> {
        if arms.is_empty() {
            // No arm matched and no wildcard: fail closed at runtime, like the
            // interpreter and value-position matches (owner decision 2026-11-14).
            let mut panic = super::expr::control::match_exhausted_panic(exhaust_msg);
            panic.ty = exhaust_ty;
            return Ok(vec![HirStmt::Expr(panic)]);
        }

        let arm = &arms[0];
        let remaining_arms = &arms[1..];

        // Only an UNGUARDED wildcard always matches (later arms are dead).
        // `case _ if c:` must fall through to the remaining arms when `c` is
        // false, so it takes the general path below (`true && guard`).
        // doc/08_tracking/bug/seed_run_wildcard_arm_guard_ignored_2026-10-10.md
        if matches!(&arm.pattern, Pattern::Wildcard) && arm.guard.is_none() {
            return self.lower_block(&arm.body, ctx);
        }

        // Generate the condition for this pattern
        self.check_enum_pattern_arity(&arm.pattern, subject_ty)?;
        self.current_pattern_span = Some((arm.span.line, arm.span.column));
        let condition = self.lower_pattern_condition_stmt(subject_idx, subject_ty, &arm.pattern, ctx)?;

        // Extract pattern bindings and add them to context
        // This needs to happen after pattern condition but before guard/body
        let bindings = self.extract_pattern_bindings(&arm.pattern, subject_ty);
        let previous_bindings = self.register_match_bindings(&arm.pattern, &bindings, ctx);

        // Generate payload extraction statements for enum bindings (shared with
        // expression-position match arm lowering in expr/control.rs).
        let binding_stmts = self.build_pattern_binding_stmts(&arm.pattern, subject_idx, subject_ty, &bindings, ctx);

        let (final_condition, binding_stmts) =
            self.lower_match_guard(condition, arm.guard.as_ref(), binding_stmts, ctx)?;

        // Isolate arm body clears from sibling arms (TODO 1222). Any invalidation
        // from `arm.guard` already ran in `lower_match_guard` and persists below.
        let after_guard_places = ctx.presence_guarded_places.clone();
        let mut cleared_in_arm = vec![false; after_guard_places.len()];

        // Lower the arm body with bindings in scope
        let mut then_block = Vec::new();
        then_block.extend(binding_stmts);
        then_block.extend(self.lower_block(&arm.body, ctx)?);
        record_cleared_places(&after_guard_places, &ctx.presence_guarded_places, &mut cleared_in_arm);
        ctx.presence_guarded_places = after_guard_places;

        // Restore context (remove pattern bindings from name scope only)
        // Keep locals in ctx.locals so they get proper indices in the final function.
        // Truncating would cause local_index references in HIR stmts to be out of bounds.
        self.restore_match_bindings(previous_bindings, ctx);

        // Recursively build the else branch from remaining arms
        let else_block = self.lower_match_arms_stmt(subject_idx, subject_ty, remaining_arms, exhaust_msg, exhaust_ty, ctx)?;
        apply_cleared_places(&mut ctx.presence_guarded_places, &cleared_in_arm);

        // Build an If statement
        let if_stmt = HirStmt::If {
            condition: final_condition,
            then_block,
            else_block: if else_block.is_empty() { None } else { Some(else_block) },
            span: Some((arm.span.line as u32, arm.span.column as u32)),
        };

        Ok(vec![if_stmt])
    }

    /// Generate the branch condition for an `if val` / `if var` (and their
    /// `elif` forms) binding.
    ///
    /// A plain-identifier binding (`if val x = opt:`) is a nil/Some check, not
    /// an unconditional match: it must mirror the pure-Simple parser desugar
    /// `val x = EXPR; if x != nil: ...`. The shared
    /// [`Self::lower_pattern_condition_stmt`] returns `Bool(true)` for a plain
    /// identifier — correct for a `match` catch-all arm, but wrong here (it made
    /// `if val x = none_option:` always take the then-branch and bind nil).
    /// Constructor patterns (`Some(x)`, `Ok(v)`, …) still go through the shared
    /// pattern-condition logic (rt_is_some / discriminant checks).
    pub(crate) fn validate_result_presence_binding(
        &self,
        subject_ty: TypeId,
        pattern: &Pattern,
        condition: &Expr,
    ) -> LowerResult<()> {
        if matches!(pattern, Pattern::Identifier(_) | Pattern::MutIdentifier(_) | Pattern::MoveIdentifier(_))
            && !matches!(condition, Expr::ExistsCheck(_))
            && matches!(self.module.types.get(subject_ty), Some(HirType::Enum { name, .. }) if name == "Result")
        {
            return Err(LowerError::Unsupported(
                "cannot bind a Result with bare if val/while val; use match Ok/Err or Result.ok.?".to_string(),
            ));
        }
        Ok(())
    }

    pub(crate) fn if_let_pattern_condition(
        &mut self,
        subject_idx: usize,
        subject_ty: TypeId,
        pattern: &Pattern,
        was_exists_check: bool,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        self.check_enum_pattern_arity(pattern, subject_ty)?;
        let is_plain_scalar = matches!(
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
        );
        if matches!(pattern, Pattern::Identifier(_) | Pattern::MutIdentifier(_)) {
            if was_exists_check {
                if is_plain_scalar {
                    return Ok(HirExpr {
                        kind: HirExprKind::Bool(true),
                        ty: TypeId::BOOL,
                    });
                }
                return Ok(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_is_present".to_string(),
                        args: vec![HirExpr {
                            kind: HirExprKind::Local(subject_idx),
                            ty: subject_ty,
                        }],
                    },
                    ty: TypeId::BOOL,
                });
            }
            return Ok(HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_some".to_string(),
                    args: vec![HirExpr {
                        kind: HirExprKind::Local(subject_idx),
                        ty: subject_ty,
                    }],
                },
                ty: TypeId::BOOL,
            });
        }
        let pat_cond = self.lower_pattern_condition_stmt(subject_idx, subject_ty, pattern, ctx)?;
        if was_exists_check && !is_plain_scalar {
            let present = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_present".to_string(),
                    args: vec![HirExpr {
                        kind: HirExprKind::Local(subject_idx),
                        ty: subject_ty,
                    }],
                },
                ty: TypeId::BOOL,
            };
            return Ok(HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(present),
                    right: Box::new(pat_cond),
                },
                ty: TypeId::BOOL,
            });
        }
        Ok(pat_cond)
    }

    /// Lower a non-nil `Pattern::Literal` condition, guarding with `rt_is_some`
    /// and unwrapping one Option layer via `rt_unwrap_or_self` when the subject
    /// is an optional (`T?` or `Option<T>`).
    ///
    /// Without this, comparing an `i64?`/`u8?`/`bool?`/`text?` subject directly
    /// against a literal compares the raw tagged word: absent `nil` (raw
    /// sentinel 3) matched `case 3:`, while `Some(3)` missed it.
    pub(crate) fn lower_non_nil_literal_pattern_condition(
        &mut self,
        subject_ref: HirExpr,
        subject_ty: TypeId,
        lit_expr: &Expr,
        lit_hir: HirExpr,
    ) -> LowerResult<HirExpr> {
        // E-MATCH-LITERAL-KIND: refuse literal arm of another kind (or
        // out-of-range narrow integer) over plain or optional subject.
        crate::hir::lower::option_pattern_shape_diag::check_hir_match_literal_expr(
            lit_expr,
            subject_ty,
            &self.module.types,
            self.current_function_name.as_deref(),
        )?;

        let (cmp_subject, cmp_ty, guard_some) = if self.is_option_type(subject_ty) {
            let inner_ty = self
                .option_payload(subject_ty)
                .or_else(|| self.optional_enum_payload_inner(subject_ty))
                .unwrap_or(lit_hir.ty);
            let unwrap_ty = if inner_ty == TypeId::ANY { lit_hir.ty } else { inner_ty };
            let unwrapped = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![subject_ref.clone()],
                },
                ty: unwrap_ty,
            };
            let is_some = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_some".to_string(),
                    args: vec![subject_ref],
                },
                ty: TypeId::BOOL,
            };
            (unwrapped, unwrap_ty, Some(is_some))
        } else {
            (subject_ref, subject_ty, None)
        };

        // Check if subject or literal is a string type - use rt_string_eq for string comparison.
        // Also check CHAR and ANY since string indexing returns single-char strings
        // and the literal may be a string (e.g., char literals like '(' are strings).
        let is_string = cmp_ty == TypeId::STRING
            || cmp_ty == TypeId::CHAR
            || matches!(self.module.types.get(cmp_ty), Some(HirType::String | HirType::Char))
            || lit_hir.ty == TypeId::STRING
            || lit_hir.ty == TypeId::CHAR
            || (cmp_ty == TypeId::ANY && matches!(lit_hir.kind, HirExprKind::String(_)));

        let eq_expr = if is_string {
            HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_string_eq".to_string(),
                    args: vec![cmp_subject, lit_hir],
                },
                ty: TypeId::BOOL,
            }
        } else {
            HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(cmp_subject),
                    right: Box::new(lit_hir),
                },
                ty: TypeId::BOOL,
            }
        };

        Ok(match guard_some {
            Some(is_some) => HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(is_some),
                    right: Box::new(eq_expr),
                },
                ty: TypeId::BOOL,
            },
            None => eq_expr,
        })
    }

    /// Lower a `Pattern::Range` condition, guarding with `rt_is_some` and
    /// unwrapping one Option layer when the subject is optional (`T?` or
    /// `Option<T>`).
    pub(crate) fn lower_range_pattern_condition(
        &mut self,
        subject_ref: HirExpr,
        subject_ty: TypeId,
        start: &Expr,
        end: &Expr,
        inclusive: bool,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        crate::hir::lower::option_pattern_shape_diag::check_hir_match_literal_expr(
            start,
            subject_ty,
            &self.module.types,
            self.current_function_name.as_deref(),
        )?;
        crate::hir::lower::option_pattern_shape_diag::check_hir_match_literal_expr(
            end,
            subject_ty,
            &self.module.types,
            self.current_function_name.as_deref(),
        )?;
        let start_hir = self.lower_expr(start, ctx)?;
        let end_hir = self.lower_expr(end, ctx)?;

        let (cmp_subject, guard_some) = if self.is_option_type(subject_ty) {
            let inner_ty = self
                .option_payload(subject_ty)
                .or_else(|| self.optional_enum_payload_inner(subject_ty))
                .unwrap_or(start_hir.ty);
            let unwrap_ty = if inner_ty == TypeId::ANY { start_hir.ty } else { inner_ty };
            let unwrapped = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![subject_ref.clone()],
                },
                ty: unwrap_ty,
            };
            let is_some = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_some".to_string(),
                    args: vec![subject_ref],
                },
                ty: TypeId::BOOL,
            };
            (unwrapped, Some(is_some))
        } else {
            (subject_ref, None)
        };

        let gte_start = HirExpr {
            kind: HirExprKind::Binary {
                op: BinOp::GtEq,
                left: Box::new(cmp_subject.clone()),
                right: Box::new(start_hir),
            },
            ty: TypeId::BOOL,
        };

        let end_op = if inclusive { BinOp::LtEq } else { BinOp::Lt };
        let lte_end = HirExpr {
            kind: HirExprKind::Binary {
                op: end_op,
                left: Box::new(cmp_subject),
                right: Box::new(end_hir),
            },
            ty: TypeId::BOOL,
        };

        let in_range = HirExpr {
            kind: HirExprKind::Binary {
                op: BinOp::And,
                left: Box::new(gte_start),
                right: Box::new(lte_end),
            },
            ty: TypeId::BOOL,
        };

        Ok(match guard_some {
            Some(is_some) => HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(is_some),
                    right: Box::new(in_range),
                },
                ty: TypeId::BOOL,
            },
            None => in_range,
        })
    }

    /// Generate a condition expression for pattern matching
    pub(crate) fn lower_pattern_condition_stmt(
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
            Pattern::Identifier(name) => {
                if self.subject_enum_has_variant(subject_ty, name) {
                    // Treat as an identity-aware enum variant pattern.
                    let expected_disc: i64 =
                        self.owner_variant_discriminant(subject_ty, None, name, "hir match bare variant arm");

                    let expected_val = HirExpr {
                        kind: HirExprKind::Integer(expected_disc),
                        ty: TypeId::I64,
                    };

                    Ok(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_enum_check_variant".to_string(),
                            args: vec![
                                subject_ref,
                                HirExpr {
                                    kind: HirExprKind::Integer(self.enum_runtime_id_for_type(subject_ty)),
                                    ty: TypeId::I64,
                                },
                                expected_val,
                            ],
                        },
                        ty: TypeId::BOOL,
                    })
                } else if ctx.lookup(name).is_none()
                    && self.resolve_match_const_pattern(name).is_some()
                {
                    // Known module constant (e.g. `val NET_SEND: u32 = 2`):
                    // compare against the constant instead of binding a new variable.
                    // Bug: seed_match_arm_named_constant_takes_every_value_2026-12-25
                    let (const_sym, const_ty) = self.resolve_match_const_pattern(name).unwrap();
                    Ok(self.match_const_eq_expr(subject_ref, const_sym, const_ty))
                } else if self.bare_case_name_is_certainly_not_a_binding(subject_ty, name) {
                    // See doc/08_tracking/bug/case_bare_ident_is_irrefutable_binding_2026-08-01.md
                    Err(LowerError::Unsupported(format!(
                        "`case {name}:` is not a variant of the matched enum, so it is an \
                         irrefutable BINDING that matches every remaining value and makes \
                         every later arm (including `case _:`) unreachable. Use a qualified \
                         variant (`case Enum.{name}:`), or a lowercase name if a binding was \
                         really intended."
                    )))
                } else if !matches!(
                    self.module.types.get(subject_ty),
                    Some(HirType::Enum { variants, .. }) if variants.is_empty()
                ) && crate::pattern_case_naming::case_name_is_spelled_like_a_variant(name)
                {
                    // Capitalized / SCREAMING_SNAKE arm name that is neither a
                    // variant of the matched enum nor a known module constant:
                    // refuse instead of silently turning it into an irrefutable
                    // binding that swallows every subsequent arm.
                    // Bug: seed_match_arm_named_constant_takes_every_value_2026-12-25
                    Err(LowerError::Unsupported(format!(
                        "`case {name}:` is not a known constant or variant, so it would be an \
                         irrefutable BINDING that matches every remaining value and makes \
                         every later arm (including `case _:`) unreachable. Declare `{name}` \
                         as a module constant (`val`/`const`), qualify an enum variant, or \
                         use a lowercase name if a binding was really intended."
                    )))
                } else {
                    // Plain binding - always matches
                    Ok(HirExpr {
                        kind: HirExprKind::Bool(true),
                        ty: TypeId::BOOL,
                    })
                }
            }
            Pattern::Literal(lit_expr) => {
                // `case nil:` is a Pattern::Literal, not a Pattern::Enum, so it
                // used to lower to a raw `subject == nil` comparison. That test
                // only recognises the *raw* nil sentinel, so it silently failed
                // to match a BOXED `Option::None` heap object -- the arm was
                // skipped, and with the `Some` arm also not matching, the whole
                // `match` fell through and bound nothing.
                //
                // `case None:` (Pattern::Enum) already routes to `rt_is_none`,
                // which accepts BOTH the raw nil sentinel and a boxed
                // `Option::None`. Using it here too makes `case nil:` and
                // `case None:` agree on every optional representation instead
                // of `case nil:` quietly handling only one of them. It stays
                // correct for a plain non-optional nil subject, since
                // `rt_is_none` returns true for raw nil.
                //
                // See doc/08_tracking/bug/array_at_returns_nil_for_every_index_2026-08-01.md.
                if matches!(**lit_expr, Expr::Nil) {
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
                        "statement form",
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

                // Compare subject == literal (unwrapping Option<T> when subject is optional).
                let lit_hir = self.lower_expr(lit_expr, ctx)?;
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

                let mut result = self.lower_pattern_condition_stmt(subject_idx, subject_ty, &patterns[0], ctx)?;
                for p in &patterns[1..] {
                    let p_cond = self.lower_pattern_condition_stmt(subject_idx, subject_ty, p, ctx)?;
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
            Pattern::MutIdentifier(_) | Pattern::MoveIdentifier(_) | Pattern::Rest => Ok(HirExpr {
                kind: HirExprKind::Bool(true),
                ty: TypeId::BOOL,
            }),
            Pattern::Typed { pattern, ty } => {
                if let Some((index, _)) = self.union_member(subject_ty, ty) {
                    return Ok(Self::union_member_test(&subject_ref, index));
                }
                self.lower_pattern_condition_stmt(subject_idx, subject_ty, pattern, ctx)
            }
            // Array patterns get a real length discriminator; tuple patterns do
            // not (arity is fixed by the type, and `rt_array_len` returns -1 on
            // a Tuple heap object). Both get element tests. See
            // `sequence_condition` in hir/lower/expr/control.rs for why a length
            // test ALONE would only trade one wrong answer for another — the
            // binders emitted by `bind_sequence` are the other required half.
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
            // Named-field spelling `case Point { x: 0, y: b }:`. Same rule as the
            // positional class spelling below: the class is fixed by the type
            // system, the FIELD sub-patterns are not, and this used to be an
            // unconditional `Bool(true)` that discarded every field test. Shared
            // with the expression twin via `named_struct_pattern_condition`.
            Pattern::Struct { name, fields } => {
                let name = name.clone();
                let fields = fields.clone();
                Ok(self.named_struct_pattern_condition(&subject_ref, &name, &fields, ctx))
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
                // This is the statement-form half of the JIT's pattern decision --
                // proved by instrumentation to be the only site reached for
                // `match x: case Some(v)` and for `if val Some(v) = x`. See
                // hir/lower/option_pattern_shape_diag.rs.
                let diag_file = self.body_diagnostic_file();
                crate::hir::lower::option_pattern_shape_diag::report_if_never_option_for_type_id(
                    Some(pattern_enum.as_str()),
                    variant,
                    subject_ty,
                    &self.module.types,
                    "statement form",
                    crate::hir::lower::option_pattern_shape_diag::DiagLocation {
                        file: (!diag_file.is_empty()).then_some(std::path::Path::new(&diag_file)),
                        function: self.current_function_name.as_deref(),
                        line: self.current_pattern_span.map(|(line, _)| line),
                        column: self.current_pattern_span.map(|(_, column)| column),
                    },
                )?;
                // Does the subject's own enum type declare this variant name?
                // Decided BEFORE the `Some`/`None` fast paths: a user-defined
                // enum may name its variants `Some`/`None`, and `rt_is_some` is
                // merely "not the nil sentinel" — true for every value of a real
                // enum, which made `case Some(x)` irrefutable and bound x = 3.
                // Kept in sync with the expression-form twin in
                // hir/lower/expr/control.rs.
                // EXCEPTION: the BUILTIN `Option<T>` annotation registers as a
                // HirType::Enum named "Option" owning Some/None, but its RUNTIME
                // representation is nil-boxing, not an enum object — the
                // discriminant path left the `None` arm unmatched (nil 0x3
                // fall-through). Kept in sync with the expression-form twin in
                // hir/lower/expr/control.rs; see
                // doc/08_tracking/bug/seed_jit_option_generic_match_none_arm_unmatched_2026-08-16.md.
                // The name alone does NOT identify the builtin: a user-declared
                // `enum Option: Some(i64) / None` is an ordinary enum object and MUST
                // stay on the discriminant path. Only the builtin is generic
                // (`generic_params: vec!["T"]`); user enums clone their own, empty.
                // See doc/08_tracking/bug/seed_builtin_option_name_heuristic_breaks_user_option_enum_2026-08-16.md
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
                // Special handling for Some - check not-none, AND the payload
                // sub-patterns. Testing presence alone made `case Some(I8):`
                // match every non-nil `Kind?` (the first `Some(...)` arm won).
                // optional_enum_some_variant_match_engine_divergence_2026-11-14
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
                // `payload` outright, making `case Point(0, y):` match EVERY Point.
                // See `class_pattern_condition` (hir/lower/expr/control.rs).
                // Guard rule (kept in sync with build_pattern_binding_stmts):
                // a subject KNOWN to be an enum never takes the class path —
                // even when the local `variants` list is empty (imported
                // enums), because Bool(true) here silently always-matches the
                // arm while extraction reads struct field offsets off the enum
                // header. A subject KNOWN to be a struct keeps the class path.
                // Unknown/ANY subjects fall back to the variant-name test
                // (enum wins on collision), mirroring the .spl lowering's
                // `not enum_variant_names.has(variant)` guard.
                let is_class_pattern = !self.is_enum_variant_for_pattern(pattern_enum, variant, subject_ty)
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

                Ok(self.lower_enum_variant_pattern_condition(
                    pattern,
                    pattern_enum.as_str(),
                    variant,
                    subject_ty,
                    &subject_ref,
                    subject_enum_owns_variant,
                    "hir match statement arm",
                    ctx,
                ))
            }
            // Fallback: treat unsupported patterns as a tautology so lowering can proceed.
            // This keeps the pipeline moving for complex patterns not yet handled here.
            _ => Ok(HirExpr {
                kind: HirExprKind::Bool(true),
                ty: TypeId::BOOL,
            }),
        }
    }

    /// Lower a tuple destructuring let binding: val (a, b) = expr
    ///
    /// This is lowered to:
    /// Element type at `index` when destructuring a sequence of static type
    /// `seq_ty` (Tuple, LabeledTuple, or homogeneous Array).
    fn sequence_destructure_element_ty(&self, seq_ty: TypeId, index: usize) -> TypeId {
        match self.module.types.get(seq_ty) {
            Some(HirType::Tuple(types)) => types.get(index).copied().unwrap_or(TypeId::ANY),
            Some(HirType::LabeledTuple(fields)) => fields.get(index).map(|(_, ty)| *ty).unwrap_or(TypeId::ANY),
            Some(HirType::Array { element, .. }) => *element,
            _ => TypeId::ANY,
        }
    }

    /// A local with a function type (`val f = add1`, a destructured lambda,
    /// `var f: fn() -> i64`) cannot be overwritten by a scalar, text or
    /// tuple/collection value: a later `f()` would be an indirect call through
    /// a non-pointer. MIR lowering rejects such a call only when the CALLEE is
    /// typed non-callable, which a function-typed local never is.
    ///
    /// Owner decision 2026-12-08 ("like Rust", todo 1110): the local has ONE
    /// function type. Writing a function of a different signature (arity,
    /// parameter or result types) into it is the same E1003 type mismatch.
    /// This is the only guard left (MIR's closure-local workaround is gone),
    /// so it holds in `unsafe` code and scripts too; only `nil` is still
    /// accepted inside `unsafe` (nil is unsafe-only).
    ///
    /// A parameter or result an unannotated lambda left open (`val t = \x: x`)
    /// unifies with a concrete signature in ONE direction: the open lambda may
    /// be written into a concretely typed local, which binds it to that
    /// signature (`fn_local_resolved_sigs`), so writing it into a local of
    /// another signature afterwards is the mismatch. Top-level lambda locals
    /// whose same-function uses agree on one signature are already concrete
    /// via `infer_open_lambda_locals` (todo 1121); a local still open here
    /// (conflicting, unknown, or escaping uses) takes no concrete function.
    fn reject_scalar_into_function_local(
        &mut self,
        target: &HirExpr,
        value: &HirExpr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<()> {
        use super::super::types::BinOp;
        let HirExprKind::Local(idx) = target.kind else {
            return Ok(());
        };
        if self.known_fn_signature(target).is_none() {
            return Ok(());
        }
        // A named function is judged by its declared or lowered function
        // type, as for a fn-typed argument (`global_fn_value_type`): one
        // declared after the use is typed by its RESULT in `globals`, and
        // one with no annotated result is judged by its body's result below.
        let global_ty = match value.kind {
            HirExprKind::Global(_) => self.global_fn_value_type(value),
            _ => None,
        };
        if global_ty.is_some() || self.known_fn_signature(value).is_some() {
            let slot_ty = target.ty;
            let closure_sig = self.lambda_closure_signature(value, ctx);
            let value_ty = closure_sig.or(global_ty).unwrap_or(value.ty);
            let name = ctx.locals.get(idx).map(|l| l.name.as_str()).unwrap_or("<local>");
            self.check_callable_slot_evidence(slot_ty, value_ty, value, ctx)?;
            self.reject_closure_early_return_mismatch(slot_ty, value, &format!("`{name}`"), ctx)?;
            if self.fn_types_equal(slot_ty, value_ty) {
                return Ok(());
            }
            // Nothing fills a position the local's own type leaves open: a
            // concrete function (or a lambda with a concrete result) sitting
            // in a slot typed `fn(_) -> _` would be carried by an alias or an
            // element of the local into a slot of another signature, and be
            // called through it. The other direction is fine for a value
            // known to be a lambda closure: it may sit in a concretely typed
            // slot, and is bound to that signature from here on.
            let fills_open = self.fn_type_fills_open_position(slot_ty, value_ty);
            // todo 1145: a named function with no annotated result (`fn mk(x:
            // f64): x * 2.0`, typed `fn(f64) -> any`) is judged by the result
            // its body produces, as when it is passed to a fn-typed parameter
            // (`check_fn_value_call_args`). Its parameters must unify with the
            // local's; a local whose own result is open takes it no more than
            // any other concrete function (see above).
            if let Some(symbol) = self.unannotated_fn_value_owner.get(&value_ty).cloned() {
                let slot_ret = match self.module.types.get(slot_ty) {
                    Some(HirType::Function { ret, .. }) => *ret,
                    _ => TypeId::ANY,
                };
                let params_fit = !fills_open
                    && !self.fn_position_is_open(slot_ret)
                    && match self.open_fn_results(slot_ty, value_ty) {
                        Some((s, v)) => self.fn_types_equal(s, v) || self.unify_fn_types(s, v).is_some(),
                        None => false,
                    };
                if params_fit {
                    if slot_ret != TypeId::VOID {
                        let prefix = format!(
                            "{} type mismatch: `{name}` holds a function `{}` but is assigned the function",
                            super::error::LOWERING_TYPE_ERROR_TAG,
                            self.signature_type_name(slot_ty)
                        );
                        self.judge_unannotated_fn_result(symbol, slot_ret, prefix)?;
                    }
                    return Ok(());
                }
            }
            let unifies = self.unify_fn_types(slot_ty, value_ty).is_some();
            if unifies && !fills_open && closure_sig.is_some() {
                if let HirExprKind::Local(source) = value.kind {
                    let origin = ctx.canonical_fn_local(source);
                    ctx.fn_local_resolved_sigs.insert(origin, slot_ty);
                }
                return Ok(());
            }
            if !fills_open
                && closure_sig.is_some()
                && self.closure_result_is_tail_only(value, ctx)
                && self.closure_literal_result_fits(slot_ty, value_ty)
            {
                if let HirExprKind::Local(source) = value.kind {
                    let origin = ctx.canonical_fn_local(source);
                    ctx.fn_local_resolved_sigs.insert(origin, slot_ty);
                }
                return Ok(());
            }
            if !fills_open
                && closure_sig.is_some()
                && (self.closure_literal_result_fits(slot_ty, value_ty)
                    || self
                        .array_elem_proof(value, ctx)
                        .is_some_and(|proof| self.closure_open_array_result_fits(slot_ty, value_ty, &proof)))
            {
                if let HirExprKind::Local(source) = value.kind {
                    let origin = ctx.canonical_fn_local(source);
                    ctx.fn_local_resolved_sigs.insert(origin, slot_ty);
                }
                return Ok(());
            }
            let advice = if unifies && fills_open {
                format!(
                    "the unannotated lambda `{name}` was bound to keeps its open parameter and result types; \
                     give the local its function type (`var {name}: fn(..) -> .. = ..`)"
                )
            } else {
                "a function-valued local keeps one signature".to_string()
            };
            let detail = self
                .fn_signature_difference(slot_ty, value_ty)
                .map(|d| format!(" ({d})"))
                .unwrap_or_default();
            return Err(LowerError::Unsupported(format!(
                "{} type mismatch: `{name}` holds a function `{}` but is assigned a function `{}`{detail}; {advice}",
                super::error::LOWERING_TYPE_ERROR_TAG,
                self.signature_type_name(slot_ty),
                self.signature_type_name(value_ty)
            )));
        }
        let name = ctx.locals.get(idx).map(|l| l.name.as_str()).unwrap_or("<local>");
        // A lambda, and a local, call, field or element holding one, is
        // function-typed (todo 1110), so a non-callable TYPE is evidence on
        // its own. Except the function-valued operators (`x |> mk` where `mk`
        // returns a closure, layer `~>`, parallel): HIR types their result
        // from an operand, not as a function. `f >> g` of function values is
        // desugared by `lower_binary` into a function-typed closure block, so
        // a `>>` still Binary here is an integer shift. A suffix-guessed
        // return type is not evidence either.
        if matches!(
            value.kind,
            HirExprKind::Binary { op, .. }
                if matches!(op, BinOp::PipeForward | BinOp::LayerConnect | BinOp::Parallel)
        ) || self.suffix_guessed_return_types.contains(&value.ty)
        {
            return Ok(());
        }
        let found = match self.module.types.get(value.ty) {
            Some(HirType::Nil) if ctx.unsafe_depth == 0 => "a nil",
            Some(HirType::Int { .. }) => "an integer",
            Some(HirType::Float { .. }) => "a float",
            Some(HirType::Bool) => "a bool",
            Some(HirType::Char) => "a char",
            Some(HirType::String) => "a text",
            Some(HirType::Tuple(_) | HirType::LabeledTuple(_)) => "a tuple",
            Some(HirType::Array { .. } | HirType::Dict { .. }) => "a collection",
            _ => return Ok(()),
        };
        Err(LowerError::Unsupported(format!(
            "{} type mismatch: `{name}` holds a function but is assigned {found} value, which is not callable",
            super::error::LOWERING_TYPE_ERROR_TAG
        )))
    }

    /// The function signature `e` has, when its type is a function type.
    fn known_fn_signature(&self, e: &HirExpr) -> Option<(Vec<TypeId>, TypeId)> {
        match self.module.types.get(e.ty) {
            Some(HirType::Function { params, ret }) => Some((params.clone(), *ret)),
            _ => None,
        }
    }

    /// 1. Evaluate the sequence expression and store in a temp
    /// 2. For each pattern element, create a let binding that indexes into the sequence
    fn lower_tuple_destructuring(
        &mut self,
        patterns: &[Pattern],
        let_stmt: &ast::LetStmt,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Vec<HirStmt>> {
        // Lower the value expression
        let value = if let Some(v) = &let_stmt.value {
            self.lower_expr(v, ctx)?
        } else {
            return Err(LowerError::CannotInferType);
        };

        let tuple_ty = value.ty;

        // Create a temp variable to hold the sequence value
        let temp_idx = ctx.add_local("__tuple_temp".to_string(), tuple_ty, Mutability::Immutable);

        let mut stmts = vec![HirStmt::Let {
            local_index: temp_idx,
            ty: tuple_ty,
            value: Some(value),
        }];

        let mut bound = Vec::new();
        self.bind_sequence_destructure(temp_idx, tuple_ty, patterns, let_stmt.mutability, ctx, &mut stmts, &mut bound)?;

        Ok(stmts)
    }

    /// Bind each element of the sequence held in local `seq_idx` to its
    /// sub-pattern: a name becomes a `Let` of `seq[i]` with `mutability`, a
    /// nested tuple/array pattern goes through a fresh immutable temp and
    /// recurses (`val ((x, a), b) = ...` used to leave `x`/`a` unbound:
    /// "Unknown variable"), wildcards bind nothing. Every name this adds to
    /// `ctx` is pushed onto `bound` with its previous binding, in binding
    /// order, so a scoped caller (`for`) can restore them in reverse.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn bind_sequence_destructure(
        &mut self,
        seq_idx: usize,
        seq_ty: TypeId,
        patterns: &[Pattern],
        mutability: Mutability,
        ctx: &mut FunctionContext,
        stmts: &mut Vec<HirStmt>,
        bound: &mut Vec<(String, Option<usize>)>,
    ) -> LowerResult<()> {
        // A sequence of statically known arity (a tuple type) must have
        // exactly as many elements as the pattern, or at least as many when it
        // carries a rest. Otherwise the element read past the end used to bind
        // garbage on the JIT (`val (a, b, c) = (1, 2); c` answered 3) and an
        // extra element was dropped silently. Arrays and untyped values have
        // no static arity: their element reads are bounds-checked at run time.
        // A suffix-guessed return type is not evidence of the arity, and
        // neither is the bare `tuple` type name (`fn g(x) -> tuple`), which
        // lowers to a tuple type with no elements: its arity is unknown.
        let declared_arity = match self.module.types.get(seq_ty) {
            Some(HirType::Tuple(types)) if !types.is_empty() => Some(types.len()),
            Some(HirType::LabeledTuple(fields)) if !fields.is_empty() => Some(fields.len()),
            _ => None,
        };
        if let Some(arity) = declared_arity {
            let has_rest = patterns.iter().any(|p| matches!(p, Pattern::Rest));
            let fixed = patterns.len() - usize::from(has_rest);
            let mismatch = if has_rest { arity < fixed } else { arity != fixed };
            if mismatch && !self.suffix_guessed_return_types.contains(&seq_ty) {
                let expected = if has_rest {
                    format!("at least {fixed}")
                } else {
                    fixed.to_string()
                };
                return Err(LowerError::Unsupported(format!(
                    "{} type mismatch: destructuring pattern expects {expected} element(s) but the value is a tuple of {arity} element(s)",
                    super::error::LOWERING_TYPE_ERROR_TAG
                )));
            }
        }
        for (i, pattern) in patterns.iter().enumerate() {
            // Get the element type (Tuple, LabeledTuple, Array) or fall back to ANY
            let elem_ty = self.sequence_destructure_element_ty(seq_ty, i);

            // Create an index expression: seq[i]
            let index_expr = HirExpr {
                kind: HirExprKind::Index {
                    receiver: Box::new(HirExpr {
                        kind: HirExprKind::Local(seq_idx),
                        ty: seq_ty,
                    }),
                    index: Box::new(HirExpr {
                        kind: HirExprKind::Integer(i as i64),
                        ty: TypeId::I64,
                    }),
                },
                ty: elem_ty,
            };

            let inner = match pattern {
                Pattern::Typed { pattern, .. } => pattern.as_ref(),
                p => p,
            };
            if let Pattern::Tuple(sub) | Pattern::Array(sub) = inner {
                let temp_name = "__tuple_temp".to_string();
                bound.push((temp_name.clone(), ctx.lookup(&temp_name)));
                let sub_idx = ctx.add_local(temp_name, elem_ty, Mutability::Immutable);
                stmts.push(HirStmt::Let {
                    local_index: sub_idx,
                    ty: elem_ty,
                    value: Some(index_expr),
                });
                self.bind_sequence_destructure(sub_idx, elem_ty, sub, mutability, ctx, stmts, bound)?;
            } else if let Some(name) = Self::extract_pattern_name(pattern) {
                bound.push((name.clone(), ctx.lookup(&name)));
                let is_user_val = !mutability.is_mutable() && !name.starts_with('$') && !name.starts_with("__");
                let local_idx = ctx.add_local(name, elem_ty, mutability);
                if is_user_val {
                    ctx.initialized_val_locals.insert(local_idx);
                }
                stmts.push(HirStmt::Let {
                    local_index: local_idx,
                    ty: elem_ty,
                    value: Some(index_expr),
                });
            }
            // Wildcards are ignored
        }
        Ok(())
    }

    /// Try to lower a statement-position host/GPU lane marker.
    /// Returns Some(stmts) only for `target.later(...) gpu|host \:` shape.
    ///
    /// Expression-position marker calls remain regular calls for now.
    fn try_lower_host_gpu_lane_statement(
        &mut self,
        expr: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<Vec<HirStmt>>> {
        let (name, args) = match expr {
            Expr::Call { callee, args } => {
                if let Expr::Identifier(name) = callee.as_ref() {
                    (name.as_str(), args)
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        };

        let lane_code = match name {
            "host" => 1,
            "gpu" => 2,
            _ => return Ok(None),
        };
        if args.len() != 2 || !matches!(args.last().map(|arg| &arg.value), Some(Expr::Lambda { .. })) {
            return Ok(None);
        }

        let payload_size = match &args[0].value {
            Expr::MethodCall {
                method,
                args: later_args,
                ..
            } if method == "later" => Self::host_gpu_lane_payload_size(later_args),
            _ => return Ok(None),
        };

        let mut stmts = Vec::new();
        stmts.push(HirStmt::Expr(self.lower_expr(&args[0].value, ctx)?));

        stmts.push(Self::host_gpu_lane_event_stmt(lane_code, 1));
        if lane_code == 2 {
            stmts.push(HirStmt::Expr(HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_host_gpu_queue_emit".to_string(),
                    args: vec![
                        Self::i64_hir(lane_code),
                        Self::i64_hir(1),
                        Self::i64_hir(payload_size),
                        Self::i64_hir(0),
                    ],
                },
                ty: TypeId::I64,
            }));
        }
        self.lower_bdd_body(&args[args.len() - 1].value, &mut stmts, ctx)?;
        stmts.push(Self::host_gpu_lane_event_stmt(lane_code, 2));

        Ok(Some(stmts))
    }

    fn host_gpu_lane_payload_size(later_args: &[ast::Argument]) -> i64 {
        for arg in later_args {
            let is_max_packet = arg.name.as_deref() == Some("max_packet") || arg.label.as_deref() == Some("max_packet");
            if is_max_packet {
                if let Expr::Integer(value) = &arg.value {
                    return (*value).max(0);
                }
            }
        }
        if later_args.len() == 1 {
            if let Expr::Integer(value) = &later_args[0].value {
                return (*value).max(0);
            }
        }
        0
    }

    fn host_gpu_lane_event_stmt(lane_code: i64, phase_code: i64) -> HirStmt {
        HirStmt::Expr(HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_host_gpu_lane_event".to_string(),
                args: vec![Self::i64_hir(lane_code), Self::i64_hir(phase_code)],
            },
            ty: TypeId::I64,
        })
    }

    fn i64_hir(value: i64) -> HirExpr {
        HirExpr {
            kind: HirExprKind::Integer(value),
            ty: TypeId::I64,
        }
    }

    /// The subject of a bare `expect(<subject>)` call, or `None` for anything
    /// else. Named/multiple arguments are rejected so a user-defined `expect`
    /// with a different arity is never hijacked.
    fn bare_expect_subject(expr: &Expr) -> Option<&Expr> {
        let Expr::Call { callee, args } = expr else {
            return None;
        };
        if !matches!(callee.as_ref(), Expr::Identifier(n) if n == "expect") || args.len() != 1 || args[0].name.is_some()
        {
            return None;
        }
        Some(&args[0].value)
    }

    /// Peel the optional negation link off a matcher-chain receiver:
    /// `expect(x)` -> (x, false); `expect(x).not` / `expect(x).not_()` ->
    /// (x, true). Returns `None` unless the innermost receiver really is a
    /// bare `expect(..)` call, so a `not` FIELD on a user struct cannot be
    /// captured.
    fn peel_expect_matcher_receiver(expr: &Expr) -> Option<(&Expr, bool)> {
        if let Some(subject) = Self::bare_expect_subject(expr) {
            return Some((subject, false));
        }
        match expr {
            Expr::FieldAccess { receiver, field } if field == "not" || field == "not_" => {
                Self::bare_expect_subject(receiver).map(|s| (s, true))
            }
            Expr::MethodCall {
                receiver, method, args, ..
            } if (method == "not" || method == "not_") && args.is_empty() => {
                Self::bare_expect_subject(receiver).map(|s| (s, true))
            }
            _ => None,
        }
    }

    /// Lower `expect(<subject>).<matcher>(<expected>)` into the same
    /// `rt_bdd_expect_*` builtins the operator form uses, by rewriting the
    /// matcher into its equivalent comparison expression.
    ///
    /// Mirrors the *textual* mapping the test runner applies in
    /// `driver/src/cli/test_runner/execution.rs::rewrite_method_expect_line`,
    /// but at the AST level so it also covers the `simple run` / compile paths
    /// that never see that pre-pass. Unknown matchers return `None` and keep
    /// their previous (non-BDD) lowering rather than being silently dropped
    /// into a passing assertion.
    fn try_lower_bdd_matcher_statement(
        &mut self,
        expr: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<Vec<HirStmt>>> {
        // The statement is either `<recv>.<matcher>(<args>)` or the paren-less
        // property form `<recv>.<matcher>` (e.g. `expect(x).to_be_nil`), which
        // the parser produces as a plain FieldAccess.
        const NO_ARGS: &[simple_parser::Argument] = &[];
        let (receiver, method, args): (&Expr, &str, &[simple_parser::Argument]) = match expr {
            Expr::MethodCall {
                receiver, method, args, ..
            } => (receiver.as_ref(), method.as_str(), args.as_slice()),
            Expr::FieldAccess { receiver, field } => (receiver.as_ref(), field.as_str(), NO_ARGS),
            _ => return Ok(None),
        };
        let Some((subject, negated)) = Self::peel_expect_matcher_receiver(receiver) else {
            return Ok(None);
        };
        if ctx.local_map.contains_key("expect") || self.bdd_name_declared_here("expect") {
            return Ok(None);
        }
        if args.len() > 1 || args.first().is_some_and(|a| a.name.is_some()) {
            return Ok(None);
        }
        let expected = args.first().map(|a| &a.value);

        use simple_parser::BinOp;
        // `to_not_<x>` is sugar for a negated `to_<x>`, exactly as the test
        // runner's textual pre-pass treats it
        // (`execution.rs::rewrite_method_expect_line`).
        let (negated, method) = match method.strip_prefix("to_not_") {
            Some(rest) => (!negated, format!("to_{rest}")),
            None => (negated, method.to_string()),
        };

        // (op, needs_expected). `to_equal`/`to_be` map onto the dedicated
        // equality builtin; ordered comparisons lower through the generic
        // truthiness builtin over a synthesized comparison.
        //
        // An unknown matcher returns `None` so the previous (loud) lowering is
        // kept — never a silently-dropped assertion.
        enum Pred {
            Cmp(BinOp, Expr),
            Truthy(Expr),
        }
        let pred = match (method.as_str(), expected) {
            ("to_equal" | "to_be", Some(e)) => Pred::Cmp(BinOp::Eq, e.clone()),
            ("to_be_greater_than", Some(e)) => Pred::Cmp(BinOp::Gt, e.clone()),
            ("to_be_less_than", Some(e)) => Pred::Cmp(BinOp::Lt, e.clone()),
            ("to_be_greater_than_or_equal" | "to_be_gte", Some(e)) => Pred::Cmp(BinOp::GtEq, e.clone()),
            ("to_be_less_than_or_equal" | "to_be_lte", Some(e)) => Pred::Cmp(BinOp::LtEq, e.clone()),
            // `expect(x).to_be_nil` — arg-less property form. The raw-nil
            // matcher keeps its nil comparison; the `nil` here is synthesized
            // by the compiler, never written in the spec's safe source.
            ("to_be_nil", None) => Pred::Cmp(BinOp::Eq, Expr::Nil),
            // `to_be_none` / `to_be_some` ask whether an Optional is present:
            // `.is_none()` / `.is_some()`, never a nil comparison (in
            // compiled code `None == nil` is false).
            // Bug: doc/08_tracking/bug/seed_to_be_none_lowered_to_nil_compare_2026-12-09.md
            // Lowered straight to the presence builtins (what `.is_some()` /
            // `.is_none()` lower to), so a non-Optional subject asks the same
            // question instead of tripping the Option-receiver shape check.
            ("to_be_none" | "to_be_some", None) => {
                let present = (method == "to_be_some") != negated;
                let subject_hir = self.lower_expr(subject, ctx)?;
                return Ok(Some(vec![HirStmt::Expr(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_bdd_expect_truthy_rv".to_string(),
                        args: vec![HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: if present { "rt_is_some" } else { "rt_is_none" }.to_string(),
                                args: vec![subject_hir],
                            },
                            ty: TypeId::BOOL,
                        }],
                    },
                    ty: TypeId::NIL,
                })]));
            }
            // `expect(xs).to_contain(y)` lowers through the builtin `contains`
            // method, which is registered for String/Array/Dict and returns
            // bool (`method_registry/builtins.rs`).
            ("to_contain", Some(e)) => Pred::Truthy(Expr::MethodCall {
                receiver: Box::new(subject.clone()),
                method: "contains".to_string(),
                args: vec![simple_parser::Argument::new(None, e.clone())],
                generic_args: vec![],
            }),
            ("to_start_with", Some(e)) => Pred::Truthy(Expr::MethodCall {
                receiver: Box::new(subject.clone()),
                method: "starts_with".to_string(),
                args: vec![simple_parser::Argument::new(None, e.clone())],
                generic_args: vec![],
            }),
            ("to_end_with", Some(e)) => Pred::Truthy(Expr::MethodCall {
                receiver: Box::new(subject.clone()),
                method: "ends_with".to_string(),
                args: vec![simple_parser::Argument::new(None, e.clone())],
                generic_args: vec![],
            }),
            _ => return Ok(None),
        };

        // Apply negation: comparisons invert their operator (keeping the
        // existing single-comparison lowering); everything else is wrapped in
        // a logical `not`.
        let (op, expected) = match (pred, negated) {
            (Pred::Cmp(op, e), false) => (op, e),
            (Pred::Cmp(op, e), true) => {
                let inverted = match op {
                    BinOp::Eq => BinOp::NotEq,
                    BinOp::NotEq => BinOp::Eq,
                    BinOp::Gt => BinOp::LtEq,
                    BinOp::Lt => BinOp::GtEq,
                    BinOp::GtEq => BinOp::Lt,
                    BinOp::LtEq => BinOp::Gt,
                    _ => return Ok(None),
                };
                (inverted, e)
            }
            (Pred::Truthy(e), negated) => {
                let e = if negated {
                    Expr::Unary {
                        op: simple_parser::UnaryOp::Not,
                        operand: Box::new(e),
                    }
                } else {
                    e
                };
                let hir = self.lower_expr(&e, ctx)?;
                return Ok(Some(vec![HirStmt::Expr(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_bdd_expect_truthy_rv".to_string(),
                        args: vec![hir],
                    },
                    ty: TypeId::NIL,
                })]));
            }
        };
        let expected = &expected;

        if op == BinOp::Eq {
            // `.?` in an assertion operand is the presence question (a bool),
            // not the payload pass-through of value position — the
            // interpreter's `eval_assertion_operand` rule. `lower_condition`
            // emits exactly that predicate (`rt_is_present`).
            let mut lower_operand = |this: &mut Self, e: &Expr| match e {
                Expr::ExistsCheck(_) => this.lower_condition(e, ctx),
                _ => this.lower_expr(e, ctx),
            };
            let left_hir = lower_operand(self, subject)?;
            let right_hir = lower_operand(self, expected)?;
            // Same rule as the `==` operator: `expect(opt).to_equal(bare)`
            // is a type error, not an implicit unwrap.
            self.reject_option_vs_bare_eq(&left_hir, &right_hir, [subject, expected], ctx)?;
            // That bool is only a presence test against `true`/`false`
            // (2026-11-09); `expect(x.?).to_equal(3)` gets the `.?` E1003.
            if matches!(subject, Expr::ExistsCheck(_)) {
                self.reject_exists_check_vs_non_bool(&right_hir)?;
            }
            if matches!(expected, Expr::ExistsCheck(_)) {
                self.reject_exists_check_vs_non_bool(&left_hir)?;
            }
            return Ok(Some(vec![HirStmt::Expr(HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_bdd_expect_eq_rv".to_string(),
                    args: vec![left_hir, right_hir],
                },
                ty: TypeId::NIL,
            })]));
        }

        let comparison = Expr::Binary {
            op,
            left: Box::new(subject.clone()),
            right: Box::new(expected.clone()),
        };
        let cmp_hir = self.lower_expr(&comparison, ctx)?;
        Ok(Some(vec![HirStmt::Expr(HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_bdd_expect_truthy_rv".to_string(),
                args: vec![cmp_hir],
            },
            ty: TypeId::NIL,
        })]))
    }

    /// True when the current non-framework module defines its own function
    /// named `name`, so BDD DSL interception must not shadow it.
    fn bdd_name_declared_here(&self, name: &str) -> bool {
        let framework_owner = self
            .current_function_owner
            .as_deref()
            .is_some_and(crate::interpreter::interpreter_call::bdd::is_spec_framework_owner);
        if framework_owner {
            return false;
        }
        if self.flatten_fn_owners.is_empty() {
            self.own_declared_function_names.contains(name)
        } else {
            self.flatten_owner_defines(self.current_function_owner.as_deref(), name)
        }
    }

    /// Narrow BDD assertion lowering for expression-position lambdas and
    /// `do:` blocks (e.g. `val h = fn(): expect(1).to_equal(1); before_each(h)`).
    ///
    /// Never hijacks value-returning lambdas, shadowed local/parameter names
    /// (such as `fn(test: fn(i64)): test(99)`, `fn(skip): skip(9)`, or
    /// `fn(expect: fn(i64) -> i64) -> i64: expect(41)`), or non-assertion BDD
    /// keywords (`test`, `it`, `describe`, `context`, `skip`, etc.).
    pub(super) fn try_lower_bdd_assertion_in_lambda(
        &mut self,
        expr: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<Vec<HirStmt>>> {
        if ctx.lambda_return_declared
            || self
                .expected_target_type
                .is_some_and(|ty| !matches!(ty, TypeId::NIL | TypeId::VOID | TypeId::ANY))
        {
            return Ok(None);
        }
        if let Some(stmts) = self.try_lower_bdd_matcher_statement(expr, ctx)? {
            return Ok(Some(stmts));
        }
        let (name, args) = match expr {
            Expr::Call { callee, args } => match callee.as_ref() {
                Expr::Identifier(name) => (name.as_str(), args),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        if ctx.local_map.contains_key(name) || self.bdd_name_declared_here(name) {
            return Ok(None);
        }
        match name {
            "fail" | "fail_assertion" | "fail_test" if args.len() <= 1 && args.iter().all(|a| a.name.is_none()) => {
                let msg = match args.first() {
                    Some(a) => self.lower_expr(&a.value, ctx)?,
                    None => HirExpr {
                        kind: HirExprKind::String("assertion failed".to_string()),
                        ty: TypeId::STRING,
                    },
                };
                Ok(Some(vec![HirStmt::Expr(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_bdd_fail_rv".to_string(),
                        args: vec![msg],
                    },
                    ty: TypeId::NIL,
                })]))
            }
            "expect" if args.len() == 1 && args[0].name.is_none() => {
                if let Expr::Binary { op, left, right } = &args[0].value {
                    if matches!(op, simple_parser::BinOp::Eq) {
                        let left_hir = self.lower_expr(left, ctx)?;
                        let right_hir = self.lower_expr(right, ctx)?;
                        return Ok(Some(vec![HirStmt::Expr(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_bdd_expect_eq_rv".to_string(),
                                args: vec![left_hir, right_hir],
                            },
                            ty: TypeId::NIL,
                        })]));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// Try to lower a BDD/SPipe call expression as a statement sequence.
    /// Returns Some(stmts) if the expression is a BDD call, None otherwise.
    ///
    /// Handles: describe, context, it, test, expect, before_each, after_each
    pub(super) fn try_lower_bdd_statement(
        &mut self,
        expr: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<Vec<HirStmt>>> {
        // `expect(<subject>).<matcher>(<expected>)` — the method/matcher form,
        // which the parser also folds `expect <subject> to_equal <expected>`
        // into (parser/src/expressions/no_paren.rs). Without this arm the whole
        // matcher form fell through to a generic method call and emitted NO BDD
        // assertion at all in compiled mode.
        if let Some(stmts) = self.try_lower_bdd_matcher_statement(expr, ctx)? {
            return Ok(Some(stmts));
        }

        let (name, args) = match expr {
            Expr::Call { callee, args } => {
                if let Expr::Identifier(name) = callee.as_ref() {
                    (name.as_str(), args)
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        };

        // A local variable or parameter (e.g. `fn(test: fn(i64)): test(99)`)
        // or a DSL name declared by the module itself must never be hijacked
        // as a BDD builtin.
        // Bug: seed_same_name_fn_binding_2026-11-27 (form 2).
        if ctx.local_map.contains_key(name) || self.bdd_name_declared_here(name) {
            return Ok(None);
        }

        match name {
            "describe" | "context" | "feature" | "scenario" => {
                // describe "name": body
                // → rt_bdd_describe_start_rv(name), <body>, rt_bdd_describe_end()
                let mut stmts = Vec::new();

                // Lower the name argument (first arg)
                let name_hir = if !args.is_empty() {
                    self.lower_expr(&args[0].value, ctx)?
                } else {
                    HirExpr {
                        kind: HirExprKind::String("unnamed".to_string()),
                        ty: TypeId::STRING,
                    }
                };

                // Emit rt_bdd_describe_start_rv(name)
                stmts.push(HirStmt::Expr(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_bdd_describe_start_rv".to_string(),
                        args: vec![name_hir],
                    },
                    ty: TypeId::NIL,
                }));

                // Group metadata may precede the trailing block.
                if let Some(body) = args.iter().skip(1).rev().find(|a| a.name.is_none() && a.label.is_none()) {
                    self.lower_bdd_body(&body.value, &mut stmts, ctx)?;
                }

                // Emit rt_bdd_describe_end()
                stmts.push(HirStmt::Expr(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_bdd_describe_end".to_string(),
                        args: vec![],
                    },
                    ty: TypeId::NIL,
                }));

                Ok(Some(stmts))
            }

            // std.spec `skip`/`skip_it`/`pending`/`planned` only print a line, so
            // the compiled lane never counted them (`skipped=0` on the JIT vs 1
            // on the interpreter). Keep the call, and count the example.
            "skip" | "skip_it" | "pending" | "planned" if !args.is_empty() && args.iter().all(|a| a.name.is_none()) => {
                let call = self.lower_expr(expr, ctx)?;
                Ok(Some(vec![
                    HirStmt::Expr(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_bdd_note_skip".to_string(),
                            args: vec![],
                        },
                        ty: TypeId::NIL,
                    }),
                    HirStmt::Expr(call),
                ]))
            }

            // `fail`/`fail_assertion`/`fail_test` are interpreter builtins
            // (interpreter_call/bdd.rs) that take precedence over any Simple
            // definition, including std.spec's. `use std.spec.{fail}` resolves
            // to `spec/__init__.spl`, which does not define them, so the
            // compiled lane had no symbol (`unresolved external symbol 'fail'`
            // under SIMPLE_JIT_STRICT). Lower them to the runtime twin so both
            // engines record the same failure.
            "fail" | "fail_assertion" | "fail_test" if args.len() <= 1 && args.iter().all(|a| a.name.is_none()) => {
                let msg = match args.first() {
                    Some(a) => self.lower_expr(&a.value, ctx)?,
                    None => HirExpr {
                        kind: HirExprKind::String("assertion failed".to_string()),
                        ty: TypeId::STRING,
                    },
                };
                Ok(Some(vec![HirStmt::Expr(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_bdd_fail_rv".to_string(),
                        args: vec![msg],
                    },
                    ty: TypeId::NIL,
                })]))
            }

            "it" | "test" | "example" | "specify" => {
                // it "name": body
                // → rt_bdd_it_start_rv(name), <body>, rt_bdd_it_end(passed)
                let mut stmts = Vec::new();

                let name_hir = if !args.is_empty() {
                    self.lower_expr(&args[0].value, ctx)?
                } else {
                    HirExpr {
                        kind: HirExprKind::String("unnamed".to_string()),
                        ty: TypeId::STRING,
                    }
                };

                if simple_parser::test_analyzer::has_skip_tag(args) {
                    return Ok(Some(vec![HirStmt::Expr(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_bdd_skip_tag_rv".to_string(),
                            args: vec![name_hir],
                        },
                        ty: TypeId::NIL,
                    })]));
                }
                // Emit rt_bdd_it_start_rv(name)
                stmts.push(HirStmt::Expr(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_bdd_it_start_rv".to_string(),
                        args: vec![name_hir],
                    },
                    ty: TypeId::NIL,
                }));

                // Named metadata precedes the trailing example block.
                if let Some(body) = args.iter().skip(1).rev().find(|a| a.name.is_none() && a.label.is_none()) {
                    self.lower_bdd_body(&body.value, &mut stmts, ctx)?;
                }

                // Emit rt_bdd_it_end(1) - passed=1, failure is detected by expect
                stmts.push(HirStmt::Expr(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_bdd_it_end".to_string(),
                        args: vec![HirExpr {
                            kind: HirExprKind::Integer(1),
                            ty: TypeId::I64,
                        }],
                    },
                    ty: TypeId::NIL,
                }));

                Ok(Some(stmts))
            }

            "expect" => {
                // expect expr  → rt_bdd_expect_truthy_rv(expr)
                // expect a == b → rt_bdd_expect_eq_rv(a, b)
                if args.is_empty() {
                    return Ok(None);
                }
                let arg_expr = &args[0].value;

                // Check for equality comparison: expect a == b
                if let Expr::Binary { op, left, right } = arg_expr {
                    if matches!(op, simple_parser::BinOp::Eq) {
                        let left_hir = self.lower_expr(left, ctx)?;
                        let right_hir = self.lower_expr(right, ctx)?;
                        return Ok(Some(vec![HirStmt::Expr(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_bdd_expect_eq_rv".to_string(),
                                args: vec![left_hir, right_hir],
                            },
                            ty: TypeId::NIL,
                        })]));
                    }
                }

                // General case: expect <expr>
                let expr_hir = self.lower_expr(arg_expr, ctx)?;
                Ok(Some(vec![HirStmt::Expr(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_bdd_expect_truthy_rv".to_string(),
                        args: vec![expr_hir],
                    },
                    ty: TypeId::NIL,
                })]))
            }

            "before_each" | "after_each" => {
                // Lower the hook block as a zero-arg RuntimeClosure and register
                // it on the current describe group's hook stack so `rt_bdd_it_start*`
                // runs `before_each` outer->inner and `rt_bdd_it_end` runs `after_each`
                // inner->outer before finalizing the example pass/fail verdict.
                // doc/08_tracking/bug/db/seed_jit_spec_entry_before_each_failure_is_not_counted_2026-12-24.sdn
                //
                // Fail closed when the hook argument is missing, has extra/named
                // arguments, takes >= 1 parameters, or is not statically proven
                // to be a zero-arg `fn()` type — preventing unsound `transmute`
                // ABI calls (SIGSEGV) and silent false-green verdicts.
                if args.len() != 1 || args[0].name.is_some() || args[0].label.is_some() {
                    crate::hir::lower::record_dropped_unsupported_expr(if name == "before_each" {
                        "before_each hook requires a single zero-arg callable argument"
                    } else {
                        "after_each hook requires a single zero-arg callable argument"
                    });
                    return Ok(Some(vec![]));
                }
                let hook_arg = &args[0];
                let hook_hir = match &hook_arg.value {
                    Expr::Lambda {
                        params,
                        body,
                        capture_all,
                        ..
                    } => {
                        if !params.is_empty() {
                            crate::hir::lower::record_dropped_unsupported_expr(if name == "before_each" {
                                "before_each hook expects a zero-arg callable"
                            } else {
                                "after_each hook expects a zero-arg callable"
                            });
                            return Ok(Some(vec![]));
                        }
                        self.lower_bdd_hook_lambda(body, *capture_all, ctx)?
                    }
                    other => {
                        let lowered = self.lower_expr(other, ctx)?;
                        let is_zero_arg_fn = matches!(
                            self.module.types.get(lowered.ty),
                            Some(HirType::Function { params, .. }) if params.is_empty()
                        );
                        if !is_zero_arg_fn {
                            crate::hir::lower::record_dropped_unsupported_expr(if name == "before_each" {
                                "before_each hook expects a zero-arg callable"
                            } else {
                                "after_each hook expects a zero-arg callable"
                            });
                            return Ok(Some(vec![]));
                        }
                        lowered
                    }
                };
                // Closures in compiled mode capture locals by value rather than
                // mutable cell. Module globals (`HirExprKind::Global`) and
                // immutable `val` locals match interpreter semantics; a hook
                // capturing a mutable function/describe-local `var` fails closed
                // so the JIT never diverges from the interpreter.
                if let HirExprKind::Lambda { captures, .. } = &hook_hir.kind {
                    let captures_mut_local = captures.iter().any(|&idx| {
                        ctx.locals
                            .get(idx)
                            .is_some_and(|local| local.mutability == simple_parser::ast::Mutability::Mutable)
                    });
                    if captures_mut_local {
                        crate::hir::lower::record_dropped_unsupported_expr(if name == "before_each" {
                            "before_each hook capturing mutable local"
                        } else {
                            "after_each hook capturing mutable local"
                        });
                    }
                }
                let runtime_fn = if name == "before_each" {
                    "rt_bdd_before_each"
                } else {
                    "rt_bdd_after_each"
                };
                Ok(Some(vec![HirStmt::Expr(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: runtime_fn.to_string(),
                        args: vec![hook_hir],
                    },
                    ty: TypeId::NIL,
                })]))
            }

            "before_all" => {
                // Not run under the JIT spec harness, so a failing expectation
                // in before_all would report false green. Record it as dropped
                // so SIMPLE_JIT_SPEC_ENTRY hands the spec to the interpreter
                // (or stops under SIMPLE_JIT_STRICT_ALL).
                // seed_jit_spec_entry_library_hook_and_after_all_failures_pass_2026-12-24
                crate::hir::lower::record_dropped_unsupported_expr("before_all hook");
                if !args.is_empty() {
                    let mut stmts = Vec::new();
                    self.lower_bdd_body(&args[0].value, &mut stmts, ctx)?;
                    if !stmts.is_empty() {
                        return Ok(Some(stmts));
                    }
                }
                Ok(None)
            }

            "after_all" => {
                // Lowered describe blocks do not drain after_all_hooks, so a
                // failing after_all would report false green. Record as dropped.
                // seed_jit_spec_entry_library_hook_and_after_all_failures_pass_2026-12-24
                crate::hir::lower::record_dropped_unsupported_expr("after_all hook");
                Ok(Some(vec![]))
            }

            _ => Ok(None),
        }
    }

    /// Extract and lower the body of a BDD block (describe/it/before_each).
    /// The body is typically a Lambda { body: DoBlock([nodes]) } from colon-block syntax.
    /// Restores `ctx.local_map` after the block (keeping `ctx.locals` slots intact)
    /// so bindings declared inside one `describe`/`it` never leak into sibling blocks.
    fn lower_bdd_body(
        &mut self,
        body_expr: &Expr,
        stmts: &mut Vec<HirStmt>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<()> {
        let saved_local_map = ctx.local_map.clone();
        let res = (|| -> LowerResult<()> {
            // Colon-block: Lambda { params: [], body: DoBlock([...]) }
            if let Expr::Lambda { body, .. } = body_expr {
                if let Expr::DoBlock(body_stmts) = body.as_ref() {
                    for stmt in body_stmts {
                        let lowered = self.lower_node(stmt, ctx)?;
                        stmts.extend(lowered);
                    }
                    return Ok(());
                }
            }
            // Direct DoBlock (shouldn't happen but handle it)
            if let Expr::DoBlock(body_stmts) = body_expr {
                for stmt in body_stmts {
                    let lowered = self.lower_node(stmt, ctx)?;
                    stmts.extend(lowered);
                }
                return Ok(());
            }
            // Fallback: lower as expression
            let body_hir = self.lower_expr(body_expr, ctx)?;
            stmts.push(HirStmt::Expr(body_hir));
            Ok(())
        })();
        ctx.local_map = saved_local_map;
        res
    }
}

#[cfg(test)]
mod host_gpu_lane_statement_tests {
    use super::super::lower;
    use crate::hir::types::{HirExprKind, HirModule, HirStmt};
    use simple_parser::Parser;

    fn lower_source(source: &str) -> crate::hir::lower::LowerResult<HirModule> {
        let mut parser = Parser::new(source);
        let ast = parser.parse().expect("parse failed");
        lower(&ast)
    }

    fn builtin_name(stmt: &HirStmt) -> Option<&str> {
        match stmt {
            HirStmt::Expr(expr) => match &expr.kind {
                HirExprKind::BuiltinCall { name, .. } => Some(name.as_str()),
                _ => None,
            },
            _ => None,
        }
    }

    fn builtin_args<'a>(stmt: &'a HirStmt, target_name: &str) -> Option<&'a [crate::hir::types::HirExpr]> {
        match stmt {
            HirStmt::Expr(expr) => match &expr.kind {
                HirExprKind::BuiltinCall { name, args } if name == target_name => Some(args.as_slice()),
                _ => None,
            },
            _ => None,
        }
    }

    #[test]
    fn lowers_statement_position_gpu_lane_to_queue_wrapped_body() {
        let module = lower_source(
            "class Target:\n    fn later(max_packet: i64):\n        pass\n\nfn run() -> i64:\n    val target = Target()\n    gpu(target.later(max_packet: 4096), \\:\n        val draw_ir_batch = 1\n    )\n    return 0\n",
        )
        .unwrap();

        let func = module
            .functions
            .iter()
            .find(|func| func.name == "run")
            .expect("run function should lower");
        let names: Vec<&str> = func.body.iter().filter_map(builtin_name).collect();

        assert_eq!(
            names,
            vec![
                "rt_host_gpu_lane_event",
                "rt_host_gpu_queue_emit",
                "rt_host_gpu_lane_event"
            ]
        );
        let queue_args = func
            .body
            .iter()
            .find_map(|stmt| builtin_args(stmt, "rt_host_gpu_queue_emit"))
            .expect("gpu lane should emit runtime queue packet");
        assert!(matches!(
            queue_args.get(2).map(|expr| &expr.kind),
            Some(HirExprKind::Integer(4096))
        ));
    }

    #[test]
    fn lowers_statement_position_host_lane_without_queue_emit() {
        let module = lower_source(
            "class Target:\n    fn later():\n        pass\n\nfn run() -> i64:\n    val target = Target()\n    host(target.later(), \\:\n        val semantic_owner = 1\n    )\n    return 0\n",
        )
        .unwrap();

        let func = module
            .functions
            .iter()
            .find(|func| func.name == "run")
            .expect("run function should lower");
        let names: Vec<&str> = func.body.iter().filter_map(builtin_name).collect();

        assert_eq!(names, vec!["rt_host_gpu_lane_event", "rt_host_gpu_lane_event"]);
    }
}

#[cfg(test)]
mod nested_struct_pattern_in_enum_payload_tests {
    use super::super::lower;
    use crate::hir::types::{HirExpr, HirExprKind, HirModule, HirStmt, LocalVar};
    use simple_parser::Parser;

    fn lower_source(source: &str) -> crate::hir::lower::LowerResult<HirModule> {
        let mut parser = Parser::new(source);
        let ast = parser.parse().expect("parse failed");
        lower(&ast)
    }

    /// Find the initializer expression of the first `Let` statement binding
    /// local `name`, recursing into `If` then/else blocks -- a `match`
    /// statement lowers to a chain of `If`s, one per arm, and the binding
    /// `Let`s for a matched arm's payload live inside that arm's `then_block`.
    fn find_let_value<'a>(stmts: &'a [HirStmt], locals: &[LocalVar], name: &str) -> Option<&'a HirExpr> {
        for stmt in stmts {
            match stmt {
                HirStmt::Let { local_index, value, .. } => {
                    if locals.get(*local_index).map(|l| l.name.as_str()) == Some(name) {
                        if let Some(v) = value {
                            return Some(v);
                        }
                    }
                }
                HirStmt::If {
                    then_block, else_block, ..
                } => {
                    if let Some(v) = find_let_value(then_block, locals, name) {
                        return Some(v);
                    }
                    if let Some(else_b) = else_block {
                        if let Some(v) = find_let_value(else_b, locals, name) {
                            return Some(v);
                        }
                    }
                }
                _ => {}
            }
        }
        None
    }

    // Bug fix 14922f8e3cb (build_pattern_binding_stmts): a nested
    // struct-destructuring sub-pattern inside an enum payload
    // (`case Shape.Circle(Point(x, y)):`) had NO handling at all in the loop
    // over payload sub-patterns -- only a plain `Identifier`/`MutIdentifier`
    // sub-pattern emitted a binding `Let`. `collect_pattern_bindings`
    // (a separate pass) still registers locals for `x`/`y`, so the names
    // exist, but pre-fix no `Let` statement initializes them from the
    // payload at all -- they keep whatever zeroed value is already on the
    // stack. Reverting the fix removes the `else if let Pattern::Enum { .. }`
    // branch this test exercises, so `find_let_value` finds NO initializer
    // for `x`/`y` and this test fails outright (not merely a wrong value).
    // Exact repro source from
    // doc/08_tracking/bug/seed_interp_nested_struct_pattern_in_enum_payload_binds_zeros_2026-07-16.md.
    #[test]
    fn nested_struct_pattern_in_single_payload_binds_fields_via_field_access() {
        let module = lower_source(
            "struct Point:\n    x: i64\n    y: i64\n\nenum Shape:\n    Circle(Point)\n    Empty\n\nfn main() -> i64:\n    val s = Shape.Circle(Point(x: 3, y: 5))\n    match s:\n        case Shape.Circle(Point(x, y)): print(x * 10 + y)\n        case Shape.Empty: print(99)\n    return 0\n",
        )
        .expect("source should lower");

        let func = module
            .functions
            .iter()
            .find(|f| f.name == "main")
            .expect("main function should lower");

        let x_value = find_let_value(&func.body, &func.locals, "x")
            .expect("nested struct pattern must emit a Let binding for x (pre-fix: none emitted at all)");
        assert!(
            matches!(x_value.kind, HirExprKind::FieldAccess { field_index: 0, .. }),
            "x should bind via FieldAccess to field 0 of the nested Point struct, got {:?}",
            x_value.kind
        );

        let y_value = find_let_value(&func.body, &func.locals, "y")
            .expect("nested struct pattern must emit a Let binding for y (pre-fix: none emitted at all)");
        assert!(
            matches!(y_value.kind, HirExprKind::FieldAccess { field_index: 1, .. }),
            "y should bind via FieldAccess to field 1 of the nested Point struct, got {:?}",
            y_value.kind
        );
    }

    // Edge case: nested struct pattern as the SECOND item of a multi-field
    // outer variant (`CircleAt(id, Point)` matched as
    // `case Shape.CircleAt(id, Point(x, y))`). This exercises the
    // `payload_patterns.len() > 1` branch, which indexes into the wrapper
    // array (`rt_enum_payload(...)[i]`) before applying `FieldAccess` -- an
    // off-by-one in that index would silently read the wrong payload slot.
    #[test]
    fn nested_struct_pattern_in_multi_payload_indexes_correct_slot() {
        let module = lower_source(
            "struct Point:\n    x: i64\n    y: i64\n\nenum Shape:\n    CircleAt(id: i64, point: Point)\n    Empty\n\nfn main() -> i64:\n    val s = Shape.CircleAt(id: 7, point: Point(x: 3, y: 5))\n    match s:\n        case Shape.CircleAt(id, Point(x, y)): print(id * 100 + x * 10 + y)\n        case Shape.Empty: print(99)\n    return 0\n",
        )
        .expect("source should lower");

        let func = module
            .functions
            .iter()
            .find(|f| f.name == "main")
            .expect("main function should lower");

        let x_value = find_let_value(&func.body, &func.locals, "x")
            .expect("nested struct pattern (2nd payload slot) must emit a Let binding for x");
        match &x_value.kind {
            HirExprKind::FieldAccess { field_index, receiver } => {
                assert_eq!(*field_index, 0, "x is Point's field 0");
                match &receiver.kind {
                    HirExprKind::Index { index, .. } => {
                        assert!(
                            matches!(index.kind, HirExprKind::Integer(1)),
                            "the nested Point pattern is the 2nd (index 1) item of the outer \
                             variant's payload array, got index expr {:?}",
                            index.kind
                        );
                    }
                    other => panic!(
                        "expected the struct payload to be indexed out of the multi-field wrapper array, got receiver {:?}",
                        other
                    ),
                }
            }
            other => panic!("expected FieldAccess for x, got {:?}", other),
        }
    }
}

#[cfg(test)]
mod user_enum_some_variant_payload_binding_tests {
    use super::super::lower;
    use crate::hir::types::{HirExpr, HirExprKind, HirModule, HirStmt, LocalVar};
    use simple_parser::Parser;

    fn lower_source(source: &str) -> crate::hir::lower::LowerResult<HirModule> {
        let mut parser = Parser::new(source);
        let ast = parser.parse().expect("parse failed");
        lower(&ast)
    }

    /// Find the initializer of the first `Let` binding local `name`, recursing
    /// into `If` then/else blocks (a `match` lowers to an If-chain and the arm
    /// payload `Let`s live inside the matching arm's `then_block`).
    fn find_let_value<'a>(stmts: &'a [HirStmt], locals: &[LocalVar], name: &str) -> Option<&'a HirExpr> {
        for stmt in stmts {
            match stmt {
                HirStmt::Let { local_index, value, .. } => {
                    if locals.get(*local_index).map(|l| l.name.as_str()) == Some(name) {
                        if let Some(v) = value {
                            return Some(v);
                        }
                    }
                }
                HirStmt::If { then_block, else_block, .. } => {
                    if let Some(v) = find_let_value(then_block, locals, name) {
                        return Some(v);
                    }
                    if let Some(else_b) = else_block {
                        if let Some(v) = find_let_value(else_b, locals, name) {
                            return Some(v);
                        }
                    }
                }
                _ => {}
            }
        }
        None
    }

    // Regression for elif_val_pattern_in_if_expression_fails_to_bind_2026-08-19
    // (compiled HIR/MIR/JIT lane). The dual-representation `Some` binder was
    // emitted for ANY single-payload enum variant merely NAMED `Some`, but its
    // else branch (`rt_unwrap_or_self`) is only correct for genuine optionals.
    // A user enum such as `Opt.Some(i64)` is a plain enum, so the else branch
    // handed the whole tagged enum word to the payload slot, read back as
    // pointer garbage under the JIT. The fix gates the dual form on the subject
    // actually being an optional, so user enums bind via `rt_enum_payload`
    // exactly like every other variant. Reverting the gate turns this
    // initializer back into an `If` and fails the match below.
    #[test]
    fn user_enum_some_variant_binds_payload_via_enum_payload() {
        let module = lower_source(
            "enum Opt:\n    Some(i64)\n    None\n\nfn main() -> i64:\n    val o = Opt.Some(7)\n    match o:\n        case Opt.Some(x): print(x)\n        case Opt.None: print(0)\n    return 0\n",
        )
        .expect("source should lower");

        let func = module
            .functions
            .iter()
            .find(|f| f.name == "main")
            .expect("main function should lower");

        let x_value = find_let_value(&func.body, &func.locals, "x")
            .expect("user-enum Some payload must emit a Let binding for x");
        match &x_value.kind {
            HirExprKind::BuiltinCall { name, .. } => {
                assert_eq!(
                    name, "rt_enum_payload",
                    "user-enum Some payload must extract via rt_enum_payload, not the optional dual-form"
                );
            }
            other => panic!(
                "user-enum Some payload must be a direct rt_enum_payload call, got {:?} \
                 (an If here means the optional-only dual-form leaked onto a plain enum)",
                other
            ),
        }
    }

    // `case Some(Evt.Click(x))` over an `Evt?`: a `T?` may hold the bare
    // user enum (implicit wrap), and that IS an enum, so the generic
    // `rt_enum_id >= 0` dual-form guard took `rt_enum_payload` and handed
    // Click's payload (8) to the inner Click binder, which then read nil.
    // The Some slot guard must be `rt_enum_id == OPTION_ENUM_ID`, the rule the
    // identifier binder and `rt_unwrap_or_self` already use.
    #[test]
    fn nested_user_variant_under_some_unwraps_only_the_option_box() {
        let module = lower_source(
            "enum Evt:\n    Click(x: i64)\n    Key(code: i64)\n\nfn opt_evt(v: Evt) -> Evt?:\n    v\n\nfn main() -> i64:\n    val c = opt_evt(Evt.Click(x: 8))\n    match c:\n        case Some(Evt.Click(x)): return x\n        case _: return 0\n    return 0\n",
        )
        .expect("source should lower");
        let func = module.functions.iter().find(|f| f.name == "main").expect("main function should lower");
        let x_value = find_let_value(&func.body, &func.locals, "x").expect("nested payload must bind x");
        let shape = format!("{:?}", x_value);
        assert!(
            shape.contains("op: Eq, left: HirExpr { kind: BuiltinCall { name: \"rt_enum_id\"")
                && shape.contains("Integer(1)"),
            "Some slot must test rt_enum_id == OPTION_ENUM_ID, got {shape}"
        );
        assert!(
            !shape.contains("op: GtEq"),
            "an `rt_enum_id >= 0` guard misreads a bare user enum as a Some box, got {shape}"
        );
    }
}

#[cfg(test)]
mod optional_bool_binding_tests {
    use super::super::lower;
    use crate::hir::types::TypeId;
    use simple_parser::Parser;

    #[test]
    fn result_presence_binding_requires_an_optional_projection() {
        for body in [
            "    if val item = value: return 1\n    0\n",
            "    while val item = value: return 1\n    0\n",
            "    if false: return 2\n    elif val item = value: return 1\n    0\n",
            "    val selected = if val item = value: 1 else: 0\n    selected\n",
        ] {
            let source = format!("fn inspect(value: Result<i64, text>) -> i64:\n{body}");
            let ast = Parser::new(&source).parse().expect("Result binding fixture parses");
            let error = lower(&ast).expect_err("Result is not an optional binding carrier");
            assert!(error.to_string().contains("cannot bind a Result"), "{error}");
        }
    }

    #[test]
    fn result_optional_projection_and_explicit_patterns_still_lower() {
        for source in [
            "fn inspect(value: Result<i64, text>) -> i64:\n    if val item = value.ok.?: return item\n    0\n",
            "fn inspect(value: Result<i64, text>) -> i64:\n    if val item = value.?: return 1\n    0\n",
            "fn inspect(value: Result<i64, text>) -> i64:\n    while val item = value.?: return 1\n    0\n",
            "fn inspect(value: Result<i64, text>?) -> i64:\n    if val item = value:\n        match item:\n            case Ok(number): return number\n            case Err(_): return 0\n    0\n",
            "fn inspect(value: Result<i64, text>) -> i64:\n    if val Ok(item) = value: return item\n    0\n",
        ] {
            let ast = Parser::new(source).parse().expect("explicit Result fixture parses");
            lower(&ast).expect("explicit projection or structural pattern remains supported");
        }
    }

    #[test]
    fn if_val_binds_bool_payload_as_bool_not_optional_presence() {
        let source = "fn inspect(value: bool?) -> i64:\n    if val opened = value:\n        return if opened: 19 else: 23\n    -17\n";
        let ast = Parser::new(source).parse().expect("optional bool fixture parses");
        let module = lower(&ast).expect("optional bool fixture lowers");
        let function = module.functions.iter().find(|function| function.name == "inspect")
            .expect("inspect function exists");
        let binding = function.locals.iter().find(|local| local.name == "opened")
            .expect("if-val binding exists");
        assert_eq!(binding.ty, TypeId::BOOL, "payload condition must inspect bool value, not presence");
    }

    #[test]
    fn if_val_binds_optional_array_inner_and_keeps_len_i64_inside_guard() {
        let source = "fn inspect(values: [i64]?) -> i64:\n    if val items = values:\n        return items.len()\n    -1\n";
        let ast = Parser::new(source).parse().expect("optional array fixture parses");
        let module = lower(&ast).expect("optional array fixture lowers");
        let function = module.functions.iter().find(|function| function.name == "inspect")
            .expect("inspect function exists");
        let binding = function.locals.iter().find(|local| local.name == "items")
            .expect("if-val binding exists");
        assert!(matches!(module.types.get(binding.ty), Some(crate::hir::types::HirType::Array { .. })));

        let (condition, then_block) = function.body.iter().find_map(|stmt| match stmt {
            crate::hir::types::HirStmt::If { condition, then_block, .. } => Some((condition, then_block)),
            _ => None,
        }).expect("optional payload must remain nested under its presence guard");
        assert_eq!(condition.ty, TypeId::BOOL, "presence guard remains boolean");
        let local_index = function.params.len() + function.locals.iter().position(|local| local.name == "items")
            .expect("if-val binding has a local slot");
        let (ty, value) = then_block.iter().find_map(|stmt| match stmt {
            crate::hir::types::HirStmt::Let { local_index: idx, ty, value: Some(value) }
                if *idx == local_index => Some((ty, value)),
            _ => None,
        }).expect("guard body binds the payload local");
        assert_eq!(*ty, binding.ty, "binding statement uses the narrowed array type");
        assert_eq!(value.ty, binding.ty, "unwrap expression uses the narrowed array type");
        let call = then_block.iter().find_map(|stmt| match stmt {
            crate::hir::types::HirStmt::Return(Some(expr)) => Some(expr),
            _ => None,
        }).expect("guard body returns the array length");
        assert_eq!(call.ty, TypeId::I64, "array length retains its builtin i64 type");
    }

    #[test]
    fn if_val_narrows_optional_struct_but_preserves_its_len_signature() {
        let source = "struct Measure:\n    count: i64\n    fn len() -> text:\n        \"measurement\"\n\nfn inspect(value: Measure?) -> text:\n    if val measure = value:\n        return measure.len()\n    \"missing\"\n";
        let ast = Parser::new(source).parse().expect("optional struct fixture parses");
        let module = lower(&ast).expect("optional struct fixture lowers");
        let function = module.functions.iter().find(|function| function.name == "inspect")
            .expect("inspect function exists");
        let binding = function.locals.iter().find(|local| local.name == "measure")
            .expect("if-val binding exists");
        assert!(matches!(module.types.get(binding.ty), Some(crate::hir::types::HirType::Struct { name, .. }) if name == "Measure"));
        let then_block = function.body.iter().find_map(|stmt| match stmt {
            crate::hir::types::HirStmt::If { then_block, .. } => Some(then_block),
            _ => None,
        }).expect("optional payload must remain nested under its presence guard");
        let call = then_block.iter().find_map(|stmt| match stmt {
            crate::hir::types::HirStmt::Return(Some(expr)) => Some(expr),
            _ => None,
        }).expect("guard body returns the declared method result");
        assert_eq!(call.ty, TypeId::STRING, "custom Measure.len return signature is preserved");
    }

    // Bug: seed_if_val_dict_contains_key_bool_mistyped_2026-12-24 (shard
    // doc/08_tracking/bug/db/). A Dict bound by `if val` from a call returning
    // `Dict<K, V>?` must be typed as the Dict, so `contains_key` is a BOOL
    // dict membership test (rt_contains -> raw bool), not an untyped
    // `Option.contains_key` whose result printed as nil / a raw word.
    #[test]
    fn if_val_binds_dict_from_optional_call_and_contains_key_is_bool() {
        let source = "fn some_dict() -> Dict<text, i64>?:\n    nil\n\nfn inspect() -> bool:\n    if val od = some_dict():\n        return od.contains_key(\"b\")\n    false\n";
        let ast = Parser::new(source).parse().expect("optional dict call fixture parses");
        let module = lower(&ast).expect("optional dict call fixture lowers");
        let function = module.functions.iter().find(|function| function.name == "inspect")
            .expect("inspect function exists");
        let binding = function.locals.iter().find(|local| local.name == "od")
            .expect("if-val binding exists");
        assert!(
            matches!(module.types.get(binding.ty), Some(crate::hir::types::HirType::Dict { .. })),
            "if-val over Dict? call binds the Dict payload, got {:?}",
            module.types.get(binding.ty)
        );
        let then_block = function.body.iter().find_map(|stmt| match stmt {
            crate::hir::types::HirStmt::If { then_block, .. } => Some(then_block),
            _ => None,
        }).expect("optional payload must remain nested under its presence guard");
        let call = then_block.iter().find_map(|stmt| match stmt {
            crate::hir::types::HirStmt::Return(Some(expr)) => Some(expr),
            _ => None,
        }).expect("guard body returns contains_key");
        assert_eq!(call.ty, TypeId::BOOL, "Dict.contains_key on the bound payload is a bool");
    }

    #[test]
    fn if_val_binds_nil_optional_array_only_inside_guard() {
        let source = "fn inspect() -> i64:\n    val values: [i64]? = nil\n    if val items = values:\n        return items.len()\n    17\n";
        let ast = Parser::new(source).parse().expect("nil optional fixture parses");
        let module = lower(&ast).expect("nil optional fixture lowers");
        let function = module.functions.iter().find(|function| function.name == "inspect")
            .expect("inspect function exists");
        let guards: Vec<_> = function.body.iter().filter_map(|stmt| match stmt {
            crate::hir::types::HirStmt::If { then_block, .. } => Some(then_block),
            _ => None,
        }).collect();
        assert_eq!(guards.len(), 1, "nil optional binding has one presence guard");
        assert!(guards[0].iter().any(|stmt| matches!(stmt, crate::hir::types::HirStmt::Let { .. })));
    }
}
