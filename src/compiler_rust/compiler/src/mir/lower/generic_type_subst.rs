//! Per-instantiation type substitution for `T`-typed parameters of a
//! `$__spec_N` specialization whose `T` is a value struct.
//!
//! A type parameter erases to `ANY` in HIR, so the shared (erased) body never
//! sees that `x: T` holds a struct: the entry copy, the array-literal place
//! copy and the fresh-array summaries all key on a concrete struct type.
//! The specialization re-lowers a CLONE of the base HIR, so it can carry the
//! concrete type without touching the shared erased body: parameters declared
//! `T` are retyped to the struct, and every `Local(i)` read of such a
//! parameter in the (cloned) body is retyped to match.
//!
//! Only value structs are substituted (`class`, scalars, text and `ANY` keep
//! the erased body), and lambda/generator bodies are not descended: they are
//! separate functions with their own local numbering, so a capture stays
//! erased exactly as before. Forms the walker does not enumerate keep `ANY`,
//! which is the previous (fail-safe) behavior.
//! Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md

use crate::hir::{HirExpr, HirExprKind, HirFunction, HirStmt, TypeId};
use std::collections::{HashMap, HashSet};

/// The key under which a parameter takes part in value-struct specialization:
/// its declared type parameter (`x: T`), or, for an unannotated parameter
/// (`fn f(x)`, an implicit type variable), the synthetic `$<name>`. `mut`,
/// `self`, `any`-declared and concretely typed parameters have none.
pub(super) fn param_target_key(func: &HirFunction, p: &crate::hir::LocalVar) -> Option<String> {
    if p.ty != TypeId::ANY || p.is_mutable() || p.name == "self" {
        return None;
    }
    match p.type_name_hint.as_deref() {
        Some(h) => func.generic_params.iter().any(|g| g == h).then(|| h.to_string()),
        None => Some(format!("${}", p.name)),
    }
}

/// Local index -> concrete struct type for every parameter of `func` whose
/// `param_target_key` is bound in `targets` to a value struct.
pub(super) fn struct_param_types(
    func: &HirFunction,
    targets: &HashMap<String, TypeId>,
    is_value_struct: &dyn Fn(TypeId) -> bool,
) -> HashMap<usize, TypeId> {
    let mut out = HashMap::new();
    for (i, p) in func.params.iter().enumerate() {
        let Some(&ty) = param_target_key(func, p).and_then(|k| targets.get(&k)) else {
            continue;
        };
        if is_value_struct(ty) {
            out.insert(i, ty);
        }
    }
    out
}

/// Retype the parameters in `types` and every read of them in the body.
/// `array_of = (elem, array)`: the return type (declared `[T]`, erased to
/// `[ANY]`) and every array literal whose elements are all `elem` become
/// `array` (an `[elem]` literal is `[elem]` whatever the declared type).
pub(super) fn substitute_param_types(
    func: &mut HirFunction,
    types: &HashMap<usize, TypeId>,
    array_of: Option<(TypeId, TypeId)>,
) {
    if types.is_empty() {
        return;
    }
    for (&i, &ty) in types {
        func.params[i].ty = ty;
    }
    if let Some((_, array)) = array_of {
        func.return_type = array;
    }
    // A single-assignment local bound from a retyped value (`val y = x`) is
    // that struct too; each round can expose the next (`val z = y`).
    let structs: HashSet<TypeId> = types.values().copied().collect();
    let nparams = func.params.len();
    let mut writes = HashMap::new();
    count_writes(&func.body, &mut writes);
    let mut locals = types.clone();
    for _ in 0..8 {
        walk_body(&mut func.body, &Ctx { locals: &locals, array_of });
        let mut found = Vec::new();
        derived_locals(&func.body, &writes, &structs, &locals, &mut found);
        let found: Vec<(usize, TypeId)> = found
            .into_iter()
            .filter(|(l, _)| l.checked_sub(nparams).and_then(|i| func.locals.get(i)).is_some_and(|v| v.ty == TypeId::ANY))
            .collect();
        if found.is_empty() {
            break;
        }
        for (l, ty) in found {
            func.locals[l - nparams].ty = ty;
            locals.insert(l, ty);
        }
    }
    walk_body(&mut func.body, &Ctx { locals: &locals, array_of });
}

/// How many times each local is written (a `Let`, an assignment to the bare
/// local, a loop pattern).
fn count_writes(stmts: &[HirStmt], writes: &mut HashMap<usize, u32>) {
    for stmt in stmts {
        match stmt {
            HirStmt::Let { local_index, .. } => *writes.entry(*local_index).or_default() += 1,
            HirStmt::Assign { target, .. } => {
                if let HirExprKind::Local(i) = target.kind {
                    *writes.entry(i).or_default() += 1;
                }
            }
            HirStmt::If { then_block, else_block, .. } => {
                count_writes(then_block, writes);
                if let Some(e) = else_block {
                    count_writes(e, writes);
                }
            }
            HirStmt::For { body, pattern_local, .. } => {
                if let Some(p) = pattern_local {
                    *writes.entry(*p).or_default() += 1;
                }
                count_writes(body, writes);
            }
            HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::Defer { body } => {
                count_writes(body, writes)
            }
            _ => {}
        }
    }
}

/// `Let`s of a once-written local whose initializer already has a substituted
/// struct type.
fn derived_locals(
    stmts: &[HirStmt],
    writes: &HashMap<usize, u32>,
    structs: &HashSet<TypeId>,
    known: &HashMap<usize, TypeId>,
    out: &mut Vec<(usize, TypeId)>,
) {
    for stmt in stmts {
        match stmt {
            HirStmt::Let { local_index, value: Some(v), .. }
                if writes.get(local_index) == Some(&1) && structs.contains(&v.ty) && !known.contains_key(local_index) =>
            {
                out.push((*local_index, v.ty));
            }
            HirStmt::If { then_block, else_block, .. } => {
                derived_locals(then_block, writes, structs, known, out);
                if let Some(e) = else_block {
                    derived_locals(e, writes, structs, known, out);
                }
            }
            HirStmt::While { body, .. }
            | HirStmt::For { body, .. }
            | HirStmt::Loop { body, .. }
            | HirStmt::Defer { body } => derived_locals(body, writes, structs, known, out),
            _ => {}
        }
    }
}

fn walk_body(body: &mut [HirStmt], t: &Ctx) {
    for stmt in body {
        match stmt {
            HirStmt::Let { local_index, ty, value } => {
                if let Some(&new_ty) = t.locals.get(local_index) {
                    *ty = new_ty;
                }
                if let Some(v) = value {
                    walk_expr(v, t);
                }
            }
            HirStmt::Expr(v) | HirStmt::Return(Some(v)) => walk_expr(v, t),
            HirStmt::Assign { target, value } => {
                walk_expr(target, t);
                walk_expr(value, t);
            }
            HirStmt::If { condition, then_block, else_block, .. } => {
                walk_expr(condition, t);
                walk_body(then_block, t);
                if let Some(e) = else_block {
                    walk_body(e, t);
                }
            }
            HirStmt::While { condition, body, .. } => {
                walk_expr(condition, t);
                walk_body(body, t);
            }
            HirStmt::For { iterable, body, .. } => {
                walk_expr(iterable, t);
                walk_body(body, t);
            }
            HirStmt::Loop { body, .. } | HirStmt::Defer { body } => walk_body(body, t),
            _ => {}
        }
    }
}

fn walk_expr(expr: &mut HirExpr, t: &Ctx) {
    match &mut expr.kind {
        HirExprKind::Local(i) => {
            if let Some(&ty) = t.locals.get(i) {
                expr.ty = ty;
            }
        }
        HirExprKind::Binary { left, right, .. } => {
            walk_expr(left, t);
            walk_expr(right, t);
        }
        HirExprKind::Unary { operand, .. }
        | HirExprKind::FieldAccess { receiver: operand, .. }
        | HirExprKind::Ref(operand)
        | HirExprKind::Deref(operand)
        | HirExprKind::Cast { expr: operand, .. } => walk_expr(operand, t),
        HirExprKind::Call { func, args } => {
            walk_expr(func, t);
            args.iter_mut().for_each(|a| walk_expr(a, t));
        }
        HirExprKind::MethodCall { receiver, args, .. } => {
            walk_expr(receiver, t);
            args.iter_mut().for_each(|a| walk_expr(a, t));
        }
        HirExprKind::Index { receiver, index } => {
            walk_expr(receiver, t);
            walk_expr(index, t);
        }
        HirExprKind::Array(items) => {
            items.iter_mut().for_each(|a| walk_expr(a, t));
            if let Some((elem, array)) = t.array_of {
                if !items.is_empty() && items.iter().all(|a| a.ty == elem) {
                    expr.ty = array;
                }
            }
        }
        HirExprKind::Tuple(items) | HirExprKind::VecLiteral(items) => {
            items.iter_mut().for_each(|a| walk_expr(a, t));
        }
        HirExprKind::StructInit { fields, .. } => fields.iter_mut().for_each(|a| walk_expr(a, t)),
        HirExprKind::If { condition, then_branch, else_branch } => {
            walk_expr(condition, t);
            walk_expr(then_branch, t);
            if let Some(e) = else_branch {
                walk_expr(e, t);
            }
        }
        HirExprKind::Block(body) | HirExprKind::UnsafeBlock { statements: body, .. } => walk_body(body, t),
        _ => {}
    }
}

/// What the walk rewrites: reads of retyped locals, and `[elem]` literals.
struct Ctx<'a> {
    locals: &'a HashMap<usize, TypeId>,
    array_of: Option<(TypeId, TypeId)>,
}

/// Caller side of an instantiated generic call: the single `val x = g(..)`
/// bindings in `calls` (local -> (specialization name, result array type))
/// call the specialization, and `x`, its `Let` and every read of it carry the
/// concrete result type. A discarded call statement is keyed
/// `generic_instantiate::DISCARD_BASE - n` and only calls the specialization.
pub(super) fn apply_call_instantiations(func: &mut HirFunction, calls: &HashMap<usize, (String, TypeId)>) {
    let nparams = func.params.len();
    let locals: HashMap<usize, TypeId> = calls
        .iter()
        .filter(|(&l, _)| l < usize::MAX / 2)
        .map(|(&l, (_, ty))| (l, *ty))
        .collect();
    for (&l, &ty) in &locals {
        if let Some(local) = l.checked_sub(nparams).and_then(|i| func.locals.get_mut(i)) {
            local.ty = ty;
        }
    }
    fn is_global_call(e: &HirExpr) -> bool {
        matches!(&e.kind, HirExprKind::Call { func, .. } if matches!(func.kind, HirExprKind::Global(_)))
    }
    fn retarget(value: &mut HirExpr, spec: &str, array: TypeId) {
        if let HirExprKind::Call { func, .. } = &mut value.kind {
            func.kind = HirExprKind::Global(spec.to_string());
            value.ty = array;
        }
    }
    fn rewrite(body: &mut [HirStmt], calls: &HashMap<usize, (String, TypeId)>, discards: &mut usize) {
        for stmt in body {
            match stmt {
                HirStmt::Let { local_index, ty, value: Some(value) } => {
                    if let Some((spec, array)) = calls.get(local_index) {
                        retarget(value, spec, *array);
                        *ty = *array;
                    }
                }
                HirStmt::Expr(value) if is_global_call(value) => {
                    let key = super::generic_instantiate::DISCARD_BASE - *discards;
                    *discards += 1;
                    if let Some((spec, array)) = calls.get(&key) {
                        retarget(value, spec, *array);
                    }
                }
                HirStmt::If { then_block, else_block, .. } => {
                    rewrite(then_block, calls, discards);
                    if let Some(e) = else_block {
                        rewrite(e, calls, discards);
                    }
                }
                HirStmt::While { body, .. }
                | HirStmt::For { body, .. }
                | HirStmt::Loop { body, .. }
                | HirStmt::Defer { body } => rewrite(body, calls, discards),
                _ => {}
            }
        }
    }
    rewrite(&mut func.body, calls, &mut 0);
    walk_body(&mut func.body, &Ctx { locals: &locals, array_of: None });
}
