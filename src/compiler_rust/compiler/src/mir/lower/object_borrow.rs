//! Object-parameter borrow summary (todo 611): which functions and methods
//! only BORROW a struct/class parameter, so a caller that built the instance
//! may still free it at block exit after lending it to them.
//!
//! The S1 object release (`array_move.rs` `obj_init_ok`) admits a local whose
//! every mention is a field access. This summary widens that by two mentions:
//!
//! * the local is the receiver of `p.m(..)`, a statically bound `T.m` whose
//!   `self` is borrowed;
//! * the local is argument `pos` of a direct call `f(.., p, ..)` whose
//!   parameter `pos` is borrowed;
//! * the local is argument `pos` of a method call `q.m(.., p, ..)` whose
//!   statically bound `Q.m` borrows parameter `pos + 1`.
//!
//! It also computes the class-factory summary (`compute_fresh_objects`):
//! functions whose every result is a fresh instance nothing else holds, so a
//! caller may release `val p = f(..)` like a literal.
//!
//! A parameter is borrowed when every mention of it in every co-compiled
//! definition of the function is the root of a field chain
//! (`local_escapes_except`, the site-J predicate), or is itself lent the same
//! way to a callee whose parameter is borrowed (greatest fixpoint, so
//! recursion is fine). Storing it anywhere, returning it, binding it to
//! another name, passing it to any other kind of call (indirect call, extern, generic or trait-typed parameter), taking its
//! address, casting it, or capturing it in a closure/generator/future/actor
//! is an escape.
//!
//! Lowering confirms each lend it relies on: a lent receiver must lower to
//! `MethodCallStatic` naming a borrowing method, a lent argument to the plain
//! `MirInst::Call` of a borrowing function (`MirLowerer::check_object_lend`).
//! The same check runs inside every summarized body for its borrowed
//! parameters, since the summary was computed from HIR before lowering chose
//! a dispatch.
//!
//! Bug: doc/08_tracking/bug/seed_jit_class_instance_never_freed_2026-12-01.md

use std::collections::{HashMap, HashSet};

use crate::hir::{HirExpr, HirExprKind, HirFunction, HirStmt, HirType, TypeId, TypeRegistry};

use super::array_move::{
    borrow_summary_def_ok, borrow_summary_name_ok, child_stmt_lists, expr_children, local_escapes_except,
    stmt_direct_exprs, EscapeExempt,
};

/// Method names that lowering or codegen may bind to a builtin (or to an
/// operator/protocol path) instead of the user body. A receiver lent to one
/// of these is an escape. Lowering verifies the rest anyway; this list keeps
/// that verification from ever having to refuse a program.
const RECEIVER_DENY: &[&str] = &[
    "len",
    "size",
    "count",
    "is_empty",
    "hash",
    "eq",
    "ne",
    "cmp",
    "lt",
    "le",
    "gt",
    "ge",
    "to_string",
    "str",
    "fmt",
    "display",
    "debug",
    "clone",
    "copy",
    "unwrap",
    "unwrap_err",
    "unwrap_or",
    "expect",
    "ok",
    "err",
    "is_some",
    "is_none",
    "is_ok",
    "is_err",
    "get",
    "has",
    "contains",
    "push",
    "append",
    "pop",
    "insert",
    "remove",
    "set",
    "clear",
    "keys",
    "values",
    "items",
    "iter",
    "next",
    "map",
    "filter",
    "bytes",
    "to_bytes",
    "ord",
    "codepoint",
    "code_point",
    "char_code_at",
    "free",
    "drop",
    "new",
    "init",
    "call",
];

/// A struct/class type whose literal lowers to one `rt_alloc` block and whose
/// methods are never specialized: not generic (template or instance), not
/// `#[snapshot]`. Returns the type's name.
pub(super) fn object_type_name(registry: &TypeRegistry, ty: TypeId) -> Option<&str> {
    if matches!(ty, TypeId::STRING | TypeId::I64 | TypeId::ANY) {
        return None;
    }
    match registry.get(ty) {
        Some(HirType::Struct {
            name,
            has_snapshot: false,
            is_generic_template: false,
            generic_params,
            type_bindings,
            ..
        }) if generic_params.is_empty() && type_bindings.is_empty() => Some(name.as_str()),
        _ => None,
    }
}

/// `T.m` key of a receiver call, when `m` may be summarized.
pub(super) fn receiver_method_key(registry: &TypeRegistry, ty: TypeId, method: &str) -> Option<String> {
    if RECEIVER_DENY.contains(&method) || method.contains(['.', ':', '$']) {
        return None;
    }
    object_type_name(registry, ty).map(|name| format!("{name}.{method}"))
}

/// (function or `T.m` name, position, argument count incl. `self`, type).
type Lend = (String, usize, usize, TypeId);

/// Every mention of parameter `p` (type `ty`) that is a receiver or a
/// direct-call argument at exactly `ty`: its node is exempted from the escape
/// walk and the lend is recorded for the fixpoint.
fn collect_lends(
    stmts: &[HirStmt],
    p: usize,
    ty: TypeId,
    registry: &TypeRegistry,
    ex: &mut EscapeExempt,
    out: &mut Vec<Lend>,
) {
    for stmt in stmts {
        // An assignment target is never a lend: a `p.m = v` property setter
        // kept as a `MethodCall` lowers through a by-name store.
        let target = match stmt {
            HirStmt::Assign { target, .. } => Some(target as *const HirExpr),
            _ => None,
        };
        for e in stmt_direct_exprs(stmt) {
            if Some(e as *const HirExpr) == target {
                continue;
            }
            collect_lends_expr(e, p, ty, registry, ex, out);
        }
        for list in child_stmt_lists(stmt) {
            collect_lends(list, p, ty, registry, ex, out);
        }
    }
}

fn collect_lends_expr(
    e: &HirExpr,
    p: usize,
    ty: TypeId,
    registry: &TypeRegistry,
    ex: &mut EscapeExempt,
    out: &mut Vec<Lend>,
) {
    match &e.kind {
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } => {
            if matches!(receiver.kind, HirExprKind::Local(idx) if idx == p) && receiver.ty == ty {
                if let Some(key) = receiver_method_key(registry, ty, method) {
                    ex.exprs.insert(&**receiver as *const HirExpr);
                    out.push((key, 0, args.len() + 1, ty));
                }
            }
            // A method argument `q.m(.., p, ..)`: position `pos + 1` of the
            // `Q.m` the receiver's static type binds (`self` is position 0).
            if let Some(key) = receiver_method_key(registry, receiver.ty, method) {
                for (pos, arg) in args.iter().enumerate() {
                    if matches!(arg.kind, HirExprKind::Local(idx) if idx == p) && arg.ty == ty {
                        ex.exprs.insert(arg as *const HirExpr);
                        out.push((key.clone(), pos + 1, args.len() + 1, ty));
                    }
                }
            }
        }
        HirExprKind::Call { func, args } => {
            if let HirExprKind::Global(name) = &func.kind {
                if borrow_summary_name_ok(name) {
                    for (pos, arg) in args.iter().enumerate() {
                        if matches!(arg.kind, HirExprKind::Local(idx) if idx == p) && arg.ty == ty {
                            ex.exprs.insert(arg as *const HirExpr);
                            out.push((name.clone(), pos, args.len(), ty));
                        }
                    }
                }
            }
        }
        _ => {}
    }
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            collect_lends(stmts, p, ty, registry, ex, out)
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for child in children {
                collect_lends_expr(child, p, ty, registry, ex, out);
            }
        }
    }
}

/// Names codegen may bind a call of `name` to instead of `name` itself: a
/// module-qualified spelling (`mod__name`) or a further-qualified method
/// (`mod.T.m`). `name` is summarized only when no other function has one.
struct QualifiedTails {
    mangled: HashSet<String>,
    dotted: HashSet<String>,
}

impl QualifiedTails {
    fn new(functions: &[HirFunction]) -> Self {
        let mut mangled = HashSet::new();
        let mut dotted = HashSet::new();
        for func in functions {
            let sanitized = func.name.replace('.', "_dot_");
            for (i, _) in sanitized.match_indices("__") {
                mangled.insert(sanitized[i + 2..].to_string());
            }
            for (i, _) in func.name.match_indices('.') {
                dotted.insert(func.name[i + 1..].to_string());
            }
        }
        QualifiedTails { mangled, dotted }
    }

    fn conflicts(&self, name: &str) -> bool {
        self.mangled.contains(&name.replace('.', "_dot_")) || (name.contains('.') && self.dotted.contains(name))
    }
}

/// Build the object-parameter summary (see the module doc). `excluded` is the
/// S2 exclusion (externs, function values, aliases, runtime spellings);
/// `method_static(type, method, explicit_args)` is lowering's own answer to
/// "does a receiver of this static type dispatch `method` statically".
pub(crate) fn compute_object_borrows(
    functions: &[HirFunction],
    registry: &TypeRegistry,
    excluded: &dyn Fn(&str) -> bool,
    method_static: &dyn Fn(&str, &str, usize) -> bool,
) -> HashMap<String, Vec<Option<TypeId>>> {
    let tails = QualifiedTails::new(functions);
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut summary: HashMap<String, Vec<Option<TypeId>>> = HashMap::new();
    let mut deps: HashMap<(String, usize), Vec<Lend>> = HashMap::new();
    for (name, defs) in &by_name {
        let method = match name.split_once('.') {
            Some((owner, method)) => {
                if owner.contains(['.', ':', '$']) || method.contains(['.', ':', '$']) || owner.is_empty() {
                    continue;
                }
                Some((owner, method))
            }
            None => {
                if !borrow_summary_name_ok(name) {
                    continue;
                }
                None
            }
        };
        if excluded(name) || tails.conflicts(name) {
            continue;
        }
        let first = defs[0];
        let mut params: Vec<Option<TypeId>> = first
            .params
            .iter()
            .map(|p| (!p.is_mutable() && object_type_name(registry, p.ty).is_some()).then_some(p.ty))
            .collect();
        if let Some((owner, method)) = method {
            // `self` first, of exactly the owner type; the receiver key must
            // be the one a caller computes, and lowering must bind it
            // statically.
            let self_ok = first
                .params
                .first()
                .is_some_and(|p| p.name == "self" && object_type_name(registry, p.ty) == Some(owner))
                && receiver_method_key(registry, first.params[0].ty, method).as_deref() == Some(*name)
                && method_static(owner, method, first.params.len() - 1);
            if !self_ok {
                continue;
            }
        }
        if params.iter().all(Option::is_none) {
            continue;
        }
        let mut name_deps: HashMap<usize, Vec<Lend>> = HashMap::new();
        for def in defs {
            // A body that runs transient-scope or session-heap reclamation
            // (`returned_struct_free::is_transient_scope_call`) is never
            // summarized, matching the release passes that skip such functions.
            if !borrow_summary_def_ok(def)
                || super::returned_struct_free::has_transient_scope_control(&def.body)
                || def.params.len() != params.len()
                || def
                    .params
                    .iter()
                    .zip(&params)
                    .any(|(p, want)| want.is_some_and(|t| p.ty != t))
            {
                params.iter_mut().for_each(|p| *p = None);
                break;
            }
            for (idx, slot) in params.iter_mut().enumerate() {
                let Some(ty) = *slot else { continue };
                let mut ex = EscapeExempt::default();
                let mut lends = Vec::new();
                collect_lends(&def.body, idx, ty, registry, &mut ex, &mut lends);
                if local_escapes_except(&def.body, idx, &ex) {
                    *slot = None;
                } else {
                    name_deps.entry(idx).or_default().extend(lends);
                }
            }
        }
        if params.iter().any(Option::is_some) {
            for (idx, lends) in name_deps {
                if params[idx].is_some() {
                    deps.insert((name.to_string(), idx), lends);
                }
            }
            summary.insert(name.to_string(), params);
        }
    }
    // Greatest fixpoint: a parameter lent to a parameter that is not (or no
    // longer) borrowed is dropped.
    loop {
        let dropped: Vec<(String, usize)> = deps
            .iter()
            .filter(|((name, idx), lends)| {
                summary.get(name).and_then(|p| p.get(*idx)).is_some_and(Option::is_some)
                    && lends
                        .iter()
                        .any(|(callee, pos, nargs, ty)| !borrows(&summary, callee, *pos, *nargs, *ty))
            })
            .map(|(key, _)| key.clone())
            .collect();
        if dropped.is_empty() {
            break;
        }
        for (name, idx) in dropped {
            if let Some(params) = summary.get_mut(&name) {
                params[idx] = None;
            }
        }
    }
    summary.retain(|_, params| params.iter().any(Option::is_some));
    summary
}

/// One definition's fresh-object result shape (see [`compute_fresh_objects`]).
pub(super) struct FreshObjectDef<'e> {
    /// Constructor literals and calls whose lowered register must be the
    /// fresh block itself (a `StructInit` dest, or the plain call of a fresh
    /// factory): every result leaf, and the `Let` initializer of every
    /// result local.
    pub checks: Vec<&'e HirExpr>,
    /// Factories this definition's results come from.
    pub calls: Vec<String>,
    /// Locals returned as a result. Each is bound once and otherwise only
    /// read through field chains or lent to a borrowing callee.
    pub result_locals: HashSet<usize>,
}

/// Every result of `def` is a block of type `ret` that nothing else holds:
/// a constructor literal, a call of a fresh factory (`calls`, settled by the
/// caller's fixpoint), or a local bound once to one of those whose other
/// mentions are field chains and lends to borrowing callees (`borrows`).
pub(super) fn fresh_object_def<'e>(
    def: &'e HirFunction,
    ret: TypeId,
    registry: &TypeRegistry,
    borrows: &dyn Fn(&str, usize, usize, TypeId) -> bool,
) -> Option<FreshObjectDef<'e>> {
    let leaves = super::array_move::return_leaves(&def.body)?;
    let nparams = def.params.len();
    let leaf_ptrs: HashSet<*const HirExpr> = leaves.iter().map(|l| *l as *const HirExpr).collect();
    let mut out = FreshObjectDef {
        checks: Vec::new(),
        calls: Vec::new(),
        result_locals: HashSet::new(),
    };
    // A fresh source: a literal of exactly `ret`, or a direct call by plain name.
    let source = |e: &'e HirExpr, out: &mut FreshObjectDef<'e>| -> bool {
        if e.ty != ret {
            return false;
        }
        match &e.kind {
            HirExprKind::StructInit { ty, .. } if *ty == ret => {}
            HirExprKind::Call { func, .. } => match &func.kind {
                HirExprKind::Global(name) if borrow_summary_name_ok(name) => out.calls.push(name.clone()),
                _ => return false,
            },
            _ => return false,
        }
        out.checks.push(e);
        true
    };
    for leaf in &leaves {
        match &leaf.kind {
            HirExprKind::Local(idx)
                if *idx >= nparams && leaf.ty == ret && def.locals.get(*idx - nparams).is_some_and(|l| l.ty == ret) =>
            {
                out.result_locals.insert(*idx);
            }
            _ => {
                if !source(leaf, &mut out) {
                    return None;
                }
            }
        }
    }
    for &idx in &out.result_locals.clone() {
        let stmt = super::returned_struct_free::find_let(&def.body, idx)?;
        let HirStmt::Let { value: Some(value), .. } = stmt else {
            return None;
        };
        if !source(value, &mut out) {
            return None;
        }
        let mut ex = EscapeExempt {
            exprs: leaf_ptrs.clone(),
            let_stmt: Some(stmt as *const HirStmt),
        };
        let mut lends = Vec::new();
        collect_lends(&def.body, idx, ret, registry, &mut ex, &mut lends);
        if lends.iter().any(|(callee, pos, nargs, ty)| !borrows(callee, *pos, *nargs, *ty))
            || local_escapes_except(&def.body, idx, &ex)
        {
            return None;
        }
    }
    Some(out)
}

/// Todo 611 (class factories): free functions whose every result is a fresh
/// class block of the recorded type, so a caller binding `val p = f(..)` is
/// its only holder and may release it like a literal. `eligible(ret)` is the
/// caller's type gate (classes only: value structs belong to
/// `returned_struct_free`); `excluded` the S2 exclusions plus `$dupN` names.
/// `borrows` is the finished object-parameter summary. Greatest fixpoint
/// over factory-to-factory results, so a recursive factory that bottoms out
/// in literals is admitted and one that returns anything held is not.
pub(crate) fn compute_fresh_objects(
    functions: &[HirFunction],
    registry: &TypeRegistry,
    excluded: &dyn Fn(&str) -> bool,
    eligible: &dyn Fn(TypeId) -> bool,
    borrows: &dyn Fn(&str, usize, usize, TypeId) -> bool,
) -> HashMap<String, TypeId> {
    let tails = QualifiedTails::new(functions);
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut fresh: HashMap<String, TypeId> = HashMap::new();
    let mut deps: HashMap<String, Vec<String>> = HashMap::new();
    'names: for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) || tails.conflicts(name) {
            continue;
        }
        let ret = defs[0].return_type;
        if object_type_name(registry, ret).is_none() || !eligible(ret) {
            continue;
        }
        let mut calls = Vec::new();
        for def in defs {
            if def.return_type != ret
                || !borrow_summary_def_ok(def)
                || super::returned_struct_free::has_transient_scope_control(&def.body)
            {
                continue 'names;
            }
            match fresh_object_def(def, ret, registry, borrows) {
                Some(shape) => calls.extend(shape.calls),
                None => continue 'names,
            }
        }
        fresh.insert(name.to_string(), ret);
        deps.insert(name.to_string(), calls);
    }
    loop {
        let dropped: Vec<String> = fresh
            .iter()
            .filter(|(name, ret)| deps[*name].iter().any(|callee| fresh.get(callee) != Some(*ret)))
            .map(|(name, _)| name.clone())
            .collect();
        if dropped.is_empty() {
            break;
        }
        for name in dropped {
            fresh.remove(&name);
        }
    }
    fresh
}

pub(super) fn borrows(
    summary: &HashMap<String, Vec<Option<TypeId>>>,
    name: &str,
    pos: usize,
    nargs: usize,
    ty: TypeId,
) -> bool {
    summary
        .get(name)
        .is_some_and(|params| params.len() == nargs && params.get(pos) == Some(&Some(ty)))
}

impl<'a> super::lowering_core::MirLowerer<'a> {
    /// A local whose lend this lowering must confirm: a struct/class local
    /// the block-end release proof admitted (`block_release_locals`), or a
    /// parameter the summary says this function only borrows.
    pub(super) fn lent_object_local(&self, e: &HirExpr) -> Option<usize> {
        let HirExprKind::Local(idx) = e.kind else {
            return None;
        };
        let registry = self.type_registry?;
        let released =
            self.array_move_sites.block_release_locals.contains(&idx) && object_type_name(registry, e.ty).is_some();
        let fresh_result = self.fresh_obj_result_locals.contains(&idx) && object_type_name(registry, e.ty).is_some();
        (released || fresh_result || self.borrowed_obj_params.contains(&idx)).then_some(idx)
    }

    /// Per-function setup for a summarized class factory (todo 611): re-derive
    /// its result shape from the tree actually lowered (it may be a rewritten
    /// clone of the summarized one) and arm the checks that every result
    /// source lowers to a fresh block and every lend of a result local
    /// reaches a borrowing body. A shape that no longer holds is a hard
    /// error: callers already release the result.
    pub(super) fn arm_fresh_object_checks(&mut self, func: &HirFunction) -> super::lowering_core::MirLowerResult<()> {
        self.fresh_obj_pending.clear();
        self.fresh_obj_result_locals.clear();
        let Some(ret) = self.borrow_summary.returns_fresh_object(&func.name) else {
            return Ok(());
        };
        let shape = match self.type_registry {
            Some(registry) if func.return_type == ret => {
                let summary = &self.borrow_summary;
                fresh_object_def(func, ret, registry, &|name, pos, nargs, ty| {
                    summary.object_param_borrows(name, pos, nargs, ty)
                })
                .map(|shape| {
                    let checks = shape.checks.iter().map(|e| *e as *const HirExpr as usize).collect::<HashSet<_>>();
                    (checks, shape.calls, shape.result_locals)
                })
            }
            _ => None,
        };
        let Some((checks, calls, result_locals)) = shape else {
            return Err(fresh_object_error(&func.name, "its body no longer has a fresh-result shape"));
        };
        if let Some(callee) = calls.iter().find(|c| self.borrow_summary.returns_fresh_object(c) != Some(ret)) {
            return Err(fresh_object_error(&func.name, &format!("its result comes from non-fresh `{callee}`")));
        }
        self.fresh_obj_pending = checks;
        self.fresh_obj_result_locals = result_locals;
        Ok(())
    }

    /// `expr` is a result source of the class factory being lowered: its
    /// register must be the `StructInit` just emitted, or the plain call of a
    /// fresh factory of the same type.
    pub(super) fn confirm_fresh_object_source(
        &mut self,
        expr: &HirExpr,
        reg: crate::mir::VReg,
    ) -> super::lowering_core::MirLowerResult<()> {
        let ok = match &expr.kind {
            HirExprKind::StructInit { .. } => self.with_func(|func, current_block| {
                func.block_mut(current_block).is_some_and(|block| {
                    matches!(block.instructions.last(), Some(crate::mir::MirInst::StructInit { dest, .. }) if *dest == reg)
                })
            })?,
            HirExprKind::Call { func, .. } => match &func.kind {
                HirExprKind::Global(name) => {
                    self.borrow_summary.returns_fresh_object(name) == Some(expr.ty)
                        && self.last_plain_call.as_ref().is_some_and(|(n, r)| n == name && *r == reg)
                }
                _ => false,
            },
            _ => false,
        };
        if !ok {
            let name = self.try_contract_ctx().map(|c| c.func_name.clone()).unwrap_or_default();
            return Err(fresh_object_error(&name, "a result did not lower to a fresh block"));
        }
        self.fresh_obj_pending.remove(&(expr as *const HirExpr as usize));
        Ok(())
    }

    /// End of a summarized factory: every result source was confirmed.
    pub(super) fn finish_fresh_object_checks(&mut self, name: &str) -> super::lowering_core::MirLowerResult<()> {
        self.fresh_obj_result_locals.clear();
        if self.fresh_obj_pending.is_empty() {
            return Ok(());
        }
        self.fresh_obj_pending.clear();
        Err(fresh_object_error(name, "a result source was never lowered"))
    }
}

fn fresh_object_error(name: &str, why: &str) -> super::lowering_core::MirLowerError {
    super::lowering_core::MirLowerError::Unsupported(format!(
        "internal: class factory `{name}` was summarized as returning a fresh instance (todo 611), but {why}"
    ))
}

impl<'a> super::lowering_core::MirLowerer<'a> {

    /// Fail closed when a lend the release proof relied on did not lower to a
    /// body the summary analysed. `lent` lists (position, type) of the lent
    /// locals; `plain` is the recorded (target, result) of the call that was
    /// expected to carry them.
    pub(super) fn check_object_lend(
        &self,
        what: &str,
        plain: Option<&(String, crate::mir::VReg)>,
        result: crate::mir::VReg,
        nargs: usize,
        lent: &[(usize, TypeId)],
    ) -> super::lowering_core::MirLowerResult<()> {
        let ok = plain.is_some_and(|(name, reg)| {
            *reg == result
                && lent
                    .iter()
                    .all(|(pos, ty)| self.borrow_summary.object_param_borrows(name, *pos, nargs, *ty))
        });
        if ok {
            Ok(())
        } else {
            Err(super::lowering_core::MirLowerError::Unsupported(format!(
                "internal: {what} in `{}` lends a struct/class local that the object release proof (todo 611) assumed \
                 borrowed, but it did not lower to a summarized body (lowered as {:?})",
                self.try_contract_ctx().map(|c| c.func_name.as_str()).unwrap_or("?"),
                plain.map(|(name, _)| name.as_str())
            )))
        }
    }
}
