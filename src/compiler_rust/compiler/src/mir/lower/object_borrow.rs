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
//!   parameter `pos` is borrowed.
//!
//! A parameter is borrowed when every mention of it in every co-compiled
//! definition of the function is the root of a field chain
//! (`local_escapes_except`, the site-J predicate), or is itself lent the same
//! way to a callee whose parameter is borrowed (greatest fixpoint, so
//! recursion is fine). Storing it anywhere, returning it, binding it to
//! another name, passing it to any other kind of call (method argument,
//! indirect call, extern, generic or trait-typed parameter), taking its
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
        } if matches!(receiver.kind, HirExprKind::Local(idx) if idx == p) && receiver.ty == ty => {
            if let Some(key) = receiver_method_key(registry, ty, method) {
                ex.exprs.insert(&**receiver as *const HirExpr);
                out.push((key, 0, args.len() + 1, ty));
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
        (released || self.borrowed_obj_params.contains(&idx)).then_some(idx)
    }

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
