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
///
/// `clear` is not listed (todo 611, Fix 6): a receiver of a known class type
/// lowers to the qualified `T.clear`, which codegen resolves to the compiled
/// user function; the `rt_clear` name tables serve bare (erased-receiver)
/// names and names with no compiled function. A key is only ever looked up
/// for a `T.clear` the program defines, and `check_object_lend` still
/// requires the `MethodCallStatic` of that name. Pinned by
/// `engine_shape_release_tests` and `jit_engine_shape_object_release_spec`.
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

/// Shape of a factory name the fresh-object summary may hold: a plain
/// function, or `T.m` (a static or instance method of object type `T`).
/// `m` must not be a name lowering or codegen may bind to a builtin
/// (`RECEIVER_DENY`), nor one of the suffix-matched conversion/trim
/// intrinsics of `codegen/instr/body.rs`.
pub(super) fn fresh_factory_name_ok(name: &str) -> bool {
    match name.split_once('.') {
        None => borrow_summary_name_ok(name),
        Some((owner, method)) => {
            !owner.is_empty()
                && !method.is_empty()
                && !owner.contains(['.', ':', '$'])
                && !method.contains(['.', ':', '$'])
                && !RECEIVER_DENY.contains(&method)
                && !method.starts_with("to_")
                && !matches!(
                    method,
                    "trim" | "trim_start" | "trim_end" | "appended" | "prepended" | "unwrap_or_else" | "then"
                )
        }
    }
}

/// `T.m` key of a method-factory call `recv.m(..)` whose result the summary
/// may know as fresh (todo 611).
pub(super) fn method_factory_key(registry: &TypeRegistry, e: &HirExpr) -> Option<String> {
    let HirExprKind::MethodCall { receiver, method, .. } = &e.kind else {
        return None;
    };
    receiver_method_key(registry, receiver.ty, method).filter(|key| fresh_factory_name_ok(key))
}

/// (function or `T.m` name, position, argument count incl. `self`, type).
pub(super) type Lend = (String, usize, usize, TypeId);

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
pub(super) struct QualifiedTails {
    mangled: HashSet<String>,
    dotted: HashSet<String>,
}

impl QualifiedTails {
    pub(super) fn new(functions: &[HirFunction]) -> Self {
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

    pub(super) fn conflicts(&self, name: &str) -> bool {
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
    class_handle: &dyn Fn(TypeId) -> bool,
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
        // A `mut` parameter aliases by contract and is never summarized,
        // except the `self` of a `me` method on a class handle: the handle
        // is passed as is (no copy in, no write back), and reassigning,
        // binding, storing or returning `self` is an escape like any other.
        let mut params: Vec<Option<TypeId>> = first
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let me_self = i == 0 && p.name == "self" && method.is_some() && class_handle(p.ty);
                ((!p.is_mutable() || me_self) && object_type_name(registry, p.ty).is_some()).then_some(p.ty)
            })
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
                    .enumerate()
                    .any(|(i, (p, want))| {
                        want.is_some_and(|t| {
                            p.ty != t || (p.is_mutable() && !(i == 0 && p.name == "self" && method.is_some()))
                        })
                    })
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
                HirExprKind::Global(name) if fresh_factory_name_ok(name) => out.calls.push(name.clone()),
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
    method_static: &dyn Fn(&str, &str, usize) -> bool,
) -> HashMap<String, TypeId> {
    let tails = QualifiedTails::new(functions);
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut fresh: HashMap<String, TypeId> = HashMap::new();
    let mut deps: HashMap<String, Vec<String>> = HashMap::new();
    'names: for (name, defs) in &by_name {
        if !fresh_factory_name_ok(name) || excluded(name) || tails.conflicts(name) {
            continue;
        }
        let ret = defs[0].return_type;
        if object_type_name(registry, ret).is_none() || !eligible(ret) {
            continue;
        }
        // `T.m` (static or method factory): `T` names an object type. An
        // instance method takes `self` of exactly `T`, is keyed the way a
        // caller keys its receiver, and is bound statically by lowering (no
        // trait vtable). Every definition agrees on having `self`.
        if let Some((owner, method)) = name.split_once('.') {
            if !registry.lookup(owner).is_some_and(|ty| object_type_name(registry, ty) == Some(owner)) {
                continue;
            }
            let has_self = |def: &HirFunction| def.params.first().is_some_and(|p| p.name == "self");
            let instance = has_self(defs[0]);
            for def in defs {
                if has_self(def) != instance {
                    continue 'names;
                }
                if instance {
                    let self_ty = def.params[0].ty;
                    if object_type_name(registry, self_ty) != Some(owner)
                        || receiver_method_key(registry, self_ty, method).as_deref() != Some(*name)
                        || !method_static(owner, method, def.params.len() - 1)
                    {
                        continue 'names;
                    }
                }
            }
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
        self.fresh_obj_owned.clear();
        self.fresh_obj_result_locals.clear();
        self.fresh_obj_owned.clear();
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
        // Owned fields (todo 611): the tree actually lowered must still
        // account for every field the summary promised to callers.
        let promised = self.borrow_summary.fresh_object_owned_fields(&func.name).to_vec();
        if !promised.is_empty() {
            let still = self.type_registry.is_some_and(|registry| {
                let g = OwnedFieldGates {
                    registry,
                    class_ok: &|ty| self.owned_field_class_ok(registry, ty),
                };
                factory_owned_leaves(func, ret, &g, &self.borrow_summary).is_some_and(|leaves| {
                    leaves.iter().all(|leaf| {
                        let mut fields = match &leaf.source {
                            OwnedSource::Literal(fields) => fields.clone(),
                            OwnedSource::Factory(callee) => {
                                self.borrow_summary.fresh_object_owned_fields(callee).to_vec()
                            }
                        };
                        fields.retain(|f| !leaf.dirty.contains(&f.index));
                        meet_owned(&promised, &fields) == promised
                    })
                })
            });
            if !still {
                return Err(fresh_object_error(&func.name, "its body no longer fills the summarized owned fields"));
            }
        }
        self.fresh_obj_owned = promised;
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
        // Owned fields (todo 611): a literal result source must have stored
        // every promised field value raw, exactly as the caller will free it.
        if !self.fresh_obj_owned.is_empty() && matches!(expr.kind, HirExprKind::StructInit { .. }) {
            let promised = self.fresh_obj_owned.clone();
            if self.confirm_owned_fields(&promised, reg) != promised {
                let name = self.try_contract_ctx().map(|c| c.func_name.clone()).unwrap_or_default();
                return Err(fresh_object_error(&name, "a summarized owned field was not stored raw"));
            }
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

impl<'a> super::lowering_core::MirLowerer<'a> {
    /// The `class_ok` gate of the owned-field plans: a class handle (never a
    /// value struct, copied on store) with no `@inject` constructor.
    pub(super) fn owned_field_class_ok(&self, registry: &TypeRegistry, ty: TypeId) -> bool {
        registry.get_type_name(ty).is_some_and(|name| {
            self.type_value_kinds.get(name) != Some(&true)
                && !self.inject_functions.contains_key(&format!("{name}.new"))
        })
    }

    /// Todo 611 (field-keep summary): callers free a field value of an
    /// instance they lent to this function unless the summary lists the
    /// field as dirty. Re-derive the body's own uses from the tree actually
    /// lowered (after `receiver_field_rewrite`); a held or replaced field
    /// the summary does not list is a hard error, never a wrong free.
    pub(super) fn check_field_keep_summary(&self, func: &HirFunction) -> super::lowering_core::MirLowerResult<()> {
        let (Some(registry), Some(params)) =
            (self.type_registry, self.borrow_summary.object_params_of(&func.name))
        else {
            return Ok(());
        };
        let g = OwnedFieldGates {
            registry,
            class_ok: &|ty| self.owned_field_class_ok(registry, ty),
        };
        let nargs = params.len();
        for (idx, slot) in params.iter().enumerate() {
            let Some(ty) = *slot else { continue };
            let Some(listed) = self.borrow_summary.object_param_field_dirty(&func.name, idx, nargs, ty) else {
                continue;
            };
            let ok = func.params.get(idx).is_some_and(|p| p.ty == ty)
                && param_field_uses(func, idx, ty, &g)
                    .dirty(&|name, pos, nargs, ty| self.borrow_summary.object_param_field_dirty(name, pos, nargs, ty))
                    .is_some_and(|dirty| dirty.is_subset(listed));
            if !ok {
                return Err(super::lowering_core::MirLowerError::Unsupported(format!(
                    "internal: `{}` was summarized as keeping the field values of parameter {idx} (todo 611), but \
                     the lowered body holds or replaces one the summary does not list",
                    func.name
                )));
            }
        }
        Ok(())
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
    /// Todo 878: the element type of a scalar-array local the block-end
    /// release proof admitted (`block_release_locals`).
    pub(super) fn released_array_local_elem(&self, e: &HirExpr) -> Option<TypeId> {
        let HirExprKind::Local(idx) = e.kind else {
            return None;
        };
        if !self.block_array_release || !self.array_move_sites.block_release_locals.contains(&idx) {
            return None;
        }
        self.type_registry?.get_array_element(e.ty)
    }

    /// Todo 878: a released array local passed to `recv.m(..)` was admitted
    /// as a lend to the statically bound `T.m` (`array_move::BorrowSummary`
    /// `method_params`). The call must have lowered to exactly that
    /// `MethodCallStatic`; anything else (trait or dict dispatch, a builtin)
    /// is a hard error, because the release is already planned. The one
    /// builtin admitted is the source of an array receiver's `write_span`
    /// (`ReleaseScan::span_source_lend`): the call must be the unbound
    /// `Array.write_span` that codegen maps to `rt_array_write_span`.
    pub(super) fn check_array_method_lend(
        &self,
        method: &str,
        plain: Option<&(String, crate::mir::VReg)>,
        result: crate::mir::VReg,
        nargs: usize,
        lent: &[(usize, TypeId)],
    ) -> super::lowering_core::MirLowerResult<()> {
        let span_source = method == "write_span"
            && nargs == 5
            && self.borrow_summary.span_source_lend()
            && lent.iter().all(|(pos, _)| *pos == 1)
            && plain.is_some_and(|(name, reg)| {
                *reg == result && name == "Array.write_span" && !self.function_param_types.contains_key(name)
            });
        let ok = span_source || plain.is_some_and(|(name, reg)| {
            *reg == result
                && lent
                    .iter()
                    .all(|(pos, elem)| self.borrow_summary.method_param_borrows(name, *pos, nargs, *elem))
        });
        if ok {
            Ok(())
        } else {
            Err(super::lowering_core::MirLowerError::Unsupported(format!(
                "internal: method call `.{method}` in `{}` lends an array local that the release proof (todo 878) \
                 assumed borrowed, but it did not lower to a summarized body (lowered as {:?})",
                self.try_contract_ctx().map(|c| c.func_name.as_str()).unwrap_or("?"),
                plain.map(|(name, _)| name.as_str())
            )))
        }
    }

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

/// Todo 611: per-function plan for UNBOUND class temporaries. A temporary is
/// a class literal (`Pt(x: 1, y: 2)`) or a fresh-factory call (`make_pt(i)`,
/// `returns_fresh_object`) that no name binds. When its direct consumer is
///
/// * a field read `T(..).f`,
/// * a borrowing receiver `T(..).m(..)` (statically bound `T.m` borrows
///   `self`),
/// * a borrowing argument `f(.., T(..), ..)` / `q.m(.., T(..), ..)`,
///
/// nothing can hold the block after that consumer returns, so lowering frees
/// it right there. A discarded factory call statement is freed at once.
/// The release is from the REGISTER the temporary lowered to, never from a
/// slot, so no stale slot can be freed on a path that skipped it.
///
/// Lowering confirms everything again (`record_temp_object`,
/// `release_temp_objects`): the temporary's register must be the
/// `StructInit` just emitted or the plain call of the fresh factory, and it
/// must reach the consumer's emitted instruction (`FieldGet` object, or a
/// `Call`/`MethodCallStatic` operand at a borrowed position of the summarized
/// body). The position is read from the emitted instruction, not the HIR
/// argument order. Anything unconfirmed is simply not freed (a leak, never a
/// wrong free).
#[derive(Debug, Default, Clone)]
pub(crate) struct TempObjectReleases {
    /// Temporary expressions (by address) whose register lowering records.
    pub sources: HashSet<usize>,
    /// Consumer expression (by address) -> its temporaries (address, type).
    pub consumers: HashMap<usize, Vec<(usize, TypeId)>>,
    /// Discarded fresh-factory call statements (by address).
    pub discarded_calls: HashSet<usize>,
}

/// Build the temporaries plan for the exact tree that is lowered (addresses
/// are the keys). `eligible(ty)` is the class gate of `compute_fresh_objects`.
/// A function that suspends or runs transient-scope reclamation gets none.
/// Lambda, generator, future and actor bodies and `defer` bodies are not
/// walked. Statements spliced directly into a list that opens an inlined
/// sspec example (#13451) are not walked either; their nested lists are.
pub(crate) fn compute_temp_object_releases(
    func: &HirFunction,
    registry: &TypeRegistry,
    summary: &super::array_move::BorrowSummary,
    eligible: &dyn Fn(TypeId) -> bool,
) -> TempObjectReleases {
    let mut plan = TempObjectReleases::default();
    if func.has_suspension || super::returned_struct_free::has_transient_scope_control(&func.body) {
        return plan;
    }
    let fresh: HashMap<String, TypeId> = summary
        .fresh_objects()
        .iter()
        .filter(|(_, ty)| object_type_name(registry, **ty).is_some() && eligible(**ty))
        .map(|(n, ty)| (n.clone(), *ty))
        .collect();
    if !fresh.is_empty() {
        super::returned_struct_free::collect_discarded_calls(
            &func.body,
            func.return_type == TypeId::VOID,
            &|e| super::returned_struct_free::fresh_call_name(e, &fresh).is_some(),
            &mut plan.discarded_calls,
        );
    }
    let mut walk = TempWalk {
        registry,
        summary,
        eligible,
        plan,
    };
    walk.list(&func.body);
    walk.plan
}

struct TempWalk<'x> {
    registry: &'x TypeRegistry,
    summary: &'x super::array_move::BorrowSummary,
    eligible: &'x dyn Fn(TypeId) -> bool,
    plan: TempObjectReleases,
}

impl TempWalk<'_> {
    fn list(&mut self, stmts: &[HirStmt]) {
        let denied = stmts.iter().any(super::array_move::is_bdd_example_start);
        for stmt in stmts {
            if denied {
                self.plan.discarded_calls.remove(&(stmt as *const HirStmt as usize));
            }
            let collect = !denied;
            match stmt {
                HirStmt::Let { value: Some(v), .. } => self.expr(v, collect, true),
                // The target is a place, never a consumer.
                HirStmt::Assign { value, .. } => self.expr(value, collect, true),
                HirStmt::Expr(e) | HirStmt::Return(Some(e)) => self.expr(e, collect, true),
                HirStmt::If {
                    condition,
                    then_block,
                    else_block,
                    ..
                } => {
                    self.expr(condition, collect, true);
                    self.list(then_block);
                    if let Some(b) = else_block {
                        self.list(b);
                    }
                }
                HirStmt::While { condition, body, .. } => {
                    self.expr(condition, collect, true);
                    self.list(body);
                }
                HirStmt::For { iterable, body, .. } => {
                    self.expr(iterable, collect, true);
                    self.list(body);
                }
                HirStmt::Loop { body, .. } => self.list(body),
                _ => {}
            }
        }
    }

    /// `register` is false for the direct operand of `&`/pointer creation:
    /// an address into a temporary's block must not outlive it.
    fn expr(&mut self, e: &HirExpr, collect: bool, register: bool) {
        match &e.kind {
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => return,
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                self.list(stmts);
                return;
            }
            HirExprKind::Ref(inner) | HirExprKind::PointerNew { value: inner, .. } => {
                self.expr(inner, collect, false);
                return;
            }
            _ => {}
        }
        if collect && register {
            self.register(e);
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        for child in children {
            self.expr(child, collect, true);
        }
    }

    fn is_temp(&self, e: &HirExpr) -> bool {
        object_type_name(self.registry, e.ty).is_some()
            && (self.eligible)(e.ty)
            && match &e.kind {
                HirExprKind::StructInit { ty, .. } => *ty == e.ty,
                HirExprKind::Call { func, .. } => matches!(
                    &func.kind,
                    HirExprKind::Global(name) if self.summary.returns_fresh_object(name) == Some(e.ty)
                ),
                _ => false,
            }
    }

    fn register(&mut self, e: &HirExpr) {
        let mut temps: Vec<(usize, TypeId)> = Vec::new();
        let addr = |t: &HirExpr| t as *const HirExpr as usize;
        match &e.kind {
            HirExprKind::FieldAccess { receiver, .. } => {
                if self.is_temp(receiver) {
                    temps.push((addr(receiver), receiver.ty));
                }
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                let nargs = args.len() + 1;
                if let Some(key) = receiver_method_key(self.registry, receiver.ty, method) {
                    if self.is_temp(receiver) && self.summary.object_param_borrows(&key, 0, nargs, receiver.ty) {
                        temps.push((addr(receiver), receiver.ty));
                    }
                    for (pos, a) in args.iter().enumerate() {
                        if self.is_temp(a) && self.summary.object_param_borrows(&key, pos + 1, nargs, a.ty) {
                            temps.push((addr(a), a.ty));
                        }
                    }
                }
            }
            HirExprKind::Call { func, args } => {
                if let HirExprKind::Global(name) = &func.kind {
                    for (pos, a) in args.iter().enumerate() {
                        if self.is_temp(a) && self.summary.object_param_borrows(name, pos, args.len(), a.ty) {
                            temps.push((addr(a), a.ty));
                        }
                    }
                }
            }
            _ => {}
        }
        if !temps.is_empty() {
            self.plan.sources.extend(temps.iter().map(|(t, _)| *t));
            self.plan.consumers.insert(addr(e), temps);
        }
    }
}

impl<'a> super::lowering_core::MirLowerer<'a> {
    /// A temporary of the plan just lowered to `reg`: record it only when
    /// `reg` is the `StructInit` just emitted or the plain call of the fresh
    /// factory. A second lowering of the same node before its consumer
    /// confirmed it poisons the entry (never freed).
    pub(super) fn record_temp_object(
        &mut self,
        expr: &HirExpr,
        reg: crate::mir::VReg,
    ) -> super::lowering_core::MirLowerResult<()> {
        let fresh = match &expr.kind {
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
        let key = expr as *const HirExpr as usize;
        let slot = if fresh && !self.temp_object_regs.contains_key(&key) && self.block_array_release {
            // Todo 1149: ownership is decided now; a later operand of the
            // consumer may end the transient scope that owns the block.
            Some((reg, self.emit_object_unscoped_answer(reg)?))
        } else {
            None
        };
        self.temp_object_regs.insert(key, slot);
        Ok(())
    }

    /// The consumer `expr` lowered to `result`. Free each of its recorded
    /// temporaries whose register reaches the emitted consuming instruction
    /// at a borrowed position. `plain` is the (target, result) recorded by
    /// the plain call/method arm for a call consumer.
    pub(super) fn release_temp_objects(
        &mut self,
        expr: &HirExpr,
        result: crate::mir::VReg,
        plain: Option<&(String, crate::mir::VReg)>,
    ) -> super::lowering_core::MirLowerResult<()> {
        let Some(temps) = self.temp_object_releases.consumers.get(&(expr as *const HirExpr as usize)).cloned() else {
            return Ok(());
        };
        let regs: Vec<(crate::mir::VReg, crate::mir::VReg, TypeId)> = temps
            .iter()
            .filter_map(|(t, ty)| {
                self.temp_object_regs
                    .remove(t)
                    .flatten()
                    .map(|(reg, flag)| (reg, flag, *ty))
            })
            .collect();
        if regs.is_empty() || !self.block_array_release {
            return Ok(());
        }
        // The plain arm must have produced exactly this result.
        let callee = match &expr.kind {
            HirExprKind::FieldAccess { .. } => None,
            HirExprKind::Call { .. } | HirExprKind::MethodCall { .. } => match plain {
                Some((name, r)) if *r == result => Some(name.clone()),
                _ => return Ok(()),
            },
            _ => return Ok(()),
        };
        // Operands of the instruction that defined `result`, with the
        // position each holds in the summarized signature (`self` at 0).
        let operands = self.with_func(|func, _| {
            func.blocks.iter().flat_map(|b| &b.instructions).find_map(|inst| match inst {
                crate::mir::MirInst::FieldGet { dest, object, .. } if *dest == result => Some(vec![(*object, 0usize)]),
                crate::mir::MirInst::Call {
                    dest: Some(dest),
                    target,
                    args,
                } if *dest == result && callee.as_deref() == Some(target.name()) => {
                    Some(args.iter().enumerate().map(|(i, a)| (*a, i)).collect())
                }
                crate::mir::MirInst::MethodCallStatic {
                    dest: Some(dest),
                    receiver,
                    func_name,
                    args,
                } if *dest == result && callee.as_deref() == Some(func_name.as_str()) => Some(
                    std::iter::once((*receiver, 0usize))
                        .chain(args.iter().enumerate().map(|(i, a)| (*a, i + 1)))
                        .collect(),
                ),
                _ => None,
            })
        })?;
        let Some(operands) = operands else {
            return Ok(());
        };
        let nargs = operands.len();
        let field_read = callee.is_none();
        for (reg, flag, ty) in regs {
            let positions: Vec<usize> = operands.iter().filter(|(r, _)| *r == reg).map(|(_, p)| *p).collect();
            let borrowed = !positions.is_empty()
                && (field_read
                    || positions.iter().all(|p| {
                        callee
                            .as_deref()
                            .is_some_and(|name| self.borrow_summary.object_param_borrows(name, *p, nargs, ty))
                    }));
            if borrowed {
                self.emit_object_release_reg_if_unscoped(reg, flag)?;
            }
        }
        Ok(())
    }

    /// A discarded fresh-factory call statement (`make_pt(i)` alone): its
    /// result is the only reference to the block.
    pub(super) fn release_discarded_temp_object(
        &mut self,
        stmt: &HirStmt,
        expr: &HirExpr,
        reg: crate::mir::VReg,
    ) -> super::lowering_core::MirLowerResult<bool> {
        if !self.block_array_release
            || !self
                .temp_object_releases
                .discarded_calls
                .contains(&(stmt as *const HirStmt as usize))
        {
            return Ok(false);
        }
        let HirExprKind::Call { func, .. } = &expr.kind else {
            return Ok(false);
        };
        let HirExprKind::Global(name) = &func.kind else {
            return Ok(false);
        };
        if self.borrow_summary.returns_fresh_object(name) != Some(expr.ty)
            || !self.last_plain_call.as_ref().is_some_and(|(n, r)| n == name && *r == reg)
        {
            return Ok(false);
        }
        self.emit_object_release_reg(reg)?;
        Ok(true)
    }

    /// [`Self::emit_object_release_reg`] only when `flag`, the
    /// `rt_object_unscoped` answer taken right after `reg` was made, permits release
    /// (todo 1149): a scope end between creation and release already freed
    /// a scoped block. Lowering continues in the join block.
    pub(super) fn emit_object_release_reg_if_unscoped(
        &mut self,
        reg: crate::mir::VReg,
        flag: crate::mir::VReg,
    ) -> super::lowering_core::MirLowerResult<()> {
        self.emit_release_if_owner_live(flag, |lowerer| lowerer.emit_object_release_reg(reg))
    }

    pub(super) fn emit_release_if_owner_live(
        &mut self,
        flag: crate::mir::VReg,
        release: impl FnOnce(&mut Self) -> super::lowering_core::MirLowerResult<()>,
    ) -> super::lowering_core::MirLowerResult<()> {
        let (release_block, join) = self.with_func(|func, current_block| {
            let (one, unscoped) = (func.new_vreg(), func.new_vreg());
            let ok = func.new_vreg();
            let release_block = func.new_block();
            let join = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(crate::mir::MirInst::Call {
                dest: Some(ok),
                target: crate::mir::CallTarget::from_name("rt_object_release_ok"),
                args: vec![flag],
            });
            block
                .instructions
                .push(crate::mir::MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(crate::mir::MirInst::BinOp {
                dest: unscoped,
                op: crate::hir::BinOp::Eq,
                left: ok,
                right: one,
            });
            block.terminator = crate::mir::Terminator::Branch {
                cond: unscoped,
                then_block: release_block,
                else_block: join,
            };
            (release_block, join)
        })?;
        self.set_current_block(release_block)?;
        release(self)?;
        self.finalize_block_jump(join)?;
        self.set_current_block(join)
    }

    /// Free the `rt_alloc` block of a class handle held in `reg` (tagged
    /// with bit 0, `compile_struct_init`): untag and `rt_free`, the same
    /// sequence as the block-end release of a local.
    pub(super) fn emit_object_release_reg(&mut self, reg: crate::mir::VReg) -> super::lowering_core::MirLowerResult<()> {
        self.with_func(|func, current_block| {
            let mask = func.new_vreg();
            let base = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(crate::mir::MirInst::ConstInt {
                dest: mask,
                value: !0x7i64,
            });
            block.instructions.push(crate::mir::MirInst::BinOp {
                dest: base,
                op: crate::hir::BinOp::BitAnd,
                left: reg,
                right: mask,
            });
            block.instructions.push(crate::mir::MirInst::Call {
                dest: None,
                target: crate::mir::CallTarget::from_name("rt_free"),
                args: vec![base],
            });
        })
    }
}

/// Todo 611 (heap fields): what a freed instance's field value is, and so
/// how it is released with the block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum OwnedKind {
    /// A scalar-element array literal: `rt_array_free`.
    Array,
    /// A fresh string (`is_fresh_string_expr`): `Drop`.
    Str,
    /// A nested class literal: its own owned fields, then `rt_free`.
    Object(Vec<OwnedField>),
    /// A nested value-struct literal built in place
    /// (`array_move::Analysis::inline_owned`): its own owned fields only;
    /// the shell is never freed.
    Inline(Vec<OwnedField>),
}

/// One field of a constructor literal whose value that literal created.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OwnedField {
    pub index: usize,
    pub ty: TypeId,
    pub kind: OwnedKind,
}

pub(super) struct OwnedFieldGates<'x> {
    pub registry: &'x TypeRegistry,
    /// A class whose literal is one `rt_alloc` block stored by handle: not a
    /// value struct (copied on store) and no `@inject` constructor.
    pub class_ok: &'x dyn Fn(TypeId) -> bool,
}

impl OwnedFieldGates<'_> {
    fn scalar_array(&self, ty: TypeId) -> bool {
        matches!(self.registry.get(ty), Some(HirType::Array { element, .. })
            if super::array_move::is_release_scalar(*element))
    }

    fn same_scalar_array(&self, a: TypeId, b: TypeId) -> bool {
        match (self.registry.get(a), self.registry.get(b)) {
            (Some(HirType::Array { element: ea, .. }), Some(HirType::Array { element: eb, .. })) => {
                ea == eb && super::array_move::is_release_scalar(*ea)
            }
            _ => false,
        }
    }

    fn fields_of(&self, ty: TypeId) -> Option<&[(String, TypeId)]> {
        object_type_name(self.registry, ty)?;
        match self.registry.get(ty) {
            Some(HirType::Struct { fields, .. }) => Some(fields.as_slice()),
            _ => None,
        }
    }
}

/// Fields of the constructor literal `value` whose initializer is itself a
/// fresh value of exactly the declared field type: a scalar array literal, a
/// fresh string, or a nested class literal (recursively). A local, parameter,
/// global, place, call result or plain string literal is never owned: the
/// literal shares it.
pub(super) fn owned_literal_fields(value: &HirExpr, g: &OwnedFieldGates<'_>) -> Vec<OwnedField> {
    let HirExprKind::StructInit { ty, fields } = &value.kind else {
        return Vec::new();
    };
    let Some(decl) = g.fields_of(*ty).filter(|decl| *ty == value.ty && decl.len() == fields.len()) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (index, (arg, (_, field_ty))) in fields.iter().zip(decl).enumerate() {
        // A literal `[a, b, c]` is typed `[T; 3]` where the field declares
        // `[T]`: the same runtime array, so only the element must agree.
        if arg.ty != *field_ty && !g.same_scalar_array(arg.ty, *field_ty) {
            continue;
        }
        let kind = if *field_ty == TypeId::STRING {
            super::array_move::is_fresh_string_expr(arg).then_some(OwnedKind::Str)
        } else if g.scalar_array(*field_ty) {
            match &arg.kind {
                HirExprKind::Array(items) => items.iter().all(|it| super::array_move::is_release_scalar(it.ty)),
                HirExprKind::ArrayRepeat { value: item, .. } => super::array_move::is_release_scalar(item.ty),
                _ => false,
            }
            .then_some(OwnedKind::Array)
        } else if g.fields_of(*field_ty).is_some()
            && (g.class_ok)(*field_ty)
            && matches!(&arg.kind, HirExprKind::StructInit { ty, .. } if ty == field_ty)
        {
            Some(OwnedKind::Object(owned_literal_fields(arg, g)))
        } else {
            None
        };
        if let Some(kind) = kind {
            out.push(OwnedField {
                index,
                ty: *field_ty,
                kind,
            });
        }
    }
    out
}

/// Todo 611 (heap fields): the field values a released object local owns.
///
/// `idx` is a `block_release_locals` member of type `ty` with `mentions`
/// mentions in `body`. Its fields are owned only when
///
/// * its `Let` binds a constructor literal (`owned_literal_fields`), or the
///   result of a fresh factory with an owned-field summary
///   (`compute_fresh_owned`);
/// * every mention is the root of a field chain typed as declared, or a
///   lend to a borrowing callee with a field-keep summary
///   (`compute_field_dirty`): the local is never bound, stored or returned
///   whole;
/// * a chain that yields a non-scalar is consumed in place: the base of a
///   scalar index read or write on a scalar array, or the receiver of
///   `len` / `char_count` / `byte_len` on a scalar array or a string. Any
///   other non-scalar chain (bound, stored, returned, passed, a receiver, an
///   assignment target) removes the field it starts with;
/// * no callee the local is lent to holds or replaces the field (its dirty
///   set).
///
/// A scalar read or write through a chain never holds a field value.
pub(super) fn owned_fields_of_local(
    body: &[HirStmt],
    idx: usize,
    ty: TypeId,
    mentions: usize,
    g: &OwnedFieldGates<'_>,
    summary: Option<&super::array_move::BorrowSummary>,
) -> Vec<OwnedField> {
    let Some(HirStmt::Let { value: Some(value), .. }) = super::returned_struct_free::find_let(body, idx) else {
        return Vec::new();
    };
    if value.ty != ty {
        return Vec::new();
    }
    let mut fields = match &value.kind {
        HirExprKind::StructInit { .. } => owned_literal_fields(value, g),
        _ => match (summary, fresh_source_name(g.registry, value)) {
            (Some(s), Some(name)) if s.returns_fresh_object(&name) == Some(ty) => {
                s.fresh_object_owned_fields(&name).to_vec()
            }
            _ => Vec::new(),
        },
    };
    if fields.is_empty() {
        return fields;
    }
    // Every mention must have been classified by the walk (`mentions`
    // counts the `Let` itself once). This is also what keeps a CAPTURED
    // local safe: `collect_local_uses_stmt` counts mentions inside a lambda
    // body, and a capture lowers through its own path, so any mention the
    // walk did not classify as a field chain drops the whole plan. Pinned
    // by `heap_field_release_tests::captured_local_has_no_owned_field_plan`.
    let uses = field_uses(body, idx, ty, mentions, 1, &HashSet::new(), g);
    let Some(dirty) = uses.dirty(&|name, pos, nargs, ty| {
        summary.and_then(|s| s.object_param_field_dirty(name, pos, nargs, ty))
    }) else {
        return Vec::new();
    };
    fields.retain(|f| !dirty.contains(&f.index));
    fields
}

/// Name of the fresh factory `e` calls: a plain or static `T.m` call, or a
/// method factory `recv.m(..)` keyed by its receiver type.
fn fresh_source_name(registry: &TypeRegistry, e: &HirExpr) -> Option<String> {
    match &e.kind {
        HirExprKind::Call { func, .. } => match &func.kind {
            HirExprKind::Global(name) if fresh_factory_name_ok(name) => Some(name.clone()),
            _ => None,
        },
        HirExprKind::MethodCall { .. } => method_factory_key(registry, e),
        _ => None,
    }
}

/// What one body does with the field values of an object local or parameter.
pub(super) struct FieldUses {
    /// The local is mentioned outside a well-typed field chain or a lend,
    /// or a mention was not classified at all.
    pub whole: bool,
    /// Top-level fields whose value may be held elsewhere or was replaced.
    pub removed: HashSet<usize>,
    /// Lends of the bare local (receiver or argument of a direct call).
    pub lends: Vec<Lend>,
}

impl FieldUses {
    /// Every field this body, and every callee it lends the local to, may
    /// hold or replace. `None`: unknown (treat every field as held).
    /// `callee_dirty` answers for a lend only when that position is borrowed.
    pub(super) fn dirty<'s>(
        &self,
        callee_dirty: &dyn Fn(&str, usize, usize, TypeId) -> Option<&'s HashSet<usize>>,
    ) -> Option<HashSet<usize>> {
        if self.whole {
            return None;
        }
        let mut out = self.removed.clone();
        for (callee, pos, nargs, ty) in &self.lends {
            out.extend(callee_dirty(callee, *pos, *nargs, *ty)?.iter().copied());
        }
        Some(out)
    }
}

/// Walk `body` for every mention of local `idx` (type `ty`). `mentions` is
/// the `collect_local_uses_stmt` count and `bound` how many of those are
/// binders the walk does not visit (1 for a `Let`-bound local, 0 for a
/// parameter). `neutral` lists bare mentions that neither hold nor lend (a
/// factory's own result leaves).
pub(super) fn field_uses(
    body: &[HirStmt],
    idx: usize,
    ty: TypeId,
    mentions: usize,
    bound: usize,
    neutral: &HashSet<*const HirExpr>,
    g: &OwnedFieldGates<'_>,
) -> FieldUses {
    let mut walk = OwnedFieldUse {
        idx,
        ty,
        g,
        neutral,
        seen: 0,
        whole: false,
        removed: HashSet::new(),
        lends: Vec::new(),
    };
    walk.stmts(body);
    FieldUses {
        whole: walk.whole || walk.seen + bound != mentions,
        removed: walk.removed,
        lends: walk.lends,
    }
}

/// [`field_uses`] of parameter `idx` of `func`. A method body may read a
/// receiver field bare (`buf` for `self.buf`; `receiver_field_rewrite` and
/// `lower_implicit_receiver_field` resolve it only at lowering), so every
/// `Global` that names a field of the receiver type counts as holding it.
pub(super) fn param_field_uses(func: &HirFunction, idx: usize, ty: TypeId, g: &OwnedFieldGates<'_>) -> FieldUses {
    let mut uses = Vec::new();
    for stmt in &func.body {
        super::array_move::collect_local_uses_stmt(stmt, &mut uses);
    }
    let mentions = uses.iter().filter(|u| **u == idx).count();
    let mut out = field_uses(&func.body, idx, ty, mentions, 0, &HashSet::new(), g);
    let receiver = idx == 0 && func.params.first().is_some_and(|p| p.name == "self" || p.name == "me");
    if receiver {
        match g.fields_of(ty) {
            Some(fields) => bare_field_names(&func.body, fields, &mut out.removed),
            None => out.whole = true,
        }
    }
    out
}

/// Every `Global` in `stmts` that names one of `fields`, by field index.
///
/// Soundness of the bare-field rule rests on this walk reaching EVERY
/// expression: it descends through `stmt_direct_exprs`, `child_stmt_lists`
/// and `expr_children`, plus the two block kinds `expr_children` leaves to
/// its callers. `expr_children` is an exhaustive `match` on `HirExprKind`
/// (no wildcard arm), so a new expression kind does not compile until it
/// is listed there. A sub-expression that walk skipped would hide a held
/// field and become a wrong free. Pinned by
/// `engine_shape_release_tests::bare_field_read_*`.
fn bare_field_names(stmts: &[HirStmt], fields: &[(String, TypeId)], out: &mut HashSet<usize>) {
    fn expr(e: &HirExpr, fields: &[(String, TypeId)], out: &mut HashSet<usize>) {
        match &e.kind {
            HirExprKind::Global(name) => {
                out.extend(fields.iter().enumerate().filter(|(_, (f, _))| f == name).map(|(i, _)| i));
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                bare_field_names(stmts, fields, out)
            }
            _ => {}
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        for child in children {
            expr(child, fields, out);
        }
    }
    for stmt in stmts {
        for e in stmt_direct_exprs(stmt) {
            expr(e, fields, out);
        }
        for list in child_stmt_lists(stmt) {
            bare_field_names(list, fields, out);
        }
    }
}

/// Todo 611 (field-keep summary): for each borrowed object parameter
/// (`obj_params`), the top-level fields whose value the body, or a callee it
/// lends the parameter to, may hold or replace. A parameter with no entry
/// keeps nothing (every field counts as held). Every co-compiled definition
/// of a name contributes. Least fixpoint on the dirty sets, so recursion is
/// fine.
pub(crate) fn compute_field_dirty(
    functions: &[HirFunction],
    registry: &TypeRegistry,
    obj_params: &HashMap<String, Vec<Option<TypeId>>>,
    class_ok: &dyn Fn(TypeId) -> bool,
) -> HashMap<(String, usize), HashSet<usize>> {
    let g = OwnedFieldGates { registry, class_ok };
    let mut dirty: HashMap<(String, usize), HashSet<usize>> = HashMap::new();
    let mut deps: HashMap<(String, usize), Vec<Lend>> = HashMap::new();
    let mut dead: HashSet<(String, usize)> = HashSet::new();
    for func in functions {
        let Some(params) = obj_params.get(&func.name) else {
            continue;
        };
        for (idx, slot) in params.iter().enumerate() {
            let Some(ty) = *slot else { continue };
            let key = (func.name.clone(), idx);
            if dead.contains(&key) {
                continue;
            }
            let uses = param_field_uses(func, idx, ty, &g);
            if uses.whole || func.params.get(idx).map(|p| p.ty) != Some(ty) {
                dirty.remove(&key);
                deps.remove(&key);
                dead.insert(key);
            } else {
                dirty.entry(key.clone()).or_default().extend(uses.removed);
                deps.entry(key).or_default().extend(uses.lends);
            }
        }
    }
    loop {
        let mut changed = false;
        let keys: Vec<(String, usize)> = dirty.keys().cloned().collect();
        for key in keys {
            if !dirty.contains_key(&key) {
                continue;
            }
            let mut add: Option<HashSet<usize>> = Some(HashSet::new());
            for (callee, pos, nargs, ty) in deps.get(&key).into_iter().flatten() {
                let callee_dirty = borrows(obj_params, callee, *pos, *nargs, *ty)
                    .then(|| dirty.get(&(callee.clone(), *pos)))
                    .flatten();
                match (callee_dirty, add.as_mut()) {
                    (Some(d), Some(add)) => add.extend(d.iter().copied()),
                    _ => add = None,
                }
            }
            match add {
                None => {
                    dirty.remove(&key);
                    changed = true;
                }
                Some(add) => {
                    let cur = dirty.get_mut(&key).unwrap();
                    let before = cur.len();
                    cur.extend(add);
                    changed |= cur.len() != before;
                }
            }
        }
        if !changed {
            break;
        }
    }
    dirty
}

/// Fields present in both plans with the same type and kind; nested object
/// plans are met recursively.
pub(super) fn meet_owned(a: &[OwnedField], b: &[OwnedField]) -> Vec<OwnedField> {
    a.iter()
        .filter_map(|fa| {
            let fb = b.iter().find(|fb| fb.index == fa.index && fb.ty == fa.ty)?;
            let kind = match (&fa.kind, &fb.kind) {
                (OwnedKind::Array, OwnedKind::Array) => OwnedKind::Array,
                (OwnedKind::Str, OwnedKind::Str) => OwnedKind::Str,
                (OwnedKind::Object(sa), OwnedKind::Object(sb)) => OwnedKind::Object(meet_owned(sa, sb)),
                (OwnedKind::Inline(sa), OwnedKind::Inline(sb)) => OwnedKind::Inline(meet_owned(sa, sb)),
                _ => return None,
            };
            Some(OwnedField {
                index: fa.index,
                ty: fa.ty,
                kind,
            })
        })
        .collect()
}

/// Where one result of a factory gets its field values from.
enum OwnedSource {
    Literal(Vec<OwnedField>),
    Factory(String),
}

/// One result leaf of a factory: its source, and the fields the factory
/// body itself may hold or replace through the result local.
struct OwnedLeaf {
    source: OwnedSource,
    dirty: HashSet<usize>,
}

/// The result leaves of fresh factory `def` (see `fresh_object_def` for the
/// shape). `None`: a leaf whose field values cannot be accounted for.
fn factory_owned_leaves(
    def: &HirFunction,
    ret: TypeId,
    g: &OwnedFieldGates<'_>,
    summary: &super::array_move::BorrowSummary,
) -> Option<Vec<OwnedLeaf>> {
    let leaves = super::array_move::return_leaves(&def.body)?;
    let nparams = def.params.len();
    let leaf_ptrs: HashSet<*const HirExpr> = leaves.iter().map(|l| *l as *const HirExpr).collect();
    let source = |e: &HirExpr| -> Option<OwnedSource> {
        if e.ty != ret {
            return None;
        }
        match &e.kind {
            HirExprKind::StructInit { ty, .. } if *ty == ret => Some(OwnedSource::Literal(owned_literal_fields(e, g))),
            HirExprKind::Call { func, .. } => match &func.kind {
                HirExprKind::Global(name) if fresh_factory_name_ok(name) => Some(OwnedSource::Factory(name.clone())),
                _ => None,
            },
            _ => None,
        }
    };
    let mut uses = Vec::new();
    for stmt in &def.body {
        super::array_move::collect_local_uses_stmt(stmt, &mut uses);
    }
    let mut out = Vec::new();
    for leaf in &leaves {
        match &leaf.kind {
            HirExprKind::Local(idx) if *idx >= nparams => {
                let HirStmt::Let { value: Some(value), .. } = super::returned_struct_free::find_let(&def.body, *idx)?
                else {
                    return None;
                };
                let mentions = uses.iter().filter(|u| **u == *idx).count();
                let dirty = field_uses(&def.body, *idx, ret, mentions, 1, &leaf_ptrs, g)
                    .dirty(&|name, pos, nargs, ty| summary.object_param_field_dirty(name, pos, nargs, ty))?;
                out.push(OwnedLeaf {
                    source: source(value)?,
                    dirty,
                });
            }
            _ => out.push(OwnedLeaf {
                source: source(leaf)?,
                dirty: HashSet::new(),
            }),
        }
    }
    Some(out)
}

/// Todo 611 (factory owned fields): for each fresh-object factory of
/// `summary`, the fields every result carries a fresh value in that nothing
/// else holds: the meet over all definitions and result leaves of the
/// literal's owned fields (`owned_literal_fields`) or the called factory's,
/// minus what the body holds or replaces through a result local. Greatest
/// fixpoint from "unknown"; a factory still unknown at the end owns nothing.
pub(crate) fn compute_fresh_owned(
    functions: &[HirFunction],
    registry: &TypeRegistry,
    summary: &super::array_move::BorrowSummary,
    class_ok: &dyn Fn(TypeId) -> bool,
) -> HashMap<String, Vec<OwnedField>> {
    let g = OwnedFieldGates { registry, class_ok };
    let fresh = summary.fresh_objects();
    // `None` leaves: the factory owns nothing.
    let mut leaves: HashMap<&str, Option<Vec<OwnedLeaf>>> = HashMap::new();
    for func in functions {
        let Some(ret) = fresh.get(&func.name).copied() else {
            continue;
        };
        let found = (func.return_type == ret && class_ok(ret))
            .then(|| factory_owned_leaves(func, ret, &g, summary))
            .flatten();
        let slot = leaves.entry(func.name.as_str()).or_insert_with(|| Some(Vec::new()));
        match (slot.as_mut(), found) {
            (Some(all), Some(found)) => all.extend(found),
            _ => *slot = None,
        }
    }
    // `None`: unknown (top).
    let mut owned: HashMap<&str, Option<Vec<OwnedField>>> = leaves.keys().map(|name| (*name, None)).collect();
    loop {
        let mut changed = false;
        for (name, name_leaves) in &leaves {
            let mut next: Option<Vec<OwnedField>> = None;
            match name_leaves {
                None => next = Some(Vec::new()),
                Some(name_leaves) => {
                    for leaf in name_leaves {
                        let fields = match &leaf.source {
                            OwnedSource::Literal(fields) => Some(fields.clone()),
                            OwnedSource::Factory(callee) => match owned.get(callee.as_str()) {
                                Some(known) => known.clone(),
                                None => Some(Vec::new()),
                            },
                        };
                        let Some(mut fields) = fields else { continue };
                        fields.retain(|f| !leaf.dirty.contains(&f.index));
                        next = Some(match next {
                            None => fields,
                            Some(prev) => meet_owned(&prev, &fields),
                        });
                    }
                }
            }
            if next.is_some() && owned[name] != next {
                owned.insert(name, next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    owned
        .into_iter()
        .filter_map(|(name, fields)| fields.filter(|f| !f.is_empty()).map(|f| (name.to_string(), f)))
        .collect()
}

struct OwnedFieldUse<'x, 'g> {
    idx: usize,
    ty: TypeId,
    g: &'x OwnedFieldGates<'g>,
    /// Bare mentions that neither hold nor lend.
    neutral: &'x HashSet<*const HirExpr>,
    /// Mentions classified so far.
    seen: usize,
    /// The local is mentioned outside a well-typed field chain or a lend.
    whole: bool,
    /// Top-level fields whose value may be held elsewhere or was replaced.
    removed: HashSet<usize>,
    /// Lends of the bare local, as `collect_lends` records them.
    lends: Vec<Lend>,
}

/// A mention of the local through `e`: `Whole` (bare, or an ill-typed
/// chain), or a chain starting at top-level field `0`.
enum ChainUse {
    Whole,
    Field(usize),
}

impl OwnedFieldUse<'_, '_> {
    /// `e` is a field chain rooted at the local: its first field, checked
    /// step by step against the declared field types. `None` when `e` is no
    /// chain of this local.
    fn chain(&self, e: &HirExpr) -> Option<ChainUse> {
        match &e.kind {
            HirExprKind::Local(i) if *i == self.idx => Some(ChainUse::Whole),
            HirExprKind::FieldAccess { receiver, field_index } => {
                let inner = self.chain(receiver)?;
                let declared = self
                    .g
                    .fields_of(receiver.ty)
                    .and_then(|fields| fields.get(*field_index))
                    .is_some_and(|(_, field_ty)| *field_ty == e.ty);
                let rooted = !matches!(receiver.kind, HirExprKind::Local(_)) || receiver.ty == self.ty;
                Some(match inner {
                    _ if !declared || !rooted => ChainUse::Whole,
                    ChainUse::Whole if matches!(receiver.kind, HirExprKind::Local(_)) => ChainUse::Field(*field_index),
                    other => other,
                })
            }
            _ => None,
        }
    }

    fn note(&mut self, chain: ChainUse, held: bool) {
        self.seen += 1;
        match chain {
            ChainUse::Whole => self.whole = true,
            ChainUse::Field(f) => {
                if held {
                    self.removed.insert(f);
                }
            }
        }
    }

    /// The bare local at its declared type (a lend candidate).
    fn is_bare(&self, e: &HirExpr) -> bool {
        matches!(e.kind, HirExprKind::Local(i) if i == self.idx) && e.ty == self.ty
    }

    fn lend(&mut self, callee: String, pos: usize, nargs: usize) {
        self.seen += 1;
        self.lends.push((callee, pos, nargs, self.ty));
    }

    fn stmts(&mut self, stmts: &[HirStmt]) {
        for stmt in stmts {
            match stmt {
                HirStmt::Assign { target, value } => {
                    self.place(target);
                    self.expr(value, false);
                }
                _ => {
                    for e in stmt_direct_exprs(stmt) {
                        self.expr(e, false);
                    }
                }
            }
            for list in child_stmt_lists(stmt) {
                self.stmts(list);
            }
        }
    }

    /// An assignment target: a scalar field store or a scalar element store
    /// into a scalar-array field keeps every field value where it is.
    fn place(&mut self, target: &HirExpr) {
        if let Some(chain) = self.chain(target) {
            let scalar = super::array_move::is_release_scalar(target.ty);
            self.note(chain, !scalar);
            return;
        }
        if let HirExprKind::Index { receiver, index } = &target.kind {
            if let Some(chain) = self.chain(receiver) {
                let in_place = self.g.scalar_array(receiver.ty)
                    && super::array_move::is_release_scalar(target.ty)
                    && super::array_move::is_release_index_ty(index.ty);
                self.note(chain, !in_place);
                self.expr(index, false);
                return;
            }
        }
        // A property-setter target (`p.m = v` kept as a `MethodCall`) lowers
        // through a by-name store, never a summarized call: not a lend.
        let lends = self.lends.len();
        self.expr(target, false);
        if self.lends.len() != lends {
            self.whole = true;
        }
    }

    /// `consumed`: the parent reads `e` in place and keeps nothing of it.
    fn expr(&mut self, e: &HirExpr, consumed: bool) {
        if self.is_bare(e) && self.neutral.contains(&(e as *const HirExpr)) {
            self.seen += 1;
            return;
        }
        if let Some(chain) = self.chain(e) {
            let held = !(consumed || super::array_move::is_release_scalar(e.ty));
            self.note(chain, held);
            return;
        }
        match &e.kind {
            HirExprKind::Index { receiver, index } => {
                let in_place = self.g.scalar_array(receiver.ty)
                    && super::array_move::is_release_scalar(e.ty)
                    && super::array_move::is_release_index_ty(index.ty);
                self.expr(receiver, in_place);
                self.expr(index, false);
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                // Lends, exactly as `collect_lends` keys them: the bare
                // local as the receiver of `T.m`, or as argument `pos` of
                // the `Q.m` the receiver's static type binds.
                let nargs = args.len() + 1;
                let own_key = self
                    .is_bare(receiver)
                    .then(|| receiver_method_key(self.g.registry, self.ty, method))
                    .flatten();
                match own_key {
                    Some(key) => self.lend(key, 0, nargs),
                    None => {
                        let in_place = args.is_empty()
                            && matches!(method.as_str(), "len" | "char_count" | "byte_len")
                            && super::array_move::is_release_index_ty(e.ty)
                            && (receiver.ty == TypeId::STRING || self.g.scalar_array(receiver.ty));
                        self.expr(receiver, in_place);
                    }
                }
                let key = receiver_method_key(self.g.registry, receiver.ty, method);
                for (pos, arg) in args.iter().enumerate() {
                    match &key {
                        Some(key) if self.is_bare(arg) => self.lend(key.clone(), pos + 1, nargs),
                        _ => self.expr(arg, false),
                    }
                }
            }
            HirExprKind::Call { func, args } => {
                let name = match &func.kind {
                    HirExprKind::Global(name) if borrow_summary_name_ok(name) => Some(name),
                    _ => None,
                };
                self.expr(func, false);
                for (pos, arg) in args.iter().enumerate() {
                    match name {
                        Some(name) if self.is_bare(arg) => self.lend(name.clone(), pos, args.len()),
                        _ => self.expr(arg, false),
                    }
                }
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => self.stmts(stmts),
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for child in children {
                    self.expr(child, false);
                }
            }
        }
    }
}

impl<'a> super::lowering_core::MirLowerer<'a> {
    /// Todo 611 (heap fields): keep the planned owned fields of the
    /// `StructInit` that produced `dest` whose value was stored exactly as
    /// its initializer lowered (`struct_init_raw_fields`). A nested object
    /// field must itself be a recorded `StructInit` (never an `@inject`
    /// constructor call). Anything unconfirmed is dropped from the plan: a
    /// leak, never a wrong free.
    pub(super) fn confirm_owned_fields(&self, plan: &[OwnedField], dest: crate::mir::VReg) -> Vec<OwnedField> {
        let Some(raw) = self.struct_init_raw_fields.get(&dest) else {
            return Vec::new();
        };
        plan.iter()
            .filter_map(|field| {
                let reg = raw.get(field.index).copied().flatten()?;
                match &field.kind {
                    OwnedKind::Array | OwnedKind::Str => Some(field.clone()),
                    OwnedKind::Object(sub) => self.struct_init_raw_fields.contains_key(&reg).then(|| OwnedField {
                        index: field.index,
                        ty: field.ty,
                        kind: OwnedKind::Object(self.confirm_owned_fields(sub, reg)),
                    }),
                    OwnedKind::Inline(sub) => self.struct_init_raw_fields.contains_key(&reg).then(|| OwnedField {
                        index: field.index,
                        ty: field.ty,
                        kind: OwnedKind::Inline(self.confirm_owned_fields(sub, reg)),
                    }),
                }
            })
            .collect()
    }

    /// Free the owned field values of the object `base` evaluates to, before
    /// its block is freed. Each field is read through ordinary field-access
    /// lowering, so the layout (vtable header included) is the one every
    /// other read uses. Children first.
    pub(super) fn emit_owned_field_releases(
        &mut self,
        base: &HirExpr,
        fields: &[OwnedField],
    ) -> super::lowering_core::MirLowerResult<()> {
        for field in fields {
            let access = HirExpr {
                kind: HirExprKind::FieldAccess {
                    receiver: Box::new(base.clone()),
                    field_index: field.index,
                },
                ty: field.ty,
            };
            match &field.kind {
                OwnedKind::Object(sub) => {
                    self.emit_owned_field_releases(&access, sub)?;
                    let reg = self.lower_expr(&access)?;
                    self.emit_object_release_reg(reg)?;
                }
                OwnedKind::Inline(sub) => self.emit_owned_field_releases(&access, sub)?,
                OwnedKind::Array => {
                    let reg = self.lower_expr(&access)?;
                    self.with_func(|func, current_block| {
                        func.block_mut(current_block).unwrap().instructions.push(crate::mir::MirInst::Call {
                            dest: None,
                            target: crate::mir::CallTarget::from_name("rt_array_free"),
                            args: vec![reg],
                        });
                    })?;
                }
                OwnedKind::Str => {
                    let reg = self.lower_expr(&access)?;
                    self.with_func(|func, current_block| {
                        func.block_mut(current_block)
                            .unwrap()
                            .instructions
                            .push(crate::mir::MirInst::Drop {
                                value: reg,
                                ty: TypeId::STRING,
                            });
                    })?;
                }
            }
        }
        Ok(())
    }
}
