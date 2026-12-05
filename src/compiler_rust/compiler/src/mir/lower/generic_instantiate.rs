//! Caller-side instantiation of generic calls whose `T` is a value struct.
//!
//! `val r = g(a)` where `g<T>(x: T) -> [T]` returns a fresh `[T]` literal: the
//! erased signature types the result `[ANY]`, so the caller's release plans
//! (`returned_struct_free`) cannot see that `r` is a fresh array of owned
//! struct blocks and the array leaks. This pass runs on a CLONE of the caller
//! before its plans are computed: for a single-assignment `val r = g(..)` it
//! calls the `$__spec_N` instantiation (whose body is the concrete-type
//! lowering of `generic_type_subst`) and types `r`, its `Let` and its reads
//! `[Struct]`, exactly what the concrete twin `fn gc(x: Struct) -> [Struct]`
//! gives. Only when the instantiation is a fresh-array function
//! (`compute_fresh_array_returns` on the substituted body); otherwise the
//! caller is untouched and the lowering-time specialization still applies.
//! Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md

use super::generic_type_subst::{apply_call_instantiations, struct_param_types, substitute_param_types};
use super::lowering_core::MirLowerer;
use crate::hir::{HirExpr, HirExprKind, HirFunction, HirStmt, HirType, TypeId};
use std::collections::HashMap;

/// A discarded call statement `g(a)` has no local: it is keyed `DISCARD_BASE - n`
/// (`n` counts such statements in tree order, the same order `apply_call_instantiations` walks).
pub(super) const DISCARD_BASE: usize = usize::MAX;

fn collect_lets<'f>(
    stmts: &'f [HirStmt],
    out: &mut Vec<(usize, &'f HirExpr)>,
    writes: &mut HashMap<usize, u32>,
    discards: &mut usize,
) {
    for stmt in stmts {
        match stmt {
            HirStmt::Let { local_index, value, .. } => {
                *writes.entry(*local_index).or_default() += 1;
                if let Some(v) = value {
                    if matches!(&v.kind, HirExprKind::Call { func, .. } if matches!(func.kind, HirExprKind::Global(_))) {
                        out.push((*local_index, v));
                    }
                }
            }
            HirStmt::Expr(v)
                if matches!(&v.kind, HirExprKind::Call { func, .. } if matches!(func.kind, HirExprKind::Global(_))) =>
            {
                let key = DISCARD_BASE - *discards;
                *discards += 1;
                writes.insert(key, 1);
                out.push((key, v));
            }
            HirStmt::Assign { target, .. } => {
                if let HirExprKind::Local(i) = target.kind {
                    *writes.entry(i).or_default() += 1;
                }
            }
            HirStmt::If { then_block, else_block, .. } => {
                collect_lets(then_block, out, writes, discards);
                if let Some(e) = else_block {
                    collect_lets(e, out, writes, discards);
                }
            }
            HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::Defer { body } => {
                collect_lets(body, out, writes, discards);
            }
            HirStmt::For { body, pattern_local, .. } => {
                if let Some(p) = pattern_local {
                    *writes.entry(*p).or_default() += 1;
                }
                collect_lets(body, out, writes, discards);
            }
            _ => {}
        }
    }
}

impl<'a> MirLowerer<'a> {
    /// `[elem]` as registered, smallest id for determinism.
    fn registered_array_of(&self, elem: TypeId) -> Option<TypeId> {
        self.type_registry?
            .iter()
            .filter(|(_, t)| matches!(t, HirType::Array { element, size: None } if *element == elem))
            .map(|(id, _)| id)
            .min_by_key(|id| id.0)
    }

    /// The caller with its eligible generic calls instantiated, or `None`
    /// when nothing applies (the common case: no clone is made).
    pub(super) fn instantiate_generic_calls(&mut self, func: &HirFunction) -> Option<HirFunction> {
        if !self.literal_releases || self.type_registry.is_none() {
            return None;
        }
        let mut lets = Vec::new();
        let mut writes = HashMap::new();
        collect_lets(&func.body, &mut lets, &mut writes, &mut 0);
        let mut calls: HashMap<usize, (String, TypeId)> = HashMap::new();
        for (local, value) in lets {
            let HirExprKind::Call { func: callee, args } = &value.kind else {
                continue;
            };
            let HirExprKind::Global(name) = &callee.kind else {
                continue;
            };
            if writes.get(&local) != Some(&1) || !self.hir_functions_by_name.get(name).is_some_and(|b| !b.generic_params.is_empty()) {
                continue;
            }
            let Some(base) = self.hir_functions_by_name.get(name).cloned() else {
                continue;
            };
            let returns_erased_array = self
                .type_registry
                .and_then(|r| r.get(base.return_type))
                .is_some_and(|t| matches!(t, HirType::Array { element, size: None } if *element == TypeId::ANY));
            if !returns_erased_array {
                continue;
            }
            let targets = self.infer_value_struct_targets(&base, args, false);
            if targets.len() != 1 {
                continue;
            }
            let elem = *targets.values().next().unwrap();
            let Some(array) = self.registered_array_of(elem) else {
                continue;
            };
            let spec = self.queue_specialization(name, targets.clone(), HashMap::new(), HashMap::new());
            if !self.spec_array_refine.contains_key(&spec) {
                // Would the substituted body be a fresh-array function? Check a
                // renamed, non-generic copy (the summary skips generic and
                // `$`-spelled names); the pending specialization is lowered
                // from the same substitution.
                let mut probe = base.clone();
                let params = struct_param_types(&probe, &targets, &|ty| self.copies_as_value_struct(ty));
                substitute_param_types(&mut probe, &params, Some((elem, array)));
                probe.generic_params.clear();
                let fresh = super::returned_struct_free::compute_fresh_array_returns(
                    std::slice::from_ref(&probe),
                    &|_| false,
                    &|ty| self.struct_array_elem(ty),
                    &self.fresh_struct_returns,
                    &|def, i| self.site_j_keeps_entry_copy(def, i),
                    !self.array_push_returns_header,
                );
                if fresh.get(name.as_str()) != Some(&array) {
                    continue;
                }
                self.spec_array_refine.insert(spec.clone(), (elem, array));
                self.fresh_array_returns.insert(spec.clone(), array);
            }
            calls.insert(local, (spec, array));
        }
        if calls.is_empty() {
            return None;
        }
        let mut out = func.clone();
        apply_call_instantiations(&mut out, &calls);
        Some(out)
    }
}
