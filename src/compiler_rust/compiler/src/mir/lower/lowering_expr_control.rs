//! Control flow expression lowering: If, LetIn.

use super::lowering_core::{MirLowerResult, MirLowerer};
use crate::hir::{BinOp, HirExpr, HirExprKind, HirStmt, TypeId};
use crate::mir::instructions::{MirInst, VReg};

/// B5 (compiler_bugs_for_crypto_2026-04-25.md): minimum dense int-match arm
/// count and maximum key span for Switch lowering. Below these thresholds the
/// MIR lowerer keeps the existing nested If chain (cheaper than a jump table
/// for small/sparse switches).
const SWITCH_MIN_ARMS: usize = 4;
const SWITCH_MAX_SPAN: i64 = 1024;

/// Try to peel a nested HIR If chain whose conditions all test
/// `Local(local_idx) == Integer(k)` against a constant. Returns the collected
/// `(key, arm_body)` pairs and the final `else_branch` (the default arm).
///
/// Returns `None` if any node in the chain doesn't match the pattern, so the
/// caller falls back to the existing `lower_expr` path.
fn try_collect_int_match<'a>(body: &'a HirExpr, local_idx: usize) -> Option<(Vec<(i64, &'a HirExpr)>, &'a HirExpr)> {
    let mut cases: Vec<(i64, &'a HirExpr)> = Vec::new();
    let mut node = body;
    loop {
        let HirExprKind::If {
            condition,
            then_branch,
            else_branch,
        } = &node.kind
        else {
            // End of chain — current node is the default arm.
            return if cases.is_empty() { None } else { Some((cases, node)) };
        };
        let else_b = else_branch.as_ref()?;
        let HirExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } = &condition.kind
        else {
            return None;
        };
        // Accept Local(idx) == Integer(k) in either operand order.
        let key = match (&left.kind, &right.kind) {
            (HirExprKind::Local(n), HirExprKind::Integer(k)) if *n == local_idx => *k,
            (HirExprKind::Integer(k), HirExprKind::Local(n)) if *n == local_idx => *k,
            _ => return None,
        };
        // First arm for a key wins (sequential match semantics); a later
        // duplicate is unreachable and must not reach a Switch consumer.
        if !cases.iter().any(|(k, _)| *k == key) {
            cases.push((key, then_branch.as_ref()));
        }
        node = else_b.as_ref();
    }
}

impl<'a> MirLowerer<'a> {
    pub(super) fn lower_block_expr(&mut self, stmts: &[HirStmt], block_ty: TypeId) -> MirLowerResult<VReg> {
        // A block expression is its own defer scope (`close_defer_scope`).
        let defer_depth = self.defer_scope_depth()?;
        let saved_last_expr = self.last_expr_value;
        self.last_expr_value = None;
        // The block's tail statement yields the BLOCK's value, so its
        // tagged/raw coercion must target `block_ty`, not the function's
        // return type. Coercing to the return type unboxed the ANY result of
        // `val a = s.parse_int() ?? 8` (lowered as a block) into an ANY local
        // inside an `-> i64` function, and the later read unboxed it again:
        // the fallback 8 came back as 1 under the JIT.
        let func_name = self.with_func(|func, _| func.name.clone())?;
        let saved_tail = self.block_expr_tail.replace((func_name, block_ty));
        let mut lowered: MirLowerResult<()> = Ok(());
        for stmt in stmts {
            lowered = self.lower_stmt(stmt, None);
            if lowered.is_err() {
                break;
            }
        }
        let (tail_wrapped_proof, tail_scalar_ok) = if lowered.is_ok() && self.defer_scope_depth()? == defer_depth {
            if let (Some(HirStmt::Expr(tail)), Some(result)) = (stmts.last(), self.last_expr_value) {
                let plain_call = self.last_plain_call.clone();
                let w = self.confirm_wrapped_expr_for_slot(tail, result, block_ty, plain_call.as_ref(), true)?;
                let s = self.confirm_scalar_option_expr_for_slot(tail, result, block_ty, true)?;
                (w, s)
            } else {
                (None, false)
            }
        } else {
            (None, false)
        };
        if lowered.is_ok() {
            lowered = self.close_defer_scope(defer_depth, None);
        }
        self.block_expr_tail = saved_tail;
        if lowered.is_ok() {
            lowered = self.emit_block_array_releases(stmts);
        }
        lowered?;
        let result = if let Some(result) = self.last_expr_value {
            if let Some(proof) = tail_wrapped_proof {
                self.last_fresh_wrapped_block = Some((result, proof));
            }
            if tail_scalar_ok {
                self.last_fresh_scalar_option_block = Some((result, block_ty));
            }
            result
        } else {
            self.lower_nil_expr()?
        };
        self.last_expr_value = saved_last_expr;
        Ok(result)
    }

    /// Box the plain scalar arm of a join whose type is an optional scalar
    /// (`if c: nil else: 3` is `i64?`: the raw word 3 is the nil word) or `any`
    /// (`if c: v else: 5` with `v: any` must tag `5`, not leave raw `0x5`;
    /// `seed_any_join_raw_scalar_arm_2026-12-23`).
    fn box_scalar_join_arm(&mut self, join_ty: TypeId, arm_ty: TypeId, value: VReg) -> MirLowerResult<VReg> {
        let tagged_join = join_ty == TypeId::ANY
            || matches!(
                self.type_registry.and_then(|types| types.get(join_ty)),
                Some(crate::hir::HirType::Pointer { inner, .. }) if Self::is_raw_scalar_type(*inner)
            );
        if !tagged_join {
            return Ok(value);
        }
        self.box_scalar_for_tagged_slot(join_ty, arm_ty, value)
    }

    pub(super) fn lower_if_expr(
        &mut self,
        condition: &HirExpr,
        then_branch: &HirExpr,
        else_branch: &Option<Box<HirExpr>>,
        expr_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        use crate::hir::TypeId;
        use crate::mir::effects::LocalKind;
        use crate::mir::function::MirLocal;

        // Lower condition
        let cond_reg = self.lower_condition_expr(condition)?;

        // Create temporary local for result BEFORE branching
        let temp_local_index = self.with_func(|func, _| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$if_merge_{}", index),
                ty: expr_ty,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            index
        })?;

        // Get address of temp local
        let temp_addr = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: temp_local_index,
            });
            addr
        })?;

        // Create basic blocks
        let (then_id, else_id, merge_id) = self.with_func(|func, current_block| {
            let then_id = func.new_block();
            let else_id = func.new_block();
            let merge_id = func.new_block();

            // Set branch terminator
            let block = func.block_mut(current_block).unwrap();
            block.terminator = crate::mir::Terminator::Branch {
                cond: cond_reg,
                then_block: then_id,
                else_block: else_id,
            };
            (then_id, else_id, merge_id)
        })?;

        let then_shared = self.hir_expr_yields_shared_struct(then_branch);
        let else_shared = else_branch
            .as_ref()
            .is_some_and(|e| self.hir_expr_yields_shared_struct(e));
        // An arm that never reaches the merge (the failure arm of `x!` and `x?`)
        // is not a fresh value: a copy would lose what `x!.method()` writes.
        let copy_mixed_shared_branch = self.copies_as_value_struct(expr_ty)
            && then_shared != else_shared
            && !Self::arm_never_merges(then_branch)
            && !else_branch.as_ref().is_some_and(|e| Self::arm_never_merges(e));

        // Lower then branch
        let saved_zero_int_locals = self.zero_int_locals.clone();
        let saved_capacity_sources = self.array_capacity_local_sources.clone();
        self.set_current_block(then_id)?;
        let then_raw = self.lower_expr(then_branch)?;
        let then_plain_call = self.last_plain_call.clone();
        let then_wrapped_proof =
            self.confirm_wrapped_expr_for_slot(then_branch, then_raw, expr_ty, then_plain_call.as_ref(), true)?;
        let then_scalar_ok = self.confirm_scalar_option_expr_for_slot(then_branch, then_raw, expr_ty, true)?;
        // A tagged branch value (`if v == nil: false else: v` with `v: any?`)
        // stored into a raw-scalar merge slot must be decoded, exactly like a
        // return/val slot; otherwise a boxed FALSE reads as true under the JIT.
        let then_value = self.unbox_scalar_for_raw_slot(expr_ty, then_branch.ty, then_raw)?;
        let then_value = self.box_scalar_join_arm(expr_ty, then_branch.ty, then_value)?;
        let then_value = if copy_mixed_shared_branch && then_shared {
            self.copy_if_value_type(then_value, expr_ty)?
        } else {
            then_value
        };
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Store {
                addr: temp_addr,
                value: then_value,
                ty: expr_ty,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        // Lower else branch
        self.zero_int_locals = saved_zero_int_locals;
        self.array_capacity_local_sources = saved_capacity_sources;
        self.set_current_block(else_id)?;
        let (else_raw, else_wrapped_proof, else_scalar_ok) = if let Some(else_expr) = else_branch {
            let ev = self.lower_expr(else_expr)?;
            let else_plain_call = self.last_plain_call.clone();
            let ew =
                self.confirm_wrapped_expr_for_slot(else_expr, ev, expr_ty, else_plain_call.as_ref(), true)?;
            let es = self.confirm_scalar_option_expr_for_slot(else_expr, ev, expr_ty, true)?;
            (ev, ew, es)
        } else {
            // No else branch - use nil (0)
            let ev = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt { dest, value: 0 });
                dest
            })?;
            (ev, None, false)
        };
        let else_value = match else_branch {
            Some(else_expr) => {
                let value = self.unbox_scalar_for_raw_slot(expr_ty, else_expr.ty, else_raw)?;
                let value = self.box_scalar_join_arm(expr_ty, else_expr.ty, value)?;
                if copy_mixed_shared_branch && else_shared {
                    self.copy_if_value_type(value, expr_ty)?
                } else {
                    value
                }
            }
            None => else_raw,
        };
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Store {
                addr: temp_addr,
                value: else_value,
                ty: expr_ty,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        // Load merged value in merge block
        self.set_current_block(merge_id)?;
        let dest = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Load {
                dest,
                addr: temp_addr,
                ty: expr_ty,
            });
            dest
        })?;
        if copy_mixed_shared_branch {
            self.fresh_value_struct_regs.insert(dest);
        }
        if let (Some(tp), Some(ep)) = (then_wrapped_proof, else_wrapped_proof) {
            if then_value == then_raw && else_value == else_raw {
                if let Some(merged) = self.merge_wrapped_confirm_proof(tp, ep) {
                    self.last_fresh_wrapped_if = Some((dest, merged));
                }
            }
        }
        if then_scalar_ok && else_scalar_ok && then_value == then_raw && else_value == else_raw {
            self.last_fresh_scalar_option_if = Some((dest, expr_ty));
        }
        self.zero_int_locals.clear();
        self.array_capacity_local_sources.clear();
        Ok(dest)
    }

    /// True when evaluating `arm` always leaves the enclosing `if`.
    fn arm_never_merges(arm: &HirExpr) -> bool {
        match &arm.kind {
            HirExprKind::BuiltinCall { name, .. } => name == "rt_panic",
            HirExprKind::Block(stmts) => matches!(stmts.last(), Some(HirStmt::Return(_))),
            _ => false,
        }
    }

    pub(super) fn lower_let_in_expr(
        &mut self,
        local_idx: usize,
        value: &HirExpr,
        body: &HirExpr,
        expr_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        // Store the value into the local variable, then evaluate body
        let val_reg = self.lower_expr(value)?;
        if self.expr_is_fresh_wrapped_call(value) {
            self.fresh_wrapped_subject_locals.insert(local_idx);
        } else {
            self.fresh_wrapped_subject_locals.remove(&local_idx);
        }
        if self.hir_expr_yields_shared_struct(value)
            && !self.fresh_value_struct_regs.contains(&val_reg)
            && !self.is_array_copy_reg(val_reg)?
        {
            self.uncopied_shared_locals.insert(local_idx);
        } else {
            self.uncopied_shared_locals.remove(&local_idx);
        }
        self.zero_int_locals.remove(&local_idx);
        self.record_array_capacity_local_source(local_idx, None);
        let value_ty = value.ty;
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: local_idx,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: val_reg,
                ty: value_ty,
            });
        })?;

        // B5: detect dense integer match (lowered as LetIn { ... If chain })
        // and emit a Switch terminator so Cranelift produces br_table.
        if value_ty == TypeId::I64 {
            if let Some((cases, default)) = try_collect_int_match(body, local_idx) {
                let span = cases
                    .iter()
                    .map(|(k, _)| *k)
                    .fold((i64::MAX, i64::MIN), |(lo, hi), k| (lo.min(k), hi.max(k)));
                let key_span = span.1.saturating_sub(span.0);
                if cases.len() >= SWITCH_MIN_ARMS && (0..=SWITCH_MAX_SPAN).contains(&key_span) {
                    let (dest, wrapped_proof, all_scalar_ok) =
                        self.lower_int_switch(val_reg, expr_ty, cases, default)?;
                    if let Some(proof) = wrapped_proof {
                        self.last_fresh_wrapped_match = Some((dest, proof));
                    }
                    if all_scalar_ok {
                        self.last_fresh_scalar_option_match = Some((dest, expr_ty));
                    }
                    return Ok(dest);
                }
            }
        }

        let body_reg = self.lower_expr(body)?;
        let body_plain_call = self.last_plain_call.clone();
        let wrapped_proof =
            self.confirm_wrapped_expr_for_slot(body, body_reg, expr_ty, body_plain_call.as_ref(), true)?;
        let scalar_ok = self.confirm_scalar_option_expr_for_slot(body, body_reg, expr_ty, true)?;
        if let Some(proof) = wrapped_proof {
            self.last_fresh_wrapped_match = Some((body_reg, proof));
        }
        if scalar_ok {
            self.last_fresh_scalar_option_match = Some((body_reg, expr_ty));
        }
        Ok(body_reg)
    }

    /// Lower a dense integer match as a Switch terminator with one block per
    /// arm and a default block. Each arm stores its result into a temp local
    /// then jumps to a merge block; the merge block loads and returns it.
    fn lower_int_switch(
        &mut self,
        discriminant: VReg,
        result_ty: TypeId,
        cases: Vec<(i64, &HirExpr)>,
        default: &HirExpr,
    ) -> MirLowerResult<(VReg, Option<super::lowering_core::WrappedConfirmProof>, bool)> {
        use crate::mir::effects::LocalKind;
        use crate::mir::function::MirLocal;

        // Temp local for merged result.
        let temp_local_index = self.with_func(|func, _| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$switch_merge_{}", index),
                ty: result_ty,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            index
        })?;
        let temp_addr = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: temp_local_index,
            });
            addr
        })?;

        // Allocate one block per case + default + merge, and seal the current
        // block with a Switch terminator.
        let merge_id = self.with_func(|func, _| func.new_block())?;
        let default_id = self.with_func(|func, _| func.new_block())?;
        let case_blocks: Vec<_> = cases
            .iter()
            .map(|(k, _)| self.with_func(|func, _| func.new_block()).map(|b| (*k, b)))
            .collect::<MirLowerResult<Vec<_>>>()?;
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.terminator = crate::mir::Terminator::Switch {
                discriminant,
                cases: case_blocks.iter().map(|(k, b)| (*k, *b)).collect(),
                default: default_id,
            };
        })?;

        let mut merged_wrapped_proof: Option<Option<super::lowering_core::WrappedConfirmProof>> = None;
        let mut all_scalar_ok = true;
        let saved_zero_int_locals = self.zero_int_locals.clone();
        let saved_capacity_sources = self.array_capacity_local_sources.clone();

        // Lower each arm body into its block, store result, jump to merge.
        for ((_, arm_body), (_, arm_block)) in cases.iter().zip(case_blocks.iter()) {
            self.zero_int_locals = saved_zero_int_locals.clone();
            self.array_capacity_local_sources = saved_capacity_sources.clone();
            self.set_current_block(*arm_block)?;
            let v = self.lower_expr(arm_body)?;
            let arm_plain_call = self.last_plain_call.clone();
            let arm_proof =
                self.confirm_wrapped_expr_for_slot(arm_body, v, result_ty, arm_plain_call.as_ref(), true)?;
            merged_wrapped_proof = Some(match (merged_wrapped_proof, arm_proof) {
                (None, p) => p,
                (Some(Some(prev)), Some(p)) => self.merge_wrapped_confirm_proof(prev, p),
                (Some(_), _) => None,
            });
            all_scalar_ok &= self.confirm_scalar_option_expr_for_slot(arm_body, v, result_ty, true)?;
            let v = self.box_scalar_join_arm(result_ty, arm_body.ty, v)?;
            self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Store {
                    addr: temp_addr,
                    value: v,
                    ty: result_ty,
                });
            })?;
            self.finalize_block_jump(merge_id)?;
        }

        // Default arm.
        self.zero_int_locals = saved_zero_int_locals;
        self.array_capacity_local_sources = saved_capacity_sources;
        self.set_current_block(default_id)?;
        let v = self.lower_expr(default)?;
        let default_plain_call = self.last_plain_call.clone();
        let default_proof =
            self.confirm_wrapped_expr_for_slot(default, v, result_ty, default_plain_call.as_ref(), true)?;
        merged_wrapped_proof = Some(match (merged_wrapped_proof, default_proof) {
            (None, p) => p,
            (Some(Some(prev)), Some(p)) => self.merge_wrapped_confirm_proof(prev, p),
            (Some(_), _) => None,
        });
        all_scalar_ok &= self.confirm_scalar_option_expr_for_slot(default, v, result_ty, true)?;
        let v = self.box_scalar_join_arm(result_ty, default.ty, v)?;
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Store {
                addr: temp_addr,
                value: v,
                ty: result_ty,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        // Merge block: load the result and return it.
        self.zero_int_locals.clear();
        self.array_capacity_local_sources.clear();
        self.set_current_block(merge_id)?;
        let dest = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Load {
                dest,
                addr: temp_addr,
                ty: result_ty,
            });
            dest
        })?;
        Ok((dest, merged_wrapped_proof.flatten(), all_scalar_ok))
    }
}
