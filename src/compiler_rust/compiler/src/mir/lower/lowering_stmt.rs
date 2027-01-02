//! Statement lowering for MIR
//!
//! This module contains methods for lowering HIR statements to MIR instructions,
//! including control flow (if, while, loop, break, continue) and assignments.

use super::lowering_core::{ArrayAppendPtrs, LoopContext, MirLowerResult, MirLowerer};
use crate::hir::{BinOp, HirContract, HirExpr, HirExprKind, HirStmt, HirType, TypeId};
use crate::mir::blocks::Terminator;
use crate::mir::effects::CallTarget;
use crate::mir::effects::LocalKind;
use crate::mir::function::MirLocal;
use crate::mir::instructions::{MirInst, UnitOverflowBehavior, VReg};

pub(super) const MAX_ARRAY_DESTRUCTURING_DEPTH: usize = 64;

/// Bound on how deep `if_merge_tail_value_ty` walks nested tail `if`s before
/// giving up. Generated HIR can nest arbitrarily; the recursion must stay
/// finite without a stack probe.
const IF_MERGE_TY_MAX_DEPTH: usize = 64;

/// HIR type of the value a statement list leaves in `last_expr_value`, i.e. the
/// value a tail-position `if`/`elif` chain merges into its temp local.
///
/// Only the *tail* statement can produce that value (`HirStmt::Expr` sets
/// `last_expr_value`; a nested tail `if` merges its own arms first). Returns
/// `None` when the block ends in something that leaves no value.
/// HIR type of the tail value left in `last_expr_value` by `stmts`, if any.
pub(super) fn tail_expr_type(stmts: &[HirStmt]) -> Option<TypeId> {
    if_merge_tail_value_ty(stmts, 0)
}

fn if_merge_tail_value_ty(stmts: &[HirStmt], depth: usize) -> Option<TypeId> {
    if depth > IF_MERGE_TY_MAX_DEPTH {
        return None;
    }
    match stmts.last()? {
        // The "no arm matched" tail of a statement match diverges: it leaves
        // no value, exactly like the missing `else` it replaced. Counting its
        // NIL type would demote a float merge slot to I64 and zero the value.
        HirStmt::Expr(expr) if expr.is_match_exhausted_panic() => None,
        HirStmt::Expr(expr) => Some(expr.ty),
        HirStmt::If {
            then_block, else_block, ..
        } => {
            let then_ty = if_merge_tail_value_ty(then_block, depth + 1);
            let else_ty = else_block
                .as_ref()
                .and_then(|stmts| if_merge_tail_value_ty(stmts, depth + 1));
            // A nested tail `if` yields its own merge slot type, so combine
            // its arms with the same rule `if_merge_local_ty` uses for that slot.
            if_merge_combine_arm_tys(then_ty, else_ty)
        }
        _ => None,
    }
}

/// Type for the `__if_merge_*` temp local an `if` STATEMENT in value (tail)
/// position merges its arms through.
///
/// Historically hardcoded `TypeId::I64`. That silently ZEROED every float:
/// `compile_store` derives the slot's Cranelift type from `MirLocal.ty`, finds
/// `I64` where the arm produced an `F64` value, matches no coercion arm, and
/// falls through to `create_default` — `iconst(I64, 0)`. So
/// `fn f(x: f64) -> f64:` with a tail `if`/`else` block returned `0.0` for every
/// input (`doc/08_tracking/bug/std_math_abs_f64_returns_zero_2026-08-08.md`;
/// `math_abs(-3.0) == 0.0`).
///
/// Narrow on purpose: only floats switch away from `I64`, and only when every
/// value-producing arm agrees on the same float type. Every other shape keeps
/// the previous `I64` slot, so this cannot perturb int/bool/heap merges.
fn if_merge_is_int(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
    )
}

fn if_merge_combine_arm_tys(then_ty: Option<TypeId>, else_ty: Option<TypeId>) -> Option<TypeId> {
    let is_float = |ty: TypeId| matches!(ty, TypeId::F32 | TypeId::F64);
    match (then_ty, else_ty) {
        (Some(a), Some(b)) if a == b => Some(a),
        // Mixed f32/f64 arms (e.g. an f32 enum payload binding beside an
        // unsuffixed float literal, which defaults to f64): widen to f64.
        (Some(TypeId::F32), Some(TypeId::F64)) | (Some(TypeId::F64), Some(TypeId::F32)) => Some(TypeId::F64),
        // One float arm + one plain integer arm (`1.5` vs the literal `2` in an
        // f64 fn): merge as the float; the integer arm is converted at its store.
        (Some(a), Some(b)) if is_float(a) && if_merge_is_int(b) => Some(a),
        (Some(a), Some(b)) if is_float(b) && if_merge_is_int(a) => Some(b),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        _ => None,
    }
}

fn if_merge_local_ty(then_block: &[HirStmt], else_block: Option<&Vec<HirStmt>>) -> TypeId {
    let then_ty = if_merge_tail_value_ty(then_block, 0);
    let else_ty = else_block.and_then(|stmts| if_merge_tail_value_ty(stmts, 0));
    match if_merge_combine_arm_tys(then_ty, else_ty) {
        Some(ty) if matches!(ty, TypeId::F32 | TypeId::F64) => ty,
        _ => TypeId::I64,
    }
}

impl<'a> MirLowerer<'a> {
    /// Assign a runtime array value into an array-shaped lvalue pattern.
    ///
    /// Pure-Simple HIR represents `[a, [b, c]] = value` with `Array` expression
    /// nodes on the left-hand side.  Those nodes are patterns, not addressable
    /// array literals, so recursively extract their elements before lowering
    /// the leaf lvalues.  Keep malformed/generated HIR from exhausting the Rust
    /// stack by enforcing the same finite-owner expectation explicitly.
    pub(super) fn lower_array_destructuring_assign(
        &mut self,
        elements: &[HirExpr],
        value_reg: VReg,
        depth: usize,
    ) -> MirLowerResult<()> {
        if depth > MAX_ARRAY_DESTRUCTURING_DEPTH {
            return Err(super::lowering_core::MirLowerError::Unsupported(format!(
                "array destructuring nesting exceeds {MAX_ARRAY_DESTRUCTURING_DEPTH} levels"
            )));
        }

        for (index, target) in elements.iter().enumerate() {
            let index_reg = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::ConstInt {
                        dest,
                        value: index as i64,
                    });
                dest
            })?;
            let raw_element = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_array_get"),
                    args: vec![value_reg, index_reg],
                });
                dest
            })?;

            if let HirExprKind::Array(nested) = &target.kind {
                self.lower_array_destructuring_assign(nested, raw_element, depth + 1)?;
                continue;
            }

            // rt_array_get crosses the RuntimeValue boundary. Decode scalar
            // leaves exactly as ordinary typed array indexing does; aggregate
            // and erased leaves already have their storage representation.
            let element_reg = match target.ty {
                TypeId::U64 => self.unbox_u64_runtime_value(raw_element)?,
                TypeId::F32 | TypeId::F64 => self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block)
                        .unwrap()
                        .instructions
                        .push(MirInst::UnboxFloat {
                            dest,
                            value: raw_element,
                        });
                    dest
                })?,
                TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::BOOL => self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block)
                        .unwrap()
                        .instructions
                        .push(MirInst::UnboxInt {
                            dest,
                            value: raw_element,
                        });
                    dest
                })?,
                _ => raw_element,
            };
            let element_reg = self.copy_if_value_type(element_reg, target.ty)?;
            let addr_reg = self.lower_lvalue(target)?;
            self.with_func(|func, current_block| {
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::Store {
                        addr: addr_reg,
                        value: element_reg,
                        ty: target.ty,
                    });
            })?;
        }

        Ok(())
    }

    /// True when a HIR expression may evaluate to an existing PLACE -- either a
    /// direct place read (local/global/field/index) or a control-flow / block
    /// wrapper whose value branches/tail can return one (`if`, `let-in` /
    /// `match`, block tail). Used by the array-local-alias and value-struct
    /// copy guards so `var m = if cond: xs else: ys` gets a private
    /// `rt_array_copy` instead of aliasing `xs` or `ys`.
    pub(super) fn hir_expr_is_place(kind: &HirExprKind) -> bool {
        match kind {
            HirExprKind::Local(_)
            | HirExprKind::Global(_)
            | HirExprKind::FieldAccess { .. }
            | HirExprKind::Index { .. } => true,
            HirExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                Self::hir_expr_is_place(&then_branch.kind)
                    || else_branch
                        .as_ref()
                        .is_some_and(|else_expr| Self::hir_expr_is_place(&else_expr.kind))
            }
            HirExprKind::LetIn { body, .. } => Self::hir_expr_is_place(&body.kind),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => stmts
                .last()
                .is_some_and(|stmt| matches!(stmt, HirStmt::Expr(expr) if Self::hir_expr_is_place(&expr.kind))),
            HirExprKind::ContractOld(inner) => Self::hir_expr_is_place(&inner.kind),
            _ => false,
        }
    }

    /// Snapshot an array produced by a control-flow wrapper (`if`, `let-in`,
    /// block tail) whose branch/tail can evaluate to an existing place before
    /// reassigning an existing local or global slot (`jit_if_expression_array_aliases_source`).
    /// Direct place reads continue through `stored_array_copy` so loop-rebind
    /// and release proofs remain untouched.
    fn copy_control_flow_array_place(
        &mut self,
        value: &HirExpr,
        val_reg: VReg,
        target_ty: TypeId,
        value_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        let is_direct_place = matches!(
            value.kind,
            HirExprKind::Local(_)
                | HirExprKind::Global(_)
                | HirExprKind::FieldAccess { .. }
                | HirExprKind::Index { .. }
        );
        let has_array_type = self
            .type_registry
            .and_then(|tr| tr.get_array_element(target_ty).or_else(|| tr.get_array_element(value_ty)))
            .is_some();
        if is_direct_place || !Self::hir_expr_is_place(&value.kind) || !has_array_type || self.is_array_copy_reg(val_reg)? {
            return Ok(val_reg);
        }
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_array_copy"),
                args: vec![val_reg],
            });
            dest
        })
    }

    fn emit_runtime_pool_safepoint(&mut self) -> MirLowerResult<()> {
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_pool_safepoint"),
                args: vec![],
            });
        })
    }

    pub(super) fn lower_stmt(&mut self, stmt: &HirStmt, contract: Option<&HirContract>) -> MirLowerResult<()> {
        if matches!(stmt, HirStmt::While { .. } | HirStmt::For { .. } | HirStmt::Loop { .. }) {
            self.forget_stale_len_sources(stmt);
        }
        self.lower_marked_stmt(stmt, contract)?;
        self.forget_stale_len_sources(stmt);
        self.forget_stale_capacity_sources(stmt);
        self.forget_stale_zero_int_locals(stmt);
        Ok(())
    }

    fn lower_marked_stmt(&mut self, stmt: &HirStmt, contract: Option<&HirContract>) -> MirLowerResult<()> {
        match Self::bdd_example_marker(stmt) {
            Some(true) => {
                self.lower_stmt_kind(stmt, contract)?;
                self.open_example_scope()
            }
            Some(false) => {
                self.close_example_scope()?;
                self.lower_stmt_kind(stmt, contract)
            }
            None => self.lower_stmt_kind(stmt, contract),
        }
    }

    fn lower_stmt_kind(&mut self, stmt: &HirStmt, contract: Option<&HirContract>) -> MirLowerResult<()> {
        match stmt {
            HirStmt::Let {
                local_index,
                ty: declared_ty,
                value,
            } => {
                self.record_zero_int_local(*local_index, value.as_ref());
                if value.as_ref().is_some_and(|v| !Self::is_raw_scalar_type(v.ty) && self.is_plain_scalar_join(v)) {
                    self.plain_join_locals.insert(*local_index);
                }
                if value
                    .as_ref()
                    .is_some_and(|v| !Self::is_raw_scalar_type(v.ty) && self.is_array_optional_element(v))
                {
                    self.array_elem_option_locals.insert(*local_index);
                }
                if let (Some(filled), Some(HirExprKind::MethodCall { method, args, .. })) =
                    (self.accessor_option_locals.get_mut(local_index), value.as_ref().map(|v| &v.kind))
                {
                    *filled = args.is_empty() && matches!(method.as_str(), "first" | "last" | "pop");
                }
                let mut effective_declared_ty = *declared_ty;
                self.with_func(|func, _| {
                    let param_count = func.params.len();
                    if *local_index >= param_count {
                        let local_slot = *local_index - param_count;
                        while func.locals.len() <= local_slot {
                            let index = param_count + func.locals.len();
                            let ty = if index == *local_index {
                                *declared_ty
                            } else {
                                TypeId::ANY
                            };
                            func.locals.push(MirLocal {
                                name: format!("$block_local_{}", index),
                                ty,
                                kind: LocalKind::Local,
                                is_ghost: false,
                            });
                        }
                        if let Some(local) = func.locals.get_mut(local_slot) {
                            effective_declared_ty = local.ty;
                        }
                    }
                })?;
                if self.dead_append_array_locals.contains(local_index) {
                    self.record_len_local_source(*local_index, None);
                    self.record_array_capacity_local_source(*local_index, None);
                    return Ok(());
                }
                if let Some(val) = value {
                    let declared_elem_ty = self
                        .type_registry
                        .and_then(|tr| tr.get(effective_declared_ty))
                        .and_then(|ty| match ty {
                            HirType::Array { element, .. } => Some(*element),
                            _ => None,
                        });
                    let is_u8_array_declared = declared_elem_ty == Some(TypeId::U8);
                    let declared_packed_array = match declared_elem_ty {
                        Some(TypeId::U8) => Some(("rt_byte_array_new", "rt_typed_bytes_u8_push", 1024i64)),
                        Some(TypeId::U64) => Some(("rt_array_new_with_cap_u64", "rt_typed_words_u64_push", 16i64)),
                        _ => None,
                    };

                    if let Some((alloc_fn, push_fn, default_cap)) = declared_packed_array {
                        if let HirExprKind::Array(elements) = &val.kind {
                            if elements.is_empty() {
                                // Empty [u8]/[u64] literal: allocate a packed buffer with default capacity.
                                let local_idx = *local_index;
                                let array_reg = self.with_func(|func, current_block| {
                                    let capacity = func.new_vreg();
                                    let array = func.new_vreg();
                                    let addr = func.new_vreg();
                                    let block = func.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::ConstInt {
                                        dest: capacity,
                                        value: default_cap,
                                    });
                                    block.instructions.push(MirInst::Call {
                                        dest: Some(array),
                                        target: CallTarget::from_name(alloc_fn),
                                        args: vec![capacity],
                                    });
                                    block.instructions.push(MirInst::LocalAddr {
                                        dest: addr,
                                        local_index: local_idx,
                                    });
                                    block.instructions.push(MirInst::Store {
                                        addr,
                                        value: array,
                                        ty: effective_declared_ty,
                                    });
                                    array
                                })?;
                                if self.block_array_release
                                    && self.array_move_sites.block_release_locals.contains(&local_idx)
                                {
                                    self.block_release_ready.insert(local_idx, effective_declared_ty);
                                } else if self.block_array_release
                                    && !self.struct_release_ready.contains(&local_idx)
                                    && (self.array_move_sites.array_transfer_holders.contains_key(&local_idx)
                                        || self.array_move_sites.array_transfer_sources.contains_key(&local_idx))
                                {
                                    self.record_object_unscoped(local_idx, array_reg)?;
                                }
                                self.record_len_local_source(*local_index, Some(val));
                                self.record_array_capacity_local_source(*local_index, Some(val));
                                return Ok(());
                            } else if !is_u8_array_declared
                                || self.array_push_returns_header
                                || elements.len() <= super::lowering_expr_collection::ARRAY_LITERAL_REPEAT_MIN
                                || !Self::repeat_scalar_element(&elements[0])
                                || !elements.iter().all(|elem| elem == &elements[0])
                            {
                                // Non-empty [u8]/[u64] literal: bare integer literals default to I64 in HIR,
                                // so the element type check in lower_array_expr misses this case.
                                // Use declared_ty here to emit packed storage.
                                let capacity = elements.len() as i64;
                                // Clone elements to avoid borrowing `self` while calling methods.
                                let elements: Vec<_> = elements.to_vec();
                                let local_idx = *local_index;
                                let capacity_reg = self.with_func(|func, current_block| {
                                    let reg = func.new_vreg();
                                    let block = func.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::ConstInt {
                                        dest: reg,
                                        value: capacity,
                                    });
                                    reg
                                })?;
                                let mut array_reg = self.with_func(|func, current_block| {
                                    let dest = func.new_vreg();
                                    let block = func.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::Call {
                                        dest: Some(dest),
                                        target: CallTarget::from_name(alloc_fn),
                                        args: vec![capacity_reg],
                                    });
                                    dest
                                })?;
                                for elem in &elements {
                                    let value_reg = self.lower_expr(elem)?;
                                    let pushed = self.with_func(|func, current_block| {
                                        let dest = func.new_vreg();
                                        let block = func.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::Call {
                                            dest: Some(dest),
                                            target: CallTarget::from_name(push_fn),
                                            args: vec![array_reg, value_reg],
                                        });
                                        dest
                                    })?;
                                    if self.array_push_returns_header {
                                        array_reg = pushed;
                                    }
                                }
                                self.with_func(|func, current_block| {
                                    let addr = func.new_vreg();
                                    let block = func.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::LocalAddr {
                                        dest: addr,
                                        local_index: local_idx,
                                    });
                                    block.instructions.push(MirInst::Store {
                                        addr,
                                        value: array_reg,
                                        ty: effective_declared_ty,
                                    });
                                })?;
                                if self.block_array_release
                                    && self.array_move_sites.block_release_locals.contains(&local_idx)
                                {
                                    self.block_release_ready.insert(local_idx, effective_declared_ty);
                                } else if self.block_array_release
                                    && !self.struct_release_ready.contains(&local_idx)
                                    && (self.array_move_sites.array_transfer_holders.contains_key(&local_idx)
                                        || self.array_move_sites.array_transfer_sources.contains_key(&local_idx))
                                {
                                    self.record_object_unscoped(local_idx, array_reg)?;
                                }
                                self.record_len_local_source(*local_index, Some(val));
                                self.record_array_capacity_local_source(*local_index, Some(val));
                                return Ok(());
                            }
                        }
                    }

                    // Todo 898 (a): this `Let` binds a pushed place's result and
                    // the block-end release proof owns the slot
                    // (`push_copy_lets`), so it binds a private copy: the
                    // push hands back the place's own buffer, and without
                    // the copy `var s = r.push(1); s.push(2)` grew `r` on
                    // this lane only. Lanes with no release never copy.
                    let push_copy_let =
                        self.block_array_release && self.array_move_sites.push_copy_lets.contains(local_index);
                    let is_array_ty = |ty: TypeId| self.type_registry.is_some_and(|tr| tr.get_array_element(ty).is_some());
                    let is_pushed_place = push_copy_let
                        && (super::array_move::pushed_array_place(val, &is_array_ty).is_some()
                            || super::array_move::pushed_chain_head(val, &is_array_ty).is_some());
                    let stmt_temp_base = self.stmt_temp_regs.len();
                    let track_coerced_struct_init = !self.variant_tests_shadowed
                        && !self.option_payload_helpers_shadowed
                        && self
                            .struct_return_releases
                            .literal_coerced_locals
                            .contains(local_index)
                        && matches!(val.kind, HirExprKind::StructInit { .. })
                        && !(self.block_array_release && self.array_move_sites.block_release_locals.contains(local_index));
                    let prev_track_coerced = self.track_struct_init_coerced_tokens;
                    self.track_struct_init_coerced_tokens = track_coerced_struct_init;
                    let lower_res = if is_u8_array_declared {
                        match &val.kind {
                            HirExprKind::ArrayRepeat { value, count } => {
                                self.lower_array_repeat_expr(value, count, effective_declared_ty)
                            }
                            HirExprKind::Array(elements) if !elements.is_empty() => {
                                let count_expr = HirExpr {
                                    kind: HirExprKind::Integer(elements.len() as i64),
                                    ty: TypeId::I64,
                                };
                                self.lower_u8_array_repeat_expr(&elements[0], &count_expr)
                            }
                            _ => self.lower_expr(val),
                        }
                    } else {
                        self.lower_expr_for_slot(effective_declared_ty, val)
                    };
                    self.track_struct_init_coerced_tokens = prev_track_coerced;
                    let raw_vreg = lower_res?;
                    // `val y: f64 = 3` — the literal is a float constant.
                    let vreg = self.float_slot_from_int_literal(effective_declared_ty, val, raw_vreg)?;
                    let local_idx = *local_index;
                    if self.slice_lambda_candidates.contains(&local_idx) && matches!(val.kind, HirExprKind::Lambda { .. })
                        && self.closure_returns_fresh_slice(vreg)?
                    {
                        self.fresh_text_lambdas.insert(local_idx);
                    }
                    let value_ty = if vreg != raw_vreg { effective_declared_ty } else { val.ty };

                    // Bug (seed_array_local_alias_cow_bypass_2026-07-17): `var c = arr`
                    // for an array-typed `arr` aliased the SAME rt_array heap handle
                    // across both bindings on the default JIT path (`bin/simple run`
                    // dispatches to `run_file_jit` -> this Rust `lower_to_mir`, a
                    // sibling of the pure-Simple compiler's MIR lowering fixed by bug
                    // #186's `maybe_copy_array_value` in
                    // src/compiler/50.mir/mir_lowering_stmts.spl). Runtime arrays are
                    // heap-allocated, POINTER-represented handles (`RuntimeArray`), so
                    // lowering a plain local-bind straight through to `Store` only
                    // copies the i64 handle, not the backing element buffer -- `c[0] =
                    // 99` then mutates the exact same heap array `arr` still points
                    // to, violating "arrays are value types". (The tree-walking
                    // interpreter path, `SIMPLE_EXECUTION_MODE=interpret`, was already
                    // correct here -- `env.get(name).clone()` Arc-clones and
                    // `Arc::make_mut` privatizes on next mutation -- so only this JIT
                    // lowering path needed the fix.)
                    //
                    // Materialize a private shallow copy (`rt_array_copy`, exact
                    // tagged-word-preserving semantics) when the initializer is a
                    // PLACE read of an EXISTING array binding (a plain local/global
                    // read, a field projection, an index projection) -- skipped for a
                    // FRESH aggregate initializer (an array literal, a call result:
                    // nothing else names that heap memory yet, so aliasing the fresh
                    // local is harmless).
                    //
                    // `[u8]` used to be carved out here on the grounds that
                    // rt_array_copy's rt_array_push-based loop "does not
                    // understand" the byte-packed heap layout. That reason is
                    // stale and was verified so before this change: BOTH
                    // runtimes reproduce the source layout rather than
                    // flattening it -- runtime/src/value/collections.rs
                    // branches on `is_byte_packed()` into rt_byte_array_new +
                    // copy_nonoverlapping::<u8>, and src/runtime/runtime_native.c
                    // branches on RT_CORE_ARRAY_FLAG_BYTES into a memcpy with
                    // elem_size 1.
                    //
                    // The carve-out was not harmless: skipping the copy ALIASES
                    // the source buffer, so `val cp = bs` and by-value argument
                    // passing gave the JIT lane reference semantics for byte
                    // arrays while the interpreter (Arc clone + make_mut) kept
                    // value semantics. The two engines therefore disagreed about
                    // the same source text, silently. Measured 2026-09-18 on
                    // test/fixtures/engine_differential/packed_array_value_semantics.spl:
                    // interpret printed arg_orig0=1 u8_copy1=2, JIT printed
                    // arg_orig0=99 u8_copy1=99 -- the fixture's own definition of
                    // an engine with reference semantics.
                    let array_copy_ty = self.type_registry.and_then(|tr| {
                        if tr.get_array_element(effective_declared_ty).is_some() {
                            Some(effective_declared_ty)
                        } else if tr.get_array_element(value_ty).is_some() {
                            Some(value_ty)
                        } else {
                            None
                        }
                    });
                    let is_array_place_alias = is_pushed_place
                        || Self::hir_expr_is_place(&val.kind) && array_copy_ty.is_some();
                    // A provably dead, uniquely owned source hands its buffer
                    // over instead (`array_move.rs`): the JIT lane never frees
                    // the copy, so `var o = st.output; ...; st = St(output: o)`
                    // retained one stale copy per round-trip.
                    let val_key = val as *const HirExpr as usize;
                    let force_deep_copy =
                        !self.deep_array_copies.is_empty() && self.deep_array_copies.contains(&val_key);
                    let is_array_place_alias =
                        is_array_place_alias && (force_deep_copy || !self.array_move_sites.let_locals.contains(&local_idx));
                    let vreg = if is_array_place_alias {
                        if let Some(copy_ty) = array_copy_ty.filter(|_| force_deep_copy) {
                            self.copy_container_value_with_depth(vreg, copy_ty, None)?
                        } else {
                            self.with_func(|func, current_block| {
                                let dest = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: Some(dest),
                                    target: CallTarget::from_name("rt_array_copy"),
                                    args: vec![vreg],
                                });
                                dest
                            })?
                        }
                    } else {
                        vreg
                    };
                    let vreg = self.own_fresh_text_write(local_idx, val, vreg)?;
                    // S1 block-end release: the register that holds a buffer
                    // no other binding can reach (a fresh literal, or the
                    // private copy just emitted). The slot is released only
                    // if this exact register is what gets stored below.
                    // S3: or the result of a direct call to a function that
                    // returns a fresh array (`BorrowSummary::returns_fresh`),
                    // confirmed to be the register that call produced.
                    let fresh_call_result = match &val.kind {
                        HirExprKind::Call { func, .. } => match &func.kind {
                            HirExprKind::Global(name) => {
                                self.borrow_summary.returns_fresh(name).is_some()
                                    && self.last_plain_call.as_ref().is_some_and(|(n, r)| n == name && *r == vreg)
                            }
                            _ => false,
                        },
                        _ => false,
                    };
                    let fresh_array_vreg = (is_array_place_alias
                        || fresh_call_result
                        || matches!(val.kind, HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. }))
                    .then_some(vreg);
                    let fresh_string_vreg = (matches!(effective_declared_ty, TypeId::STRING | TypeId::ANY)
                        && matches!(value_ty, TypeId::STRING | TypeId::ANY)
                        && self.is_owned_fresh_text(val, vreg))
                    .then_some(vreg);
                    // Object release: the register is the result of the
                    // `StructInit` just emitted (one `rt_alloc` block), not an
                    // `@inject` constructor call or a builtin conversion.
                    let fresh_object_vreg = if matches!(val.kind, HirExprKind::StructInit { .. })
                        && self.array_move_sites.block_release_locals.contains(&local_idx)
                    {
                        self.with_func(|func, current_block| {
                            func.block_mut(current_block).is_some_and(|block| {
                                matches!(block.instructions.last(),
                                    Some(MirInst::StructInit { dest, .. }) if *dest == vreg)
                            })
                        })?
                        .then_some(vreg)
                    } else if self.array_move_sites.block_release_locals.contains(&local_idx) {
                        // Todo 611: the result of a fresh class factory,
                        // confirmed to be the register its plain call
                        // produced. Any other dispatch is simply not released.
                        match &val.kind {
                            HirExprKind::Call { func, .. } => match &func.kind {
                                HirExprKind::Global(name)
                                    if self.borrow_summary.returns_fresh_object(name) == Some(effective_declared_ty)
                                        && self
                                            .last_plain_call
                                            .as_ref()
                                            .is_some_and(|(n, r)| n == name && *r == vreg) =>
                                {
                                    Some(vreg)
                                }
                                _ => None,
                            },
                            // A method factory `recv.m(..)`: the register is
                            // the `MethodCallStatic` of the fresh `T.m`.
                            HirExprKind::MethodCall { .. } => self
                                .type_registry
                                .and_then(|registry| super::object_borrow::method_factory_key(registry, val))
                                .filter(|key| {
                                    self.borrow_summary.returns_fresh_object(key) == Some(effective_declared_ty)
                                        && self
                                            .last_method_result
                                            .as_ref()
                                            .is_some_and(|(n, r)| n == key && *r == vreg)
                                })
                                .map(|_| vreg),
                            _ => None,
                        }
                    } else {
                        None
                    };

                    // Wrap value in union if assigning to a union type
                    let vreg = self.emit_union_wrap_if_needed(effective_declared_ty, value_ty, vreg)?;

                    // Emit unit bound check if assigning to a unit type with constraints
                    self.emit_unit_bound_check(effective_declared_ty, vreg)?;

                    // Box a raw scalar initializer into an ANY-declared local, so
                    // later ANY-typed reads (print/to_text, boxing-aware dispatch)
                    // see a tagged RuntimeValue instead of a raw scalar whose low
                    // 3 bits get misread as tag bits. This is the SAME block the
                    // `HirExprKind::Global` assign arm already runs (see below in
                    // this file); `HirStmt::Let` was simply missing it, so
                    //     val x: Any = 42     -> x.to_text() gave a DENORMAL FLOAT
                    //     val b: Any = true   -> b.to_text() gave "nil"
                    //     val f: Any = 10.0   -> f.to_text() gave "0"
                    // while the values themselves stayed intact (`x == 42` is true).
                    // Text/heap values were already fine: they arrive tagged.
                    //
                    // Bool goes through `rt_value_bool`, not BoxInt -- see the
                    // matching note in lowering_expr_call.rs::box_arg_for_any_param.
                    //
                    // A nullable scalar `T?` is the SAME kind of slot: it must be
                    // able to hold tagged nil, so it too stores a tagged
                    // RuntimeValue. `slot_holds_tagged_value` covers both, which is
                    // what fixes `val x: i64? = 42` printing a denormal float.
                    let vreg = self.box_scalar_for_tagged_slot(effective_declared_ty, value_ty, vreg)?;

                    // ...and the exact mirror. A RAW scalar slot fed by a
                    // TAGGED value must be untagged, or the local keeps
                    // `v << 3`. A generic function's return slot is `ANY`
                    // (a single-uppercase type parameter resolves to
                    // TypeId::ANY, type_resolver.rs), so `HirStmt::Return`
                    // boxes it on the way out; without this mirror
                    // `var n: i64 = ident(3)` stores 24. See
                    // doc/08_tracking/bug/generic_struct_field_untagged_payload_seed_2026-08-21.md.
                    let vreg = self.unbox_scalar_for_raw_slot(effective_declared_ty, value_ty, vreg)?;

                    // Track tagged status: if storing a tagged VReg, mark the local as tagged
                    if self.tagged_vregs.contains(&vreg) {
                        self.tagged_locals.insert(local_idx);
                    } else {
                        self.tagged_locals.remove(&local_idx);
                    }

                    // F1/S5 site G — binding an existing declared value-type
                    // PLACE is a copy site (`val b = a`). Fresh call and
                    // constructor results already have unique ownership and
                    // transfer directly into the binding; copying those
                    // results can reinterpret an aggregate return value as an
                    // aliased heap handle during staged bootstrap.
                    let pre_copy_vreg = vreg;
                    let stmt_key = stmt as *const HirStmt as usize;
                    let is_synthetic_subject = self
                        .state
                        .try_current_func()
                        .ok()
                        .and_then(|f| {
                            if local_idx < f.params.len() {
                                None
                            } else {
                                f.locals.get(local_idx - f.params.len()).map(|l| l.name.as_str())
                            }
                        })
                        .is_some_and(|n| n.starts_with("$coalesce_subject") || n.starts_with("$try_subject"));
                    if is_synthetic_subject && self.expr_is_fresh_wrapped_call(val) {
                        self.fresh_wrapped_subject_locals.insert(local_idx);
                    } else {
                        self.fresh_wrapped_subject_locals.remove(&local_idx);
                    }
                    // A planned value-struct store (`decide_struct`) keeps its
                    // copy: the copy is where its array fields get private buffers.
                    let elide_place_copy = is_synthetic_subject
                        || (self.struct_copy_elided_lets.contains(&stmt_key)
                            && !self.param_copy_binds.contains_key(&stmt_key)
                            && !self.struct_array_copies.contains_key(&(val as *const HirExpr as usize)));
                    let yields_shared = self.hir_expr_yields_shared_struct(val);
                    let vreg = if (yields_shared && !elide_place_copy)
                        || self.pending_struct_array_copies.contains_key(&vreg)
                    {
                        self.copy_if_value_type(vreg, effective_declared_ty)?
                    } else {
                        vreg
                    };
                    if yields_shared && vreg == pre_copy_vreg && !self.is_array_copy_reg(vreg)? {
                        self.uncopied_shared_locals.insert(local_idx);
                    } else {
                        self.uncopied_shared_locals.remove(&local_idx);
                    }
                    // A planned `val x = m` of an entry-copy parameter is
                    // confirmed only when this binding really deep-copied.
                    if vreg != pre_copy_vreg && self.param_copy_binds.contains_key(&(stmt as *const HirStmt as usize)) {
                        self.param_copy_binds_ok.insert(stmt as *const HirStmt as usize);
                    }

                    // Returned-struct release (b): the slot holds exactly the
                    // block a fresh-struct callee returned through the plain
                    // call arm. See `returned_struct_free`.
                    if vreg == raw_vreg
                        && self.struct_return_releases.release_locals.contains(&local_idx)
                        && (self.is_plain_fresh_struct_call(val, raw_vreg)
                            || (self.struct_return_releases.wrapped_locals.contains(&local_idx)
                                && {
                                    let plain_call = self.last_plain_call.clone();
                                    self.confirm_wrapped_expr_for_slot(
                                        val,
                                        raw_vreg,
                                        effective_declared_ty,
                                        plain_call.as_ref(),
                                        false,
                                    )?
                                    .is_some()
                                }))
                    {
                        self.struct_release_ready.insert(local_idx);
                    }
                    // ...or the call-site snapshot a `\x: x` closure call
                    // returned (`closure_owned_results`), stored with no copy.
                    if vreg == raw_vreg
                        && self.struct_return_releases.release_locals.contains(&local_idx)
                        && self.struct_return_releases.bind_locals.contains_key(&local_idx)
                        && self.closure_owned_results.get(&vreg).is_some_and(|t| {
                            self.struct_return_releases.closure_result_types.get(&local_idx) == Some(t)
                        })
                    {
                        self.struct_release_ready.insert(local_idx);
                    }
                    // ...or the block of a struct literal: the register is the
                    // `StructInit` just emitted (not an `@inject` constructor
                    // call or any other lowering of the literal). On the JIT
                    // lane a slot the todo-611 object release already proved
                    // stays with that path (it also frees owned text/array
                    // fields), so its behaviour there is unchanged.
                    if vreg == raw_vreg
                        && self.struct_return_releases.literal_locals.contains_key(&local_idx)
                        && !(self.block_array_release && self.array_move_sites.block_release_locals.contains(&local_idx))
                        && self.with_func(|func, current_block| {
                            func.block_mut(current_block).is_some_and(|block| {
                                matches!(block.instructions.last(),
                                    Some(MirInst::StructInit { dest, type_id, .. })
                                        if *dest == vreg && *type_id == effective_declared_ty)
                            })
                        })?
                    {
                        self.struct_release_ready.insert(local_idx);
                        if let Some(tokens) = self.struct_init_coerced_tokens.remove(&vreg) {
                            let mut slots = Vec::with_capacity(tokens.len());
                            for (release_fn, tok_vregs) in tokens {
                                let mut arg_locals = Vec::with_capacity(tok_vregs.len());
                                for tok_vreg in tok_vregs {
                                    let tok_local = self.with_func(|func, current_block| {
                                        let idx = func.params.len() + func.locals.len();
                                        func.locals.push(crate::mir::function::MirLocal {
                                            name: format!("$struct_field_tok_{idx}"),
                                            ty: TypeId::I64,
                                            kind: crate::mir::effects::LocalKind::Local,
                                            is_ghost: false,
                                        });
                                        let addr = func.new_vreg();
                                        let block = func.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::LocalAddr { dest: addr, local_index: idx });
                                        block.instructions.push(MirInst::Store { addr, value: tok_vreg, ty: TypeId::I64 });
                                        idx
                                    })?;
                                    arg_locals.push(tok_local);
                                }
                                slots.push((release_fn, arg_locals));
                            }
                            if !slots.is_empty() {
                                self.struct_release_field_tokens.insert(local_idx, slots);
                            }
                        }
                    }
                    // ...or the private copy a place binding (`val x = m`,
                    // `var q = h.p`, ...) made: the register is the
                    // `AggregateCopy` of exactly the loaded place, emitted by
                    // this binding and nothing since (copy-elided bindings keep
                    // `vreg == pre_copy_vreg` and never enter here).
                    if vreg != pre_copy_vreg
                        && pre_copy_vreg == raw_vreg
                        && self.struct_return_releases.bind_locals.contains_key(&local_idx)
                        && !(self.block_array_release && self.array_move_sites.block_release_locals.contains(&local_idx))
                        && self.with_func(|func, current_block| {
                            func.block_mut(current_block).is_some_and(|block| {
                                matches!(block.instructions.last(),
                                    Some(MirInst::AggregateCopy { dest, src, .. })
                                        if *dest == vreg && *src == pre_copy_vreg)
                            })
                        })?
                    {
                        self.struct_release_ready.insert(local_idx);
                    }

                    // ...or a fresh array of structs: the register is the
                    // result of the plain fresh-array call, or the `ArrayLit`
                    // just emitted for the literal, stored with no copy.
                    if vreg == raw_vreg
                        && self.struct_return_releases.array_locals.contains_key(&local_idx)
                        && self.fresh_array_stored(val, vreg)?
                    {
                        self.struct_release_ready.insert(local_idx);
                    }
                    // ...or the `Option<[S]>` / `Result<[S], E>` the plain call
                    // to a fresh wrapped-array callee returned, or a direct
                    // `Some([...])` / `Ok([...])` array literal.
                    if vreg == raw_vreg
                        && self.struct_return_releases.wrapped_array_locals.contains(&local_idx)
                        && (self.is_plain_wrapped_array_call(val, vreg)
                            || self.is_fresh_wrapped_array_literal_reg(val, vreg)?)
                    {
                        self.struct_release_ready.insert(local_idx);
                    }

                    // The proof applies only to the box this constructor
                    // emitted (or a literal None owning no box). Observe its
                    // allocation owner after the store.
                    let option_none_init = vreg == raw_vreg
                        && (self.struct_return_releases.scalar_option_locals.contains(&local_idx)
                            || self.struct_return_releases.wrapped_locals.contains(&local_idx))
                        && !self.is_fresh_option_reg(vreg)?
                        && !self.is_plain_fresh_struct_call(val, raw_vreg)
                        && super::returned_struct_free::is_direct_scalar_none(val);
                    if vreg == raw_vreg
                        && ((self.struct_return_releases.scalar_option_locals.contains(&local_idx)
                            && self.confirm_scalar_option_expr_for_slot(val, vreg, effective_declared_ty, false)?)
                            || option_none_init)
                    {
                        self.struct_release_ready.insert(local_idx);
                    }
                    // Never two release mechanisms for one slot: a local the
                    // returned-struct pass frees is not also block-released.
                    if self.block_array_release
                        && !self.struct_release_ready.contains(&local_idx)
                        && (fresh_array_vreg == Some(vreg)
                            || fresh_string_vreg == Some(vreg)
                            || fresh_object_vreg == Some(vreg))
                        && self.array_move_sites.block_release_locals.contains(&local_idx)
                    {
                        self.block_release_ready.insert(local_idx, effective_declared_ty);
                        // Todo 611 (heap fields): the field values this literal
                        // created and stored raw are freed with the block.
                        // A fresh-factory result (`fresh_object_vreg` confirmed
                        // the plain call above) carries the factory's summarized
                        // owned fields; the factory's own lowering confirmed
                        // each was stored raw (`confirm_fresh_object_source`).
                        if fresh_object_vreg == Some(vreg) {
                            let literal = matches!(val.kind, HirExprKind::StructInit { .. });
                            let owned = self
                                .array_move_sites
                                .block_release_owned_fields
                                .get(&local_idx)
                                .map(|plan| {
                                    if literal {
                                        self.confirm_owned_fields(plan, vreg)
                                    } else {
                                        plan.clone()
                                    }
                                })
                                .unwrap_or_default();
                            if !owned.is_empty() {
                                self.block_release_owned.insert(local_idx, owned);
                            }
                        }
                    }

                    self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::LocalAddr {
                            dest,
                            local_index: local_idx,
                        });
                        block.instructions.push(MirInst::Store {
                            addr: dest,
                            value: vreg,
                            ty: effective_declared_ty,
                        });
                    })?;
                    let confirm_transfer_init = |kind: &super::array_move::TransferInitKind| match kind {
                        super::array_move::TransferInitKind::StructLit => vreg == raw_vreg,
                        super::array_move::TransferInitKind::FreshCall(name) => {
                            vreg == raw_vreg
                                && self
                                    .last_plain_call
                                    .as_ref()
                                    .is_some_and(|(called, reg)| called == name && *reg == raw_vreg)
                        }
                        super::array_move::TransferInitKind::WholeStructCopy => vreg != pre_copy_vreg,
                    };
                    let is_transfer_holder = self.block_array_release
                        && !self.struct_release_ready.contains(&local_idx)
                        && !self.block_release_ready.contains_key(&local_idx)
                        && self
                            .array_move_sites
                            .transfer_holders
                            .get(&local_idx)
                            .is_some_and(|(_, _, kind)| confirm_transfer_init(kind));
                    let is_transfer_source = self.block_array_release
                        && !self.struct_release_ready.contains(&local_idx)
                        && !self.block_release_ready.contains_key(&local_idx)
                        && self
                            .array_move_sites
                            .transfer_sources
                            .get(&local_idx)
                            .is_some_and(|(_, _, _, kind)| confirm_transfer_init(kind));
                    let is_array_transfer_holder = self.block_array_release
                        && !self.struct_release_ready.contains(&local_idx)
                        && !self.block_release_ready.contains_key(&local_idx)
                        && self.array_move_sites.array_transfer_holders.contains_key(&local_idx)
                        && fresh_array_vreg == Some(vreg);
                    let is_array_transfer_source = self.block_array_release
                        && !self.struct_release_ready.contains(&local_idx)
                        && !self.block_release_ready.contains_key(&local_idx)
                        && self.array_move_sites.array_transfer_sources.contains_key(&local_idx)
                        && fresh_array_vreg == Some(vreg);
                    if option_none_init {
                        let zero = self.lower_expr(&HirExpr {
                            kind: HirExprKind::Integer(0),
                            ty: TypeId::I64,
                        })?;
                        self.store_object_owner_token(local_idx, zero)?;
                    } else if self.array_move_sites.replaced_snapshots.contains_key(&local_idx)
                        || self.struct_release_ready.contains(&local_idx)
                        || self
                            .block_release_ready
                            .get(&local_idx)
                            .is_some_and(|&ty| self.is_struct_object_type(ty))
                        || is_transfer_holder
                        || is_transfer_source
                        || is_array_transfer_holder
                        || is_array_transfer_source
                    {
                        self.record_object_unscoped(local_idx, vreg)?;
                    }
                    self.record_len_local_source(*local_index, Some(val));
                    self.record_array_capacity_local_source(*local_index, Some(val));
                    self.release_stmt_temp_structs_from(stmt_temp_base)?;
                } else {
                    self.record_len_local_source(*local_index, None);
                    self.record_array_capacity_local_source(*local_index, None);
                }
                Ok(())
            }

            HirStmt::Assign { target, value } => {
                let stmt_temp_base = self.stmt_temp_regs.len();
                if let HirExprKind::Local(local_index) = &target.kind {
                    self.record_len_local_source(*local_index, None);
                    self.record_array_capacity_local_source(*local_index, None);
                    self.record_zero_int_local(*local_index, Some(value));
                    if !Self::is_raw_scalar_type(value.ty) && self.is_array_optional_element(value) {
                        self.array_elem_option_locals.insert(*local_index);
                    } else {
                        self.array_elem_option_locals.remove(local_index);
                    }
                }
                let raw_val_reg = self.lower_expr_for_slot(target.ty, value)?;
                // Todo 878: the plain call (if any) whose result `value` is,
                // taken before anything else is lowered.
                let raw_plain_call = self.last_plain_call.clone();
                let value_plain_call = raw_plain_call.clone().filter(|(_, reg)| *reg == raw_val_reg);
                let (value_scalar_option_fresh, value_wrapped_fresh) = match &target.kind {
                    HirExprKind::Local(local) if self.struct_release_ready.contains(local) => (
                        self.struct_return_releases.scalar_option_locals.contains(local)
                            && self.confirm_scalar_option_expr_for_slot(value, raw_val_reg, target.ty, false)?,
                        self.struct_return_releases.wrapped_locals.contains(local)
                            && self
                                .confirm_wrapped_expr_for_slot(
                                    value,
                                    raw_val_reg,
                                    target.ty,
                                    raw_plain_call.as_ref(),
                                    false,
                                )?
                                .is_some(),
                    ),
                    _ => (false, false),
                };
                // `z = 4` into an f32/f64 local or field is a float constant.
                let val_reg = self.float_slot_from_int_literal(target.ty, value, raw_val_reg)?;
                let ty = if val_reg != raw_val_reg { target.ty } else { value.ty };

                // A tagged value (`any`, erased `T`) assigned to a RAW scalar
                // field is decoded, as struct construction does. `p.x = v`
                // with `v: any = 4` stored the tagged word (`p.x` read 32).
                let val_reg = if matches!(target.kind, HirExprKind::FieldAccess { .. })
                    && val_reg == raw_val_reg
                    && !Self::is_raw_literal_typed_any(value)
                {
                    self.unbox_scalar_for_raw_slot(target.ty, value.ty, val_reg)?
                } else {
                    val_reg
                };

                // Emit unit bound check if assigning to a unit type with constraints
                self.emit_unit_bound_check(ty, val_reg)?;

                // Handle different assignment targets
                match &target.kind {
                    // Field assignment: obj.field = value -> FieldSet (or rt_tuple_set for tuples)
                    HirExprKind::FieldAccess { receiver, field_index } => {
                        let receiver_ty = self.recover_receiver_type(receiver).unwrap_or(receiver.ty);
                        let receiver_reg = self.lower_expr(receiver)?;
                        let field_index = *field_index;
                        // S3: the source is a local the release proof frees
                        // (`block_release_locals`). The proof counted this
                        // store as one that leaves the local its buffer, so
                        // it must either copy or be the recorded hand-over.
                        let released_source = match &value.kind {
                            HirExprKind::Local(o)
                                if self.block_array_release
                                    && self.array_move_sites.block_release_locals.contains(o) =>
                            {
                                Some(*o)
                            }
                            _ => None,
                        };
                        let mut released_source_settled = released_source.is_none();

                        if let Some(HirType::Bitfield { fields, .. }) =
                            self.type_registry.and_then(|tr| tr.get(receiver_ty))
                        {
                            if let (Some(field), HirExprKind::Local(local_idx)) =
                                (fields.get(field_index), &receiver.kind)
                            {
                                let field_mask = if field.bit_width >= 64 {
                                    u64::MAX
                                } else {
                                    (1u64 << field.bit_width) - 1
                                };
                                let shifted_mask = field_mask << field.bit_offset;
                                let keep_mask = !(shifted_mask as i64);

                                let updated = self.with_func(|func, current_block| {
                                    let keep_mask_reg = func.new_vreg();
                                    let value_mask_reg = func.new_vreg();
                                    let shift_reg = func.new_vreg();
                                    let kept = func.new_vreg();
                                    let masked_value = func.new_vreg();
                                    let shifted_value = func.new_vreg();
                                    let combined = func.new_vreg();
                                    let addr = func.new_vreg();
                                    let block = func.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::ConstInt {
                                        dest: keep_mask_reg,
                                        value: keep_mask,
                                    });
                                    block.instructions.push(MirInst::BinOp {
                                        dest: kept,
                                        op: BinOp::BitAnd,
                                        left: receiver_reg,
                                        right: keep_mask_reg,
                                    });
                                    block.instructions.push(MirInst::ConstInt {
                                        dest: value_mask_reg,
                                        value: field_mask as i64,
                                    });
                                    block.instructions.push(MirInst::BinOp {
                                        dest: masked_value,
                                        op: BinOp::BitAnd,
                                        left: val_reg,
                                        right: value_mask_reg,
                                    });
                                    block.instructions.push(MirInst::ConstInt {
                                        dest: shift_reg,
                                        value: field.bit_offset as i64,
                                    });
                                    block.instructions.push(MirInst::BinOp {
                                        dest: shifted_value,
                                        op: BinOp::ShiftLeft,
                                        left: masked_value,
                                        right: shift_reg,
                                    });
                                    block.instructions.push(MirInst::BinOp {
                                        dest: combined,
                                        op: BinOp::BitOr,
                                        left: kept,
                                        right: shifted_value,
                                    });
                                    block.instructions.push(MirInst::LocalAddr {
                                        dest: addr,
                                        local_index: *local_idx,
                                    });
                                    block.instructions.push(MirInst::Store {
                                        addr,
                                        value: combined,
                                        ty: receiver_ty,
                                    });
                                    combined
                                })?;
                                if self.tagged_vregs.contains(&updated) {
                                    self.tagged_locals.insert(*local_idx);
                                } else {
                                    self.tagged_locals.remove(local_idx);
                                }
                                if !released_source_settled {
                                    return Err(super::lowering_core::MirLowerError::Unsupported(
                                        "internal: a bitfield store took a released array local".to_string(),
                                    ));
                                }
                                self.release_stmt_temp_structs_from(stmt_temp_base)?;
                                return Ok(());
                            }
                        }

                        // Check if the receiver is a tuple type — tuples use
                        // rt_tuple_set, not raw memory stores.
                        let is_tuple = self
                            .type_registry
                            .and_then(|tr| tr.get(receiver_ty))
                            .is_some_and(|t| matches!(t, HirType::Tuple(_)));

                        if is_tuple {
                            // Emit: index_reg = ConstInt(field_index)
                            //        Call rt_tuple_set(receiver_reg, index_reg, val_reg)
                            let index_reg = self.with_func(|func, current_block| {
                                let idx = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::ConstInt {
                                    dest: idx,
                                    value: field_index as i64,
                                });
                                idx
                            })?;

                            let target = CallTarget::from_name("rt_tuple_set");
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target,
                                    args: vec![receiver_reg, index_reg, val_reg],
                                });
                            })?;
                        } else {
                            let byte_offset = (field_index as u32) * 8;
                            let owner_name = self.field_owner_name(receiver, receiver_ty);
                            // Native-project lowering replaces this with an
                            // authoritative module-qualified layout decision.
                            let owner_has_vtable = None;

                            // A field declared `T?` or `any` holds a tagged
                            // value, as struct construction stores it: the raw
                            // word 3 of `p.n = 3` read as nil.
                            let boxed = match self.declared_field_type(receiver_ty, field_index) {
                                Some(declared) => self.box_scalar_for_tagged_slot(declared, ty, val_reg)?,
                                None => val_reg,
                            };
                            let ty = if boxed == val_reg { ty } else { target.ty };
                            let val_reg = boxed;

                            // F1/S5 site H — storing an existing declared
                            // value-type PLACE into a field must snapshot it.
                            // A fresh constructor/call/enum result transfers
                            // directly; re-copying it can reinterpret aggregate
                            // return material as an aliased heap handle.
                            let val_reg = if self.hir_expr_yields_shared_struct(value)
                                || self.pending_struct_array_copies.contains_key(&val_reg)
                            {
                                self.copy_if_value_type(val_reg, ty)?
                            } else {
                                val_reg
                            };
                            // Bug seed_jit_class_field_array_assign_aliases_local_2026-11-04:
                            // `obj.buf = local_arr` stored the source's rt_array
                            // handle into the slot, so later writes through the
                            // field mutated the local too (the interpreter's
                            // Arc clone + make_mut keeps value semantics). Same
                            // rule as the `var c = arr` Let arm above: an array
                            // PLACE gets a private `rt_array_copy`; a fresh
                            // literal / call result transfers directly.
                            // A `var` local proven uniquely owned and dead after
                            // this store hands its buffer over instead
                            // (`array_move.rs`): the JIT lane never frees the
                            // copy, so `st.buf = o` in a loop retained one per
                            // iteration (bug seed_jit_field_store_array_copy_never_freed_2026-11-04).
                            let handed_over = matches!(&value.kind,
                                HirExprKind::Local(o) if self.array_move_sites.field_store_locals.contains(o));
                            // S3 hand-over: this statement is the last
                            // mention of a released local in its declaring
                            // list and its slot holds a confirmed fresh
                            // buffer. The field takes it; the local is no
                            // longer released on any later edge of the list.
                            let val_key = value as *const HirExpr as usize;
                            let force_deep_copy =
                                !self.deep_array_copies.is_empty() && self.deep_array_copies.contains(&val_key);
                            let moved_source = if force_deep_copy {
                                None
                            } else {
                                released_source.filter(|o| {
                                    self.array_move_sites
                                        .field_store_move_stmts
                                        .get(&(stmt as *const HirStmt as usize))
                                        == Some(o)
                                        && self.block_release_ready.contains_key(o)
                                })
                            };
                            if let Some(o) = moved_source {
                                self.block_release_ready.remove(&o);
                                released_source_settled = true;
                            }
                            let handed_over = !force_deep_copy && (handed_over || moved_source.is_some());
                            let field_array_ty = self.type_registry.and_then(|tr| {
                                if tr.get_array_element(target.ty).is_some() {
                                    Some(target.ty)
                                } else if tr.get_array_element(ty).is_some() {
                                    Some(ty)
                                } else {
                                    None
                                }
                            });
                            let is_array_place = !handed_over
                                && Self::hir_expr_is_place(&value.kind)
                                && field_array_ty.is_some();
                            let dict_type = |t: TypeId| {
                                self.type_registry
                                    .and_then(|tr| tr.get(t))
                                    .is_some_and(|ht| matches!(ht, HirType::Dict { .. }))
                            };
                            let is_dict_place = !is_array_place
                                && !handed_over
                                && Self::hir_expr_is_place(&value.kind)
                                && (dict_type(target.ty) || dict_type(ty));
                            released_source_settled |= is_array_place;
                            let val_reg = if is_array_place || is_dict_place {
                                if is_array_place && force_deep_copy {
                                    self.copy_container_value_with_depth(
                                        val_reg,
                                        field_array_ty.unwrap_or(ty),
                                        None,
                                    )?
                                } else {
                                    let copy_fn = if is_dict_place { "rt_dict_copy" } else { "rt_array_copy" };
                                    self.with_func(|func, current_block| {
                                        let dest = func.new_vreg();
                                        let block = func.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::Call {
                                            dest: Some(dest),
                                            target: CallTarget::from_name(copy_fn),
                                            args: vec![val_reg],
                                        });
                                        dest
                                    })?
                                }
                            } else {
                                val_reg
                            };

                            // Free the replaced buffer when `array_move.rs`
                            // proved the field is its only holder (bug
                            // seed_jit_array_copy_never_freed_2026-10-19). The
                            // new value is already materialised, so
                            // `st.buf = st.buf` style copies read it first.
                            let release_old = matches!(&receiver.kind,
                                HirExprKind::Local(r) if self.array_move_sites.field_release_structs.contains(r))
                                && self.type_registry.and_then(|tr| tr.get_array_element(target.ty)).is_some();
                            let old_reg = if release_old {
                                let owner_name = owner_name.clone();
                                Some(self.with_func(|func, current_block| {
                                    let dest = func.new_vreg();
                                    let block = func.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::FieldGet {
                                        dest,
                                        object: receiver_reg,
                                        owner_name,
                                        owner_has_vtable,
                                        byte_offset,
                                        field_type: target.ty,
                                    });
                                    dest
                                })?)
                            } else {
                                None
                            };
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::FieldSet {
                                    object: receiver_reg,
                                    owner_name,
                                    owner_has_vtable,
                                    byte_offset,
                                    // The SLOT's declared type, not the RHS's.
                                    // `MirInst::FieldGet` is emitted with the
                                    // field-access expression's type
                                    // (`lowering_expr_struct.rs`, `field_type:
                                    // expr_ty`) and the backend loads the slot at
                                    // exactly that width, so a store typed from
                                    // the right-hand side disagreed with the load
                                    // whenever the two differ: `s.a = 7.5` on an
                                    // `a: f32` field stored 8 bytes of f64 that a
                                    // 4-byte F32 load then read back as 0.0.
                                    // `target` here IS the `obj.field` expression,
                                    // so `target.ty` is the same type FieldGet uses.
                                    field_type: if target.ty == TypeId::ANY { ty } else { target.ty },
                                    value: val_reg,
                                });
                            })?;
                            if let Some(old_reg) = old_reg {
                                self.with_func(|func, current_block| {
                                    let block = func.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::Call {
                                        dest: None,
                                        target: CallTarget::from_name("rt_array_free"),
                                        args: vec![old_reg],
                                    });
                                })?;
                            }
                        }
                        if !released_source_settled {
                            return Err(super::lowering_core::MirLowerError::Unsupported(
                                "internal: a field store of a released array local neither copied nor handed over \
                                 its buffer"
                                    .to_string(),
                            ));
                        }
                    }

                    // Index assignment: arr[i] = value -> rt_index_set call
                    HirExprKind::Index { receiver, index } => {
                        // Key before container (Stage 2 order): a key that rebinds
                        // the container (`g[bump()] = 1`) stores into the new array.
                        let index_reg = self.lower_expr(index)?;
                        let receiver_reg = self.lower_expr(receiver)?;
                        let by_position = self.is_indexed_by_position(receiver.ty);

                        // Only known integer values take the raw-byte store;
                        // `any` and non-integers (nil, float, bool, text, ...)
                        // go through generic `rt_array_set` so non-integers trap.
                        let is_u8_array_set = matches!(
                            value.ty,
                            TypeId::I8
                                | TypeId::I16
                                | TypeId::I32
                                | TypeId::I64
                                | TypeId::U8
                                | TypeId::U16
                                | TypeId::U32
                                | TypeId::U64
                        )
                            && matches!(
                                index.ty,
                                TypeId::I16
                                    | TypeId::I32
                                    | TypeId::I64
                                    | TypeId::U8
                                    | TypeId::U16
                                    | TypeId::U32
                                    | TypeId::U64
                            )
                            && self.type_registry.and_then(|tr| tr.get(receiver.ty)).is_some_and(
                                |ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::U8),
                            );
                        let is_u32_array_set = value.ty == TypeId::U32
                            && matches!(
                                index.ty,
                                TypeId::I16
                                    | TypeId::I32
                                    | TypeId::I64
                                    | TypeId::U8
                                    | TypeId::U16
                                    | TypeId::U32
                                    | TypeId::U64
                            )
                            && self.type_registry.and_then(|tr| tr.get(receiver.ty)).is_some_and(
                                |ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::U32),
                            );
                        let is_u64_array_set = value.ty == TypeId::U64
                            && matches!(
                                index.ty,
                                TypeId::I16
                                    | TypeId::I32
                                    | TypeId::I64
                                    | TypeId::U8
                                    | TypeId::U16
                                    | TypeId::U32
                                    | TypeId::U64
                            )
                            && self.type_registry.and_then(|tr| tr.get(receiver.ty)).is_some_and(
                                |ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::U64),
                            );
                        let is_i64_array_set = value.ty == TypeId::I64
                            && self.signed_word_lane
                            && matches!(
                                index.ty,
                                TypeId::I8
                                    | TypeId::I16
                                    | TypeId::I32
                                    | TypeId::I64
                                    | TypeId::U8
                                    | TypeId::U16
                                    | TypeId::U32
                                    | TypeId::U64
                            )
                            && self.type_registry.and_then(|tr| tr.get(receiver.ty)).is_some_and(
                                |ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::I64),
                            );
                        let is_text_array_set = value.ty == TypeId::STRING
                            && matches!(
                                index.ty,
                                TypeId::I16
                                    | TypeId::I32
                                    | TypeId::I64
                                    | TypeId::U8
                                    | TypeId::U16
                                    | TypeId::U32
                                    | TypeId::U64
                            )
                            && self.type_registry.and_then(|tr| tr.get(receiver.ty)).is_some_and(
                                |ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::STRING),
                            );
                        // `ty`, not `value.ty`: an integer literal was already
                        // rewritten to a float constant for an f64 slot above.
                        let is_f64_array_set = ty == TypeId::F64
                            && matches!(
                                index.ty,
                                TypeId::I8
                                    | TypeId::I16
                                    | TypeId::I32
                                    | TypeId::I64
                                    | TypeId::U8
                                    | TypeId::U16
                                    | TypeId::U32
                                    | TypeId::U64
                            )
                            && self.is_f64_lane_array(receiver.ty);
                        if is_f64_array_set {
                            // Packed `[f64]` store: out-of-line runtime call takes a
                            // signed position, so keep `position_of_index`.
                            let index_reg = self.position_of_index(index, index.ty, index_reg)?;
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target: crate::mir::CallTarget::from_name("rt_typed_f64_set"),
                                    args: vec![receiver_reg, index_reg, val_reg],
                                });
                            })?;
                        } else if is_u8_array_set {
                            // Inlined store checks `index < len` unsigned when stamped `u64`.
                            let index_reg = self.stamp_unsigned_index(index.ty, index_reg)?;
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target: crate::mir::CallTarget::from_name("rt_typed_bytes_u8_set"),
                                    args: vec![receiver_reg, index_reg, val_reg],
                                });
                            })?;
                        } else if is_u32_array_set {
                            // Inlined store checks `index < len` unsigned when stamped `u64`.
                            let index_reg = self.stamp_unsigned_index(index.ty, index_reg)?;
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target: crate::mir::CallTarget::from_name("rt_typed_words_u32_set"),
                                    args: vec![receiver_reg, index_reg, val_reg],
                                });
                            })?;
                        } else if is_u64_array_set {
                            // Inlined store checks `index < len` unsigned when stamped `u64`.
                            let index_reg = self.stamp_unsigned_index(index.ty, index_reg)?;
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target: crate::mir::CallTarget::from_name("rt_typed_words_u64_set"),
                                    args: vec![receiver_reg, index_reg, val_reg],
                                });
                            })?;
                        } else if is_i64_array_set {
                            // Layout-aware signed store: out-of-line runtime call takes a
                            // signed position, so keep `position_of_index`.
                            let index_reg = self.position_of_index(index, index.ty, index_reg)?;
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target: crate::mir::CallTarget::from_name("rt_typed_words_i64_set"),
                                    args: vec![receiver_reg, index_reg, val_reg],
                                });
                            })?;
                        } else if is_text_array_set {
                            // Inlined store checks `index < len` unsigned when stamped `u64`.
                            let index_reg = self.stamp_unsigned_index(index.ty, index_reg)?;
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target: crate::mir::CallTarget::from_name("rt_array_set_text"),
                                    args: vec![receiver_reg, index_reg, val_reg],
                                });
                            })?;
                        } else {
                            // A position is boxed as a plain tagged integer, also a
                            // u64. `rt_value_u64` keeps a dict key exact, but it
                            // makes a heap box, and runtimes that expect a tagged
                            // position stored nothing.
                            // Bug: seed_loses_struct_store_at_u64_index_2026-12-23
                            if by_position && self.cannot_be_position(index.ty) {
                                return Err(super::lowering_core::MirLowerError::Unsupported(
                                    "the index of an array store must be an integer".to_string(),
                                ));
                            }
                            let index_reg = if by_position {
                                self.position_of_index(index, index.ty, index_reg)?
                            } else {
                                index_reg
                            };
                            // Box index if it's a native type (int index for arrays)
                            let boxed_index = {
                                let needs_int_boxing = matches!(
                                    index.ty,
                                    TypeId::I8
                                        | TypeId::I16
                                        | TypeId::I32
                                        | TypeId::I64
                                        | TypeId::U8
                                        | TypeId::U16
                                        | TypeId::U32
                                        | TypeId::U64
                                );
                                let needs_bool_boxing = index.ty == TypeId::BOOL;
                                if index.ty == TypeId::U64 && !by_position {
                                    self.box_u64_runtime_value(index_reg)?
                                } else if needs_int_boxing {
                                    self.with_func(|func, current_block| {
                                        let boxed = func.new_vreg();
                                        let block = func.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::BoxInt {
                                            dest: boxed,
                                            value: index_reg,
                                        });
                                        boxed
                                    })?
                                } else if needs_bool_boxing {
                                    self.with_func(|func, current_block| {
                                        let boxed = func.new_vreg();
                                        let block = func.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::Call {
                                            dest: Some(boxed),
                                            target: crate::mir::CallTarget::from_name("rt_value_bool"),
                                            args: vec![index_reg],
                                        });
                                        boxed
                                    })?
                                } else {
                                    index_reg
                                }
                            };

                            // Derive the receiver's element/value type. For a
                            // Dict<K, V> whose value type V is a heap type
                            // (struct/enum/string/array), the value operand is
                            // ALREADY a heap RuntimeValue; boxing it with BoxInt
                            // would wrap the heap pointer as a boxed-int and
                            // destroy its tag (task #117 / #107: env
                            // `Dict<text, Value>` round-trip → disc -1). Only box
                            // when the destination slot expects a raw scalar.
                            let recv_elem_ty: Option<TypeId> = self
                                .type_registry
                                .and_then(|tr| tr.get(receiver.ty))
                                .and_then(|ty| match ty {
                                    HirType::Array { element, .. } => Some(*element),
                                    HirType::Dict { value, .. } => Some(*value),
                                    _ => None,
                                });
                            // Optional scalar slots (`i64?`, `u8?`, `u64?`, `f64?`,
                            // `bool?`, `Any?`, `Option<i64>`) hold tagged
                            // RuntimeValues (not unboxed heap pointers): raw
                            // scalars stored into them MUST be boxed so e.g.
                            // `xs[1] = 3` on `[i64?]` stores tagged `3` instead
                            // of raw `3` (`RuntimeValue::NIL`).
                            // Bug: seed_jit_optional_scalar_list_elements_misread_2026-12-23
                            let elem_is_tagged_optional = recv_elem_ty.is_some_and(|t| {
                                self.slot_holds_tagged_value(t)
                                    || self.scalar_option_payload(t).is_some()
                                    || self.type_registry.is_some_and(|tr| {
                                        tr.optional_inner(t).is_some()
                                            || matches!(tr.get(t), Some(HirType::Enum { name, .. }) if name == "Option")
                                    })
                            });
                            let elem_is_heap = matches!(
                                recv_elem_ty,
                                Some(t)
                                    if t != TypeId::ANY
                                        && !elem_is_tagged_optional
                                        && !matches!(
                                            t,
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
                                        )
                            );

                            // Box value if it's a native type
                            let boxed_val = {
                                let needs_int_boxing = !elem_is_heap
                                    && matches!(
                                        value.ty,
                                        TypeId::I8
                                            | TypeId::I16
                                            | TypeId::I32
                                            | TypeId::I64
                                            | TypeId::U8
                                            | TypeId::U16
                                            | TypeId::U32
                                            | TypeId::U64
                                    );
                                let needs_float_boxing = !elem_is_heap && matches!(value.ty, TypeId::F32 | TypeId::F64);
                                let needs_bool_boxing = !elem_is_heap && value.ty == TypeId::BOOL;
                                if let Some(boxed_float) = recv_elem_ty
                                    .filter(|_| !elem_is_heap)
                                    .map(|et| self.box_int_for_optional_float(et, value.ty, val_reg))
                                    .transpose()?
                                    .flatten()
                                {
                                    boxed_float
                                } else if value.ty == TypeId::U64 && !elem_is_heap {
                                    self.box_u64_runtime_value(val_reg)?
                                } else if needs_int_boxing {
                                    self.with_func(|func, current_block| {
                                        let boxed = func.new_vreg();
                                        let block = func.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::BoxInt {
                                            dest: boxed,
                                            value: val_reg,
                                        });
                                        boxed
                                    })?
                                } else if needs_float_boxing {
                                    self.with_func(|func, current_block| {
                                        let boxed = func.new_vreg();
                                        let block = func.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::BoxFloat {
                                            dest: boxed,
                                            value: val_reg,
                                        });
                                        boxed
                                    })?
                                } else if needs_bool_boxing {
                                    self.with_func(|func, current_block| {
                                        let boxed = func.new_vreg();
                                        let block = func.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::Call {
                                            dest: Some(boxed),
                                            target: crate::mir::CallTarget::from_name("rt_value_bool"),
                                            args: vec![val_reg],
                                        });
                                        boxed
                                    })?
                                } else if value.ty == TypeId::ANY
                                    && matches!(
                                        self.type_registry.and_then(|tr| tr.get(receiver.ty)),
                                        Some(HirType::Dict {
                                            value: TypeId::F32 | TypeId::F64,
                                            ..
                                        })
                                    )
                                {
                                    let bits = if recv_elem_ty == Some(TypeId::F32) { -32 } else { -64 };
                                    self.with_func(|func, current_block| {
                                        let bits_reg = func.new_vreg();
                                        let checked = func.new_vreg();
                                        let block = func.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::ConstInt {
                                            dest: bits_reg,
                                            value: bits,
                                        });
                                        block.instructions.push(MirInst::Call {
                                            dest: Some(checked),
                                            target: crate::mir::CallTarget::from_name("rt_any_cast_float_checked"),
                                            args: vec![val_reg, bits_reg],
                                        });
                                        checked
                                    })?
                                } else {
                                    val_reg
                                }
                            };
                            // Bug jit_struct_assignment_aliases_not_copies: `arr[i] = s`
                            // for an existing value-struct PLACE must snapshot it,
                            // same rule as the Let (site G) and field (site H) arms.
                            let boxed_val = if self.hir_expr_yields_shared_struct(value)
                                || self.pending_struct_array_copies.contains_key(&boxed_val)
                            {
                                self.copy_if_value_type(boxed_val, value.ty)?
                            } else {
                                boxed_val
                            };

                            // Use rt_index_set for array/dict index assignment (handles both types)
                            let target = crate::mir::CallTarget::from_name("rt_index_set");
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target,
                                    args: vec![receiver_reg, boxed_index, boxed_val],
                                });
                            })?;
                        }
                    }

                    // Property setter: obj.field = value (when field access became MethodCall)
                    // This happens when type information is lost or for dynamic property access
                    HirExprKind::MethodCall {
                        receiver, method, args, ..
                    } if args.is_empty() => {
                        let receiver_reg = self.lower_expr(receiver)?;

                        // Create a string constant for the field name
                        let field_name_reg = self.with_func(|func, current_block| {
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::ConstString {
                                dest,
                                value: method.clone(),
                            });
                            dest
                        })?;

                        // Use rt_field_set for dynamic field assignment
                        let target = crate::mir::CallTarget::from_name("rt_field_set");
                        self.with_func(|func, current_block| {
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::Call {
                                dest: None,
                                target,
                                args: vec![receiver_reg, field_name_reg, val_reg],
                            });
                        })?;
                    }

                    // Array destructuring: [a, [b, c]] = expr. Array-shaped
                    // HIR lvalues are patterns, not addressable literals.
                    HirExprKind::Array(elements) => {
                        self.lower_array_destructuring_assign(elements, val_reg, 0)?;
                    }

                    // Tuple destructuring: (a, b, c) = expr
                    HirExprKind::Tuple(elements) => {
                        // val_reg holds the tuple value; extract each element and assign
                        for (i, elem) in elements.iter().enumerate() {
                            // Create index constant
                            let index_reg = self.with_func(|func, current_block| {
                                let dest = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::ConstInt { dest, value: i as i64 });
                                dest
                            })?;
                            // Extract tuple element via rt_tuple_get
                            let elem_reg = self.with_func(|func, current_block| {
                                let dest = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: Some(dest),
                                    target: crate::mir::CallTarget::from_name("rt_tuple_get"),
                                    args: vec![val_reg, index_reg],
                                });
                                dest
                            })?;
                            // A nested array is itself a destructuring pattern;
                            // all other tuple leaves retain the existing path.
                            if let HirExprKind::Array(nested) = &elem.kind {
                                self.lower_array_destructuring_assign(nested, elem_reg, 1)?;
                                continue;
                            }
                            // `rt_tuple_get` returns the stored tagged
                            // RuntimeValue verbatim, so storing `elem_reg` raw
                            // fed `v << 3` into an int-typed sink (`10` read
                            // back as `80` under JIT). Decode the leaf through
                            // the same shared type-directed unbox tail as
                            // tuple `.get(const)` / `d[k]` before the Store;
                            // aggregate and erased (ANY) leaves pass through
                            // unchanged. Same defect family as
                            // jit_tuple_get_returns_raw_tagged_word_to_i64_sink_2026-08-17
                            // — that fix (ee815637f72) typed only the `.get()`
                            // path and missed this destructuring-assign site.
                            let elem_reg = self.unbox_dict_read_result(elem_reg, elem.ty)?;
                            // A global leaf has no addressable lvalue:
                            // `lower_lvalue(Global)` is a dynamic value lookup,
                            // not an address, so the generic Store below wrote
                            // nowhere the global read path observes (the sink
                            // kept its initial value under JIT). Mirror the
                            // plain `g = v` arm: GlobalStore with the
                            // tagged-slot boxing tail.
                            if let HirExprKind::Global(global_name) = &elem.kind {
                                let global_name = global_name.clone();
                                let stored_val =
                                    self.box_scalar_for_tagged_slot(elem.ty, elem.ty, elem_reg)?;
                                let stored_ty =
                                    if stored_val != elem_reg { TypeId::ANY } else { elem.ty };
                                self.with_func(|func, current_block| {
                                    let block = func.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::GlobalStore {
                                        global_name,
                                        value: stored_val,
                                        ty: stored_ty,
                                    });
                                })?;
                                continue;
                            }
                            let elem_reg = self.copy_if_value_type(elem_reg, elem.ty)?;
                            let addr_reg = self.lower_lvalue(elem)?;
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Store {
                                    addr: addr_reg,
                                    value: elem_reg,
                                    ty: elem.ty,
                                });
                            })?;
                        }
                    }

                    // Global variable assignment: use GlobalStore directly.
                    //
                    // When the global's declared type is ANY/dynamic but the
                    // source value is a native int/float/bool (e.g. a
                    // module-level `val X = get_value()` whose global stayed
                    // untyped -- see the module-init dynamic pass in
                    // hir/lower/module_lowering/module_pass.rs), box it first
                    // so later ANY-typed reads (print, boxing-aware dispatch)
                    // see a tagged RuntimeValue instead of a raw int
                    // misread as a pointer -- mirrors the identical
                    // needs_boxing pattern in lowering_expr_builtin.rs and
                    // lowering_expr_struct.rs.
                    HirExprKind::Global(name) => {
                        let global_name = name.clone();
                        // Nullable scalar globals (`T?`) are tagged-value slots too,
                        // not just `Any` -- see `slot_holds_tagged_value`.
                        let stored_val = self.box_scalar_for_tagged_slot(target.ty, ty, val_reg)?;
                        let stored_val = self.unbox_scalar_for_raw_slot(target.ty, ty, stored_val)?;
                        let stored_val = if self.hir_expr_yields_shared_struct(value)
                            || self.pending_struct_array_copies.contains_key(&stored_val)
                        {
                            self.copy_if_value_type(stored_val, ty)?
                        } else {
                            stored_val
                        };
                        let stored_val = self.copy_control_flow_array_place(value, stored_val, target.ty, ty)?;
                        let stored_ty = if stored_val != val_reg { TypeId::ANY } else { ty };
                        // `UnboxFloat` (a tagged value into a raw float global)
                        // yields an f64.
                        let float_ty = if stored_val != val_reg && self.slot_holds_tagged_value(ty) {
                            TypeId::F64
                        } else {
                            ty
                        };
                        let (converted, converted_ty) = self.convert_float_for_slot(target.ty, float_ty, stored_val)?;
                        let (stored_val, stored_ty) =
                            if converted != stored_val { (converted, converted_ty) } else { (stored_val, stored_ty) };
                        self.with_func(|func, current_block| {
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::GlobalStore {
                                global_name,
                                value: stored_val,
                                ty: stored_ty,
                            });
                        })?;
                    }

                    // Local variable assignment: use address + store pattern
                    _ => {
                        // Tagged value tracking: if storing a tagged RuntimeValue
                        // (e.g., from rt_enum_payload) to a concrete int-typed local,
                        // insert UnboxInt to convert tagged→raw before storing.
                        // This prevents double-tagging when the local is later BoxInt'd.
                        let is_tagged_val = self.tagged_vregs.contains(&val_reg);
                        let target_is_int = matches!(
                            target.ty,
                            TypeId::I8
                                | TypeId::I16
                                | TypeId::I32
                                | TypeId::I64
                                | TypeId::U8
                                | TypeId::U16
                                | TypeId::U32
                                | TypeId::U64
                                | TypeId::BOOL
                        );
                        let target_is_float = matches!(target.ty, TypeId::F32 | TypeId::F64);

                        let store_val = if is_tagged_val && target.ty == TypeId::U64 {
                            self.unbox_u64_runtime_value(val_reg)?
                        } else if is_tagged_val && target_is_int {
                            // Unbox tagged RuntimeValue to raw integer before storing
                            self.with_func(|func, current_block| {
                                let unboxed = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::UnboxInt {
                                    dest: unboxed,
                                    value: val_reg,
                                });
                                unboxed
                            })?
                        } else if is_tagged_val && target_is_float && ty == TypeId::ANY {
                            let bits = if target.ty == TypeId::F32 { -32i64 } else { -64i64 };
                            self.with_func(|func, current_block| {
                                let bits_reg = func.new_vreg();
                                let boxed = func.new_vreg();
                                let unboxed = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::ConstInt {
                                    dest: bits_reg,
                                    value: bits,
                                });
                                block.instructions.push(MirInst::Call {
                                    dest: Some(boxed),
                                    target: CallTarget::from_name("rt_any_cast_float_checked"),
                                    args: vec![val_reg, bits_reg],
                                });
                                block.instructions.push(MirInst::UnboxFloat {
                                    dest: unboxed,
                                    value: boxed,
                                });
                                unboxed
                            })?
                        } else if is_tagged_val && target_is_float {
                            self.with_func(|func, current_block| {
                                let unboxed = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::UnboxFloat {
                                    dest: unboxed,
                                    value: val_reg,
                                });
                                unboxed
                            })?
                        } else {
                            // Assigning a raw scalar into a `T?`/`Any` local is
                            // the same tagged-slot store the `Let` arm boxes for.
                            self.box_scalar_for_tagged_slot(target.ty, ty, val_reg)?
                        };
                        // Static-type mirror of the dynamic `tagged_vregs`
                        // check above: that set only tracks vregs this
                        // lowering itself marked, so a tagged value arriving
                        // from a slot the TYPE says is tagged (`ANY`, `T?`)
                        // slipped through raw. A generic call returns exactly
                        // such a slot (`-> T` resolves to `TypeId::ANY`, and
                        // `HirStmt::Return` boxes into it), so
                        // `ai = ident(ai) + 1` re-stored `(v << 3)` and the
                        // error compounded on every generic hop. No-op unless
                        // the value's static type is a tagged slot, and bool
                        // is excluded there (it is tagged via `rt_value_bool`,
                        // whose inverse is not `UnboxInt`). See
                        // doc/08_tracking/bug/generic_struct_field_untagged_payload_seed_2026-08-21.md.
                        let store_val = if is_tagged_val {
                            store_val
                        } else {
                            self.unbox_scalar_for_raw_slot(target.ty, ty, store_val)?
                        };
                        // Both unboxing arms above yield an f64.
                        let float_ty = if target_is_float && store_val != val_reg { TypeId::F64 } else { ty };
                        let (converted, converted_ty) = self.convert_float_for_slot(target.ty, float_ty, store_val)?;
                        let (store_val, store_ty) =
                            if converted != store_val { (converted, converted_ty) } else { (store_val, ty) };
                        // Bug jit_struct_assignment_aliases_not_copies: `b = a`
                        // re-assignment of an existing value-struct PLACE must
                        // copy, mirroring the Let arm's site G.
                        // Snapshot-transfer hand-over (`acc = nx` with `nx`
                        // dead afterwards) moves `nx`'s fresh block directly
                        // into `acc` without a redundant `AggregateCopy`.
                        let transfer_source_local = match (&target.kind, &value.kind) {
                            (HirExprKind::Local(dst), HirExprKind::Local(src))
                                if self.block_array_release
                                    && self
                                        .array_move_sites
                                        .transfer_sources
                                        .get(src)
                                        .is_some_and(|(holder, _, _, _)| holder == dst)
                                    && self.object_token_addresses.contains_key(src) =>
                            {
                                Some(*src)
                            }
                            _ => None,
                        };
                        let array_transfer_source_local = match (&target.kind, &value.kind) {
                            (HirExprKind::Local(dst), HirExprKind::Local(src))
                                if self.block_array_release
                                    && self
                                        .array_move_sites
                                        .array_transfer_sources
                                        .get(src)
                                        .is_some_and(|(holder, _)| holder == dst)
                                    && self.object_token_addresses.contains_key(src) =>
                            {
                                Some(*src)
                            }
                            _ => None,
                        };
                        let raw_val_reg = store_val;
                        let copy_ty = if target.ty == TypeId::ANY { ty } else { target.ty };
                        let store_val = if transfer_source_local.is_none()
                            && (self.hir_expr_yields_shared_struct(value)
                                || self.pending_struct_array_copies.contains_key(&store_val))
                        {
                            self.copy_if_value_type(store_val, copy_ty)?
                        } else {
                            store_val
                        };
                        let store_val = self.copy_control_flow_array_place(value, store_val, target.ty, ty)?;
                        if let HirExprKind::Local(local_idx) = &target.kind {
                            let rhs_still_held = self.expr_is_still_held_at_return(value)
                                || self.hir_expr_yields_shared_struct(value);
                            if transfer_source_local.is_none()
                                && rhs_still_held
                                && store_val == raw_val_reg
                                && !self.is_array_copy_reg(store_val)?
                                && !self.fresh_value_struct_regs.contains(&store_val)
                            {
                                self.uncopied_shared_locals.insert(*local_idx);
                            }
                            // Keep uncopied_shared_locals / uncopied_for_array_locals
                            // monotonic (may-alias) across control-flow branches so
                            // a conditional overwrite (`if flag: row = [7u32]`) never
                            // clears taint for the untouched path.
                        }

                        // `w = v` to a `mut` / `me`-receiver value-struct
                        // parameter: overwrite the caller's storage in place.
                        // Bug: doc/08_tracking/bug/free_me_receiver_reassignment_propagates_2026-12-15.md
                        if let HirExprKind::Local(local_idx) = &target.kind {
                            if self.lambda_frames.is_empty()
                                && self.aliased_struct_params.contains(local_idx)
                                && !self.array_move_sites.replaced_snapshots.contains_key(local_idx)
                                && self.overwrite_aliased_struct_param(*local_idx, target.ty, store_val)?
                            {
                                self.release_stmt_temp_structs_from(stmt_temp_base)?;
                                return Ok(());
                            }
                        }
                        let store_val = match &target.kind {
                            HirExprKind::Local(local_idx) => self.own_fresh_text_write(*local_idx, value, store_val)?,
                            _ => store_val,
                        };
                        let release_old_string = self.block_array_release
                            && matches!(&target.kind, HirExprKind::Local(local_idx)
                                if self.array_move_sites.string_overwrite_locals.contains(local_idx));
                        // Todo 878: `x = [..]` / `x = [v; n]` into a released
                        // scalar-array local. The proof admitted every write
                        // to `x` only as such a fresh literal
                        // (`ReleaseScan::fresh_array_overwrite`), and the `Let`
                        // stored a confirmed fresh buffer (`block_release_ready`),
                        // so the slot's current buffer has no other holder:
                        // free it once the new one is stored.
                        // An empty literal, or the result of a plain call to a
                        // fresh-array function, is admitted the same way;
                        // the call is confirmed to be the register stored.
                        let released_array_target = self.block_array_release
                            && self
                                .type_registry
                                .and_then(|tr| tr.get_array_element(target.ty))
                                .is_some()
                            && matches!(&target.kind, HirExprKind::Local(local_idx)
                                if self.array_move_sites.block_release_locals.contains(local_idx)
                                    && self.block_release_ready.contains_key(local_idx));
                        let fresh_call = super::array_move::fresh_array_call_name(value).filter(|_| released_array_target);
                        if let Some(name) = fresh_call {
                            // The proof admitted no other call shape for this
                            // local (`ReleaseScan::fresh_array_overwrite`).
                            let confirmed =
                                store_val == raw_val_reg && value_plain_call.as_ref().is_some_and(|(n, _)| n == name);
                            if !confirmed {
                                return Err(super::lowering_core::MirLowerError::Unsupported(format!(
                                    "internal: `{name}(..)` overwrites an array local that the release proof \
                                     (todo 878) admitted as a fresh call result, but the stored value is not that \
                                     plain call's result (lowered as {:?})",
                                    value_plain_call.as_ref().map(|(n, _)| n.as_str())
                                )));
                            }
                        }
                        // `x = b` with a planned snapshot of `b`
                        // (`ReleaseScan::fresh_array_overwrite`): the stored
                        // register must be that `rt_array_copy`, or `x` would
                        // alias `b` and the release would free `b`'s buffer.
                        let array_copy_overwrite = released_array_target
                            && matches!(value.kind, HirExprKind::Local(_))
                            && self.stored_array_copies.contains(&(value as *const HirExpr as usize));
                        if array_copy_overwrite && !(store_val == raw_val_reg && self.is_array_copy_reg(store_val)?) {
                            return Err(super::lowering_core::MirLowerError::Unsupported(
                                "internal: an array local that the release proof admitted as a snapshot overwrite \
                                 was not stored as that planned `rt_array_copy`"
                                    .to_string(),
                            ));
                        }
                        let release_old_array = released_array_target
                            && (fresh_call.is_some()
                                || array_copy_overwrite
                                || matches!(value.kind, HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. }));
                        let option_write = match &target.kind {
                            HirExprKind::Local(local) if self.struct_release_ready.contains(local) => {
                                if self.struct_return_releases.scalar_option_locals.contains(local) {
                                    let fresh = store_val == raw_val_reg && value_scalar_option_fresh;
                                    let is_none = store_val == raw_val_reg
                                        && super::returned_struct_free::is_direct_scalar_none(value);
                                    Some((*local, fresh, is_none))
                                } else if self.struct_return_releases.wrapped_locals.contains(local) {
                                    let fresh = store_val == raw_val_reg && value_wrapped_fresh;
                                    let is_none = store_val == raw_val_reg
                                        && super::returned_struct_free::is_direct_scalar_none(value);
                                    Some((*local, fresh, is_none))
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        // The RHS may read the old payload. Only a fresh Some/Ok
                        // or a direct None reset is known not to alias it.
                        if let Some((local, fresh, is_none)) = option_write {
                            if fresh || is_none {
                                self.emit_struct_release_of_local(local)?;
                            }
                        }
                        // RHS evaluation is complete. Read the old fields
                        // before the store replaces their only holder.
                        if let HirExprKind::Local(local) = &target.kind {
                            if let Some(fields) = self.array_move_sites.replaced_snapshots.get(local).cloned() {
                                self.emit_if_object_unscoped(*local, |this| {
                                    this.emit_owned_field_releases(target, &fields)
                                })?;
                                self.record_object_unscoped(*local, store_val)?;
                            } else if let Some((fields, holder_ty, _)) =
                                self.array_move_sites.transfer_holders.get(local).cloned()
                            {
                                let is_self_assign = matches!(value.kind, HirExprKind::Local(src) if src == *local);
                                if !is_self_assign {
                                    self.emit_if_object_unscoped(*local, |this| {
                                        this.emit_replaced_value_struct_free(*local, holder_ty, store_val, &fields)
                                    })?;
                                    if let Some(src_local) = transfer_source_local {
                                        self.transfer_object_owner_token(src_local, *local)?;
                                    } else if matches!(value.kind, HirExprKind::StructInit { .. }) && store_val == raw_val_reg {
                                        self.record_object_unscoped(*local, store_val)?;
                                    } else {
                                        let zero = self.with_func(|func, current_block| {
                                            let z = func.new_vreg();
                                            func.block_mut(current_block)
                                                .unwrap()
                                                .instructions
                                                .push(MirInst::ConstInt { dest: z, value: 0 });
                                            z
                                        })?;
                                        self.store_object_owner_token(*local, zero)?;
                                    }
                                }
                            } else if let Some(&holder_ty) = self.array_move_sites.array_transfer_holders.get(local) {
                                let is_self_assign = matches!(value.kind, HirExprKind::Local(src) if src == *local);
                                if !is_self_assign {
                                    self.emit_if_object_unscoped(*local, |this| {
                                        this.emit_replaced_array_free(*local, holder_ty, store_val)
                                    })?;
                                    if let Some(src_local) = array_transfer_source_local {
                                        self.transfer_object_owner_token(src_local, *local)?;
                                    } else if store_val == raw_val_reg
                                        && (matches!(
                                            value.kind,
                                            HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. } | HirExprKind::VecLiteral(_)
                                        ) || super::array_move::fresh_array_call_name(value)
                                            .is_some_and(|n| value_plain_call.as_ref().is_some_and(|(c, _)| c == n)))
                                    {
                                        self.record_object_unscoped(*local, store_val)?;
                                    } else {
                                        let zero = self.with_func(|func, current_block| {
                                            let z = func.new_vreg();
                                            func.block_mut(current_block)
                                                .unwrap()
                                                .instructions
                                                .push(MirInst::ConstInt { dest: z, value: 0 });
                                            z
                                        })?;
                                        self.store_object_owner_token(*local, zero)?;
                                    }
                                }
                            }
                        }
                        let old_ty = target.ty;
                        let addr_reg = self.lower_lvalue(target)?;
                        self.with_func(|func, current_block| {
                            let old_val = if release_old_string || release_old_array {
                                Some(func.new_vreg())
                            } else {
                                None
                            };
                            let block = func.block_mut(current_block).unwrap();
                            if let Some(old) = old_val {
                                block.instructions.push(MirInst::Load {
                                    dest: old,
                                    addr: addr_reg,
                                    ty: if release_old_array { old_ty } else { TypeId::STRING },
                                });
                            }
                            block.instructions.push(MirInst::Store {
                                addr: addr_reg,
                                value: store_val,
                                ty: store_ty,
                            });
                            if let Some(old) = old_val {
                                if release_old_array {
                                    block.instructions.push(MirInst::Call {
                                        dest: None,
                                        target: CallTarget::from_name("rt_array_free"),
                                        args: vec![old],
                                    });
                                } else {
                                    block.instructions.push(MirInst::Drop {
                                        value: old,
                                        ty: TypeId::STRING,
                                    });
                                }
                            }
                        })?;
                        if let Some((local, fresh, _)) = option_write {
                            let token = if fresh {
                                self.emit_object_unscoped_answer(store_val)?
                            } else {
                                // A literal None owns no box. An unconfirmed
                                // producer carries no ownership proof either.
                                self.lower_expr(&HirExpr { kind: HirExprKind::Integer(0), ty: TypeId::I64 })?
                            };
                            self.store_object_owner_token(local, token)?;
                        }
                    }
                }

                self.release_stmt_temp_structs_from(stmt_temp_base)?;
                Ok(())
            }

            HirStmt::Return(value) => {
                // The innermost of an enclosing lambda / inlined example wins.
                let lambda_depth = self.lambda_frames.len();
                if let Some(scope) = self.example_scopes.last().copied() {
                    if scope.lambda_depth == lambda_depth {
                        return self.lower_example_return(value.as_ref(), scope);
                    }
                }
                if let Some(frame) = self.lambda_frames.last().copied() {
                    return self.lower_lambda_return(value.as_ref(), frame);
                }
                let stmt_temp_base = self.stmt_temp_regs.len();
                let ret_reg = if let Some(v) = value {
                    let ret_ty = self.with_func(|func, _| func.return_type)?;
                    let reg = match &v.kind {
                        HirExprKind::ArrayRepeat { value, count } if self.is_f64_lane_repeat(value, ret_ty) => {
                            self.lower_f64_array_repeat_expr(value, count, ret_ty)?
                        }
                        _ => self.lower_expr(v)?,
                    };
                    // `fn give() -> i64?: return 7` returns into a tagged-value
                    // slot; returning the raw word 7 made `7 & 7 == 7` an
                    // invalid tag, printed as `<value:0x7>` by rt_to_string and
                    // unwrapped to nil by `!`. Same rule as a `T?`/`Any` local.
                    // `-> f64` returning `3` returns a float constant.
                    let reg = self.float_slot_from_int_literal(ret_ty, v, reg)?;
                    let reg = self.box_scalar_for_tagged_slot(ret_ty, v.ty, reg)?;
                    let reg = self.coerce_option_for_any_return(ret_ty, v, reg)?;
                    let reg = if ret_ty == TypeId::ANY
                        && matches!(v.kind, HirExprKind::Local(idx) if self.guarded_optional_locals.contains(&idx))
                    {
                        self.with_func(|func, current_block| {
                            let unwrapped = func.new_vreg();
                            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                                dest: Some(unwrapped),
                                target: crate::mir::effects::CallTarget::from_name("rt_unwrap_or_self"),
                                args: vec![reg],
                            });
                            unwrapped
                        })?
                    } else {
                        reg
                    };
                    // ...and the mirror: a RAW scalar return slot fed by a
                    // TAGGED value (`-> i64` returning an `ANY` expression, e.g.
                    // `l[i] & 0xFF` over an untyped `list`) must be untagged, or
                    // the caller reads `v << 3`.
                    let reg = self.unbox_scalar_for_raw_slot(ret_ty, v.ty, reg)?;
                    let reg = self.narrow_int_for_return(ret_ty, v.ty, reg)?;
                    Some(reg)
                } else {
                    None
                };

                // Emit contract checks before the actual return based on contract mode
                if let Some(contract) = contract {
                    if self.should_emit_contracts() {
                        // Detect if this is a Result::Err return to call the appropriate contract handler
                        let is_error_return = value
                            .as_ref()
                            .map(|v| self.is_result_err_construction(v))
                            .unwrap_or(false);

                        if is_error_return && !contract.error_postconditions.is_empty() {
                            // This is an error return - emit error postconditions
                            if let Some(ret) = ret_reg {
                                self.emit_error_contracts(contract, ret)?;
                            }
                        } else {
                            // This is a success return - emit normal postconditions
                            self.emit_exit_contracts(contract, ret_reg)?;
                        }
                    }
                }

                // Emit deferred blocks in LIFO order before returning
                self.emit_deferred_blocks(contract)?;

                // S2: the return value is computed; free the proven-unique
                // array locals this edge leaves.
                self.release_stmt_temp_structs_from(stmt_temp_base)?;
                self.emit_exit_array_releases(stmt)?;

                // Todo 878: free the current and unvisited strings of each text
                // loop whose latch would have freed them. This reads the
                // characters array, so it runs before that array's release.
                self.emit_text_loop_char_drops(0)?;
                // A `return` out of a `for` body leaves the loop without
                // passing its exit block: release the entry snapshots of the
                // loops this function is inside.
                self.emit_for_snapshot_releases(0)?;

                // Emit drop instructions for all locals before returning
                // This ensures proper cleanup in LIFO order (Rust-level memory safety)
                self.emit_function_drops()?;

                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.terminator = Terminator::Return(ret_reg);
                })?;
                // The block is now terminated. Any statements that textually
                // follow this `return` in the same block are unreachable, so
                // lower them into a fresh block: otherwise they are appended
                // to this block and still execute, and a later `return` here
                // OVERWRITES the terminator just written (last-return-wins).
                self.start_unreachable_block()?;
                Ok(())
            }

            HirStmt::Expr(expr) => {
                let stmt_temp_base = self.stmt_temp_regs.len();
                if let HirExprKind::MethodCall {
                    receiver, method, args, ..
                } = &expr.kind
                {
                    if method == "insert" && args.len() == 2 {
                        let receiver_ty = self.recover_receiver_type(receiver);
                        if self.receiver_is_array(receiver, receiver_ty) {
                            let array = self.lower_array_insert(receiver, args, receiver_ty)?;
                            self.release_stmt_temp_structs_from(stmt_temp_base)?;
                            self.last_expr_value = Some(array);
                            return Ok(());
                        }
                    }
                    if (method == "push" || method == "append") && args.len() == 1 {
                        if self.is_dead_append_array_local(receiver) {
                            let arg_reg = self.lower_expr(&args[0])?;
                            self.pending_struct_array_copies.remove(&arg_reg);
                            self.release_stmt_temp_structs_from(stmt_temp_base)?;
                            self.last_expr_value = None;
                            return Ok(());
                        }

                        let typed_push_target = if matches!(
                            args[0].ty,
                            TypeId::I8
                                | TypeId::I16
                                | TypeId::I32
                                | TypeId::I64
                                | TypeId::U8
                                | TypeId::U16
                                | TypeId::U32
                                | TypeId::U64
                        ) && self.type_registry.and_then(|tr| tr.get(receiver.ty)).is_some_and(
                            |ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::U8),
                        ) {
                            Some("rt_typed_bytes_u8_push")
                        } else if args[0].ty == TypeId::U32
                                && self.type_registry.and_then(|tr| tr.get(receiver.ty)).is_some_and(
                                    |ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::U32),
                                )
                            {
                                Some("rt_typed_words_u32_push")
                            } else if args[0].ty == TypeId::U64
                                && self.type_registry.and_then(|tr| tr.get(receiver.ty)).is_some_and(
                                    |ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::U64),
                                )
                            {
                                Some("rt_typed_words_u64_push")
                            } else if args[0].ty == TypeId::I64
                                && self.signed_word_lane
                                && self.type_registry.and_then(|tr| tr.get(receiver.ty)).is_some_and(
                                    |ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::I64),
                                )
                            {
                                Some("rt_typed_words_i64_push")
                            } else if (args[0].ty == TypeId::F64 || Self::int_literal_value(&args[0]).is_some())
                                && self.is_f64_lane_array(receiver.ty)
                            {
                                Some("rt_typed_f64_push")
                            } else {
                                None
                            };

                        if let Some(target) = typed_push_target {
                            let receiver_reg = self.lower_expr(receiver)?;
                            let value_reg = self.lower_expr(&args[0])?;
                            // An `ANY` element is a TAGGED word; the typed byte
                            // push stores its low byte (JIT inflate:
                            // `out.push(block_out[k])` stored 104 as 0x40).
                            let value_reg = if target == "rt_typed_bytes_u8_push" && args[0].ty == TypeId::ANY {
                                self.unbox_scalar_for_raw_slot(TypeId::U8, TypeId::ANY, value_reg)?
                            } else if target == "rt_typed_f64_push" {
                                // `xs.push(3)` into `[f64]` pushes the float constant.
                                self.float_slot_from_int_literal(TypeId::F64, &args[0], value_reg)?
                            } else {
                                value_reg
                            };
                            // The signed and f64 pushes have no known-slot variants: each always
                            // takes (array, value), so skip the append-index proof.
                            let no_known_slot_push = matches!(target, "rt_typed_words_i64_push" | "rt_typed_f64_push");
                            let append_ptrs = if no_known_slot_push {
                                None
                            } else {
                                self.active_array_append_ptrs(receiver)
                            };
                            let append_index = if no_known_slot_push {
                                None
                            } else {
                                append_ptrs
                                    .map(|ptrs| ptrs.index_local_index)
                                    .or_else(|| self.active_array_append_index(receiver))
                            };
                            let index_reg = if let Some(index_local_index) = append_index {
                                Some(self.with_func(|func, current_block| {
                                    let addr = func.new_vreg();
                                    let index = func.new_vreg();
                                    let block = func.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::LocalAddr {
                                        dest: addr,
                                        local_index: index_local_index,
                                    });
                                    block.instructions.push(MirInst::Load {
                                        dest: index,
                                        addr,
                                        ty: TypeId::U64,
                                    });
                                    index
                                })?)
                            } else {
                                None
                            };
                            let target = match (target, append_index) {
                                ("rt_typed_words_u32_push", Some(_)) if append_ptrs.is_some() => {
                                    "rt_typed_words_u32_store_known_data_at"
                                }
                                ("rt_typed_words_u64_push", Some(_)) if append_ptrs.is_some() => {
                                    "rt_typed_words_u64_store_known_data_at"
                                }
                                ("rt_typed_words_u32_push", Some(_)) => "rt_typed_words_u32_push_known_at",
                                ("rt_typed_words_u64_push", Some(_)) => "rt_typed_words_u64_push_known_at",
                                _ => target,
                            };
                            // FAM freestanding push ABI: the typed push returns
                            // the possibly realloc-moved header — capture it,
                            // store it back into the receiver local, and yield
                            // it as the statement value. (The known_at /
                            // known_data_at proof variants write through
                            // hoisted pointers inside a capacity-bounded loop:
                            // no grow, no move, so they keep the bool-ABI
                            // shape below.)
                            if self.array_push_returns_header && append_index.is_none() {
                                let pushed = self.with_func(|func, current_block| {
                                    let pushed = func.new_vreg();
                                    let block = func.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::Call {
                                        dest: Some(pushed),
                                        target: CallTarget::from_name(target),
                                        args: vec![receiver_reg, value_reg],
                                    });
                                    pushed
                                })?;
                                self.store_array_push_receiver_back(receiver, pushed)?;
                                let ret_ty = self.expr_stmt_tail_ty()?;
                                let result = self.box_scalar_for_tagged_slot(ret_ty, expr.ty, pushed)?;
                                let result = self.unbox_scalar_for_raw_slot(ret_ty, expr.ty, result)?;
                                self.release_stmt_temp_structs_from(stmt_temp_base)?;
                                self.last_expr_value = Some(result);
                                return Ok(());
                            }
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target: CallTarget::from_name(target),
                                    args: if let (Some(ptrs), Some(index_reg)) = (append_ptrs, index_reg) {
                                        vec![ptrs.header_ptr, ptrs.data_ptr, index_reg, value_reg]
                                    } else if let Some(index_reg) = index_reg {
                                        vec![receiver_reg, index_reg, value_reg]
                                    } else {
                                        vec![receiver_reg, value_reg]
                                    },
                                });
                            })?;
                            // A statement can also be the function's implicit
                            // tail. Typed push helpers return success, while
                            // push/append expressions yield the mutated array.
                            // Keep that receiver just like lower_method_call;
                            // dropping it leaves value-returning helpers with
                            // an Unreachable terminator instead of a return.
                            let ret_ty = self.expr_stmt_tail_ty()?;
                            let result = self.box_scalar_for_tagged_slot(ret_ty, expr.ty, receiver_reg)?;
                            let result = self.unbox_scalar_for_raw_slot(ret_ty, expr.ty, result)?;
                            self.release_stmt_temp_structs_from(stmt_temp_base)?;
                            self.last_expr_value = Some(result);
                            return Ok(());
                        }
                    }
                }

                let stmt_key = stmt as *const HirStmt as usize;
                let track_discarded_coerced = !self.variant_tests_shadowed
                    && !self.option_payload_helpers_shadowed
                    && self.struct_return_releases.discarded_literals.contains(&stmt_key)
                    && matches!(expr.kind, HirExprKind::StructInit { .. });
                let prev_track_coerced = self.track_struct_init_coerced_tokens;
                self.track_struct_init_coerced_tokens = track_discarded_coerced;
                let expr_key = expr as *const HirExpr as usize;
                let is_fn_return_tail = !self.dead_value_stmts.contains(&stmt_key)
                    && self.lambda_frames.is_empty()
                    && self.example_scopes.is_empty()
                    && self.return_value_exprs.contains(&expr_key);
                let lower_res = if is_fn_return_tail {
                    let ret_ty = self.with_func(|func, _| func.return_type)?;
                    match &expr.kind {
                        HirExprKind::ArrayRepeat { value, count } if self.is_f64_lane_repeat(value, ret_ty) => {
                            self.lower_f64_array_repeat_expr(value, count, ret_ty)
                        }
                        _ => self.lower_expr(expr),
                    }
                } else {
                    self.lower_expr(expr)
                };
                self.track_struct_init_coerced_tokens = prev_track_coerced;
                let vreg = lower_res?;
                // Returned-struct release (a): a non-tail call statement to a
                // fresh-struct callee drops the only reference to the block.
                // The value is gone, so nothing may read it as a block or
                // implicit-return value either. See `returned_struct_free`.
                if self
                    .struct_return_releases
                    .discarded_calls
                    .contains(&(stmt as *const HirStmt as usize))
                    && self.is_plain_fresh_struct_call(expr, vreg)
                {
                    if self.is_wrapped_fresh_call(expr) {
                        let name = super::returned_struct_free::fresh_call_name(expr, &self.fresh_wrapped_returns);
                        let inner = name
                            .and_then(|n| self.fresh_inner_fields.get(n))
                            .cloned()
                            .unwrap_or_default();
                        let arrs = name
                            .and_then(|n| self.fresh_struct_array_fields.get(n))
                            .cloned()
                            .unwrap_or_default();
                        self.emit_wrapped_release(vreg, expr.ty, &inner, &arrs)?;
                    } else {
                        let name = super::returned_struct_free::fresh_call_name(expr, &self.fresh_struct_returns);
                        let inner = name
                            .and_then(|n| self.fresh_inner_fields.get(n))
                            .cloned()
                            .unwrap_or_default();
                        let arrs = name
                            .and_then(|n| self.fresh_struct_array_fields.get(n))
                            .cloned()
                            .unwrap_or_default();
                        self.emit_guarded_struct_array_fields_free(vreg, expr.ty, &arrs)?;
                        self.emit_guarded_struct_free_with_inner(vreg, expr.ty, &inner)?;
                    }
                    self.release_stmt_temp_structs_from(stmt_temp_base)?;
                    self.last_expr_value = None;
                    return Ok(());
                }
                if self
                    .struct_return_releases
                    .discarded_literals
                    .contains(&(stmt as *const HirStmt as usize))
                    && self.with_func(|func, current_block| {
                        func.block_mut(current_block).is_some_and(|block| {
                            matches!(block.instructions.last(),
                                Some(MirInst::StructInit { dest, type_id, .. })
                                    if *dest == vreg && *type_id == expr.ty)
                        })
                    })?
                {
                    if let Some(tokens) = self.struct_init_coerced_tokens.remove(&vreg) {
                        self.with_func(|func, current_block| {
                            let block = func.block_mut(current_block).unwrap();
                            for (release_fn, tok_vregs) in tokens {
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target: CallTarget::from_name(release_fn),
                                    args: tok_vregs,
                                });
                            }
                        })?;
                    }
                    if let Some((arrs, inner)) = self
                        .struct_return_releases
                        .discarded_literal_arrays
                        .get(&(stmt as *const HirStmt as usize))
                        .cloned()
                    {
                        self.emit_guarded_struct_array_fields_free(vreg, expr.ty, &arrs)?;
                        self.emit_guarded_struct_free_with_inner(vreg, expr.ty, &inner)?;
                    } else {
                        self.emit_guarded_struct_free(vreg)?;
                    }
                    self.release_stmt_temp_structs_from(stmt_temp_base)?;
                    self.last_expr_value = None;
                    return Ok(());
                }
                // A discarded `\x: x` closure call: its result is the
                // call-site snapshot, which nothing else holds.
                if self
                    .struct_return_releases
                    .closure_result_stmts
                    .contains(&(stmt as *const HirStmt as usize))
                    && self.closure_owned_results.contains_key(&vreg)
                {
                    let ty = self.closure_owned_results[&vreg];
                    let inner = self.entry_copy_deep_value_fields(ty);
                    self.emit_guarded_struct_free_with_inner(vreg, ty, &inner)?;
                    self.release_stmt_temp_structs_from(stmt_temp_base)?;
                    self.last_expr_value = None;
                    return Ok(());
                }
                // The same for a discarded fresh-array call: nothing holds the
                // array or its elements.
                if self
                    .struct_return_releases
                    .discarded_array_calls
                    .contains(&(stmt as *const HirStmt as usize))
                    && self.is_plain_fresh_array_call(expr, vreg)
                {
                    let elements = self.release_array_elem(expr.ty).is_some_and(|(_, value)| value);
                    self.emit_fresh_array_release(vreg, elements, None)?;
                    self.release_stmt_temp_structs_from(stmt_temp_base)?;
                    self.last_expr_value = None;
                    return Ok(());
                }
                // ...and for a discarded fresh wrapped-array call.
                if self
                    .struct_return_releases
                    .discarded_wrapped_array_calls
                    .contains(&(stmt as *const HirStmt as usize))
                    && self.is_plain_wrapped_array_call(expr, vreg)
                {
                    self.emit_wrapped_array_release(vreg, expr.ty)?;
                    self.release_stmt_temp_structs_from(stmt_temp_base)?;
                    self.last_expr_value = None;
                    return Ok(());
                }
                // Todo 611: the same for a discarded class-factory call
                // (`object_borrow::TempObjectReleases::discarded_calls`).
                if self.release_discarded_temp_object(stmt, expr, vreg)? {
                    self.release_stmt_temp_structs_from(stmt_temp_base)?;
                    self.last_expr_value = None;
                    return Ok(());
                }
                // Track the last expression value for implicit returns.
                //
                // An expression statement in tail position IS the return value
                // (`lowering_core.rs` turns `last_expr_value` straight into
                // `Terminator::Return`), so it needs exactly the same tagged-slot
                // coercion `HirStmt::Return` performs. Without it,
                // `fn f() -> i64?: 42` returned the RAW word 42 into a tagged
                // return slot: the caller decoded it through the wrong tag and
                // printed a denormal f64, `f64?` came back as `bits >> 3`, and
                // `bool?` came back as `nil` — silently, with `??` unable to
                // rescue it. `return 42` was already correct, which is what
                // pinned the defect to this path.
                // See doc/08_tracking/bug/jit_optional_i64_payload_reinterpreted_2026-08-17.md
                if self.dead_value_stmts.contains(&stmt_key) {
                    self.release_stmt_temp_structs_from(stmt_temp_base)?;
                    self.last_expr_value = Some(vreg);
                    return Ok(());
                }
                let ret_ty = self.expr_stmt_tail_ty()?;
                // `fn tail3() -> f64: 3` — the tail literal is a float constant.
                let vreg = self.float_slot_from_int_literal(ret_ty, expr, vreg)?;
                let vreg = self.box_scalar_for_tagged_slot(ret_ty, expr.ty, vreg)?;
                let vreg = self.coerce_option_for_any_return(ret_ty, expr, vreg)?;
                let vreg = if ret_ty == TypeId::ANY
                    && matches!(expr.kind, HirExprKind::Local(idx) if self.guarded_optional_locals.contains(&idx))
                {
                    self.with_func(|func, current_block| {
                        let unwrapped = func.new_vreg();
                        func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                            dest: Some(unwrapped),
                            target: crate::mir::effects::CallTarget::from_name("rt_unwrap_or_self"),
                            args: vec![vreg],
                        });
                        unwrapped
                    })?
                } else {
                    vreg
                };
                let vreg = self.unbox_scalar_for_raw_slot(ret_ty, expr.ty, vreg)?;
                self.release_stmt_temp_structs_from(stmt_temp_base)?;
                self.last_expr_value = Some(vreg);
                Ok(())
            }

            HirStmt::If {
                condition,
                then_block,
                else_block,
                span,
            } => {
                let stmt_temp_base = self.stmt_temp_regs.len();
                let saved_decision_span = self.current_decision_span;
                self.current_decision_span = *span;
                let cond_reg = self.lower_condition_expr(condition)?;
                self.current_decision_span = saved_decision_span;
                self.release_stmt_temp_structs_from(stmt_temp_base)?;

                // Emit decision probe for coverage (before branch)
                let (line, column) = span.unwrap_or((0, 0));
                self.emit_decision_probe(cond_reg, line, column)?;

                // Save last_expr_value before branches (for proper value merging)
                let saved_last_expr = self.last_expr_value;

                // Pre-allocate a temporary local for value merging BEFORE branching.
                // This is critical: when branches contain nested if/else, the current
                // block after lowering is an inner merge block, not then_id/else_id.
                // We must store values in the current block before finalize_block_jump,
                // not go back to then_id/else_id after the fact.
                use crate::hir::TypeId;
                use crate::mir::effects::LocalKind;
                use crate::mir::function::MirLocal;

                // Slot type must match what the arms actually produce; a
                // hardcoded I64 here zeroed every float merge (see
                // `if_merge_local_ty`).
                let merge_ty = if_merge_local_ty(then_block, else_block.as_ref());

                let temp_local_index = self.with_func(|func, _| {
                    let index = func.params.len() + func.locals.len();
                    func.locals.push(MirLocal {
                        name: format!("__if_merge_{}", index),
                        ty: merge_ty,
                        kind: LocalKind::Local,
                        is_ghost: false,
                    });
                    index
                })?;

                // Create blocks
                let (then_id, else_id, merge_id) = self.with_func(|func, current_block| {
                    let then_id = func.new_block();
                    let else_id = func.new_block();
                    let merge_id = func.new_block();

                    // Set branch terminator
                    let block = func.block_mut(current_block).unwrap();
                    block.terminator = Terminator::Branch {
                        cond: cond_reg,
                        then_block: then_id,
                        else_block: else_id,
                    };
                    (then_id, else_id, merge_id)
                })?;

                // Lower then block
                let saved_zero_int_locals = self.zero_int_locals.clone();
                let saved_capacity_sources = self.array_capacity_local_sources.clone();
                let saved_guarded_optional_locals = self.guarded_optional_locals.clone();
                if let HirExprKind::BuiltinCall { name, args } = &condition.kind {
                    if name == "rt_is_present" {
                        if let [arg] = args.as_slice() {
                            if let HirExprKind::Local(idx) = arg.kind {
                                if self.is_optional_any(arg.ty) && !Self::body_assigns_local(then_block, idx) {
                                    self.guarded_optional_locals.insert(idx);
                                }
                            }
                        }
                    }
                }
                self.set_current_block(then_id)?;
                self.last_expr_value = saved_last_expr;
                let defer_depth = self.defer_scope_depth()?;
                for stmt in then_block {
                    self.lower_stmt(stmt, contract)?;
                }
                self.close_defer_scope(defer_depth, contract)?;
                self.emit_block_array_releases(then_block)?;
                let then_value = self.last_expr_value;
                // Store then value in temp local BEFORE finalize (current block may be inner merge)
                if let Some(tv) = then_value {
                    let arm_ty = if_merge_tail_value_ty(then_block, 0);
                    self.with_func(|func, current_block| {
                        let addr = func.new_vreg();
                        let tv = if_merge_int_arm_to_float(func, current_block, tv, arm_ty, merge_ty);
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::LocalAddr {
                            dest: addr,
                            local_index: temp_local_index,
                        });
                        block.instructions.push(MirInst::Store {
                            addr,
                            value: tv,
                            ty: merge_ty,
                        });
                    })?;
                }
                self.finalize_block_jump(merge_id)?;

                // Lower else block
                self.zero_int_locals = saved_zero_int_locals;
                self.array_capacity_local_sources = saved_capacity_sources;
                self.guarded_optional_locals = saved_guarded_optional_locals;
                self.set_current_block(else_id)?;
                self.last_expr_value = saved_last_expr;
                if let Some(else_stmts) = else_block {
                    for stmt in else_stmts {
                        self.lower_stmt(stmt, contract)?;
                    }
                    self.close_defer_scope(defer_depth, contract)?;
                    self.emit_block_array_releases(else_stmts)?;
                }
                let else_value = self.last_expr_value;
                // Store else value in temp local BEFORE finalize
                if let Some(ev) = else_value {
                    let arm_ty = else_block.as_ref().and_then(|s| if_merge_tail_value_ty(s, 0));
                    self.with_func(|func, current_block| {
                        let addr = func.new_vreg();
                        let ev = if_merge_int_arm_to_float(func, current_block, ev, arm_ty, merge_ty);
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::LocalAddr {
                            dest: addr,
                            local_index: temp_local_index,
                        });
                        block.instructions.push(MirInst::Store {
                            addr,
                            value: ev,
                            ty: merge_ty,
                        });
                    })?;
                }
                self.finalize_block_jump(merge_id)?;

                // Load merged value in merge block
                self.set_current_block(merge_id)?;

                match (then_value, else_value) {
                    (Some(_), _) | (_, Some(_)) => {
                        // At least one branch produced a value - load from temp local
                        let merged_value = self.with_func(|func, current_block| {
                            let addr = func.new_vreg();
                            let value = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::LocalAddr {
                                dest: addr,
                                local_index: temp_local_index,
                            });
                            block.instructions.push(MirInst::Load {
                                dest: value,
                                addr,
                                ty: merge_ty,
                            });
                            value
                        })?;
                        self.last_expr_value = Some(merged_value);
                    }
                    (None, None) => {
                        // Neither branch produced a value - restore saved
                        self.last_expr_value = saved_last_expr;
                    }
                }

                Ok(())
            }

            HirStmt::While {
                condition, body, span, ..
            } => {
                let bound_proof = self
                    .loop_len_bound_proof(condition)
                    .filter(|proof| !Self::body_may_mutate_or_escape_array(body, proof.array_local_index))
                    .filter(|proof| Self::index_keeps_its_bound(body, proof.index_local_index));
                let append_bound_proof = self.loop_append_bound_proof(condition, body);
                // Create blocks and set initial jump
                let (cond_id, body_id, exit_id) = self.with_func(|func, current_block| {
                    let cond_id = func.new_block();
                    let body_id = func.new_block();
                    let exit_id = func.new_block();
                    (cond_id, body_id, exit_id)
                })?;

                let hoisted_data_ptr = if let Some(proof) = bound_proof {
                    Some(self.with_func(|func, current_block| {
                        let addr = func.new_vreg();
                        let array = func.new_vreg();
                        let data_ptr = func.new_vreg();
                        let packed = func.new_vreg();
                        let one = func.new_vreg();
                        let packed_bit = func.new_vreg();
                        let slot_bit = func.new_vreg();
                        let u8_ptr = func.new_vreg();
                        let word_ptr = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::LocalAddr {
                            dest: addr,
                            local_index: proof.array_local_index,
                        });
                        block.instructions.push(MirInst::Load {
                            dest: array,
                            addr,
                            ty: TypeId::ANY,
                        });
                        block.instructions.push(MirInst::Call {
                            dest: Some(data_ptr),
                            target: CallTarget::from_name("rt_array_data_ptr"),
                            args: vec![array],
                        });
                        // `[u8]` reads use a layout-tagged pointer, decided once
                        // here: bit 0 set = slot layout (8-byte tagged elements),
                        // clear = byte-packed. Bit 0 is free by contract: slot
                        // buffers are `RuntimeValue`-aligned and packed byte
                        // buffers are allocated 8-aligned (Rust runtime
                        // `BYTE_ARRAY_DATA_ALIGN` in value/collections.rs; the C
                        // runtime uses malloc, >= 8). Bug:
                        // jit_hoisted_u8_data_ptr_ignores_slot_layout_2026-10-19.
                        block.instructions.push(MirInst::Call {
                            dest: Some(packed),
                            target: CallTarget::from_name("rt_array_is_byte_packed"),
                            args: vec![array],
                        });
                        block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
                        // Mask: the C twin returns a C `int`.
                        block.instructions.push(MirInst::BinOp {
                            dest: packed_bit,
                            op: BinOp::BitAnd,
                            left: packed,
                            right: one,
                        });
                        block.instructions.push(MirInst::BinOp {
                            dest: slot_bit,
                            op: BinOp::BitXor,
                            left: packed_bit,
                            right: one,
                        });
                        block.instructions.push(MirInst::BinOp {
                            dest: u8_ptr,
                            op: BinOp::BitOr,
                            left: data_ptr,
                            right: slot_bit,
                        });
                        // Word readers (`[u32]`/`[u64]` `_data_at`) use the opposite
                        // tag: bit 0 set = byte-packed. A `[u8]` can reach a word-typed
                        // parameter through an untyped caller, and 8-byte loads over its
                        // byte buffer read past it. Bug:
                        // seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27.
                        block.instructions.push(MirInst::BinOp {
                            dest: word_ptr,
                            op: BinOp::BitOr,
                            left: data_ptr,
                            right: packed_bit,
                        });
                        (word_ptr, u8_ptr)
                    })?)
                } else {
                    None
                };
                let hoisted_append_ptrs = if let Some(proof) = append_bound_proof {
                    Some(self.with_func(|func, current_block| {
                        let addr = func.new_vreg();
                        let array = func.new_vreg();
                        let header_ptr = func.new_vreg();
                        let data_ptr = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::LocalAddr {
                            dest: addr,
                            local_index: proof.array_local_index,
                        });
                        block.instructions.push(MirInst::Load {
                            dest: array,
                            addr,
                            ty: TypeId::ANY,
                        });
                        block.instructions.push(MirInst::Call {
                            dest: Some(header_ptr),
                            target: CallTarget::from_name("rt_array_header_ptr"),
                            args: vec![array],
                        });
                        block.instructions.push(MirInst::Call {
                            dest: Some(data_ptr),
                            target: CallTarget::from_name("rt_array_data_ptr"),
                            args: vec![array],
                        });
                        ArrayAppendPtrs {
                            array_local_index: proof.array_local_index,
                            index_local_index: proof.index_local_index,
                            capacity_local_index: proof.capacity_local_index,
                            header_ptr,
                            data_ptr,
                        }
                    })?)
                } else {
                    None
                };

                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.terminator = Terminator::Jump(cond_id);
                })?;

                // Push loop context for break/continue
                let defer_depth = self.defer_scope_depth()?;
                self.push_loop(LoopContext {
                    continue_target: cond_id,
                    break_target: exit_id,
                    defer_depth,
                })?;

                // Check condition
                self.set_current_block(cond_id)?;
                let stmt_temp_base = self.stmt_temp_regs.len();
                let saved_decision_span = self.current_decision_span;
                self.current_decision_span = *span;
                let cond_reg = self.lower_condition_expr(condition)?;
                self.current_decision_span = saved_decision_span;
                self.release_stmt_temp_structs_from(stmt_temp_base)?;

                // Emit decision probe for while condition coverage
                let (line, column) = span.unwrap_or((0, 0));
                self.emit_decision_probe(cond_reg, line, column)?;

                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.terminator = Terminator::Branch {
                        cond: cond_reg,
                        then_block: body_id,
                        else_block: exit_id,
                    };
                })?;

                // Lower body
                self.set_current_block(body_id)?;
                self.emit_runtime_pool_safepoint()?;
                if let Some(proof) = bound_proof {
                    self.active_array_len_bounds.push(proof);
                    if let Some((data_ptr, u8_ptr)) = hoisted_data_ptr {
                        self.active_array_data_ptrs.push((proof.array_local_index, data_ptr));
                        self.active_array_u8_data_ptrs.push((proof.array_local_index, u8_ptr));
                    }
                }
                if let Some(proof) = append_bound_proof {
                    self.active_array_append_bounds.push(proof);
                }
                if let Some(ptrs) = hoisted_append_ptrs {
                    self.active_array_append_ptrs.push(ptrs);
                }
                self.lower_loop_body(body, contract)?;
                self.close_defer_scope(defer_depth, contract)?;
                self.emit_block_array_releases(body)?;
                if hoisted_append_ptrs.is_some() {
                    self.active_array_append_ptrs.pop();
                }
                if append_bound_proof.is_some() {
                    self.active_array_append_bounds.pop();
                }
                if bound_proof.is_some() {
                    self.active_array_len_bounds.pop();
                    if hoisted_data_ptr.is_some() {
                        self.active_array_data_ptrs.pop();
                        self.active_array_u8_data_ptrs.pop();
                    }
                }
                self.finalize_block_jump(cond_id)?;

                // Pop loop context
                self.pop_loop()?;

                self.set_current_block(exit_id)?;
                if let Some(ptrs) = hoisted_append_ptrs {
                    let capacity_reg = self.with_func(|func, current_block| {
                        let addr = func.new_vreg();
                        let capacity = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::LocalAddr {
                            dest: addr,
                            local_index: ptrs.capacity_local_index,
                        });
                        block.instructions.push(MirInst::Load {
                            dest: capacity,
                            addr,
                            ty: TypeId::U64,
                        });
                        capacity
                    })?;
                    self.with_func(|func, current_block| {
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: None,
                            target: CallTarget::from_name("rt_array_set_len_known"),
                            args: vec![ptrs.header_ptr, capacity_reg],
                        });
                    })?;
                }
                Ok(())
            }

            HirStmt::Loop { body, .. } => {
                // Create blocks
                let (body_id, exit_id) = self.with_func(|func, current_block| {
                    let body_id = func.new_block();
                    let exit_id = func.new_block();

                    let block = func.block_mut(current_block).unwrap();
                    block.terminator = Terminator::Jump(body_id);
                    (body_id, exit_id)
                })?;

                // Push loop context
                let defer_depth = self.defer_scope_depth()?;
                self.push_loop(LoopContext {
                    continue_target: body_id,
                    break_target: exit_id,
                    defer_depth,
                })?;

                self.set_current_block(body_id)?;
                self.emit_runtime_pool_safepoint()?;
                self.lower_loop_body(body, contract)?;
                self.close_defer_scope(defer_depth, contract)?;
                self.emit_block_array_releases(body)?;
                self.finalize_block_jump(body_id)?;

                // Pop loop context
                self.pop_loop()?;

                self.set_current_block(exit_id)?;
                Ok(())
            }

            HirStmt::Break => {
                // Use loop context for proper jump target
                let loop_ctx = self
                    .current_loop()
                    .ok_or(super::lowering_core::MirLowerError::BreakOutsideLoop)?
                    .clone();

                // Leave the loop body's defer scopes (the function's own
                // defers run at its exit, not here)
                self.emit_deferred_blocks_from(loop_ctx.defer_depth, contract)?;
                self.emit_exit_array_releases(stmt)?;
                // Todo 878: a `break` out of a text loop skips its latch; free
                // the current and unvisited strings here. Only when the
                // innermost loop IS that text loop: a `break` out of a nested
                // loop keeps them.
                let frame = (self.lambda_frames.len(), self.state.loop_depth());
                if let Some(&(chars, index_local, _, _)) =
                    self.text_loop_char_drops.last().filter(|(_, _, d, l)| (*d, *l) == frame)
                {
                    self.emit_text_tail_free(chars, index_local)?;
                }

                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.terminator = Terminator::Jump(loop_ctx.break_target);
                })?;
                // Same terminator-clobber hazard as `return` above: statements
                // after a `break` in the same block are unreachable and must
                // not be appended to the block we just terminated.
                self.start_unreachable_block()?;
                Ok(())
            }

            HirStmt::Continue => {
                // Use loop context for proper jump target
                let loop_ctx = self
                    .current_loop()
                    .ok_or(super::lowering_core::MirLowerError::ContinueOutsideLoop)?
                    .clone();

                // Leave this iteration's defer scopes only
                self.emit_deferred_blocks_from(loop_ctx.defer_depth, contract)?;
                self.emit_exit_array_releases(stmt)?;

                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.terminator = Terminator::Jump(loop_ctx.continue_target);
                })?;
                // Same terminator-clobber hazard as `return` / `break` above.
                self.start_unreachable_block()?;
                Ok(())
            }

            HirStmt::Assert {
                condition,
                message,
                span,
            } => {
                // Lower the assertion condition
                let saved_decision_span = self.current_decision_span;
                self.current_decision_span = *span;
                let cond_reg = self.lower_condition_expr(condition)?;
                self.current_decision_span = saved_decision_span;

                // Emit decision probe for assert condition coverage (#674)
                let (line, column) = span.unwrap_or((0, 0));
                self.emit_decision_probe(cond_reg, line, column)?;

                // Get function name for error message (best effort)
                let func_name = self
                    .try_contract_ctx()
                    .map(|ctx| ctx.func_name.clone())
                    .unwrap_or_else(|_| "<unknown>".to_string());

                // Emit contract check instruction with Assertion kind
                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ContractCheck {
                        condition: cond_reg,
                        kind: crate::mir::instructions::ContractKind::Assertion,
                        func_name,
                        message: message.clone(),
                    });
                })?;
                Ok(())
            }

            HirStmt::For {
                pattern,
                pattern_local,
                iterable,
                body,
                invariants,
                simd_requested: _simd_requested,
            } => {
                // Check if this is a range-based for loop (0..n or 0..=n)
                // Range iterables are represented as BuiltinCall("rt_range"/"rt_range_inclusive")
                if let HirExprKind::BuiltinCall { name, args: range_args } = &iterable.kind {
                    if (name == "rt_range" || name == "rt_range_inclusive") && range_args.len() == 2 {
                        let is_inclusive = name == "rt_range_inclusive";
                        return self.lower_for_range(
                            pattern,
                            *pattern_local,
                            &range_args[0],
                            &range_args[1],
                            is_inclusive,
                            body,
                            contract,
                        );
                    }
                }

                let text_registry = self.type_registry;
                let is_text_ty = |ty: crate::hir::TypeId| {
                    text_registry
                        .and_then(|registry| registry.get(ty))
                        .is_some_and(|ty| match ty {
                            HirType::String => true,
                            HirType::Struct { name, .. } => name == "String" || name == "text" || name == "str",
                            _ => false,
                        })
                };
                // `for x in s.chars()` walks exactly what `for x in s` walks
                // (the pure-Simple desugar rewrites it so, Pattern F of
                // `collection_desugar.spl`): lower it as the text loop, whose
                // `rt_string_chars` array is fresh and released at loop exit
                // on the JIT lane (todo 878). Lowered as a method call, the
                // array came back unowned and was never freed. Builtin `text`
                // receivers only: a user type named `String` keeps its own
                // `chars` method.
                let iterable = match &iterable.kind {
                    HirExprKind::MethodCall { receiver, method, args, .. }
                        if method == "chars"
                            && args.is_empty()
                            && text_registry
                                .and_then(|registry| registry.get(receiver.ty))
                                .is_some_and(|ty| matches!(ty, HirType::String)) =>
                    {
                        &**receiver
                    }
                    _ => iterable,
                };

                // For loops use index-based iteration over collections
                // 1. Evaluate iterable once
                // 2. Get length
                // 3. Loop: check index < len, get element, execute body, increment index

                // Lower the iterable expression
                //
                // A `List<T>` class value (std.common.core.collections.List) is
                // not an array: its elements live in the `items` field. Iterate
                // that payload, matching the interpreter
                // (interp_for_over_list_generic_2026-07-02). Without this the
                // loop treated the object handle as an empty array and ran
                // ZERO times, silently.
                let list_items_field = self
                    .type_registry
                    .and_then(|registry| registry.get(iterable.ty))
                    .and_then(|ty| match ty {
                        HirType::Struct { name, fields, .. } if name == "List" || name.starts_with("List<") => fields
                            .iter()
                            .position(|(fname, _)| fname == "items")
                            .map(|idx| (idx, fields[idx].1)),
                        _ => None,
                    });
                let collection_reg = if let Some((field_index, field_ty)) = list_items_field {
                    let items_expr = crate::hir::HirExpr {
                        kind: HirExprKind::FieldAccess {
                            receiver: Box::new(iterable.clone()),
                            field_index,
                        },
                        ty: field_ty,
                    };
                    self.lower_expr(&items_expr)?
                } else {
                    self.lower_expr(iterable)?
                };

                // Text iterables must yield one UTF-8 CODEPOINT per step, not
                // one byte. `rt_for_iterable` cannot do this for us here: its
                // string branch is gated on `rt_core_as_string`, which requires
                // string-registry membership, and the handles reaching it on
                // the JIT/native paths are not registered core strings — so the
                // backstop never fires and the loop falls through to
                // `rt_array_len` + `IndexGet`, i.e. BYTE indexing. `"café,"`
                // (6 bytes / 5 codepoints) then ran 6 times and bound raw bytes
                // whose concat produced a corrupt text with `len() == -1`.
                //
                // Split the codepoints up front instead, exactly as the
                // pure-Simple lowering already does — see
                // `src/compiler/50.mir/mir_lowering_stmts.spl:1988` ("Do not
                // index bytes here"). `rt_string_chars` returns an array of
                // 1-codepoint texts, so the counted `rt_array_len`/`IndexGet`
                // loop below is then correct unchanged.
                //
                // NOT fixable at the desugar level: `collection_desugar.spl`
                // Pattern F rewrites `for x in s.chars()` -> `for x in s`, the
                // opposite direction, and would undo it.
                let iterable_is_text = is_text_ty(iterable.ty);

                // Normalize the iterable for index-based iteration. Dicts are
                // converted to an array of (key, value) tuples at runtime
                // (rt_for_iterable is a pass-through for everything else).
                // Without this, `rt_array_len(dict)` / `IndexGet(dict, i)`
                // below silently treat the dict handle as an array: the loop
                // body sees nil/garbage items (stage4 SIGSEGV in
                // `desugar_module` iterating `module.functions`).
                let normalize_fn = if iterable_is_text {
                    "rt_string_chars"
                } else {
                    "rt_for_iterable"
                };
                let collection_reg = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::CallTarget::from_name(normalize_fn),
                        args: vec![collection_reg],
                    });
                    dest
                })?;

                // `for x in xs` yields the elements `xs` held at loop entry,
                // as the interpreter does (it iterates a copy). The loop below
                // reads the array in place, by index, up to the entry length,
                // so a body that shrank, grew or overwrote the array it
                // iterates read past the end (sum 6 for 21, then `array index
                // out of bounds` once reads were checked) or saw the new
                // elements. On the JIT lane, walk a private shallow copy when
                // the body may change the iterated array through its name
                // (`stmts_may_change_place`); a body that only reads it, hands
                // it to a function that only reads it, or never names it keeps
                // the in-place walk and pays nothing.
                // `rt_array_copy` keeps the element layout the typed readers
                // below expect. The copy is released where the loop exits
                // and on a `return` out of the body, from a function, a lambda
                // or an inlined example (`emit_for_snapshot_releases`).
                // Text and dict iterables are fresh arrays already. AOT lanes
                // keep the in-place walk: they have no release for the copy.
                // The `rt_string_chars` array of a text iterable has no other
                // holder, so the JIT lane releases it the same way, uncopied
                // (todo 878). A dict's entries array is not released: the
                // `rt_for_iterable` pass-through is not told apart statically.
                // Bug: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 2)
                let iterable_is_array_place = !iterable_is_text
                    && (list_items_field.is_some()
                        || self
                            .type_registry
                            .and_then(|registry| registry.get(iterable.ty))
                            .is_some_and(|ty| matches!(ty, HirType::Array { .. })));
                // Determine element type up front so entry snapshots of
                // value-struct arrays can also snapshot each struct element
                // when the loop body may mutate element fields through a
                // second holder (protecting both turn 0 and later turns).
                let element_ty = if let Some(registry) = self.type_registry {
                    let arr_ty = list_items_field.map(|(_, fty)| fty).unwrap_or(iterable.ty);
                    if let Some(crate::hir::HirType::Array { element, .. }) = registry.get(arr_ty) {
                        *element
                    } else {
                        crate::hir::TypeId::ANY
                    }
                } else {
                    crate::hir::TypeId::ANY
                };
                let can_snapshot_for_array =
                    (self.block_array_release || self.snapshot_captured_arrays) && self.struct_releases;
                let iterable_origin = if self.lambda_frames.is_empty() {
                    match &iterable.kind {
                        HirExprKind::Local(l) => self.local_place_origins.get(l),
                        _ => None,
                    }
                } else {
                    None
                };
                let effective_iterable = iterable_origin.unwrap_or(iterable);
                let iterable_is_fresh_unshared = iterable_origin.is_none()
                    && (super::lowering_core::MirLowerer::is_fresh_struct_array_literal(iterable)
                        || (self.lambda_frames.is_empty()
                            && matches!(iterable.kind, HirExprKind::Local(l) if self.fresh_non_escaping_array_locals.contains(&l))));
                // Code that runs without a call in the text writes what it
                // likes, except into a proven-fresh non-escaping local literal.
                let body_runs_hidden_code = !iterable_is_fresh_unshared && self.stmts_run_hidden_code(body);
                // Calls that write neither the list nor, when the loop variable
                // is a copy of its element (value struct or inner container),
                // anything inside an element.
                let list_ty = list_items_field.map_or(iterable.ty, |(_, field_ty)| field_ty);
                let element_holds_inner_container = self.type_registry.is_some_and(|registry| {
                    super::stored_array_copy::type_holds_mutable_container(
                        registry,
                        &self.type_value_kinds,
                        element_ty,
                    )
                });
                let watched = if self.copies_as_value_struct(element_ty) {
                    vec![(list_ty, true), (element_ty, true)]
                } else if element_holds_inner_container {
                    vec![(list_ty, true)]
                } else {
                    vec![(list_ty, false)]
                };
                let harmless = |e: &HirExpr| self.call_leaves_alone(e, &watched);
                let summary = &self.borrow_summary;
                let reads = |callee: &str, pos: usize, nargs: usize| summary.reads_param_only(callee, pos, nargs);
                let ro = super::array_move::CallFacts {
                    reads_param_only: &reads,
                    harmless: &harmless,
                };
                let struct_alias_write = self.copies_as_value_struct(element_ty) && {
                    let global_reaches = |target: crate::hir::TypeId| self.global_may_reach_type(target);
                    let is_shareable = |ty: crate::hir::TypeId| self.is_shareable_ref_type(ty);
                    super::array_move::stmts_may_write_struct_via_alias(
                        body,
                        effective_iterable,
                        element_ty,
                        *pattern_local,
                        ro,
                        &|ty, target| self.type_reaches(ty, target),
                        &|ty| self.is_builtin_container(ty),
                        Some(&global_reaches),
                        Some(&is_shareable),
                        iterable_is_fresh_unshared,
                    ) || body_runs_hidden_code
                };
                let body_may_change_iterable =
                    can_snapshot_for_array && iterable_is_array_place && !iterable_is_fresh_unshared && {
                    struct_alias_write || body_runs_hidden_code || {
                        let reaches = |ty: crate::hir::TypeId, target: crate::hir::TypeId| self.type_reaches(ty, target);
                        let is_builtin_container = |ty: crate::hir::TypeId| self.is_builtin_container(ty);
                        let global_reaches = |target: crate::hir::TypeId| self.global_may_reach_type(target);
                        let is_shareable = |ty: crate::hir::TypeId| self.is_shareable_ref_type(ty);
                        let check_place = |place: &HirExpr| {
                            let root_captured = super::array_move::place_root_local_pub(place)
                                .is_some_and(|r| self.array_move_sites.captured_locals.contains(&r));
                            super::array_move::stmts_may_change_place_with_reaches(
                                body,
                                place,
                                ro,
                                root_captured,
                                Some(&reaches),
                                Some(&is_builtin_container),
                                Some(&global_reaches),
                                Some(&is_shareable),
                            )
                        };
                        check_place(iterable) || iterable_origin.is_some_and(check_place)
                    }
                };
                let snapshot_deep_elements = can_snapshot_for_array
                    && iterable_is_array_place
                    && !iterable_is_fresh_unshared
                    && element_holds_inner_container
                    && (body_runs_hidden_code || {
                        let reaches = |ty: crate::hir::TypeId, target: crate::hir::TypeId| self.type_reaches(ty, target);
                        let is_builtin_container = |ty: crate::hir::TypeId| self.is_builtin_container(ty);
                        let global_reaches = |target: crate::hir::TypeId| self.global_may_reach_type(target);
                        let is_shareable = |ty: crate::hir::TypeId| self.is_shareable_ref_type(ty);
                        let check_deep = |place: &HirExpr| {
                            let root_captured = super::array_move::place_root_local_pub(place)
                                .is_some_and(|r| self.array_move_sites.captured_locals.contains(&r));
                            super::array_move::stmts_may_write_inner_container(
                                body,
                                body,
                                place,
                                element_ty,
                                *pattern_local,
                                ro,
                                root_captured,
                                &reaches,
                                &is_builtin_container,
                                Some(&global_reaches),
                                Some(&is_shareable),
                            )
                        };
                        check_deep(iterable) || iterable_origin.is_some_and(check_deep)
                    });
                let body_may_change_iterable = body_may_change_iterable || snapshot_deep_elements;
                let self_iterable_elem_field_write = can_snapshot_for_array
                    && iterable_is_array_place
                    && !iterable_is_fresh_unshared
                    && self.copies_as_value_struct(element_ty)
                    && super::array_move::stmts_write_elem_of_place_index(
                        body,
                        iterable,
                        element_ty,
                        *pattern_local,
                        &|ty, target| self.type_reaches(ty, target),
                    );
                let snapshot_struct_elements = !snapshot_deep_elements
                    && body_may_change_iterable
                    && (struct_alias_write || self_iterable_elem_field_write);
                let entry_snapshot = if snapshot_deep_elements {
                    Some(self.copy_container_value_with_depth(collection_reg, list_ty, None)?)
                } else if body_may_change_iterable {
                    Some(self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(dest),
                            target: CallTarget::from_name("rt_array_copy"),
                            args: vec![collection_reg],
                        });
                        dest
                    })?)
                } else if self.block_array_release && iterable_is_text {
                    Some(collection_reg)
                } else {
                    None
                };
                // Todo 878: the character strings of an owned text-loop array.
                // A loop variable that is only read (`text_loop_var_only_read`)
                // leaves no holder of the iteration's string, so the iteration
                // frees it when it completes or continues. Single-byte
                // characters are shared cache entries, which `rt_string_free`
                // leaves alone. A `break` out of this loop and a `return` in it
                // skip the latch and free the string on their own edge
                // (`text_loop_char_drops`).
                let drop_char_local = pattern_local.as_ref().filter(|idx| {
                    !body_may_change_iterable
                        && self.block_array_release
                        && iterable_is_text
                        && super::array_move::text_loop_var_only_read(body, **idx, &|n| self.borrow_summary.shadows(n))
                });
                let collection_reg = entry_snapshot.unwrap_or(collection_reg);
                if let Some(snapshot) = entry_snapshot {
                    let struct_elements_free = if snapshot_struct_elements {
                        let can_free_elems = self.struct_releases
                            && pattern_local.is_some_and(|p| {
                                super::returned_struct_free::for_body_keeps_snapshot_elements_local(
                                    body,
                                    invariants,
                                    p,
                                )
                            });
                        self.emit_snapshot_struct_elements(snapshot, element_ty, can_free_elems)?
                            .map(|token_local| (element_ty, token_local))
                    } else {
                        None
                    };
                    self.for_entry_snapshots.push(super::lowering_core::ForEntrySnapshot {
                        snapshot,
                        lambda_depth: self.lambda_frames.len(),
                        struct_elements_free,
                    });
                }

                // Bind the loop variable. Prefer the exact local index that
                // HIR lowering allocated for it (`pattern_local`): the body's
                // `Local(idx)` references that slot, and resolving by NAME is
                // ambiguous — `add_local` appends a fresh slot for every
                // same-named `val`/`var`/loop variable, so both an earlier
                // shadowed binding and a later same-named loop produce
                // duplicate names. First-name-match stored elements into a
                // stale slot while the body read nil from the real one
                // (stage4 10th-site (b): check.spl `for arg in file_args`
                // after `val arg` in the arg-parse loop → "1 of 0 file(s)").
                let pattern_local_index = if let Some(idx) = pattern_local {
                    *idx
                } else {
                    // Fallback for HIR producers that don't track the index
                    // (HIR-level transforms, tests): legacy name search.
                    self.with_func(|func, _| {
                        let num_params = func.params.len();
                        // First check params
                        for (i, param) in func.params.iter().enumerate() {
                            if param.name == *pattern {
                                return i;
                            }
                        }
                        // Then check locals
                        for (i, local) in func.locals.iter().enumerate() {
                            if local.name == *pattern {
                                return num_params + i;
                            }
                        }
                        // Not found - create a new local for the loop variable
                        let index = num_params + func.locals.len();
                        func.locals.push(crate::mir::function::MirLocal {
                            name: pattern.clone(),
                            ty: crate::hir::TypeId::ANY, // Type will be inferred from collection element type
                            kind: crate::mir::effects::LocalKind::Local,
                            is_ghost: false,
                        });
                        index
                    })?
                };

                // Get collection length via rt_array_len call
                let len_reg = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::CallTarget::from_name("rt_array_len"),
                        args: vec![collection_reg],
                    });
                    dest
                })?;

                // Create index register, initialize to 0
                let index_reg = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt { dest, value: 0 });
                    dest
                })?;

                // We need a mutable index, so use a local slot for it
                // Allocate a stack slot for the index
                let index_addr_reg = self.with_func(|func, current_block| {
                    // Add a synthetic local for the index counter
                    let index_local_idx = func.params.len() + func.locals.len();
                    func.locals.push(crate::mir::function::MirLocal {
                        name: format!("__for_index_{}", pattern),
                        ty: crate::hir::TypeId::I64,
                        kind: crate::mir::effects::LocalKind::Local,
                        is_ghost: false,
                    });

                    let addr = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::LocalAddr {
                        dest: addr,
                        local_index: index_local_idx,
                    });
                    block.instructions.push(MirInst::Store {
                        addr,
                        value: index_reg,
                        ty: crate::hir::TypeId::I64,
                    });
                    (addr, index_local_idx)
                })?;
                let (index_addr, index_local_idx) = index_addr_reg;

                // Create blocks (including separate increment block for correct continue behavior)
                let (header_id, body_id, increment_id, exit_id) = self.with_func(|func, current_block| {
                    let header_id = func.new_block();
                    let body_id = func.new_block();
                    let increment_id = func.new_block();
                    let exit_id = func.new_block();

                    let block = func.block_mut(current_block).unwrap();
                    block.terminator = Terminator::Jump(header_id);
                    (header_id, body_id, increment_id, exit_id)
                })?;

                // continue must jump to increment (not header) so the index advances
                let defer_depth = self.defer_scope_depth()?;
                self.push_loop(LoopContext {
                    continue_target: increment_id,
                    break_target: exit_id,
                    defer_depth,
                })?;

                // Header: load index, compare with len, branch
                self.set_current_block(header_id)?;
                let cond_reg = self.with_func(|func, current_block| {
                    // Allocate all vregs first
                    let addr = func.new_vreg();
                    let current_idx = func.new_vreg();
                    let cond = func.new_vreg();

                    // Now get the block and emit instructions
                    let block = func.block_mut(current_block).unwrap();

                    // Load current index
                    block.instructions.push(MirInst::LocalAddr {
                        dest: addr,
                        local_index: index_local_idx,
                    });
                    block.instructions.push(MirInst::Load {
                        dest: current_idx,
                        addr,
                        ty: crate::hir::TypeId::I64,
                    });

                    // Compare index < len
                    block.instructions.push(MirInst::BinOp {
                        dest: cond,
                        op: crate::hir::BinOp::Lt,
                        left: current_idx,
                        right: len_reg,
                    });
                    cond
                })?;

                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.terminator = Terminator::Branch {
                        cond: cond_reg,
                        then_block: body_id,
                        else_block: exit_id,
                    };
                })?;

                // Body: get element, store to loop var, execute body, increment index
                self.set_current_block(body_id)?;

                // A statically-typed array iterable reads its elements with
                // `rt_array_get(array, i64)` directly -- exactly the call
                // `rt_index_get`'s Array arm makes with the same index, so the
                // element (and the NIL answered past a body-shortened end) is
                // identical. The generic `IndexGet` path validated the handle
                // against the global heap registry TWICE per element (once in
                // `rt_index_get`'s `heap_type()`, again in `rt_array_get`),
                // a mutex + SipHash lookup each: a 3840x2160 `[u32]` for-in
                // took ~1.3 s where the indexed `while` over the same array
                // (already `rt_array_get`, see lower_index_expr) took ~40 ms.
                // Text iterables (normalized by `rt_string_chars`) and dicts
                // (an entries array from `rt_for_iterable`) are not statically
                // `Array`, so they keep the generic path unchanged.
                let iterable_is_array = !iterable_is_text
                    && self
                        .type_registry
                        .and_then(|registry| registry.get(iterable.ty))
                        .is_some_and(|ty| matches!(ty, HirType::Array { .. }));

                let needs_int_unbox = matches!(
                    element_ty,
                    crate::hir::TypeId::I8
                        | crate::hir::TypeId::I16
                        | crate::hir::TypeId::I32
                        | crate::hir::TypeId::I64
                        | crate::hir::TypeId::U8
                        | crate::hir::TypeId::U16
                        | crate::hir::TypeId::U32
                        | crate::hir::TypeId::U64
                        | crate::hir::TypeId::BOOL
                );
                let needs_float_unbox = matches!(element_ty, crate::hir::TypeId::F32 | crate::hir::TypeId::F64);
                // A typed `[u64]` reads its element with the same layout-aware
                // raw accessor `a[i]` uses (lower_index_expr). `rt_array_get`
                // + UnboxInt was wrong for a U64_PACKED array: the JIT's inline
                // `rt_array_get` and the C `rt_array_get` both hand back the RAW
                // word, so UnboxInt's `>> 3` turned 56 into 7.
                let typed_u64_read = iterable_is_array && element_ty == crate::hir::TypeId::U64;
                // A `[i64]` element is read through the layout-aware signed
                // accessor too: an array that a wide store packed in place
                // holds raw words, and `rt_array_get` + UnboxInt would box a
                // wide word on every read. FAM freestanding targets keep the
                // generic read (their arrays have a different layout).
                let typed_i64_read =
                    iterable_is_array && element_ty == crate::hir::TypeId::I64 && self.signed_word_lane;
                // A `[f64]` element is read raw through the packed-f64 accessor
                // (it boxes nothing and falls back for a boxed array).
                let typed_f64_read = iterable_is_array && self.is_f64_lane_array(iterable.ty);
                let typed_word_read = typed_u64_read || typed_i64_read || typed_f64_read;
                // Match lower_index_expr for `[u8]`: the typed accessor reads
                // both packed bytes and tagged slots as a raw byte. The core-C
                // rt_array_get returns packed bytes raw, so UnboxInt after it
                // corrupts multiples of eight (e.g. 'p' = 112 becomes 14).
                let typed_u8_read = iterable_is_array && element_ty == crate::hir::TypeId::U8;
                let typed_raw_read = typed_word_read || typed_u8_read;
                // Narrow raw byte reads or unboxed narrow integers so the
                // loop variable's value gets the correct narrow TypeId.
                let narrow_to_signed: Option<(u8, bool)> = match element_ty {
                    crate::hir::TypeId::U8 => Some((8, false)),
                    crate::hir::TypeId::U16 => Some((16, false)),
                    crate::hir::TypeId::U32 => Some((32, false)),
                    crate::hir::TypeId::I8 => Some((8, true)),
                    crate::hir::TypeId::I16 => Some((16, true)),
                    crate::hir::TypeId::I32 => Some((32, true)),
                    _ => None,
                };

                // Only a loop variable that the body assigns, field-writes,
                // or calls a method on needs the private copy (so `v.x = ...`
                // and `v.bump()` cannot write through into the array). This
                // also binds `for k in d.keys()` to the dict's own key block:
                // native struct keys hash and compare by address, so copying a
                // read-only key makes `d[k]` miss (Stage 2 SIGSEGV; see
                // doc/08_tracking/bug/stage2_for_keys_struct_key_copy_misses_dict_2026-12-12.md).
                // The copy is a BORROWED-FIELDS copy, like a site-G
                // `val w = v`: it owns its outer block and the nested value
                // blocks `deep_fields` copied, and shares every array/text
                // word with the source element. It is never released here, so
                // nothing frees a shared field through it (pinned by
                // tests/for_in_struct_copy_release_jit.rs). Escape-only
                // bindings stay uncopied for IDENTITY, not lifetime: a struct
                // dict key hashes by address, so a copied `k` that reaches
                // `d[k]` (directly, or returned to a caller) misses. Both
                // Stage 2 SEGVs were that miss
                // (doc/08_tracking/bug/seed_for_in_struct_copy_shallow_release_stage2_segv_2026-12-12.md).
                let elide_for_struct_copy = snapshot_struct_elements
                    || snapshot_deep_elements
                    || !self.copies_as_value_struct(element_ty)
                    || !(pattern_local.is_some_and(|p| {
                        let may_be_value_struct = |ty: crate::hir::TypeId| self.may_copy_as_value_struct(ty);
                        super::array_move::stmts_write_through_local(body, p, &may_be_value_struct)
                            || super::array_move::stmts_call_method_on_local(body, p, &may_be_value_struct)
                    }) || struct_alias_write);

                // Load current index and get element
                let element = self.with_func(|func, current_block| {
                    // Allocate all vregs first
                    let addr = func.new_vreg();
                    let current_idx = func.new_vreg();
                    let boxed_idx = func.new_vreg();
                    let raw_element = func.new_vreg();
                    let element = if typed_u8_read || ((needs_int_unbox || needs_float_unbox) && !typed_raw_read) {
                        func.new_vreg()
                    } else {
                        raw_element
                    };
                    // A typed byte read is already raw; other narrow integers
                    // first unbox into an intermediate i64 before UnitNarrow.
                    let unboxed_intermediate = if typed_u8_read {
                        raw_element
                    } else if narrow_to_signed.is_some() {
                        func.new_vreg()
                    } else {
                        element
                    };

                    // Now get the block and emit instructions
                    let block = func.block_mut(current_block).unwrap();

                    // Load current index
                    block.instructions.push(MirInst::LocalAddr {
                        dest: addr,
                        local_index: index_local_idx,
                    });
                    block.instructions.push(MirInst::Load {
                        dest: current_idx,
                        addr,
                        ty: crate::hir::TypeId::I64,
                    });

                    if iterable_is_array {
                        // Same element read as rt_index_get's Array arm, minus
                        // the second registry validation (see iterable_is_array).
                        let _ = boxed_idx;
                        block.instructions.push(MirInst::Call {
                            dest: Some(raw_element),
                            target: crate::mir::CallTarget::from_name(if typed_f64_read {
                                "rt_typed_f64_at"
                            } else if typed_i64_read {
                                "rt_typed_words_i64_at"
                            } else if typed_u64_read {
                                "rt_typed_words_u64_at"
                            } else if typed_u8_read {
                                "rt_typed_bytes_u8_at"
                            } else {
                                "rt_array_get"
                            }),
                            args: vec![collection_reg, current_idx],
                        });
                    } else {
                        // Box the raw i64 index for rt_index_get (expects RuntimeValue)
                        block.instructions.push(MirInst::BoxInt {
                            dest: boxed_idx,
                            value: current_idx,
                        });

                        // Get element via IndexGet (which calls rt_index_get internally)
                        block.instructions.push(MirInst::IndexGet {
                            dest: raw_element,
                            collection: collection_reg,
                            index: boxed_idx,
                        });
                    }

                    // Generic reads need unboxing; typed byte reads only narrow.
                    if needs_int_unbox && !typed_word_read {
                        if !typed_u8_read {
                            block.instructions.push(MirInst::UnboxInt {
                                dest: unboxed_intermediate,
                                value: raw_element,
                            });
                        }
                        // FR-DRIVER-0002b: narrow to actual element width when needed.
                        if let Some((to_bits, signed)) = narrow_to_signed {
                            block.instructions.push(MirInst::UnitNarrow {
                                dest: element,
                                value: unboxed_intermediate,
                                from_bits: 64,
                                to_bits,
                                signed,
                                overflow: UnitOverflowBehavior::Wrap,
                            });
                        }
                    } else if needs_float_unbox && !typed_f64_read {
                        block.instructions.push(MirInst::UnboxFloat {
                            dest: element,
                            value: raw_element,
                        });
                    }
                    element
                })?;

                let element = if elide_for_struct_copy {
                    if self.copies_as_value_struct(element_ty) {
                        self.uncopied_for_struct_locals.insert(pattern_local_index);
                    }
                    element
                } else {
                    self.uncopied_for_struct_locals.remove(&pattern_local_index);
                    self.copy_if_value_type(element, element_ty)?
                };
                let element_is_container = self.type_registry.is_some_and(|tr| {
                    tr.get_array_element(element_ty).is_some()
                        || matches!(tr.get(element_ty), Some(crate::hir::HirType::Dict { .. }))
                });
                let prev_for_array_local = if element_is_container {
                    !self.uncopied_for_array_locals.insert(pattern_local_index)
                } else {
                    self.uncopied_for_array_locals.remove(&pattern_local_index);
                    false
                };

                // Store element to loop variable's local
                self.with_func(|func, current_block| {
                    let var_addr = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::LocalAddr {
                        dest: var_addr,
                        local_index: pattern_local_index,
                    });
                    block.instructions.push(MirInst::Store {
                        addr: var_addr,
                        value: element,
                        ty: element_ty,
                    });
                })?;

                // Execute body statements
                self.emit_runtime_pool_safepoint()?;
                if drop_char_local.is_some() {
                    let entry = (
                        collection_reg,
                        index_local_idx,
                        self.lambda_frames.len(),
                        self.state.loop_depth(),
                    );
                    self.text_loop_char_drops.push(entry);
                }
                let mark_for_array_opt_elem =
                    iterable_is_array_place && self.is_optional_scalar_pointer(element_ty);
                let prev_array_opt_elem = if mark_for_array_opt_elem {
                    !self.array_elem_option_locals.insert(pattern_local_index)
                } else {
                    false
                };
                self.lower_loop_body(body, contract)?;
                if element_is_container && !prev_for_array_local {
                    self.uncopied_for_array_locals.remove(&pattern_local_index);
                }
                if mark_for_array_opt_elem && !prev_array_opt_elem {
                    self.array_elem_option_locals.remove(&pattern_local_index);
                }
                self.close_defer_scope(defer_depth, contract)?;
                if drop_char_local.is_some() {
                    self.text_loop_char_drops.pop();
                }
                self.emit_block_array_releases(body)?;

                // Body falls through to increment block
                self.finalize_block_jump(increment_id)?;

                // Increment block: increment index, then jump back to header
                self.set_current_block(increment_id)?;
                if let Some(&char_local) = drop_char_local {
                    self.emit_string_local_drop(char_local)?;
                }
                self.with_func(|func, current_block| {
                    // Allocate all vregs first
                    let addr = func.new_vreg();
                    let current_idx = func.new_vreg();
                    let one = func.new_vreg();
                    let new_idx = func.new_vreg();

                    // Now get the block and emit instructions
                    let block = func.block_mut(current_block).unwrap();

                    // Load current index
                    block.instructions.push(MirInst::LocalAddr {
                        dest: addr,
                        local_index: index_local_idx,
                    });
                    block.instructions.push(MirInst::Load {
                        dest: current_idx,
                        addr,
                        ty: crate::hir::TypeId::I64,
                    });

                    // Increment
                    block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
                    block.instructions.push(MirInst::BinOp {
                        dest: new_idx,
                        op: crate::hir::BinOp::Add,
                        left: current_idx,
                        right: one,
                    });

                    // Store back
                    block.instructions.push(MirInst::Store {
                        addr,
                        value: new_idx,
                        ty: crate::hir::TypeId::I64,
                    });
                })?;

                self.finalize_block_jump(header_id)?;

                self.pop_loop()?;
                self.set_current_block(exit_id)?;
                if entry_snapshot.is_some() {
                    if let Some(entry) = self.for_entry_snapshots.pop() {
                        self.emit_for_snapshot_release_one(entry)?;
                    }
                }
                Ok(())
            }

            HirStmt::Assume {
                condition,
                message,
                span,
            } => {
                // Assume is a verification statement similar to assert
                // At runtime, we treat it as an assertion
                let saved_decision_span = self.current_decision_span;
                self.current_decision_span = *span;
                let cond_reg = self.lower_condition_expr(condition)?;
                self.current_decision_span = saved_decision_span;

                // Emit decision probe for assume condition coverage (#674)
                let (line, column) = span.unwrap_or((0, 0));
                self.emit_decision_probe(cond_reg, line, column)?;

                let func_name = self
                    .try_contract_ctx()
                    .map(|ctx| ctx.func_name.clone())
                    .unwrap_or_else(|_| "<unknown>".to_string());

                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ContractCheck {
                        condition: cond_reg,
                        kind: crate::mir::instructions::ContractKind::Assertion,
                        func_name,
                        message: message.clone(),
                    });
                })?;
                Ok(())
            }

            HirStmt::Admit { condition, message } => {
                // Admit is a verification-only statement that admits a fact without proof
                // At runtime, this is a no-op (we trust the admitted fact)
                let _ = condition;
                let _ = message;
                Ok(())
            }

            HirStmt::ProofHint { hint: _ } => {
                // Proof hints are verification-only statements that provide tactic hints to Lean
                // At runtime, this is a no-op
                Ok(())
            }

            HirStmt::Calc { steps: _ } => {
                // Calculational proofs are verification-only statements for Lean calc blocks
                // At runtime, this is a no-op
                Ok(())
            }

            HirStmt::InlineAsm {
                dialect,
                instructions,
                volatile,
                operands,
                clobbers,
            } => {
                use crate::hir::HirAsmOperandKind;
                use crate::mir::asm_operands::{asm_constraint_for, escape_raw_asm_dollars, rewrite_asm_placeholders};

                // Outputs first (LLVM numbers outputs before inputs), then
                // inputs. An `inout` operand contributes one output slot and
                // one input slot tied to it with a numeric constraint.
                let mut constraint_parts: Vec<String> = Vec::new();
                let mut placeholder_index: Vec<(Option<String>, usize)> = Vec::new();
                let mut outputs: Vec<(VReg, TypeId)> = Vec::new();
                let mut output_places: Vec<(VReg, &HirExpr)> = Vec::new();
                for op in operands {
                    if matches!(op.kind, HirAsmOperandKind::Out | HirAsmOperandKind::InOut) {
                        let out_vreg = self.with_func(|func, _| func.new_vreg())?;
                        placeholder_index.push((op.name.clone(), constraint_parts.len()));
                        constraint_parts.push(format!("={}", asm_constraint_for(&op.reg)));
                        outputs.push((out_vreg, op.expr.ty));
                        output_places.push((out_vreg, &op.expr));
                    }
                }
                let mut inputs: Vec<VReg> = Vec::new();
                let mut out_slot = 0usize;
                for op in operands {
                    match op.kind {
                        HirAsmOperandKind::In => {
                            let v = self.lower_expr(&op.expr)?;
                            placeholder_index.push((op.name.clone(), constraint_parts.len()));
                            constraint_parts.push(asm_constraint_for(&op.reg));
                            inputs.push(v);
                        }
                        HirAsmOperandKind::InOut => {
                            let v = self.lower_expr(&op.expr)?;
                            constraint_parts.push(out_slot.to_string());
                            inputs.push(v);
                            out_slot += 1;
                        }
                        HirAsmOperandKind::Out => out_slot += 1,
                    }
                }
                // Every asm block is a compiler barrier for memory: a fence
                // intrinsic without `~{memory}` could be reordered against
                // ordinary loads/stores, which defeats its purpose.
                for c in clobbers {
                    if c != "memory" {
                        constraint_parts.push(format!("~{{{}}}", c));
                    }
                }
                if *volatile || !operands.is_empty() || !clobbers.is_empty() {
                    constraint_parts.push("~{memory}".to_string());
                }
                let constraints = constraint_parts.join(",");
                // Design A.3.1: the author's raw text is opaque — every `$`
                // must reach LLVM as a literal `$$`. This MUST run BEFORE the
                // `{name}` -> `$N` rewriter below, otherwise the placeholders
                // the rewriter inserts would themselves be escaped to `$$N`.
                let escaped: Vec<String> = instructions.iter().map(|line| escape_raw_asm_dollars(line)).collect();
                let rewritten: Vec<String> = escaped
                    .iter()
                    .map(|line| rewrite_asm_placeholders(line, &placeholder_index))
                    .collect();

                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::InlineAsm {
                        dialect: *dialect,
                        instructions: rewritten,
                        volatile: *volatile,
                        constraints,
                        inputs,
                        outputs,
                    });
                })?;
                // Write each output back to its place (same address+store
                // pattern as local assignment).
                for (out_vreg, place) in output_places {
                    let addr_reg = self.lower_lvalue(place)?;
                    let ty = place.ty;
                    self.with_func(|func, current_block| {
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Store {
                            addr: addr_reg,
                            value: out_vreg,
                            ty,
                        });
                    })?;
                }
                Ok(())
            }

            HirStmt::Defer { body } => {
                // Defer statement for RAII/cleanup patterns
                // Push the body onto the defer stack; it will be emitted in LIFO order
                // at scope exit points (return, break, continue, end of function)
                self.push_defer(body.clone())?;
                Ok(())
            }
        }
    }

    /// Check if an expression constructs a Result::Err variant
    ///
    /// This is used to determine whether to emit error postconditions or
    /// normal postconditions when processing a return statement.
    ///
    /// Detection strategies:
    /// 1. Check if it's a Call to a Global("Err") function
    /// 2. Check if the type is a Result enum and look at the construction pattern
    fn is_result_err_construction(&self, expr: &HirExpr) -> bool {
        // Strategy 1: Check if it's a direct call to Err()
        if let HirExprKind::Call { func, args: _ } = &expr.kind {
            if let HirExprKind::Global(name) = &func.kind {
                if name == "Err" {
                    return true;
                }
            }
        }

        // Strategy 2: Check if the type is Result and look up variant info
        if let Some(registry) = self.type_registry {
            if let Some(HirType::Enum { name, variants: _, .. }) = registry.get(expr.ty) {
                // If the type is named "Result", check the expression pattern
                if name == "Result" {
                    // For StructInit, check if the type name contains "Err"
                    if let HirExprKind::StructInit { ty, fields: _ } = &expr.kind {
                        if let Some(HirType::Struct { name: struct_name, .. }) = registry.get(*ty) {
                            return struct_name.contains("Err");
                        }
                    }
                }
            }
        }

        false
    }

    /// Emit drop instructions for all locals in the current function.
    /// Drops are emitted in LIFO order (last declared first) to ensure proper
    /// cleanup ordering, matching Rust's drop semantics.
    ///
    /// This is called before return statements to ensure all locals are properly
    /// cleaned up. For scope-level drops (e.g., block exit), use emit_scope_drops.
    /// S1 block-end release (`array_move.rs`, design doc
    /// `doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`):
    /// called when the statement list `stmts` falls through. Frees each array
    /// local declared DIRECTLY in `stmts` that the analysis proved unique
    /// (`block_release_locals`) and whose `Let` stored a fresh buffer raw into
    /// the slot (`block_release_ready`). The proof guarantees the `Let` ran on
    /// this entry of the list and that nothing reads the slot afterwards.
    ///
    /// This is a release of a PROVEN-UNIQUE buffer, which is why a plain
    /// `rt_array_free` is correct: no other name can hold it.
    // TODO: [compiler][P2] if arrays become shared copy-on-write buffers,
    // this call must become a counted release (decrement, free at zero);
    // an unconditional free would then free a buffer another holder reads.
    // doc/03_plan/compiler/memory_model/unified_memory_model_plan.md
    pub(super) fn emit_block_array_releases(&mut self, stmts: &[HirStmt]) -> MirLowerResult<()> {
        self.emit_block_struct_releases(stmts)?;
        self.emit_block_string_final_drops(stmts)?;
        self.emit_capture_snapshot_frees(stmts)?;
        if self.block_array_release
            && (!self.array_move_sites.transfer_sources.is_empty()
                || !self.array_move_sites.transfer_holder_final_drop.is_empty()
                || !self.array_move_sites.array_transfer_sources.is_empty()
                || !self.array_move_sites.array_transfer_holder_final_drop.is_empty())
        {
            for stmt in stmts.iter().rev() {
                let HirStmt::Let { local_index, .. } = stmt else {
                    continue;
                };
                let local_index = *local_index;
                if let Some((_, fields, ty, _)) = self.array_move_sites.transfer_sources.get(&local_index).cloned() {
                    self.emit_if_object_unscoped(local_index, |this| {
                        this.emit_value_struct_and_fields_free(local_index, ty, &fields)
                    })?;
                } else if let Some((fields, ty)) = self
                    .array_move_sites
                    .transfer_holder_final_drop
                    .get(&local_index)
                    .cloned()
                {
                    self.emit_if_object_unscoped(local_index, |this| {
                        this.emit_value_struct_and_fields_free(local_index, ty, &fields)
                    })?;
                }
                if let Some((_, ty)) = self.array_move_sites.array_transfer_sources.get(&local_index).copied() {
                    self.emit_if_object_unscoped(local_index, |this| this.emit_array_transfer_free(local_index, ty))?;
                } else if let Some(ty) = self
                    .array_move_sites
                    .array_transfer_holder_final_drop
                    .get(&local_index)
                    .copied()
                {
                    self.emit_if_object_unscoped(local_index, |this| this.emit_array_transfer_free(local_index, ty))?;
                }
            }
        }
        if !self.block_array_release || self.block_release_ready.is_empty() {
            return Ok(());
        }
        for stmt in stmts {
            let HirStmt::Let { local_index, .. } = stmt else {
                continue;
            };
            let local_index = *local_index;
            if !self.array_move_sites.block_release_locals.contains(&local_index) {
                continue;
            }
            let Some(ty) = self.block_release_ready.get(&local_index).copied() else {
                continue;
            };
            self.emit_array_release_of_local(local_index, ty)?;
        }
        Ok(())
    }

    /// Todo 878: the fallthrough end of a statement list frees the last value
    /// of each `string_final_drop_locals` local the list declares. Every write
    /// of the slot stored a literal or a fresh string that nothing else holds
    /// (`string_overwrite_locals`), no `return` / tail hands it out, and the
    /// slot is out of scope after the list. The `Let` ran on this path: it is
    /// in the list, and the only jump past it (an inlined sspec example's
    /// `return`) disqualifies the function.
    fn emit_block_string_final_drops(&mut self, stmts: &[HirStmt]) -> MirLowerResult<()> {
        if !self.block_array_release || self.array_move_sites.string_final_drop_locals.is_empty() {
            return Ok(());
        }
        for stmt in stmts {
            if let HirStmt::Let { local_index, .. } = stmt {
                if self.array_move_sites.string_final_drop_locals.contains(local_index) {
                    self.emit_string_local_drop(*local_index)?;
                }
            }
        }
        Ok(())
    }

    /// Todo 1139: the end of the statement list declaring an only-called
    /// `val f = \..` releases that closure's creation snapshots.
    fn emit_capture_snapshot_frees(&mut self, stmts: &[HirStmt]) -> MirLowerResult<()> {
        if self.capture_snapshot_frees.is_empty() {
            return Ok(());
        }
        for stmt in stmts {
            let HirStmt::Let { value: Some(value), .. } = stmt else {
                continue;
            };
            let HirExprKind::Lambda { body, .. } = &value.kind else {
                continue;
            };
            let key = &**body as *const HirExpr as usize;
            for allocation in self.capture_snapshot_frees.remove(&key).unwrap_or_default() {
                self.emit_capture_free(allocation, None)?;
            }
        }
        Ok(())
    }

    /// A struct/class type, whose values are `rt_alloc` blocks the
    /// block-end release frees with `rt_free`.
    fn is_struct_object_type(&self, ty: TypeId) -> bool {
        self.type_registry
            .is_some_and(|tr| matches!(tr.get(ty), Some(HirType::Struct { .. })))
    }

    /// Todo 1149: right after a `Let` stored the fresh object `value` that a
    /// block-end release will free, ask whether a transient scope or session
    /// owns it (`rt_object_unscoped`) into the local's `$obj_unscoped_<l>`
    /// companion, zeroed at function entry. A scope ended between creation
    /// and release (even through a wrapper fn, which no analysis sees) has
    /// already freed a scoped object, and a release-time check cannot tell
    /// that address from a reused one. Same shape as `rt_closure_unscoped`
    /// (todo 1124) and `rt_string_unscoped` (todo 1125).
    fn record_object_unscoped(&mut self, local_index: usize, value: VReg) -> MirLowerResult<()> {
        let token = self.emit_object_unscoped_answer(value)?;
        self.store_object_owner_token(local_index, token)
    }

    fn store_object_owner_token(&mut self, local_index: usize, token: VReg) -> MirLowerResult<()> {
        if !self.object_token_addresses.contains_key(&local_index) {
            let addr = self.with_func(|func, _| {
                let (zero, addr) = (func.new_vreg(), func.new_vreg());
                let entry = func.entry_block;
                func.block_mut(entry).unwrap().instructions.splice(
                    0..0,
                    [
                        MirInst::ConstInt { dest: zero, value: 0 },
                        MirInst::LocalAddr { dest: addr, local_index: 0 },
                        MirInst::Store { addr, value: zero, ty: TypeId::I64 },
                    ],
                );
                addr
            })?;
            self.object_token_addresses.entry(local_index).or_default().push(addr);
        }
        let addr = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr { dest: addr, local_index: 0 });
            block.instructions.push(MirInst::Store { addr, value: token, ty: TypeId::I64 });
            addr
        })?;
        self.object_token_addresses.entry(local_index).or_default().push(addr);
        Ok(())
    }

    /// Transfer `from_local`'s creation owner token into `to_local` and clear
    /// `from_local`'s token to 0 so `from_local`'s scope/exit cleanup becomes a
    /// no-op after `to_local = from_local`.
    fn transfer_object_owner_token(&mut self, from_local: usize, to_local: usize) -> MirLowerResult<()> {
        if !self.object_token_addresses.contains_key(&from_local) {
            let zero = self.with_func(|func, current_block| {
                let z = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::ConstInt { dest: z, value: 0 });
                z
            })?;
            return self.store_object_owner_token(to_local, zero);
        }
        let (tok, from_addr, zero) = self.with_func(|func, current_block| {
            let (from_addr, tok, zero) = (func.new_vreg(), func.new_vreg(), func.new_vreg());
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: from_addr,
                local_index: 0,
            });
            block.instructions.push(MirInst::Load {
                dest: tok,
                addr: from_addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::Store {
                addr: from_addr,
                value: zero,
                ty: TypeId::I64,
            });
            (tok, from_addr, zero)
        })?;
        let _ = zero;
        self.object_token_addresses.entry(from_local).or_default().push(from_addr);
        self.store_object_owner_token(to_local, tok)
    }

    /// Free a replaced value-struct local's owned scalar-element array fields
    /// (direct or nested through inline value structs, guarded by `old != new`)
    /// and, when `self.struct_releases` is enabled, its old struct blocks
    /// (guarded by `old_obj != new_val`).
    fn emit_replaced_value_struct_free(
        &mut self,
        local_index: usize,
        ty: TypeId,
        new_val: VReg,
        fields: &[super::object_borrow::OwnedField],
    ) -> MirLowerResult<()> {
        let (old_val, free_block, done_block) = self.with_func(|func, current_block| {
            let (addr, old_val, ne) = (func.new_vreg(), func.new_vreg(), func.new_vreg());
            let free_block = func.new_block();
            let done_block = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.instructions.push(MirInst::Load {
                dest: old_val,
                addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::BinOp {
                dest: ne,
                op: BinOp::NotEq,
                left: old_val,
                right: new_val,
            });
            block.terminator = Terminator::Branch {
                cond: ne,
                then_block: free_block,
                else_block: done_block,
            };
            (old_val, free_block, done_block)
        })?;
        self.set_current_block(free_block)?;
        self.emit_replaced_value_struct_fields_free(old_val, new_val, ty, fields)?;
        if self.struct_releases {
            self.emit_untagged_struct_block_free(old_val)?;
        }
        self.finalize_block_jump(done_block)?;
        self.set_current_block(done_block)
    }

    fn emit_replaced_value_struct_fields_free(
        &mut self,
        old_val: VReg,
        new_val: VReg,
        ty: TypeId,
        fields: &[super::object_borrow::OwnedField],
    ) -> MirLowerResult<()> {
        let owner_name = self
            .type_registry
            .and_then(|tr| tr.get_type_name(ty))
            .map(str::to_owned);
        for field in fields {
            let byte_offset = (field.index as u32) * 8;
            match &field.kind {
                super::object_borrow::OwnedKind::Array => {
                    let (old_arr, arr_free_blk, arr_join_blk) = self.with_func(|func, current_block| {
                        let (old_arr, new_arr, ne) = (func.new_vreg(), func.new_vreg(), func.new_vreg());
                        let arr_free_blk = func.new_block();
                        let arr_join_blk = func.new_block();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::FieldGet {
                            dest: old_arr,
                            object: old_val,
                            owner_name: owner_name.clone(),
                            owner_has_vtable: None,
                            byte_offset,
                            field_type: field.ty,
                        });
                        block.instructions.push(MirInst::FieldGet {
                            dest: new_arr,
                            object: new_val,
                            owner_name: owner_name.clone(),
                            owner_has_vtable: None,
                            byte_offset,
                            field_type: field.ty,
                        });
                        block.instructions.push(MirInst::BinOp {
                            dest: ne,
                            op: BinOp::NotEq,
                            left: old_arr,
                            right: new_arr,
                        });
                        block.terminator = Terminator::Branch {
                            cond: ne,
                            then_block: arr_free_blk,
                            else_block: arr_join_blk,
                        };
                        (old_arr, arr_free_blk, arr_join_blk)
                    })?;
                    self.set_current_block(arr_free_blk)?;
                    self.with_func(|func, current_block| {
                        func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                            dest: None,
                            target: CallTarget::from_name("rt_array_free"),
                            args: vec![old_arr],
                        });
                    })?;
                    self.finalize_block_jump(arr_join_blk)?;
                    self.set_current_block(arr_join_blk)?;
                }
                super::object_borrow::OwnedKind::Inline(sub) => {
                    let (old_sub, new_sub, sub_free_blk, sub_join_blk) = self.with_func(|func, current_block| {
                        let (old_sub, new_sub, ne) = (func.new_vreg(), func.new_vreg(), func.new_vreg());
                        let sub_free_blk = func.new_block();
                        let sub_join_blk = func.new_block();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::FieldGet {
                            dest: old_sub,
                            object: old_val,
                            owner_name: owner_name.clone(),
                            owner_has_vtable: None,
                            byte_offset,
                            field_type: field.ty,
                        });
                        block.instructions.push(MirInst::FieldGet {
                            dest: new_sub,
                            object: new_val,
                            owner_name: owner_name.clone(),
                            owner_has_vtable: None,
                            byte_offset,
                            field_type: field.ty,
                        });
                        block.instructions.push(MirInst::BinOp {
                            dest: ne,
                            op: BinOp::NotEq,
                            left: old_sub,
                            right: new_sub,
                        });
                        block.terminator = Terminator::Branch {
                            cond: ne,
                            then_block: sub_free_blk,
                            else_block: sub_join_blk,
                        };
                        (old_sub, new_sub, sub_free_blk, sub_join_blk)
                    })?;
                    self.set_current_block(sub_free_blk)?;
                    self.emit_replaced_value_struct_fields_free(old_sub, new_sub, field.ty, sub)?;
                    if self.struct_releases {
                        self.emit_untagged_struct_block_free(old_sub)?;
                    }
                    self.finalize_block_jump(sub_join_blk)?;
                    self.set_current_block(sub_join_blk)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn emit_untagged_struct_block_free(&mut self, val: VReg) -> MirLowerResult<()> {
        self.with_func(|func, current_block| {
            let (mask, base) = (func.new_vreg(), func.new_vreg());
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt {
                dest: mask,
                value: !0x7i64,
            });
            block.instructions.push(MirInst::BinOp {
                dest: base,
                op: BinOp::BitAnd,
                left: val,
                right: mask,
            });
            block.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_free"),
                args: vec![base],
            });
        })
    }

    fn emit_value_struct_tree_free(
        &mut self,
        val: VReg,
        ty: TypeId,
        fields: &[super::object_borrow::OwnedField],
    ) -> MirLowerResult<()> {
        let owner_name = self
            .type_registry
            .and_then(|tr| tr.get_type_name(ty))
            .map(str::to_owned);
        for field in fields {
            let byte_offset = (field.index as u32) * 8;
            match &field.kind {
                super::object_borrow::OwnedKind::Array => {
                    self.with_func(|func, current_block| {
                        let arr = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::FieldGet {
                            dest: arr,
                            object: val,
                            owner_name: owner_name.clone(),
                            owner_has_vtable: None,
                            byte_offset,
                            field_type: field.ty,
                        });
                        block.instructions.push(MirInst::Call {
                            dest: None,
                            target: CallTarget::from_name("rt_array_free"),
                            args: vec![arr],
                        });
                    })?;
                }
                super::object_borrow::OwnedKind::Inline(sub) => {
                    let sub_val = self.with_func(|func, current_block| {
                        let sub_val = func.new_vreg();
                        func.block_mut(current_block).unwrap().instructions.push(MirInst::FieldGet {
                            dest: sub_val,
                            object: val,
                            owner_name: owner_name.clone(),
                            owner_has_vtable: None,
                            byte_offset,
                            field_type: field.ty,
                        });
                        sub_val
                    })?;
                    self.emit_value_struct_tree_free(sub_val, field.ty, sub)?;
                }
                _ => {}
            }
        }
        if self.struct_releases {
            self.emit_untagged_struct_block_free(val)?;
        }
        Ok(())
    }

    /// Free a discarded value-struct local's owned scalar-element array fields
    /// (direct or nested) and, when `self.struct_releases` is enabled, its
    /// struct blocks.
    fn emit_value_struct_and_fields_free(
        &mut self,
        local_index: usize,
        ty: TypeId,
        fields: &[super::object_borrow::OwnedField],
    ) -> MirLowerResult<()> {
        let val = self.with_func(|func, current_block| {
            let (addr, value) = (func.new_vreg(), func.new_vreg());
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.instructions.push(MirInst::Load {
                dest: value,
                addr,
                ty: TypeId::I64,
            });
            value
        })?;
        self.emit_value_struct_tree_free(val, ty, fields)?;
        if self.object_token_addresses.contains_key(&local_index) {
            let zero = self.with_func(|func, current_block| {
                let z = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::ConstInt { dest: z, value: 0 });
                z
            })?;
            self.store_object_owner_token(local_index, zero)?;
        }
        Ok(())
    }

    /// Free a replaced scalar-element array local's old buffer (guarded by
    /// `old_arr != new_val`).
    fn emit_replaced_array_free(
        &mut self,
        local_index: usize,
        ty: TypeId,
        new_val: VReg,
    ) -> MirLowerResult<()> {
        let (old_val, free_block, done_block) = self.with_func(|func, current_block| {
            let (addr, old_val, ne) = (func.new_vreg(), func.new_vreg(), func.new_vreg());
            let free_block = func.new_block();
            let done_block = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.instructions.push(MirInst::Load {
                dest: old_val,
                addr,
                ty,
            });
            block.instructions.push(MirInst::BinOp {
                dest: ne,
                op: BinOp::NotEq,
                left: old_val,
                right: new_val,
            });
            block.terminator = Terminator::Branch {
                cond: ne,
                then_block: free_block,
                else_block: done_block,
            };
            (old_val, free_block, done_block)
        })?;
        self.set_current_block(free_block)?;
        self.with_func(|func, current_block| {
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_array_free"),
                args: vec![old_val],
            });
        })?;
        self.finalize_block_jump(done_block)?;
        self.set_current_block(done_block)
    }

    /// Free a discarded scalar-element array local (`array_transfer_sources` or
    /// `array_transfer_holder_final_drop`) and clear its owner token.
    fn emit_array_transfer_free(&mut self, local_index: usize, ty: TypeId) -> MirLowerResult<()> {
        self.with_func(|func, current_block| {
            let (addr, value) = (func.new_vreg(), func.new_vreg());
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.instructions.push(MirInst::Load { dest: value, addr, ty });
            block.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_array_free"),
                args: vec![value],
            });
        })?;
        if self.object_token_addresses.contains_key(&local_index) {
            let zero = self.with_func(|func, current_block| {
                let z = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::ConstInt { dest: z, value: 0 });
                z
            })?;
            self.store_object_owner_token(local_index, zero)?;
        }
        Ok(())
    }

    fn is_fresh_option_reg(&mut self, value: VReg) -> MirLowerResult<bool> {
        self.with_func(|func, current_block| {
            func.block_mut(current_block).is_some_and(|block| {
                matches!(block.instructions.last(), Some(MirInst::OptionSome { dest, .. }) if *dest == value)
            })
        })
    }

    fn is_confirmed_none_option_expr(&mut self, expr: &HirExpr, reg: VReg) -> MirLowerResult<bool> {
        if !super::returned_struct_free::is_direct_scalar_none(expr) {
            return Ok(false);
        }
        self.with_func(|func, current_block| {
            func.block_mut(current_block).is_some_and(|block| match block.instructions.last() {
                Some(MirInst::OptionNone { dest }) => *dest == reg,
                Some(MirInst::ConstInt { dest, value: 3 }) => *dest == reg,
                Some(MirInst::EnumUnit {
                    dest,
                    enum_name,
                    variant_name,
                    ..
                }) => *dest == reg && enum_name == "Option" && matches!(variant_name.as_str(), "None" | "none"),
                _ => false,
            })
        })
    }

    fn is_confirmed_panic_bottom_expr(&mut self, expr: &HirExpr, reg: VReg) -> MirLowerResult<bool> {
        if !super::returned_struct_free::is_match_exhausted_panic(expr) {
            return Ok(false);
        }
        self.with_func(|func, current_block| {
            func.block_mut(current_block).is_some_and(|block| {
                matches!(
                    block.instructions.last(),
                    Some(MirInst::Call { dest: Some(dest), target, .. })
                        if *dest == reg && target.name() == "rt_panic"
                )
            })
        })
    }

    fn confirm_direct_wrapper_payload(
        &mut self,
        wrapper_reg: VReg,
        payload: &HirExpr,
        is_option: bool,
        plain_call: Option<&(String, VReg)>,
    ) -> MirLowerResult<bool> {
        let payload_reg = self.with_func(|func, current_block| {
            let block = func.block_mut(current_block)?;
            match block.instructions.last() {
                Some(MirInst::OptionSome { dest, value }) if is_option && *dest == wrapper_reg => Some(*value),
                Some(MirInst::ResultOk { dest, value }) if !is_option && *dest == wrapper_reg => Some(*value),
                _ => None,
            }
        })?;
        let Some(payload_reg) = payload_reg else {
            return Ok(false);
        };
        if let Some(name) = super::returned_struct_free::fresh_call_name(payload, &self.fresh_struct_returns) {
            return Ok(plain_call.is_some_and(|(n, r)| n == name && *r == payload_reg));
        }
        if let HirExprKind::StructInit { ty, .. } = &payload.kind {
            if !self.literal_releases || !self.copies_as_value_struct(*ty) {
                return Ok(false);
            }
            return self.with_func(|func, current_block| {
                func.block_mut(current_block).is_some_and(|block| {
                    matches!(
                        block.instructions.iter().rev().nth(1),
                        Some(MirInst::StructInit { dest, type_id, .. })
                            if *dest == payload_reg && *type_id == *ty
                    )
                })
            });
        }
        Ok(false)
    }

    /// Confirm at lowering time that `expr` produced a fresh wrapped value
    /// (`fresh_wrapped_returns` call, direct `Some`/`Option.Some`/`Ok`/
    /// `Result.Ok`/`Err`/`Result.Err`, or an `If`/`Block`/`LetIn` (`match`)
    /// whose every arm produced one or, when `allow_none` and `slot_ty` is
    /// `Option`, `None`).
    pub(super) fn confirm_wrapped_expr_for_slot(
        &mut self,
        expr: &HirExpr,
        reg: VReg,
        slot_ty: TypeId,
        plain_call: Option<&(String, VReg)>,
        allow_none: bool,
    ) -> MirLowerResult<Option<super::lowering_core::WrappedConfirmProof>> {
        use super::lowering_core::WrappedConfirmProof;

        if super::returned_struct_free::fresh_call_name(expr, &self.fresh_wrapped_returns)
            .is_some_and(|name| plain_call.is_some_and(|(n, r)| n == name && *r == reg))
        {
            let proof = WrappedConfirmProof::Concrete(expr.ty);
            return Ok(self.wrapped_proof_matches_slot(proof, slot_ty, allow_none).then_some(proof));
        }
        if allow_none && self.is_confirmed_none_option_expr(expr, reg)? {
            let proof = WrappedConfirmProof::PolymorphicNone;
            return Ok(self.wrapped_proof_matches_slot(proof, slot_ty, allow_none).then_some(proof));
        }
        if allow_none && self.is_confirmed_panic_bottom_expr(expr, reg)? {
            let proof = WrappedConfirmProof::PolymorphicPanic;
            return Ok(self.wrapped_proof_matches_slot(proof, slot_ty, allow_none).then_some(proof));
        }
        if let Some((ctor, args)) = super::returned_struct_free::wrapper_ctor(expr) {
            match (ctor, args) {
                ("Some", [payload]) => {
                    let ty_ok = expr.ty == TypeId::ANY
                        || self
                            .wrapped_value_struct(expr.ty)
                            .is_some_and(|s| s.is_option && s.payload == payload.ty)
                        || self.is_unparameterized_builtin_wrapper(expr.ty, "Option");
                    if !ty_ok || !self.confirm_direct_wrapper_payload(reg, payload, true, plain_call)? {
                        return Ok(None);
                    }
                    let proof = WrappedConfirmProof::PolymorphicOption(payload.ty);
                    return Ok(self.wrapped_proof_matches_slot(proof, slot_ty, allow_none).then_some(proof));
                }
                ("Ok", [payload]) => {
                    let ty_ok = expr.ty == TypeId::ANY
                        || self
                            .wrapped_value_struct(expr.ty)
                            .is_some_and(|s| !s.is_option && s.payload == payload.ty)
                        || self.is_unparameterized_builtin_wrapper(expr.ty, "Result");
                    if !ty_ok || !self.confirm_direct_wrapper_payload(reg, payload, false, plain_call)? {
                        return Ok(None);
                    }
                    let proof = WrappedConfirmProof::PolymorphicResult {
                        payload: payload.ty,
                        requires_err_gated: false,
                    };
                    return Ok(self.wrapped_proof_matches_slot(proof, slot_ty, allow_none).then_some(proof));
                }
                ("Err", [err_arg]) => {
                    let scalar_err = super::returned_struct_free::scalar_payload(err_arg.ty);
                    let ty_ok = expr.ty == TypeId::ANY
                        || self
                            .wrapped_value_struct(expr.ty)
                            .is_some_and(|s| !s.is_option && (s.err_gated || scalar_err))
                        || self.is_unparameterized_builtin_wrapper(expr.ty, "Result");
                    if !ty_ok {
                        return Ok(None);
                    }
                    if let Some(shape) = self.wrapped_value_struct(slot_ty) {
                        if shape.is_option || (!shape.err_gated && !scalar_err) {
                            return Ok(None);
                        }
                    }
                    let confirmed = self.with_func(|func, current_block| {
                        func.block_mut(current_block).is_some_and(|block| {
                            matches!(block.instructions.last(), Some(MirInst::ResultErr { dest, .. }) if *dest == reg)
                        })
                    })?;
                    if !confirmed {
                        return Ok(None);
                    }
                    let proof = WrappedConfirmProof::PolymorphicResultErr { scalar_err };
                    return Ok(self.wrapped_proof_matches_slot(proof, slot_ty, allow_none).then_some(proof));
                }
                _ => return Ok(None),
            }
        }
        match &expr.kind {
            HirExprKind::If { .. } => Ok(self
                .last_fresh_wrapped_if
                .filter(|(r, proof)| *r == reg && self.wrapped_proof_matches_slot(*proof, slot_ty, allow_none))
                .map(|(_, proof)| proof)),
            HirExprKind::Block(_) | HirExprKind::UnsafeBlock { .. } => Ok(self
                .last_fresh_wrapped_block
                .filter(|(r, proof)| *r == reg && self.wrapped_proof_matches_slot(*proof, slot_ty, allow_none))
                .map(|(_, proof)| proof)),
            HirExprKind::LetIn { .. } => Ok(self
                .last_fresh_wrapped_match
                .filter(|(r, proof)| *r == reg && self.wrapped_proof_matches_slot(*proof, slot_ty, allow_none))
                .map(|(_, proof)| proof)),
            _ => Ok(None),
        }
    }

    fn scalar_option_slot_matches(&self, slot_ty: TypeId, expr_ty: TypeId, allow_none: bool) -> bool {
        if slot_ty == TypeId::NIL {
            allow_none && expr_ty == TypeId::NIL
        } else {
            self.same_scalar_option_slot_type(slot_ty, expr_ty)
        }
    }

    /// Confirm at lowering time that `expr` produced a fresh scalar `Option`
    /// (`Some(...)`, or an `If`/`Block`/`LetIn` (`match`) choosing between
    /// `Some(...)` and `None`) compatible with `slot_ty`.
    pub(super) fn confirm_scalar_option_expr_for_slot(
        &mut self,
        expr: &HirExpr,
        reg: VReg,
        slot_ty: TypeId,
        allow_none: bool,
    ) -> MirLowerResult<bool> {
        if !self.scalar_option_slot_matches(slot_ty, expr.ty, allow_none) {
            return Ok(false);
        }
        if super::returned_struct_free::is_direct_scalar_some(expr) {
            return self.is_fresh_option_reg(reg);
        }
        if self.is_plain_fresh_scalar_option_call(expr, reg) {
            return Ok(true);
        }
        if allow_none && self.is_confirmed_none_option_expr(expr, reg)? {
            return Ok(true);
        }
        if allow_none && self.is_confirmed_panic_bottom_expr(expr, reg)? {
            return Ok(true);
        }
        match &expr.kind {
            HirExprKind::If { .. } => Ok(self
                .last_fresh_scalar_option_if
                .as_ref()
                .is_some_and(|(r, t)| *r == reg && self.scalar_option_slot_matches(slot_ty, *t, allow_none))),
            HirExprKind::Block(_) | HirExprKind::UnsafeBlock { .. } => Ok(self
                .last_fresh_scalar_option_block
                .as_ref()
                .is_some_and(|(r, t)| *r == reg && self.scalar_option_slot_matches(slot_ty, *t, allow_none))),
            HirExprKind::LetIn { .. } => Ok(self
                .last_fresh_scalar_option_match
                .as_ref()
                .is_some_and(|(r, t)| *r == reg && self.scalar_option_slot_matches(slot_ty, *t, allow_none))),
            _ => Ok(false),
        }
    }

    /// `value` is defined in the current block by `rt_array_copy`,
    /// `rt_dict_copy`, or an outlined `__spl_copy_container_ty_*` helper: a
    /// buffer no other binding holds.
    pub(super) fn is_array_copy_reg(&mut self, value: VReg) -> MirLowerResult<bool> {
        self.with_func(|func, current_block| {
            func.block_mut(current_block).is_some_and(|block| {
                block.instructions.iter().any(|inst| {
                    matches!(inst, MirInst::Call { dest: Some(dest), target, .. }
                        if *dest == value
                            && (matches!(target.name(), "rt_array_copy" | "rt_dict_copy")
                                || target.name().contains("__spl_copy_container_ty_")))
                })
            })
        })
    }

    /// Todo 1149: `rt_object_unscoped(value)`, asked right after `value` (a
    /// fresh object the compiler will release) was made.
    pub(super) fn emit_object_unscoped_answer(&mut self, value: VReg) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let flag = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(flag),
                target: CallTarget::from_name("rt_object_unscoped"),
                args: vec![value],
            });
            flag
        })
    }

    /// Todo 1149: lower `release` (the whole release of `local_index`,
    /// including field reads) when its creation token permits release in
    /// the current scope. The entry token of zero skips uninitialized locals.
    fn emit_if_object_unscoped(
        &mut self,
        local_index: usize,
        release: impl FnOnce(&mut Self) -> MirLowerResult<()>,
    ) -> MirLowerResult<()> {
        if !self.object_token_addresses.contains_key(&local_index) {
            return Ok(());
        }
        let (release_block, join, addr) = self.with_func(|func, current_block| {
            let (addr, flag, ok) = (func.new_vreg(), func.new_vreg(), func.new_vreg());
            let (one, unscoped) = (func.new_vreg(), func.new_vreg());
            let release_block = func.new_block();
            let join = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: 0,
            });
            block.instructions.push(MirInst::Load {
                dest: flag,
                addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(ok),
                target: CallTarget::from_name("rt_object_release_ok"),
                args: vec![flag],
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: unscoped,
                op: BinOp::Eq,
                left: ok,
                right: one,
            });
            block.terminator = Terminator::Branch {
                cond: unscoped,
                then_block: release_block,
                else_block: join,
            };
            (release_block, join, addr)
        })?;
        self.object_token_addresses.entry(local_index).or_default().push(addr);
        self.set_current_block(release_block)?;
        release(self)?;
        self.finalize_block_jump(join)?;
        self.set_current_block(join)
    }

    /// The block-end release of a struct/class local (todo 611 heap fields
    /// first), lowered behind [`Self::emit_if_object_unscoped`].
    fn emit_object_release_of_local(&mut self, local_index: usize, ty: TypeId) -> MirLowerResult<()> {
        // A struct/class literal is an `rt_alloc` block tagged with bit
        // 0 (`compile_struct_init`, vtable header included); field access
        // masks `!0x7`. Load the slot as a raw word, untag, `rt_free`.
        // Todo 611 (heap fields): first the field values the literal
        // created (`block_release_owned`), read while the block is live.
        if let Some(owned) = self.block_release_owned.get(&local_index).cloned() {
            let root = HirExpr {
                kind: HirExprKind::Local(local_index),
                ty,
            };
            self.emit_owned_field_releases(&root, &owned)?;
        }
        if let Some(arr_fields) = self.struct_return_releases.literal_array_fields.get(&local_index).cloned() {
            let skip: std::collections::HashSet<usize> = self
                .block_release_owned
                .get(&local_index)
                .map(|fields| fields.iter().map(|f| f.index).collect())
                .unwrap_or_default();
            let filtered = arr_fields.without_top_indices(&skip);
            if !filtered.is_empty() {
                let obj_val = self.with_func(|func, current_block| {
                    let addr = func.new_vreg();
                    let value = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::LocalAddr {
                        dest: addr,
                        local_index,
                    });
                    block.instructions.push(MirInst::Load { dest: value, addr, ty });
                    value
                })?;
                self.emit_guarded_struct_array_fields_free(obj_val, ty, &filtered)?;
            }
        }
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let value = func.new_vreg();
            let mask = func.new_vreg();
            let base = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.instructions.push(MirInst::Load {
                dest: value,
                addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::ConstInt {
                dest: mask,
                value: !0x7i64,
            });
            block.instructions.push(MirInst::BinOp {
                dest: base,
                op: BinOp::BitAnd,
                left: value,
                right: mask,
            });
            block.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_free"),
                args: vec![base],
            });
        })
    }

    fn emit_array_release_of_local(&mut self, local_index: usize, ty: TypeId) -> MirLowerResult<()> {
        if self.is_struct_object_type(ty) {
            // Guard the field reads with the object's creation token.
            return self
                .emit_if_object_unscoped(local_index, |this| this.emit_object_release_of_local(local_index, ty));
        }
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let value = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.instructions.push(MirInst::Load { dest: value, addr, ty });
            if ty == TypeId::STRING {
                block.instructions.push(MirInst::Drop { value, ty });
            } else {
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_array_free"),
                    args: vec![value],
                });
            }
        })
    }

    /// Confirm the stored closure's outlined entry exits directly with the actual
    /// fresh slicing call's register. Branches, coercions and other dispatches fail closed.
    fn closure_returns_fresh_slice(&mut self, closure: VReg) -> MirLowerResult<bool> {
        let result = self.with_func(|func, current| {
            let entry = func.block(current)?.instructions.iter().rev().find_map(|inst| match inst {
                MirInst::ClosureCreate { dest, body_block, .. } if *dest == closure => *body_block,
                _ => None,
            })?;
            let body = func.block(entry)?;
            let Terminator::Return(Some(returned)) = body.terminator else { return None; };
            body.instructions.iter().find_map(|inst| match inst {
                MirInst::Call { dest: Some(dest), target, .. }
                    if *dest == returned && target.name() == "rt_string_slice_fresh" => Some(returned),
                _ => None,
            })
        })?;
        Ok(result.is_some_and(|reg| self.fresh_text_call_regs.contains(&reg)))
    }

    /// A `return` inside a lambda body (`\:` lambda, trailing block) leaves
    /// the LAMBDA's outlined function, typed by the return type that function
    /// declares, and runs the lambda's own defers. It used to take the enclosing
    /// function's path: `return 7` was boxed or bit-cast for the PARENT's slot
    /// (`-> i64?` parent: 56), the parent's contracts and defers ran inside
    /// the lambda, and a bare `return` became `Return(None)` in an outlined
    /// function declared I64, which codegen lowers to the fail-fast `ud2` trap
    /// (SIGILL, exit 132).
    /// doc/08_tracking/bug/jit_spec_it_early_return_after_class_binding_sigill_2026-12-01.md
    fn lower_lambda_return(
        &mut self,
        value: Option<&HirExpr>,
        frame: super::lowering_core::LambdaFrame,
    ) -> MirLowerResult<()> {
        let ret_ty = frame.return_type;
        let ret_reg = match value {
            Some(v) => {
                let reg = self.lower_expr(v)?;
                let reg = self.float_slot_from_int_literal(ret_ty, v, reg)?;
                let reg = self.box_scalar_for_tagged_slot(ret_ty, v.ty, reg)?;
                let reg = self.coerce_option_for_any_return(ret_ty, v, reg)?;
                let reg = self.unbox_scalar_for_raw_slot(ret_ty, v.ty, reg)?;
                Some(self.narrow_int_for_return(ret_ty, v.ty, reg)?)
            }
            // A bare `return` leaves with nil (Simple's missing value) where
            // the body has a nil-like value: tagged nil for a nil/void/`any`
            // body, false (0) for a bool body (raw in the I64 slot; tagged nil
            // there would read as true). A bare `return` from a raw value body
            // (`i64`, `f64`, a handle) has no value to give, so it keeps the
            // codegen fail-fast trap instead of returning a made-up one.
            None if matches!(frame.body_type, TypeId::VOID | TypeId::NIL | TypeId::ANY) => Some(self.lower_nil_expr()?),
            None if frame.body_type == TypeId::BOOL => Some(self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt { dest, value: 0 });
                dest
            })?),
            None => None,
        };
        // The lambda's own defers; its locals are outside the S2 array-release
        // analysis (`array_move.rs` disqualifies lambda bodies) and its
        // return-edge drops would only be scalar no-ops, so neither is emitted.
        self.emit_deferred_blocks_from(frame.defer_depth, None)?;
        // Entry snapshots of the `for` loops inside this lambda body (the
        // return value is computed), after the defers that may read them.
        self.emit_text_loop_char_drops(0)?;
        self.emit_for_snapshot_releases(0)?;
        self.emit_lambda_param_copy_frees(self.lambda_frames.len())?;
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.terminator = Terminator::Return(ret_reg);
        })?;
        self.start_unreachable_block()
    }

    /// A `return` is about to leave the current frame (the function, a
    /// lambda body, or an inlined example) from inside `for` loops that walk
    /// an entry snapshot: release those copies, innermost first. Only the
    /// snapshots of this lambda depth from stack position `from` on belong to
    /// the frame being left; the loop exits release the rest.
    /// Todo 878: free the current and unvisited strings of the text loops in
    /// `text_loop_char_drops[from..]` opened in this lambda frame, innermost
    /// first. Called where a `return` leaves those loops without their latch.
    fn emit_text_loop_char_drops(&mut self, from: usize) -> MirLowerResult<()> {
        let depth = self.lambda_frames.len();
        let loops: Vec<(VReg, usize)> = self
            .text_loop_char_drops
            .iter()
            .skip(from)
            .filter(|(_, _, d, _)| *d == depth)
            .map(|(chars, index_local, _, _)| (*chars, *index_local))
            .collect();
        for (chars, index_local) in loops.into_iter().rev() {
            self.emit_text_tail_free(chars, index_local)?;
        }
        Ok(())
    }

    /// Todo 878: `rt_string_free` every string of the owned characters array
    /// `chars` from the loop's current index (`index_local`) to its end. The
    /// latch already freed the earlier ones; nothing reads the array again
    /// before its own release. Shared (cached) strings are left alone.
    fn emit_text_tail_free(&mut self, chars: VReg, index_local: usize) -> MirLowerResult<()> {
        let (cursor, head, body, done) = self.with_func(|func, current_block| {
            let cursor = func.params.len() + func.locals.len();
            func.locals.push(crate::mir::function::MirLocal {
                name: "__text_tail_index".to_string(),
                ty: TypeId::I64,
                kind: crate::mir::effects::LocalKind::Local,
                is_ghost: false,
            });
            let (head, body, done) = (func.new_block(), func.new_block(), func.new_block());
            let (from_addr, start, to_addr) = (func.new_vreg(), func.new_vreg(), func.new_vreg());
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: from_addr,
                local_index: index_local,
            });
            block.instructions.push(MirInst::Load {
                dest: start,
                addr: from_addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: to_addr,
                local_index: cursor,
            });
            block.instructions.push(MirInst::Store {
                addr: to_addr,
                value: start,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Jump(head);
            (cursor, head, body, done)
        })?;
        self.set_current_block(head)?;
        self.with_func(|func, current_block| {
            let (addr, index, len, more) = (func.new_vreg(), func.new_vreg(), func.new_vreg(), func.new_vreg());
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: cursor,
            });
            block.instructions.push(MirInst::Load {
                dest: index,
                addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(len),
                target: CallTarget::from_name("rt_array_len"),
                args: vec![chars],
            });
            block.instructions.push(MirInst::BinOp {
                dest: more,
                op: BinOp::Lt,
                left: index,
                right: len,
            });
            block.terminator = Terminator::Branch {
                cond: more,
                then_block: body,
                else_block: done,
            };
        })?;
        self.set_current_block(body)?;
        self.with_func(|func, current_block| {
            let (addr, index, boxed, element, one, next) = (
                func.new_vreg(),
                func.new_vreg(),
                func.new_vreg(),
                func.new_vreg(),
                func.new_vreg(),
                func.new_vreg(),
            );
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: cursor,
            });
            block.instructions.push(MirInst::Load {
                dest: index,
                addr,
                ty: TypeId::I64,
            });
            // Same element read as the loop header (`IndexGet`, boxed index).
            block.instructions.push(MirInst::BoxInt { dest: boxed, value: index });
            block.instructions.push(MirInst::IndexGet {
                dest: element,
                collection: chars,
                index: boxed,
            });
            block.instructions.push(MirInst::Drop {
                value: element,
                ty: TypeId::STRING,
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: next,
                op: BinOp::Add,
                left: index,
                right: one,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: next,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Jump(head);
        })?;
        self.set_current_block(done)
    }

    /// `Drop { STRING }` of the value in `local` (`rt_string_free`, which
    /// leaves shared strings alone).
    /// Todo 1125: a write of a `string_overwrite_locals` slot whose value
    /// the proof admitted as a call to a fresh-text function
    /// (`BorrowSummary::returns_fresh_text`) must store that plain call's
    /// own result: the slot's value is freed on the next write and at the
    /// list's end. Any other lowering of the call stores a private copy
    /// instead (`rt_string_concat` with "" always allocates, or returns a
    /// shared cached string `rt_string_free` refuses).
    pub(super) fn own_fresh_text_write(&mut self, local: usize, val: &HirExpr, reg: VReg) -> MirLowerResult<VReg> {
        if !self.block_array_release
            || !self.array_move_sites.string_overwrite_locals.contains(&local)
            || !matches!(val.kind, HirExprKind::Call { .. } | HirExprKind::MethodCall { .. })
            || super::array_move::is_fresh_string_expr(val)
            || self.is_owned_fresh_text(val, reg)
        {
            return Ok(reg);
        }
        // The copy must be the runtime's `rt_string_concat`, not a
        // co-compiled function of that name.
        if self.hir_functions_by_name.contains_key("rt_string_concat")
            || self.function_param_types.contains_key("rt_string_concat")
        {
            return Err(super::lowering_core::MirLowerError::Unsupported(format!(
                "internal: a write of text local {local} admitted as a fresh-text call (todo 1125) did not \
                 lower to that plain call, and `rt_string_concat` is co-compiled, so no private copy can be made"
            )));
        }
        let empty = self.lower_string_expr(String::new())?;
        let copy = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_string_concat"),
                args: vec![reg, empty],
            });
            dest
        })?;
        self.fresh_text_call_regs.insert(copy);
        Ok(copy)
    }

    fn emit_string_local_drop(&mut self, local: usize) -> MirLowerResult<()> {
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let value = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: local,
            });
            block.instructions.push(MirInst::Load {
                dest: value,
                addr,
                ty: TypeId::STRING,
            });
            block.instructions.push(MirInst::Drop {
                value,
                ty: TypeId::STRING,
            });
        })
    }

    /// Copy every value-struct element of a `for`-loop entry `snapshot` array
    /// in place (`snapshot[j] = copy_if_value_type(snapshot[j], element_ty)`)
    /// so later in-place field mutations through `place` or a second holder of
    /// its container cannot alter either the current or a later turn's value.
    ///
    /// When `track_free_token` is true and `copy_if_value_type` actually emits
    /// a copy, records a single `rt_object_unscoped` creation token for the
    /// copied elements in a synthetic `i64` local and returns that local index
    /// so loop exit / `break` / `return` / example exit can free every copied
    /// element cleanly once (and skip freeing if empty or already reclaimed by
    /// a transient scope).
    pub(super) fn emit_snapshot_struct_elements(
        &mut self,
        snapshot: VReg,
        element_ty: TypeId,
        track_free_token: bool,
    ) -> MirLowerResult<Option<usize>> {
        let (len_reg, snap_idx_local, snap_token_local, header_id, body_id, done_id) =
            self.with_func(|func, current_block| {
                let len_reg = func.new_vreg();
                let zero = func.new_vreg();
                let snap_idx_local = func.params.len() + func.locals.len();
                func.locals.push(crate::mir::function::MirLocal {
                    name: format!("__for_snap_idx_{snap_idx_local}"),
                    ty: TypeId::I64,
                    kind: crate::mir::effects::LocalKind::Local,
                    is_ghost: false,
                });
                let snap_token_local = if track_free_token {
                    let tok_idx = func.params.len() + func.locals.len();
                    func.locals.push(crate::mir::function::MirLocal {
                        name: format!("__for_snap_tok_{tok_idx}"),
                        ty: TypeId::I64,
                        kind: crate::mir::effects::LocalKind::Local,
                        is_ghost: false,
                    });
                    Some(tok_idx)
                } else {
                    None
                };
                let idx_addr = func.new_vreg();
                let tok_addr = snap_token_local.map(|_| func.new_vreg());
                let header_id = func.new_block();
                let body_id = func.new_block();
                let done_id = func.new_block();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(len_reg),
                    target: CallTarget::from_name("rt_array_len"),
                    args: vec![snapshot],
                });
                block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                block.instructions.push(MirInst::LocalAddr {
                    dest: idx_addr,
                    local_index: snap_idx_local,
                });
                block.instructions.push(MirInst::Store {
                    addr: idx_addr,
                    value: zero,
                    ty: TypeId::I64,
                });
                if let (Some(tok_idx), Some(tok_addr)) = (snap_token_local, tok_addr) {
                    block.instructions.push(MirInst::LocalAddr {
                        dest: tok_addr,
                        local_index: tok_idx,
                    });
                    block.instructions.push(MirInst::Store {
                        addr: tok_addr,
                        value: zero,
                        ty: TypeId::I64,
                    });
                }
                block.terminator = Terminator::Jump(header_id);
                (len_reg, snap_idx_local, snap_token_local, header_id, body_id, done_id)
            })?;

        self.set_current_block(header_id)?;
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let cur = func.new_vreg();
            let cond = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: snap_idx_local,
            });
            block.instructions.push(MirInst::Load {
                dest: cur,
                addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::BinOp {
                dest: cond,
                op: BinOp::Lt,
                left: cur,
                right: len_reg,
            });
            block.terminator = Terminator::Branch {
                cond,
                then_block: body_id,
                else_block: done_id,
            };
        })?;

        self.set_current_block(body_id)?;
        let (cur_reg, raw_elem) = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let cur = func.new_vreg();
            let raw = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: snap_idx_local,
            });
            block.instructions.push(MirInst::Load {
                dest: cur,
                addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(raw),
                target: CallTarget::from_name("rt_array_get"),
                args: vec![snapshot, cur],
            });
            (cur, raw)
        })?;
        let copied_elem = self.copy_if_value_type(raw_elem, element_ty)?;
        let emitted_copy = copied_elem != raw_elem;
        if emitted_copy {
            if let Some(tok_idx) = snap_token_local {
                let (record_id, after_tok_id) = self.with_func(|func, current_block| {
                    let taddr = func.new_vreg();
                    let cur_tok = func.new_vreg();
                    let zero = func.new_vreg();
                    let need_tok = func.new_vreg();
                    let record_id = func.new_block();
                    let after_tok_id = func.new_block();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::LocalAddr {
                        dest: taddr,
                        local_index: tok_idx,
                    });
                    block.instructions.push(MirInst::Load {
                        dest: cur_tok,
                        addr: taddr,
                        ty: TypeId::I64,
                    });
                    block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                    block.instructions.push(MirInst::BinOp {
                        dest: need_tok,
                        op: BinOp::Eq,
                        left: cur_tok,
                        right: zero,
                    });
                    block.terminator = Terminator::Branch {
                        cond: need_tok,
                        then_block: record_id,
                        else_block: after_tok_id,
                    };
                    (record_id, after_tok_id)
                })?;
                self.set_current_block(record_id)?;
                self.with_func(|func, current_block| {
                    let tok = func.new_vreg();
                    let taddr = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(tok),
                        target: CallTarget::from_name("rt_object_unscoped"),
                        args: vec![copied_elem],
                    });
                    block.instructions.push(MirInst::LocalAddr {
                        dest: taddr,
                        local_index: tok_idx,
                    });
                    block.instructions.push(MirInst::Store {
                        addr: taddr,
                        value: tok,
                        ty: TypeId::I64,
                    });
                    block.terminator = Terminator::Jump(after_tok_id);
                })?;
                self.set_current_block(after_tok_id)?;
            }
        }
        self.with_func(|func, current_block| {
            let one = func.new_vreg();
            let next = func.new_vreg();
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_array_set"),
                args: vec![snapshot, cur_reg, copied_elem],
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: next,
                op: BinOp::Add,
                left: cur_reg,
                right: one,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: snap_idx_local,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: next,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Jump(header_id);
        })?;

        self.set_current_block(done_id)?;
        Ok(if emitted_copy { snap_token_local } else { None })
    }

    /// Free every value-struct copy previously allocated by
    /// `emit_snapshot_struct_elements` (outer block + deep-copied nested value-
    /// struct blocks, never shared text/array/class fields), guarded once by
    /// `rt_object_release_ok(token_local)` so empty snapshots and transient-
    /// scope-reclaimed snapshots skip the loop without double-freeing.
    fn emit_free_snapshot_struct_elements(
        &mut self,
        snapshot: VReg,
        element_ty: TypeId,
        token_local: usize,
    ) -> MirLowerResult<()> {
        let (loop_entry_id, done_id) = self.with_func(|func, current_block| {
            let taddr = func.new_vreg();
            let tok = func.new_vreg();
            let ok = func.new_vreg();
            let one = func.new_vreg();
            let can_release = func.new_vreg();
            let loop_entry_id = func.new_block();
            let done_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: taddr,
                local_index: token_local,
            });
            block.instructions.push(MirInst::Load {
                dest: tok,
                addr: taddr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(ok),
                target: CallTarget::from_name("rt_object_release_ok"),
                args: vec![tok],
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: can_release,
                op: BinOp::Eq,
                left: ok,
                right: one,
            });
            block.terminator = Terminator::Branch {
                cond: can_release,
                then_block: loop_entry_id,
                else_block: done_id,
            };
            (loop_entry_id, done_id)
        })?;

        self.set_current_block(loop_entry_id)?;
        let (len_reg, free_idx_local, header_id, body_id) = self.with_func(|func, current_block| {
            let len_reg = func.new_vreg();
            let zero = func.new_vreg();
            let free_idx_local = func.params.len() + func.locals.len();
            func.locals.push(crate::mir::function::MirLocal {
                name: format!("__for_snap_free_idx_{free_idx_local}"),
                ty: TypeId::I64,
                kind: crate::mir::effects::LocalKind::Local,
                is_ghost: false,
            });
            let idx_addr = func.new_vreg();
            let header_id = func.new_block();
            let body_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(len_reg),
                target: CallTarget::from_name("rt_array_len"),
                args: vec![snapshot],
            });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::LocalAddr {
                dest: idx_addr,
                local_index: free_idx_local,
            });
            block.instructions.push(MirInst::Store {
                addr: idx_addr,
                value: zero,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Jump(header_id);
            (len_reg, free_idx_local, header_id, body_id)
        })?;

        self.set_current_block(header_id)?;
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let cur = func.new_vreg();
            let cond = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: free_idx_local,
            });
            block.instructions.push(MirInst::Load {
                dest: cur,
                addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::BinOp {
                dest: cond,
                op: BinOp::Lt,
                left: cur,
                right: len_reg,
            });
            block.terminator = Terminator::Branch {
                cond,
                then_block: body_id,
                else_block: done_id,
            };
        })?;

        self.set_current_block(body_id)?;
        let (cur_reg, elem_reg) = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let cur = func.new_vreg();
            let elem = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: free_idx_local,
            });
            block.instructions.push(MirInst::Load {
                dest: cur,
                addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(elem),
                target: CallTarget::from_name("rt_array_get"),
                args: vec![snapshot, cur],
            });
            (cur, elem)
        })?;
        let inner = self.entry_copy_deep_value_fields(element_ty);
        self.emit_guarded_struct_free_with_inner(elem_reg, element_ty, &inner)?;
        self.with_func(|func, current_block| {
            let one = func.new_vreg();
            let next = func.new_vreg();
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: next,
                op: BinOp::Add,
                left: cur_reg,
                right: one,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: free_idx_local,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: next,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Jump(header_id);
        })?;

        self.set_current_block(done_id)?;
        Ok(())
    }

    fn emit_for_snapshot_release_one(&mut self, entry: super::lowering_core::ForEntrySnapshot) -> MirLowerResult<()> {
        if let Some((element_ty, token_local)) = entry.struct_elements_free {
            self.emit_free_snapshot_struct_elements(entry.snapshot, element_ty, token_local)?;
        }
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_array_free"),
                args: vec![entry.snapshot],
            });
        })
    }

    fn emit_for_snapshot_releases(&mut self, from: usize) -> MirLowerResult<()> {
        let depth = self.lambda_frames.len();
        let snapshots: Vec<super::lowering_core::ForEntrySnapshot> = self
            .for_entry_snapshots
            .iter()
            .skip(from)
            .filter(|entry| entry.lambda_depth == depth)
            .copied()
            .collect();
        for entry in snapshots.into_iter().rev() {
            self.emit_for_snapshot_release_one(entry)?;
        }
        Ok(())
    }

    /// A `return` inside an inlined BDD example body leaves the EXAMPLE: the
    /// HIR lowers `it "x": body` to `rt_bdd_it_start_rv`, body,
    /// `rt_bdd_it_end` inline in the enclosing function (the JIT spec entry's
    /// `main`), so a `return` there used to leave `main` itself, skipping
    /// `rt_bdd_it_end` and every later example, and as `Return(None)` in a
    /// non-void `main` it hit the codegen `ud2` trap (SIGILL, exit 132). The
    /// value, if any, is evaluated for its effects and dropped. No defers or
    /// array releases run here: the example's locals are the enclosing
    /// function's locals and are released on its own exit.
    fn lower_example_return(
        &mut self,
        value: Option<&HirExpr>,
        scope: super::lowering_core::ExampleScope,
    ) -> MirLowerResult<()> {
        if let Some(v) = value {
            self.lower_expr(v)?;
        }
        // Entry snapshots of the `for` loops opened inside this example.
        self.emit_text_loop_char_drops(scope.char_drop_base)?;
        self.emit_for_snapshot_releases(scope.snapshot_base)?;
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.terminator = Terminator::Jump(scope.exit);
        })?;
        self.start_unreachable_block()
    }

    /// `Some(true)` for the `rt_bdd_it_start_rv` / `rt_bdd_describe_start_rv`
    /// statement that opens an inlined BDD scope, `Some(false)` for the
    /// `rt_bdd_it_end` / `rt_bdd_describe_end` that closes it (see
    /// `lower_example_return`, todo #699).
    fn bdd_example_marker(stmt: &HirStmt) -> Option<bool> {
        match stmt {
            HirStmt::Expr(HirExpr {
                kind: HirExprKind::BuiltinCall { name, .. },
                ..
            }) => match name.as_str() {
                "rt_bdd_it_start_rv" | "rt_bdd_describe_start_rv" => Some(true),
                "rt_bdd_it_end" | "rt_bdd_describe_end" => Some(false),
                _ => None,
            },
            _ => None,
        }
    }

    /// After `rt_bdd_it_start_rv`: reserve the example's exit block.
    fn open_example_scope(&mut self) -> MirLowerResult<()> {
        let exit = self.with_func(|func, _| func.new_block())?;
        self.example_scopes.push(super::lowering_core::ExampleScope {
            exit,
            lambda_depth: self.lambda_frames.len(),
            snapshot_base: self.for_entry_snapshots.len(),
            char_drop_base: self.text_loop_char_drops.len(),
        });
        Ok(())
    }

    /// Before `rt_bdd_it_end`: fall into the exit block and continue there. An
    /// end with no open scope at this lambda depth is left alone.
    fn close_example_scope(&mut self) -> MirLowerResult<()> {
        let Some(scope) = self.example_scopes.last().copied() else {
            return Ok(());
        };
        if scope.lambda_depth != self.lambda_frames.len() {
            return Ok(());
        }
        self.example_scopes.pop();
        self.finalize_block_jump(scope.exit)?;
        self.set_current_block(scope.exit)
    }

    /// S2 exit-edge release: `stmt` is a `return` / `break` / `continue`
    /// about to jump. Frees the proven-unique locals the analysis attributed
    /// to this exact statement (`exit_release_locals`: declared before it in
    /// a statement list the jump leaves) whose `Let` stored a fresh buffer
    /// (`block_release_ready`). Any value the exit carries is already
    /// computed, and it is never one of these arrays.
    fn emit_exit_array_releases(&mut self, stmt: &HirStmt) -> MirLowerResult<()> {
        self.emit_exit_struct_releases(stmt)?;
        let key = stmt as *const HirStmt as usize;
        if !self.capture_snapshot_frees.is_empty() {
            if let Some(bodies) = self.capture_plan.exit_bodies.get(&key) {
                // Other paths can still reach this list's fallthrough. Only
                // fallthrough consumes the compile-time cleanup registration.
                let frees: Vec<_> = bodies.iter()
                    .filter_map(|body| self.capture_snapshot_frees.get(body))
                    .flatten().copied().collect();
                for allocation in frees {
                    self.emit_capture_free(allocation, None)?;
                }
            }
        }
        if self.block_array_release {
            if let Some(transfers) = self.array_move_sites.transfer_exit_locals.get(&key).cloned() {
                for (local_index, fields, ty) in transfers {
                    self.emit_if_object_unscoped(local_index, |this| {
                        this.emit_value_struct_and_fields_free(local_index, ty, &fields)
                    })?;
                }
            }
            if let Some(arr_transfers) = self.array_move_sites.array_transfer_exit_locals.get(&key).cloned() {
                for (local_index, ty) in arr_transfers {
                    self.emit_if_object_unscoped(local_index, |this| this.emit_array_transfer_free(local_index, ty))?;
                }
            }
        }
        if !self.block_array_release || self.block_release_ready.is_empty() {
            return Ok(());
        }
        let Some(locals) = self.array_move_sites.exit_release_locals.get(&key).cloned() else {
            return Ok(());
        };
        for local_index in locals {
            if !self.array_move_sites.block_release_locals.contains(&local_index) {
                continue;
            }
            let Some(ty) = self.block_release_ready.get(&local_index).copied() else {
                continue;
            };
            self.emit_array_release_of_local(local_index, ty)?;
        }
        Ok(())
    }

    /// `expr` is a direct call to a fresh-struct function
    /// (`fresh_struct_returns`) that lowered through the plain call arm into
    /// exactly `result` (no `$__spec_N` redirect, no other dispatch).
    pub(super) fn is_plain_fresh_struct_call(&self, expr: &HirExpr, result: VReg) -> bool {
        let HirExprKind::Call { func, .. } = &expr.kind else {
            return false;
        };
        let HirExprKind::Global(name) = &func.kind else {
            return false;
        };
        (self.fresh_struct_returns.get(name) == Some(&expr.ty) || self.fresh_wrapped_returns.get(name) == Some(&expr.ty))
            && self
                .last_plain_call
                .as_ref()
                .is_some_and(|(n, r)| n == name && *r == result)
    }

    /// `expr` is a direct call to a fresh-array function (`fresh_array_returns`)
    /// that lowered through the plain call arm into exactly `result`.
    pub(super) fn is_plain_fresh_array_call(&self, expr: &HirExpr, result: VReg) -> bool {
        let HirExprKind::Call { func, .. } = &expr.kind else {
            return false;
        };
        let HirExprKind::Global(name) = &func.kind else {
            return false;
        };
        self.fresh_array_returns.get(name) == Some(&expr.ty)
            && self
                .last_plain_call
                .as_ref()
                .is_some_and(|(n, r)| n == name && *r == result)
    }

    /// The initializer `val` of a planned fresh-array local was stored as
    /// `vreg`: the plain call's result, or the `ArrayLit` of this literal.
    fn fresh_array_stored(&mut self, val: &HirExpr, vreg: VReg) -> MirLowerResult<bool> {
        match &val.kind {
            HirExprKind::Call { .. } => Ok(self.is_plain_fresh_array_call(val, vreg)),
            HirExprKind::Array(_) => self.with_func(|func, current_block| {
                func.block_mut(current_block).is_some_and(|block| {
                    block
                        .instructions
                        .iter()
                        .rev()
                        .any(|i| match i {
                            MirInst::ArrayLit { dest, .. } => *dest == vreg,
                            // a packed `[f64]` literal (`lower_f64_lane_literal`)
                            MirInst::Call { dest: Some(dest), target, .. } => {
                                *dest == vreg && target.name() == "rt_array_new_with_cap_f64"
                            }
                            _ => false,
                        })
                })
            }),
            _ => Ok(false),
        }
    }

    /// Free the fresh array held in `array` when it dies: with `elements`,
    /// first each element's outer block (behind the heap-tag check; the array
    /// alone holds them), then the buffer through `rt_array_free`.
    ///
    /// ```text
    ///   i = 0
    /// head:  if i < rt_array_len(array) goto body else done
    /// body:  e = rt_array_get(array, i); guarded rt_free(e); i += 1; goto head
    /// done:  rt_array_free(array)
    /// ```
    pub(super) fn emit_fresh_array_release(
        &mut self,
        array: VReg,
        elements: bool,
        inner: Option<&(TypeId, Vec<super::returned_struct_free::InnerFree>)>,
    ) -> MirLowerResult<()> {
        if elements {
            let (index_local, head, body, done) = self.with_func(|func, current_block| {
                let index_local = func.params.len() + func.locals.len();
                func.locals.push(crate::mir::function::MirLocal {
                    name: "__array_release_index".to_string(),
                    ty: TypeId::I64,
                    kind: crate::mir::effects::LocalKind::Local,
                    is_ghost: false,
                });
                let (head, body, done) = (func.new_block(), func.new_block(), func.new_block());
                let addr = func.new_vreg();
                let zero = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: addr,
                    local_index: index_local,
                });
                block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                block.instructions.push(MirInst::Store {
                    addr,
                    value: zero,
                    ty: TypeId::I64,
                });
                block.terminator = Terminator::Jump(head);
                (index_local, head, body, done)
            })?;
            self.set_current_block(head)?;
            self.with_func(|func, current_block| {
                let addr = func.new_vreg();
                let index = func.new_vreg();
                let len = func.new_vreg();
                let more = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: addr,
                    local_index: index_local,
                });
                block.instructions.push(MirInst::Load {
                    dest: index,
                    addr,
                    ty: TypeId::I64,
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(len),
                    target: CallTarget::from_name("rt_array_len"),
                    args: vec![array],
                });
                block.instructions.push(MirInst::BinOp {
                    dest: more,
                    op: BinOp::Lt,
                    left: index,
                    right: len,
                });
                block.terminator = Terminator::Branch {
                    cond: more,
                    then_block: body,
                    else_block: done,
                };
            })?;
            self.set_current_block(body)?;
            let element = self.with_func(|func, current_block| {
                let addr = func.new_vreg();
                let index = func.new_vreg();
                let element = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: addr,
                    local_index: index_local,
                });
                block.instructions.push(MirInst::Load {
                    dest: index,
                    addr,
                    ty: TypeId::I64,
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(element),
                    target: CallTarget::from_name("rt_array_get"),
                    args: vec![array, index],
                });
                element
            })?;
            match inner {
                Some((elem_ty, blocks)) => self.emit_guarded_struct_free_with_inner(element, *elem_ty, blocks)?,
                None => self.emit_guarded_struct_free(element)?,
            }
            self.with_func(|func, current_block| {
                let addr = func.new_vreg();
                let index = func.new_vreg();
                let one = func.new_vreg();
                let next = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: addr,
                    local_index: index_local,
                });
                block.instructions.push(MirInst::Load {
                    dest: index,
                    addr,
                    ty: TypeId::I64,
                });
                block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
                block.instructions.push(MirInst::BinOp {
                    dest: next,
                    op: BinOp::Add,
                    left: index,
                    right: one,
                });
                block.instructions.push(MirInst::Store {
                    addr,
                    value: next,
                    ty: TypeId::I64,
                });
                block.terminator = Terminator::Jump(head);
            })?;
            self.set_current_block(done)?;
        }
        self.with_func(|func, current_block| {
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_array_free"),
                args: vec![array],
            });
        })
    }

    /// A planned fresh call-argument temporary (`arg_temp_sources`) just
    /// lowered to `reg`: keep the register only when it is the result of the
    /// plain call to the fresh-struct (not wrapped) callee. A second lowering
    /// of the same node before its consumer ran poisons the entry.
    pub(super) fn record_struct_arg_temp(&mut self, expr: &HirExpr, reg: VReg) {
        let key = expr as *const HirExpr as usize;
        if self.struct_return_releases.stmt_temp_structs.contains_key(&key) {
            let fresh = match &expr.kind {
                HirExprKind::Call { .. } => self.is_plain_fresh_struct_call(expr, reg) && !self.is_wrapped_fresh_call(expr),
                HirExprKind::StructInit { ty, .. } => self
                    .with_func(|func, current_block| {
                        func.block_mut(current_block).is_some_and(|block| {
                            matches!(block.instructions.last(),
                                Some(MirInst::StructInit { dest, type_id, .. })
                                    if *dest == reg && *type_id == *ty)
                        })
                    })
                    .unwrap_or(false),
                _ => false,
            };
            if fresh {
                self.stmt_temp_regs.push((key, reg));
            }
            return;
        }
        let fresh = self.is_plain_fresh_struct_call(expr, reg) && !self.is_wrapped_fresh_call(expr);
        let slot = (fresh && !self.arg_temp_regs.contains_key(&key)).then_some(reg);
        self.arg_temp_regs.insert(key, slot);
    }

    /// Stage S5: free unbound inline struct temporaries created during the
    /// current statement (`stmt_temp_structs`), in LIFO order.
    pub(super) fn release_stmt_temp_structs_from(&mut self, base: usize) -> MirLowerResult<()> {
        while self.stmt_temp_regs.len() > base {
            let (key, reg) = self.stmt_temp_regs.pop().unwrap();
            let Some((ty, arrs, inner)) = self.struct_return_releases.stmt_temp_structs.get(&key).cloned() else {
                continue;
            };
            self.emit_guarded_struct_array_fields_free(reg, ty, &arrs)?;
            self.emit_guarded_struct_free_with_inner(reg, ty, &inner)?;
        }
        Ok(())
    }

    /// The call `expr` lowered to `result`. Free each planned fresh struct
    /// temporary it consumed (`arg_temp_consumers`): the callee copied the
    /// argument on entry and never kept the incoming block
    /// (`entry_copy_params`), and the temporary has no other holder, so it is
    /// dead once the call returned. Freed only when the plain call arm emitted
    /// `Call <callee>` into exactly `result` with the temporary's own register
    /// at the planned position and nowhere else. The inner blocks freed with
    /// it are those the temporary solely owns (`fresh_inner_fields` of its
    /// producer) AND the entry copy duplicated (`entry_copy_deep_value_fields`).
    pub(super) fn release_struct_arg_temps(&mut self, expr: &HirExpr, result: VReg) -> MirLowerResult<()> {
        if self.struct_return_releases.arg_temp_consumers.is_empty() {
            return Ok(());
        }
        let Some(temps) = self
            .struct_return_releases
            .arg_temp_consumers
            .get(&(expr as *const HirExpr as usize))
            .cloned()
        else {
            return Ok(());
        };
        let regs: Vec<(usize, usize, Option<VReg>)> = temps
            .iter()
            .map(|(key, pos)| (*key, *pos, self.arg_temp_regs.remove(key).flatten()))
            .collect();
        let HirExprKind::Call { func, args } = &expr.kind else {
            return Ok(());
        };
        let HirExprKind::Global(name) = &func.kind else {
            return Ok(());
        };
        if !self
            .last_plain_call
            .as_ref()
            .is_some_and(|(n, r)| n == name && *r == result)
        {
            return Ok(());
        }
        let Some(flags) = self
            .entry_copy_params
            .get(name)
            .or_else(|| self.call_tree_read_only_params.get(name))
            .cloned()
        else {
            return Ok(());
        };
        let operands = self.with_func(|func, _| {
            func.blocks.iter().flat_map(|b| &b.instructions).find_map(|inst| match inst {
                MirInst::Call {
                    dest: Some(dest),
                    target,
                    args,
                } if *dest == result && target.name() == name.as_str() => Some(args.clone()),
                _ => None,
            })
        })?;
        let Some(operands) = operands else {
            return Ok(());
        };
        if operands.len() != args.len() || flags.len() != args.len() {
            return Ok(());
        }
        for (key, pos, reg) in regs {
            let Some(reg) = reg else {
                continue;
            };
            let arg = &args[pos];
            if operands[pos] != reg || operands.iter().filter(|r| **r == reg).count() != 1 || flags[pos] != Some(arg.ty) {
                continue;
            }
            let Some(producer) = super::returned_struct_free::fresh_call_name(arg, &self.fresh_struct_returns) else {
                continue;
            };
            if let Some(arrs) = self.struct_return_releases.arg_temp_array_fields.get(&key).cloned() {
                self.emit_guarded_struct_array_fields_free(reg, arg.ty, &arrs)?;
            }
            let copied = self.entry_copy_deep_value_fields(arg.ty);
            let inner = self
                .fresh_inner_fields
                .get(producer)
                .map(|fields| super::returned_struct_free::intersect_inner(fields, &copied))
                .unwrap_or_default();
            self.emit_guarded_struct_free_with_inner(reg, arg.ty, &inner)?;
        }
        Ok(())
    }

    /// `expr` calls a `fresh_wrapped_returns` function (a `Result`/`Option`
    /// around a fresh struct), not a plain fresh-struct one.
    fn is_wrapped_fresh_call(&self, expr: &HirExpr) -> bool {
        matches!(&expr.kind, HirExprKind::Call { func, .. }
            if matches!(&func.kind, HirExprKind::Global(name) if self.fresh_wrapped_returns.get(name) == Some(&expr.ty)))
    }

    /// Release a dropped `Result`/`Option` from a `fresh_wrapped_returns`
    /// callee: read its payload word, free the box through the fail-closed
    /// `rt_enum_release_fresh` (which keeps interned, singleton and
    /// scope-owned boxes), then free the payload's OUTER block behind the
    /// heap-tag check. The callee's `Err`/`None` payloads are scalars or nil,
    /// so only an `Ok`/`Some` struct block passes that check -- unless the
    /// wrapper type is `err_gated` (`Result<S, text>`, ...): an `Err` payload
    /// may then be a heap handle too, so the variant is read while the box is
    /// alive and the payload free runs only in the `Ok` branch. The `Err`
    /// payload is never read as a struct and never freed.
    /// `inner` are the payload struct's solely-owned inner value-struct
    /// fields (`fresh_inner_fields` of the callee), freed with the payload's
    /// outer block; `wrapper_ty` names the `Result`/`Option` type.
    fn emit_wrapped_release(
        &mut self,
        value: VReg,
        wrapper_ty: TypeId,
        inner: &[super::returned_struct_free::InnerFree],
        arrays: &super::returned_struct_free::StructArrayFields,
    ) -> MirLowerResult<()> {
        let shape = self.wrapped_value_struct(wrapper_ty);
        let err_gated = shape.is_none_or(|s| s.err_gated);
        let ok_disc = Self::enum_variant_discriminant("Ok");
        let (payload, is_ok) = self.with_func(|func, current_block| {
            let payload = func.new_vreg();
            let released = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(payload),
                target: CallTarget::from_name("rt_enum_payload"),
                args: vec![value],
            });
            // Same test `r.is_ok()` lowers to (enum id 0: the builtin Result
            // lane). It must read the box before the release below frees it.
            let is_ok = err_gated.then(|| {
                let id_reg = func.new_vreg();
                let disc_reg = func.new_vreg();
                let is_ok = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt { dest: id_reg, value: 0 });
                block.instructions.push(MirInst::ConstInt {
                    dest: disc_reg,
                    value: ok_disc,
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(is_ok),
                    target: CallTarget::from_name("rt_enum_check_variant"),
                    args: vec![value, id_reg, disc_reg],
                });
                is_ok
            });
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(released),
                target: CallTarget::from_name("rt_enum_release_fresh"),
                args: vec![value],
            });
            (payload, is_ok)
        })?;
        let join = match is_ok {
            Some(is_ok) => {
                let (ok_block, join) = self.with_func(|func, current_block| {
                    let ok_block = func.new_block();
                    let join = func.new_block();
                    func.block_mut(current_block).unwrap().terminator = Terminator::Branch {
                        cond: is_ok,
                        then_block: ok_block,
                        else_block: join,
                    };
                    (ok_block, join)
                })?;
                self.set_current_block(ok_block)?;
                Some(join)
            }
            None => None,
        };
        match shape {
            Some(shape) => {
                self.emit_guarded_struct_array_fields_free(payload, shape.payload, arrays)?;
                self.emit_guarded_struct_free_with_inner(payload, shape.payload, inner)?;
            }
            None => self.emit_guarded_struct_free(payload)?,
        }
        if let Some(join) = join {
            self.with_func(|func, current_block| {
                func.block_mut(current_block).unwrap().terminator = Terminator::Jump(join);
            })?;
            self.set_current_block(join)?;
        }
        Ok(())
    }

    /// `expr` is a direct call to a `fresh_scalar_opt_returns` function that
    /// lowered through the plain call arm into exactly `result`.
    pub(super) fn is_plain_fresh_scalar_option_call(&self, expr: &HirExpr, result: VReg) -> bool {
        let HirExprKind::Call { func, .. } = &expr.kind else {
            return false;
        };
        let HirExprKind::Global(name) = &func.kind else {
            return false;
        };
        self.fresh_scalar_opt_returns.get(name) == Some(&expr.ty)
            && self
                .last_plain_call
                .as_ref()
                .is_some_and(|(n, r)| n == name && *r == result)
    }

    /// `expr` is a direct `Some([...])` / `Option.Some([...])` / `Ok([...])` /
    /// `Result.Ok([...])` literal whose `OptionSome` / `EnumWith` instruction
    /// wrapped a freshly allocated array literal in the current block.
    fn is_fresh_wrapped_array_literal_reg(&mut self, expr: &HirExpr, result: VReg) -> MirLowerResult<bool> {
        let Some((ctor, [payload_expr])) = super::returned_struct_free::wrapper_ctor(expr) else {
            return Ok(false);
        };
        if !matches!(ctor, "Some" | "Ok") || !matches!(payload_expr.kind, HirExprKind::Array(_)) {
            return Ok(false);
        }
        let payload_reg = self.with_func(|func, current_block| {
            func.block_mut(current_block).and_then(|block| match block.instructions.last() {
                Some(MirInst::OptionSome { dest, value }) if *dest == result && ctor == "Some" => Some(*value),
                Some(MirInst::ResultOk { dest, value }) if *dest == result && ctor == "Ok" => Some(*value),
                Some(MirInst::EnumWith {
                    dest,
                    variant_name,
                    payload,
                    ..
                }) if *dest == result
                    && ((ctor == "Some" && matches!(variant_name.as_str(), "Some" | "some"))
                        || (ctor == "Ok" && variant_name == "Ok")) =>
                {
                    Some(*payload)
                }
                _ => None,
            })
        })?;
        match payload_reg {
            Some(reg) => self.fresh_array_stored(payload_expr, reg),
            None => Ok(false),
        }
    }

    /// `expr` is a direct call to a `fresh_wrapped_array_returns` function that
    /// lowered through the plain call arm into exactly `result`.
    fn is_plain_wrapped_array_call(&self, expr: &HirExpr, result: VReg) -> bool {
        let HirExprKind::Call { func, .. } = &expr.kind else {
            return false;
        };
        let HirExprKind::Global(name) = &func.kind else {
            return false;
        };
        self.fresh_wrapped_array_returns.get(name) == Some(&expr.ty)
            && self
                .last_plain_call
                .as_ref()
                .is_some_and(|(n, r)| n == name && *r == result)
    }

    /// Release a dropped `Option<[S]>` / `Result<[S], E>` from a
    /// `fresh_wrapped_array_returns` callee. The payload word and the variant
    /// (`Some` / `Ok`, the same test `is_some()` / `is_ok()` lowers to) are
    /// read while the box is alive; the box goes through the fail-closed
    /// `rt_enum_release_fresh` (which never frees a payload); only in the
    /// `Some` / `Ok` branch is the payload, the callee's fresh array literal,
    /// released by `emit_fresh_array_release`. A `None` (nil) or `Err` payload
    /// is never read: `rt_array_len` has no nil or tag guard.
    fn emit_wrapped_array_release(&mut self, value: VReg, wrapper_ty: TypeId) -> MirLowerResult<()> {
        let Some(shape) = self.wrapped_release_array(wrapper_ty) else {
            return Ok(());
        };
        let Some((_, elements)) = self.release_array_elem(shape.payload) else {
            return Ok(());
        };
        let disc = Self::enum_variant_discriminant(if shape.is_option { "Some" } else { "Ok" });
        let (payload, ok_block, join) = self.with_func(|func, current_block| {
            let payload = func.new_vreg();
            let id_reg = func.new_vreg();
            let disc_reg = func.new_vreg();
            let is_variant = func.new_vreg();
            let released = func.new_vreg();
            let ok_block = func.new_block();
            let join = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(payload),
                target: CallTarget::from_name("rt_enum_payload"),
                args: vec![value],
            });
            // Option is runtime enum id 1 (as `f64_option_some_as_tagged_float`);
            // 0 is the builtin Result lane (as `emit_wrapped_release`).
            block.instructions.push(MirInst::ConstInt {
                dest: id_reg,
                value: i64::from(shape.is_option),
            });
            block.instructions.push(MirInst::ConstInt {
                dest: disc_reg,
                value: disc,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(is_variant),
                target: CallTarget::from_name("rt_enum_check_variant"),
                args: vec![value, id_reg, disc_reg],
            });
            block.instructions.push(MirInst::Call {
                dest: Some(released),
                target: CallTarget::from_name("rt_enum_release_fresh"),
                args: vec![value],
            });
            block.terminator = Terminator::Branch {
                cond: is_variant,
                then_block: ok_block,
                else_block: join,
            };
            (payload, ok_block, join)
        })?;
        self.set_current_block(ok_block)?;
        self.emit_fresh_array_release(payload, elements, None)?;
        self.with_func(|func, current_block| {
            func.block_mut(current_block).unwrap().terminator = Terminator::Jump(join);
        })?;
        self.set_current_block(join)
    }

    /// Free the OUTER block of a struct handle in `value` with `rt_free`,
    /// only if it is a heap-tagged handle (`(value & 7) == 1`). A param-copy
    /// result can be its source unchanged when that source is nil or not a
    /// heap handle (`compile_aggregate_copy`); those are left alone, and
    /// `rt_free(NULL)` is a no-op. Lowering continues in the join block.
    pub(super) fn emit_guarded_struct_free(&mut self, value: VReg) -> MirLowerResult<()> {
        let join = self.with_func(|func, current_block| {
            let seven = func.new_vreg();
            let tag = func.new_vreg();
            let one = func.new_vreg();
            let is_heap = func.new_vreg();
            let free_block = func.new_block();
            let join = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt { dest: seven, value: 7 });
            block.instructions.push(MirInst::BinOp {
                dest: tag,
                op: BinOp::BitAnd,
                left: value,
                right: seven,
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: is_heap,
                op: BinOp::Eq,
                left: tag,
                right: one,
            });
            block.terminator = Terminator::Branch {
                cond: is_heap,
                then_block: free_block,
                else_block: join,
            };
            let mask = func.new_vreg();
            let untagged = func.new_vreg();
            let fb = func.block_mut(free_block).unwrap();
            fb.instructions.push(MirInst::ConstInt {
                dest: mask,
                value: !7i64,
            });
            fb.instructions.push(MirInst::BinOp {
                dest: untagged,
                op: BinOp::BitAnd,
                left: value,
                right: mask,
            });
            fb.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_free"),
                args: vec![untagged],
            });
            fb.terminator = Terminator::Jump(join);
            join
        })?;
        self.set_current_block(join)
    }

    /// Returned-struct release (b) of a local, guarded by its creation
    /// token (todo 1149): every shape below reads the block (fields,
    /// array elements, payload) before freeing it.
    fn emit_struct_release_of_local(&mut self, local_index: usize) -> MirLowerResult<()> {
        self.emit_if_object_unscoped(local_index, |this| {
            this.emit_struct_release_of_local_unguarded(local_index)
        })
    }

    fn emit_struct_release_of_local_unguarded(&mut self, local_index: usize) -> MirLowerResult<()> {
        // A literal local is released only once every planned lend of it has
        // lowered as the plain call the proof assumed (a lend not lowered yet,
        // e.g. after an early `return`, keeps the block).
        let literal_inner = self.struct_return_releases.literal_locals.get(&local_index).cloned();
        if literal_inner.is_some()
            && (self.param_copy_lend_bad.contains(&local_index)
                || self
                    .struct_return_releases
                    .literal_lends
                    .iter()
                    .filter(|(_, l, ..)| *l == local_index)
                    .any(|(call, ..)| {
                        !self
                            .param_copy_lends
                            .get(call)
                            .is_some_and(|sites| sites.iter().any(|site| site.0 == local_index && site.3))
                    }))
        {
            return Ok(());
        }
        let value = self.with_func(|func, current_block| {
            let nparams = func.params.len();
            let ty = if local_index < nparams {
                func.params[local_index].ty
            } else {
                func.locals[local_index - nparams].ty
            };
            let addr = func.new_vreg();
            let value = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.instructions.push(MirInst::Load { dest: value, addr, ty });
            value
        })?;
        if self.struct_return_releases.scalar_option_locals.contains(&local_index) {
            return self.emit_option_box_release(value);
        }
        if let Some(owned) = self.struct_return_releases.array_locals.get(&local_index).copied() {
            let inner = self.struct_return_releases.array_inner.get(&local_index).cloned();
            return self.emit_fresh_array_release(value, owned, inner.as_ref());
        }
        if self.struct_return_releases.wrapped_array_locals.contains(&local_index) {
            let wrapper_ty = self.with_func(|func, _| {
                let nparams = func.params.len();
                if local_index < nparams {
                    func.params[local_index].ty
                } else {
                    func.locals[local_index - nparams].ty
                }
            })?;
            return self.emit_wrapped_array_release(value, wrapper_ty);
        }
        if self.struct_return_releases.wrapped_locals.contains(&local_index) {
            let inner = self
                .struct_return_releases
                .wrapped_inner_locals
                .get(&local_index)
                .cloned()
                .or_else(|| {
                    self.struct_return_releases
                        .inner_locals
                        .get(&local_index)
                        .and_then(|n| self.fresh_inner_fields.get(n))
                        .cloned()
                })
                .unwrap_or_default();
            let arrays = self
                .struct_return_releases
                .local_array_fields
                .get(&local_index)
                .cloned()
                .unwrap_or_default();
            let wrapper_ty = self.with_func(|func, _| {
                let nparams = func.params.len();
                if local_index < nparams {
                    func.params[local_index].ty
                } else {
                    func.locals[local_index - nparams].ty
                }
            })?;
            self.emit_wrapped_release(value, wrapper_ty, &inner, &arrays)
        } else {
            let bind_inner = self
                .struct_return_releases
                .bind_locals
                .get(&local_index)
                .copied()
                .unwrap_or(false);
            // A `\x: x` closure result: the slot may be `ANY`; the block is a
            // snapshot of the recorded value-struct type.
            let closure_ty = self.struct_return_releases.closure_result_types.get(&local_index).copied();
            let ty = match closure_ty {
                Some(t) => t,
                None => self.with_func(|func, _| {
                    let nparams = func.params.len();
                    if local_index < nparams {
                        func.params[local_index].ty
                    } else {
                        func.locals[local_index - nparams].ty
                    }
                })?,
            };
            let arrays = if literal_inner.is_some() {
                if bind_inner {
                    super::returned_struct_free::StructArrayFields::default()
                } else {
                    self.struct_return_releases
                        .literal_array_fields
                        .get(&local_index)
                        .cloned()
                        .unwrap_or_default()
                }
            } else {
                self.struct_return_releases
                    .local_array_fields
                    .get(&local_index)
                    .cloned()
                    .unwrap_or_default()
            };
            let inner = match literal_inner {
                Some(_) if bind_inner => self.entry_copy_deep_value_fields(ty),
                Some(inner) => inner,
                None => self
                    .struct_return_releases
                    .inner_locals
                    .get(&local_index)
                    .and_then(|n| self.fresh_inner_fields.get(n))
                    .cloned()
                    .unwrap_or_default(),
            };
            self.emit_guarded_struct_array_fields_free(value, ty, &arrays)?;
            if let Some(tokens) = self.struct_release_field_tokens.get(&local_index).cloned() {
                self.with_func(|func, current_block| {
                    let allocated: Vec<_> = tokens
                        .into_iter()
                        .map(|(release_fn, arg_locals)| {
                            let pairs: Vec<_> = arg_locals
                                .into_iter()
                                .map(|tok_local| (tok_local, func.new_vreg(), func.new_vreg()))
                                .collect();
                            (release_fn, pairs)
                        })
                        .collect();
                    let block = func.block_mut(current_block).unwrap();
                    for (release_fn, pairs) in allocated {
                        let mut call_args = Vec::with_capacity(pairs.len());
                        for (tok_local, addr, tok) in pairs {
                            block.instructions.push(MirInst::LocalAddr {
                                dest: addr,
                                local_index: tok_local,
                            });
                            block.instructions.push(MirInst::Load {
                                dest: tok,
                                addr,
                                ty: TypeId::I64,
                            });
                            call_args.push(tok);
                        }
                        block.instructions.push(MirInst::Call {
                            dest: None,
                            target: CallTarget::from_name(release_fn),
                            args: call_args,
                        });
                    }
                })?;
            }
            self.emit_guarded_struct_free_with_inner(value, ty, &inner)
        }
    }

    pub(super) fn emit_option_box_release(&mut self, value: VReg) -> MirLowerResult<()> {
        self.with_func(|func, current_block| {
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_option_release_local"),
                args: vec![value],
            });
        })
    }

    /// [`Self::emit_guarded_struct_free`] of an outer struct block that first
    /// frees the listed inner value-struct field blocks (`InnerFree`, from
    /// `fresh_inner_fields`), each behind its own heap-tag check and each
    /// after its own listed sub-fields (recursively). The field words are
    /// read only when the outer handle is a heap block. With no inner fields,
    /// or no registry name for `outer_ty` (the field load needs the owner's
    /// layout), this is the outer-only free.
    pub(super) fn emit_guarded_struct_array_fields_free(
        &mut self,
        value: VReg,
        outer_ty: TypeId,
        fields: &super::returned_struct_free::StructArrayFields,
    ) -> MirLowerResult<()> {
        if fields.is_empty() {
            return Ok(());
        }
        let Some(owner_name) = self
            .type_registry
            .and_then(|r| r.get_type_name(outer_ty))
            .map(str::to_owned)
        else {
            return Ok(());
        };
        let (free_block, join) = self.with_func(|func, current_block| {
            let seven = func.new_vreg();
            let tag = func.new_vreg();
            let one = func.new_vreg();
            let is_heap = func.new_vreg();
            let free_block = func.new_block();
            let join = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt { dest: seven, value: 7 });
            block.instructions.push(MirInst::BinOp {
                dest: tag,
                op: BinOp::BitAnd,
                left: value,
                right: seven,
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: is_heap,
                op: BinOp::Eq,
                left: tag,
                right: one,
            });
            block.terminator = Terminator::Branch {
                cond: is_heap,
                then_block: free_block,
                else_block: join,
            };
            (free_block, join)
        })?;
        self.set_current_block(free_block)?;
        for arr in &fields.arrays {
            let owner = owner_name.clone();
            let field_ty = arr.ty;
            let offset = (arr.index as u32) * 8;
            let deep = arr.deep;
            self.with_func(|func, current_block| {
                let field_reg = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::FieldGet {
                    dest: field_reg,
                    object: value,
                    owner_name: Some(owner),
                    owner_has_vtable: None,
                    byte_offset: offset,
                    field_type: field_ty,
                });
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name(if deep { "rt_array_free_deep" } else { "rt_array_free" }),
                    args: vec![field_reg],
                });
            })?;
        }
        for (index, sub_ty, sub_fields) in &fields.nested {
            let owner = owner_name.clone();
            let sub_reg = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::FieldGet {
                    dest,
                    object: value,
                    owner_name: Some(owner),
                    owner_has_vtable: None,
                    byte_offset: (*index as u32) * 8,
                    field_type: *sub_ty,
                });
                dest
            })?;
            self.emit_guarded_struct_array_fields_free(sub_reg, *sub_ty, sub_fields)?;
        }
        self.with_func(|func, current_block| {
            func.block_mut(current_block).unwrap().terminator = Terminator::Jump(join);
        })?;
        self.set_current_block(join)
    }

    pub(super) fn emit_guarded_struct_free_with_inner(
        &mut self,
        value: VReg,
        outer_ty: TypeId,
        inner: &[super::returned_struct_free::InnerFree],
    ) -> MirLowerResult<()> {
        let owner_name = self
            .type_registry
            .and_then(|r| r.get_type_name(outer_ty))
            .map(str::to_owned);
        let Some(owner_name) = owner_name.filter(|_| !inner.is_empty()) else {
            return self.emit_guarded_struct_free(value);
        };
        let (free_block, join) = self.with_func(|func, current_block| {
            let seven = func.new_vreg();
            let tag = func.new_vreg();
            let one = func.new_vreg();
            let is_heap = func.new_vreg();
            let free_block = func.new_block();
            let join = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt { dest: seven, value: 7 });
            block.instructions.push(MirInst::BinOp {
                dest: tag,
                op: BinOp::BitAnd,
                left: value,
                right: seven,
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: is_heap,
                op: BinOp::Eq,
                left: tag,
                right: one,
            });
            block.terminator = Terminator::Branch {
                cond: is_heap,
                then_block: free_block,
                else_block: join,
            };
            (free_block, join)
        })?;
        self.set_current_block(free_block)?;
        for f in inner {
            let (index, field_type) = (f.index, f.ty);
            let owner = owner_name.clone();
            let field = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::FieldGet {
                    dest,
                    object: value,
                    owner_name: Some(owner),
                    owner_has_vtable: None,
                    byte_offset: (index as u32) * 8,
                    field_type,
                });
                dest
            })?;
            self.emit_guarded_struct_free_with_inner(field, field_type, &f.nested)?;
        }
        self.with_func(|func, current_block| {
            let mask = func.new_vreg();
            let untagged = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt {
                dest: mask,
                value: !7i64,
            });
            block.instructions.push(MirInst::BinOp {
                dest: untagged,
                op: BinOp::BitAnd,
                left: value,
                right: mask,
            });
            block.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_free"),
                args: vec![untagged],
            });
            block.terminator = Terminator::Jump(join);
        })?;
        self.set_current_block(join)
    }

    /// Returned-struct release (b), list fall-through: free each
    /// `release_locals` member declared directly in `stmts` whose `Let`
    /// stored the fresh call result (`struct_release_ready`).
    fn emit_block_struct_releases(&mut self, stmts: &[HirStmt]) -> MirLowerResult<()> {
        if self.struct_release_ready.is_empty() {
            return Ok(());
        }
        for stmt in stmts {
            if let HirStmt::Let { local_index, .. } = stmt {
                if self.struct_release_ready.contains(local_index) {
                    self.emit_struct_release_of_local(*local_index)?;
                }
            }
        }
        Ok(())
    }

    /// Returned-struct release (b), exit edge: `stmt` is a `return` whose
    /// value is already computed; free the locals the plan attributed to it.
    fn emit_exit_struct_releases(&mut self, stmt: &HirStmt) -> MirLowerResult<()> {
        if self.struct_release_ready.is_empty() {
            return Ok(());
        }
        let key = stmt as *const HirStmt as usize;
        let Some(locals) = self.struct_return_releases.exit_releases.get(&key).cloned() else {
            return Ok(());
        };
        for local_index in locals {
            if self.struct_release_ready.contains(&local_index) {
                self.emit_struct_release_of_local(local_index)?;
            }
        }
        Ok(())
    }

    pub(super) fn emit_function_drops(&mut self) -> MirLowerResult<()> {
        // First, collect information about which locals need dropping.
        // Only emit return-edge drops for scalar primitives (which are codegen
        // no-ops) until full value-escape ownership tracking covers non-scalars;
        // otherwise returning or aliasing a string/object local double-frees it.
        let locals_to_drop: Vec<(usize, crate::hir::TypeId)> = self.with_func(|func, _| {
            let local_base = func.params.len();
            func.locals
                .iter()
                .enumerate()
                .rev() // LIFO order
                .filter_map(|(idx, local)| {
                    // Skip ghost variables (verification-only)
                    if local.is_ghost {
                        return None;
                    }
                    // Skip parameters (not owned by this function)
                    if local.kind.is_parameter() {
                        return None;
                    }
                    if !crate::codegen::instr::is_drop_scalar_type(local.ty) {
                        return None;
                    }
                    Some((local_base + idx, local.ty))
                })
                .collect()
        })?;

        // Now emit drop instructions for each local
        for (local_index, ty) in locals_to_drop {
            self.with_func(|func, current_block| {
                let addr_vreg = func.new_vreg();
                let value_vreg = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();

                // Get address of local
                block.instructions.push(MirInst::LocalAddr {
                    dest: addr_vreg,
                    local_index,
                });

                // Load the value to drop
                block.instructions.push(MirInst::Load {
                    dest: value_vreg,
                    addr: addr_vreg,
                    ty,
                });

                // Emit the drop instruction
                block.instructions.push(MirInst::Drop { value: value_vreg, ty });
            })?;
        }

        Ok(())
    }

    /// Emit EndScope marker for a local going out of scope.
    /// This provides lifetime information for static analysis but is a no-op at runtime.
    pub(super) fn emit_end_scope(&mut self, local_index: usize) -> MirLowerResult<()> {
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::EndScope { local_index });
        })
    }

    /// Lower a for-range loop (e.g., `for i in 0..n`) as a counter-based loop.
    /// This avoids creating a range collection object and uses direct integer comparison.
    #[allow(clippy::too_many_arguments)] // reason: mirrors HirStmt::For fields; loop-var index must travel with the pattern name
    fn lower_for_range(
        &mut self,
        pattern: &str,
        pattern_local: Option<usize>,
        start_expr: &crate::hir::HirExpr,
        end_expr: &crate::hir::HirExpr,
        inclusive: bool,
        body: &[crate::hir::HirStmt],
        contract: Option<&HirContract>,
    ) -> MirLowerResult<()> {
        use crate::hir::BinOp;
        use crate::mir::MirInst;

        // A range bound that is statically `ANY` is a tagged word; the
        // counter is a raw integer. Decode the bound once (`for i in 0..v`
        // with `v: any = 4` ran 32 iterations: the raw counter was compared
        // with the tagged 4).
        let raw_bound_ty = |ty: TypeId| if ty == TypeId::ANY { TypeId::I64 } else { ty };
        let loop_ty = range_counter_type(raw_bound_ty(start_expr.ty), raw_bound_ty(end_expr.ty));

        // Lower start and end expressions
        let start_reg = self.lower_expr(start_expr)?;
        let end_reg = self.lower_expr(end_expr)?;
        let start_reg = if start_expr.ty == TypeId::ANY && !Self::is_raw_literal_typed_any(start_expr) {
            self.unbox_scalar_for_raw_slot(TypeId::I64, TypeId::ANY, start_reg)?
        } else {
            start_reg
        };
        let end_reg = if end_expr.ty == TypeId::ANY && !Self::is_raw_literal_typed_any(end_expr) {
            self.unbox_scalar_for_raw_slot(TypeId::I64, TypeId::ANY, end_reg)?
        } else {
            end_reg
        };

        // Bind the loop variable: prefer the exact HIR-allocated local index
        // (see HirStmt::For binder above — name search is ambiguous with
        // shadowed or sequential same-named loop variables).
        let pattern_local_index = if let Some(idx) = pattern_local {
            self.with_func(|func, _| {
                let num_params = func.params.len();
                if idx >= num_params {
                    if let Some(local) = func.locals.get_mut(idx - num_params) {
                        local.ty = loop_ty;
                    }
                }
                idx
            })?
        } else {
            self.with_func(|func, _| {
                let num_params = func.params.len();
                for (i, param) in func.params.iter().enumerate() {
                    if param.name == pattern {
                        return i;
                    }
                }
                for (i, local) in func.locals.iter().enumerate() {
                    if local.name == pattern {
                        if let Some(local) = func.locals.get_mut(i) {
                            local.ty = loop_ty;
                        }
                        return num_params + i;
                    }
                }
                let index = num_params + func.locals.len();
                func.locals.push(crate::mir::function::MirLocal {
                    name: pattern.to_string(),
                    ty: loop_ty,
                    kind: crate::mir::effects::LocalKind::Local,
                    is_ghost: false,
                });
                index
            })?
        };

        // Store start value to the loop variable
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: pattern_local_index,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: start_reg,
                ty: loop_ty,
            });
        })?;

        // Create blocks (separate increment block for correct continue behavior)
        let (header_id, body_id, increment_id, exit_id) = self.with_func(|func, current_block| {
            let header_id = func.new_block();
            let body_id = func.new_block();
            let increment_id = func.new_block();
            let exit_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.terminator = Terminator::Jump(header_id);
            (header_id, body_id, increment_id, exit_id)
        })?;

        // continue must jump to increment (not header) so the counter advances;
        // jumping to the header re-tests the SAME counter value = infinite loop.
        let defer_depth = self.defer_scope_depth()?;
        self.push_loop(LoopContext {
            continue_target: increment_id,
            break_target: exit_id,
            defer_depth,
        })?;

        // Header: load loop var, compare with end, branch
        self.set_current_block(header_id)?;
        let cond_reg = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let current_val = func.new_vreg();
            let cond = func.new_vreg();

            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: pattern_local_index,
            });
            block.instructions.push(MirInst::Load {
                dest: current_val,
                addr,
                ty: loop_ty,
            });

            // For exclusive range: i < end; for inclusive: i <= end
            let op = if inclusive { BinOp::LtEq } else { BinOp::Lt };
            block.instructions.push(MirInst::BinOp {
                dest: cond,
                op,
                left: current_val,
                right: end_reg,
            });
            cond
        })?;

        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.terminator = Terminator::Branch {
                cond: cond_reg,
                then_block: body_id,
                else_block: exit_id,
            };
        })?;

        // Body: execute body, then fall through to the increment block
        self.set_current_block(body_id)?;

        // Execute body statements
        self.emit_runtime_pool_safepoint()?;
        self.lower_loop_body(body, contract)?;
        self.close_defer_scope(defer_depth, contract)?;
        self.emit_block_array_releases(body)?;

        // Body falls through to increment block
        self.finalize_block_jump(increment_id)?;

        // Increment block: increment loop variable, then jump back to header
        self.set_current_block(increment_id)?;
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let current_val = func.new_vreg();
            let one = func.new_vreg();
            let new_val = func.new_vreg();

            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: pattern_local_index,
            });
            block.instructions.push(MirInst::Load {
                dest: current_val,
                addr,
                ty: loop_ty,
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: new_val,
                op: BinOp::Add,
                left: current_val,
                right: one,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: new_val,
                ty: loop_ty,
            });
        })?;

        self.finalize_block_jump(header_id)?;

        self.pop_loop()?;
        self.set_current_block(exit_id)?;
        Ok(())
    }

    /// Lower a loop body, hoisting consecutive pure early-exit guards
    /// (`if c: break`, `if c: continue`, or pure `if c: return expr`) above a
    /// preceding `var nx = <pure init>; nx.items.push(..); ...` window when `c`
    /// does not mention `nx` (todo `#1545`,
    /// `stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17`).
    ///
    /// On the exit-taken path the mutation never executes, so an aliased source
    /// buffer (`acc.items`) is untouched (`interp == JIT`). On the non-exiting
    /// path zero copies are emitted, keeping accumulator loops strictly linear.
    pub(super) fn lower_loop_body(
        &mut self,
        body: &[HirStmt],
        contract: Option<&HirContract>,
    ) -> MirLowerResult<()> {
        self.zero_int_locals.clear();
        let saved_capacity_sources = std::mem::take(&mut self.array_capacity_local_sources);
        let result = (|| -> MirLowerResult<()> {
            let mut i = 0;
            while i < body.len() {
                if let Some((nx, exit_idx)) = self.hoistable_exit_window(&body[i..]) {
                    let mut end = exit_idx + 1;
                    while end < body[i..].len() && self.is_hoistable_exit_stmt(&body[i + end], nx) {
                        end += 1;
                    }
                    // `j = j + 1` between the write and the exit test: run the
                    // steps, test, then go back and replay the window in order.
                    let mut before: Vec<(usize, VReg, TypeId)> = Vec::new();
                    for step in &body[i..i + exit_idx] {
                        if let Some(j) = self.scalar_step_target(step, nx, &self.array_move_sites.captured_locals) {
                            if !before.iter().any(|(seen, ..)| *seen == j) {
                                let HirStmt::Assign { target, .. } = step else {
                                    continue;
                                };
                                let old = self.lower_expr(target)?;
                                before.push((j, old, target.ty));
                            }
                            self.lower_stmt(step, contract)?;
                        }
                    }
                    for exit_stmt in &body[i + exit_idx..i + end] {
                        self.lower_stmt(exit_stmt, contract)?;
                    }
                    for (local_index, value, ty) in before {
                        self.with_func(|func, current_block| {
                            let addr = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::LocalAddr {
                                dest: addr,
                                local_index,
                            });
                            block.instructions.push(MirInst::Store { addr, value, ty });
                        })?;
                    }
                    for stmt in &body[i..i + exit_idx] {
                        self.lower_stmt(stmt, contract)?;
                    }
                    i += end;
                } else {
                    self.lower_stmt(&body[i], contract)?;
                    i += 1;
                }
            }
            Ok(())
        })();
        self.zero_int_locals.clear();
        self.array_capacity_local_sources = saved_capacity_sources;
        result
    }

    fn hoistable_exit_window(&self, stmts: &[HirStmt]) -> Option<(usize, usize)> {
        if stmts.len() < 3 {
            return None;
        }
        let HirStmt::Let {
            local_index: nx,
            value: Some(init),
            ..
        } = &stmts[0]
        else {
            return None;
        };
        let nx = *nx;
        if self.array_move_sites.block_release_locals.contains(&nx)
            || self.array_move_sites.captured_locals.contains(&nx)
            || self.array_move_sites.transfer_sources.contains_key(&nx)
            || self.array_move_sites.array_transfer_sources.contains_key(&nx)
            || self.struct_return_releases.release_locals.contains(&nx)
            || !self.is_pure_no_trap_holder_init(init)
        {
            return None;
        }
        let mut idx = 1;
        while idx < stmts.len() {
            if self.is_hoistable_exit_stmt(&stmts[idx], nx) {
                return (idx >= 2).then_some((nx, idx));
            }
            if !self.is_nx_only_no_trap_mutation(&stmts[idx], nx)
                && self
                    .scalar_step_target(&stmts[idx], nx, &self.array_move_sites.captured_locals)
                    .is_none()
            {
                return None;
            }
            idx += 1;
        }
        None
    }

    /// Pre-compute the exact loop-body early-exit windows that `lower_loop_body`
    /// is guaranteed to hoist above `var nx = ...`, keyed by the `Let` statement
    /// address -> hoisted exit statement addresses. Requires a whole-local
    /// `dst = nx` assignment after the exit window (and no lambda capture of
    /// `nx`) so `nx` cannot be claimed by `block_release_locals` or
    /// `struct_return_releases.release_locals`, keeping `plan_stored_array_copies`
    /// and `lower_loop_body` in exact agreement.
    pub(super) fn collect_hoisted_exit_windows(&self, body: &[HirStmt]) -> std::collections::HashMap<usize, Vec<usize>> {
        let captured = super::stored_array_copy::collect_captured_locals(body);

        fn has_whole_local_assign(stmts: &[HirStmt], nx: usize) -> bool {
            stmts.iter().any(|s| match s {
                HirStmt::Assign { target, value } => {
                    matches!(value.kind, HirExprKind::Local(v) if v == nx)
                        && !matches!(target.kind, HirExprKind::Local(d) if d == nx)
                }
                _ => super::array_move::child_stmt_lists(s)
                    .into_iter()
                    .any(|child| has_whole_local_assign(child, nx)),
            })
        }

        fn scan_loop_body(
            this: &MirLowerer<'_>,
            captured: &std::collections::HashSet<usize>,
            loop_body: &[HirStmt],
            out: &mut std::collections::HashMap<usize, Vec<usize>>,
        ) {
            let mut i = 0;
            while i < loop_body.len() {
                let mut hoisted_end: Option<usize> = None;
                if loop_body[i..].len() >= 3 {
                    if let HirStmt::Let {
                        local_index: nx,
                        value: Some(init),
                        ..
                    } = &loop_body[i]
                    {
                        let nx = *nx;
                        if !captured.contains(&nx) && this.is_pure_no_trap_holder_init(init) {
                            let mut idx = 1;
                            while idx < loop_body[i..].len() {
                                if this.is_hoistable_exit_stmt(&loop_body[i + idx], nx) {
                                    if idx >= 2 {
                                        let mut end = idx + 1;
                                        while end < loop_body[i..].len()
                                            && this.is_hoistable_exit_stmt(&loop_body[i + end], nx)
                                        {
                                            end += 1;
                                        }
                                        if has_whole_local_assign(&loop_body[i + end..], nx) {
                                            let let_addr = &loop_body[i] as *const HirStmt as usize;
                                            let exits: Vec<usize> = loop_body[i + idx..i + end]
                                                .iter()
                                                .map(|s| s as *const HirStmt as usize)
                                                .collect();
                                            out.insert(let_addr, exits);
                                        }
                                        hoisted_end = Some(end);
                                    }
                                    break;
                                }
                                if !this.is_nx_only_no_trap_mutation(&loop_body[i + idx], nx)
                                    && this.scalar_step_target(&loop_body[i + idx], nx, captured).is_none()
                                {
                                    break;
                                }
                                idx += 1;
                            }
                        }
                    }
                }
                let step = hoisted_end.unwrap_or(1);
                for s in &loop_body[i..i + step] {
                    scan_stmts(this, captured, std::slice::from_ref(s), out);
                }
                i += step;
            }
        }

        fn scan_stmts(
            this: &MirLowerer<'_>,
            captured: &std::collections::HashSet<usize>,
            stmts: &[HirStmt],
            out: &mut std::collections::HashMap<usize, Vec<usize>>,
        ) {
            for stmt in stmts {
                match stmt {
                    HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::For { body, .. } => {
                        scan_loop_body(this, captured, body, out);
                    }
                    _ => {
                        for child in super::array_move::child_stmt_lists(stmt) {
                            scan_stmts(this, captured, child, out);
                        }
                    }
                }
            }
        }

        let mut out = std::collections::HashMap::new();
        scan_stmts(self, &captured, body, &mut out);
        out
    }

    fn is_pure_no_trap_holder_init(&self, init: &HirExpr) -> bool {
        if !Self::expr_has_no_trap(init) {
            return false;
        }
        if self.leaf_expr_ok(init, usize::MAX, None) {
            return true;
        }
        let HirExprKind::Call { func, args } = &init.kind else {
            return false;
        };
        let HirExprKind::Global(name) = &func.kind else {
            return false;
        };
        if self.extern_fn_name_set.contains(name.as_str())
            || self.imported_function_names.contains(name.as_str())
            || self.private_dup_overloads.contains_key(name.as_str())
            || self.function_value_globals.contains(name.as_str())
            || name.starts_with("rt_")
            || !args
                .iter()
                .all(|a| self.leaf_expr_ok(a, usize::MAX, None) && Self::expr_has_no_trap(a))
        {
            return false;
        }
        let Some(callee) = self.hir_functions_by_name.get(name.as_str()) else {
            return false;
        };
        super::array_move::borrow_summary_def_ok(callee)
            && !callee.params.iter().any(|p| p.is_mutable())
            && !super::returned_struct_free::has_defer(&callee.body)
            && callee
                .body
                .iter()
                .all(|s| self.leaf_stmt_ok(s, usize::MAX, None) && Self::stmt_has_no_trap(s))
    }

    fn is_nx_only_no_trap_mutation(&self, stmt: &HirStmt, nx: usize) -> bool {
        match stmt {
            HirStmt::Expr(expr) => match &expr.kind {
                HirExprKind::MethodCall {
                    receiver, method, args, ..
                } => {
                    super::array_move::place_root_local_pub(receiver) == Some(nx)
                        && matches!(
                            method.as_str(),
                            "push" | "append" | "pop" | "clear" | "reverse" | "set" | "insert" | "remove"
                                | "remove_at" | "swap" | "truncate" | "resize" | "fill"
                        )
                        && Self::expr_has_no_trap(receiver)
                        && args
                            .iter()
                            .all(|a| self.leaf_expr_ok(a, usize::MAX, None) && Self::expr_has_no_trap(a))
                }
                _ => false,
            },
            HirStmt::Assign { target, value } => {
                super::array_move::place_root_local_pub(target) == Some(nx)
                    && matches!(target.kind, HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. })
                    && Self::expr_has_no_trap(target)
                    && self.leaf_expr_ok(value, usize::MAX, None)
                    && Self::expr_has_no_trap(value)
            }
            _ => false,
        }
    }

    /// The local `j` of `j = <scalar expression>` when running the statement
    /// twice, before and after the holder `nx` is made, gives the same word:
    /// the value is pure, cannot trap and does not mention `nx`, and no closure
    /// holds `j`.
    fn scalar_step_target(
        &self,
        stmt: &HirStmt,
        nx: usize,
        captured: &std::collections::HashSet<usize>,
    ) -> Option<usize> {
        let HirStmt::Assign { target, value } = stmt else {
            return None;
        };
        let HirExprKind::Local(j) = target.kind else {
            return None;
        };
        (j != nx
            && Self::is_pure_primitive_scalar(target.ty)
            && value.ty == target.ty
            && !captured.contains(&j)
            && !Self::expr_mentions_local(value, nx)
            && self.leaf_expr_ok(value, usize::MAX, None)
            && Self::expr_has_no_trap(value))
        .then_some(j)
    }

    fn is_hoistable_exit_stmt(&self, stmt: &HirStmt, nx: usize) -> bool {
        let HirStmt::If {
            condition,
            then_block,
            else_block: None,
            ..
        } = stmt
        else {
            return false;
        };
        if then_block.len() != 1
            || Self::expr_mentions_local(condition, nx)
            || !self.leaf_expr_ok(condition, nx, None)
        {
            return false;
        }
        match &then_block[0] {
            HirStmt::Break | HirStmt::Continue => true,
            HirStmt::Return(None) => true,
            HirStmt::Return(Some(val)) => {
                !Self::expr_mentions_local(val, nx) && self.leaf_expr_ok(val, nx, None)
            }
            _ => false,
        }
    }

    fn stmt_has_no_trap(stmt: &HirStmt) -> bool {
        super::array_move::stmt_direct_exprs(stmt)
            .into_iter()
            .all(Self::expr_has_no_trap)
            && super::array_move::child_stmt_lists(stmt)
                .into_iter()
                .flatten()
                .all(Self::stmt_has_no_trap)
    }

    fn expr_has_no_trap(expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Index { .. } => false,
            HirExprKind::Binary { op, left, right } => {
                !matches!(op, crate::hir::BinOp::Div | crate::hir::BinOp::Mod)
                    && Self::expr_has_no_trap(left)
                    && Self::expr_has_no_trap(right)
            }
            HirExprKind::BuiltinCall { name, .. } if name == "rt_panic" => false,
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().all(Self::stmt_has_no_trap)
            }
            _ => {
                let mut children = Vec::new();
                super::array_move::expr_children(expr, &mut children);
                children.into_iter().all(Self::expr_has_no_trap)
            }
        }
    }
}

fn range_counter_type(start_ty: TypeId, end_ty: TypeId) -> TypeId {
    match end_ty {
        TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64 => end_ty,
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 => end_ty,
        _ => match start_ty {
            TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64 => start_ty,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 => start_ty,
            _ => TypeId::I64,
        },
    }
}

/// Convert an integer-typed (or f32 into an f64 slot) tail value to the float
/// merge slot type (see `if_merge_local_ty`); any other combination passes the
/// vreg through.
fn if_merge_int_arm_to_float(
    func: &mut crate::mir::function::MirFunction,
    block: crate::mir::instructions::BlockId,
    value: VReg,
    arm_ty: Option<TypeId>,
    merge_ty: TypeId,
) -> VReg {
    match arm_ty {
        Some(ty)
            if (matches!(merge_ty, TypeId::F32 | TypeId::F64) && if_merge_is_int(ty))
                || (merge_ty == TypeId::F64 && ty == TypeId::F32) =>
        {
            let dest = func.new_vreg();
            func.block_mut(block).unwrap().instructions.push(MirInst::Cast {
                dest,
                source: value,
                from_ty: ty,
                to_ty: merge_ty,
            });
            dest
        }
        _ => value,
    }
}
