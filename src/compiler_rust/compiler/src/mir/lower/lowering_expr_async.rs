//! Async/closure expression lowering: Lambda, Yield, GeneratorCreate, FutureCreate, Await, ActorSpawn.

use super::lowering_core::{CaptureCleanup, MirLowerError, MirLowerResult, MirLowerer};
use crate::hir::{HirExpr, HirExprKind, TypeId};
use crate::mir::instructions::{LambdaParamBinding, MirInst, VReg};

impl<'a> MirLowerer<'a> {
    pub(super) fn lower_lambda_expr(
        &mut self,
        params: &[(String, TypeId)],
        param_local_indices: &[usize],
        body: &HirExpr,
        captures: &[usize],
    ) -> MirLowerResult<VReg> {
        // A spawned closure owns what it captures; lambdas inside it do not.
        let owned_captures = std::mem::take(&mut self.owned_captures);
        // A captured array contributes just one scalar to `\: a.len()`.
        // Capture that length once when the by-value capture would otherwise
        // copy the entire buffer. Both size-changing and element writes in
        // the enclosing code then observe the original capture semantics.
        let body_key = body as *const HirExpr as usize;
        let projected = if params.is_empty() && self.snapshot_captured_arrays && self.builtin_capture_length {
            self.capture_array_length(body, captures)?
        } else {
            None
        };
        let body = projected.as_ref().map_or(body, |(body, _)| body);
        let captures = projected.as_ref().map_or(captures, |(_, slot)| slot.as_slice());
        // Todo 1139: a capture-all lambda (`\: ..`) lists every local in
        // scope, an earlier `val f = \..` included. Seating `f`'s closure in
        // this one disqualifies `f` from its block-end release
        // (`dead_closures_by_block`), so a loop leaked one closure per
        // iteration. An only-called closure local that this body (nested
        // capture lists counted) never names is unreachable from it: drop it.
        let kept_captures: Vec<usize>;
        let captures: &[usize] = if self.snapshot_captured_arrays
            && captures.iter().any(|&c| self.capture_plan.is_scoped_closure(c))
        {
            let mut named = Vec::new();
            super::array_move::collect_local_uses_expr(body, &mut named);
            kept_captures = captures
                .iter()
                .copied()
                .filter(|c| !self.capture_plan.is_scoped_closure(*c) || named.contains(c))
                .collect();
            &kept_captures
        } else {
            captures
        };

        // Save current block
        let original_block = self.with_func(|_, current_block| current_block)?;

        // Create body block and switch to it (like generators/futures)
        let body_block = self.with_func(|func, _| func.new_block())?;
        self.set_current_block(body_block)?;

        // Todo 1139: every call starts from the captured snapshot (the
        // interpreter drops a body's `a.push(..)` when the call returns), so a
        // body that writes a captured array works on a private copy of its
        // capture slot, never the closure's (or the parent's) buffer.
        let mut entry_copy_frees: Vec<(usize, VReg)> = Vec::new();
        let mut entry_copied_array_captures: std::collections::HashSet<usize> = std::collections::HashSet::new();
        let changed_captures = if self.snapshot_captured_arrays && !captures.is_empty() {
            super::capture_copy::body_unsafe_locals(body)
        } else {
            std::collections::HashSet::new()
        };
        if self.snapshot_captured_arrays && !captures.is_empty() {
            let body_stmts = [crate::hir::HirStmt::Expr(body.clone())];
            let plain_frame = !super::returned_struct_free::has_defer(&body_stmts)
                && !super::returned_struct_free::has_transient_scope_control(&body_stmts);
            for &local_idx in captures.iter() {
                let array_ty = if changed_captures.contains(&local_idx) {
                    self.local_array_ty(local_idx)?
                } else {
                    None
                };
                if let Some(array_ty) = array_ty {
                    entry_copied_array_captures.insert(local_idx);
                    self.with_func(|func, current_block| {
                        let addr = func.new_vreg();
                        let val = func.new_vreg();
                        let copy = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::LocalAddr {
                            dest: addr,
                            local_index: local_idx,
                        });
                        block.instructions.push(MirInst::Load {
                            dest: val,
                            addr,
                            ty: array_ty,
                        });
                        block.instructions.push(MirInst::Call {
                            dest: Some(copy),
                            target: crate::mir::effects::CallTarget::from_name("rt_array_copy"),
                            args: vec![val],
                        });
                        block.instructions.push(MirInst::Store {
                            addr,
                            value: copy,
                            ty: array_ty,
                        });
                    })?;
                    if plain_frame && super::capture_copy::copy_stays_private(body, local_idx) {
                        let owner = self.emit_allocation_owner()?;
                        entry_copy_frees.push((local_idx, owner));
                    }
                }
            }
        }

        // Lower the lambda body INTO the body block
        let outer_lambda_params = self.lambda_param_types.len();
        self.lambda_param_types
            .extend(param_local_indices.iter().copied().zip(params.iter().map(|(_, ty)| *ty)));
        // A `return` in the body leaves the lambda, not the enclosing function,
        // and a `defer` in the body belongs to the lambda: it runs on each of
        // the lambda's exits (here and in `lower_lambda_return`) and is popped
        // before the parent resumes, so the parent's exits never run it.
        let defer_depth = self.state.try_defer_stack()?.len();
        self.lambda_frames.push(super::lowering_core::LambdaFrame {
            return_type: crate::codegen::lambda_outlined_return_type(body.ty),
            body_type: body.ty,
            defer_depth,
        });
        let lambda_depth = self.lambda_frames.len();
        self.capture_copy_frees
            .extend(entry_copy_frees.into_iter().map(|(local, owner)| (lambda_depth, local, owner)));
        let saved_return_value_exprs = std::mem::take(&mut self.return_value_exprs);
        let saved_uncopied_lambda_captures = self.uncopied_lambda_captures.clone();
        let saved_uncopied_struct_params = self.uncopied_struct_params.clone();
        Self::collect_explicit_return_leaves_in_expr(body, &mut self.return_value_exprs);
        if body.ty != TypeId::VOID {
            Self::collect_return_expr_leaves(body, &mut self.return_value_exprs);
        }
        let mut entry_copied_lambda_locals: std::collections::HashSet<usize> = std::collections::HashSet::new();
        if params.iter().any(|(_, ty)| *ty != TypeId::ANY) {
            let body_stmts = [crate::hir::HirStmt::Expr(body.clone())];
            let plain_frame = !super::returned_struct_free::has_defer(&body_stmts)
                && !super::returned_struct_free::has_transient_scope_control(&body_stmts);
            let empty_exempt = super::array_move::EscapeExempt::default();
            let empty_exprs = std::collections::HashSet::new();
            for (&param_local, (_, param_ty)) in param_local_indices.iter().zip(params.iter()) {
                if *param_ty == TypeId::ANY || self.struct_param_is_read_only_leaf(&body_stmts, param_local) {
                    if self.copies_as_value_struct(*param_ty) {
                        self.uncopied_struct_params.insert(param_local);
                    }
                    continue;
                }
                if let Some((incoming, copy)) = self.copy_param_if_value_type(param_local, *param_ty)? {
                    entry_copied_lambda_locals.insert(param_local);
                    let can_free_on_exit = self.struct_releases
                        && plain_frame
                        && !super::array_move::local_escapes_except(&body_stmts, param_local, &empty_exempt);
                    if can_free_on_exit {
                        let inner = if super::returned_struct_free::mentions_scalar_except(
                            &body_stmts,
                            param_local,
                            &empty_exprs,
                        ) {
                            self.entry_copy_deep_value_fields(*param_ty)
                        } else {
                            Vec::new()
                        };
                        let unscoped = self.emit_object_unscoped_answer(copy)?;
                        self.lambda_param_copy_frees.push((
                            lambda_depth,
                            super::lowering_core::ParamCopyFree {
                                param: param_local,
                                incoming,
                                copy,
                                unscoped,
                                ty: *param_ty,
                                inner,
                            },
                        ));
                    }
                }
            }
        }
        if self.snapshot_captured_arrays && !changed_captures.is_empty() {
            let body_stmts = [crate::hir::HirStmt::Expr(body.clone())];
            let plain_frame = !super::returned_struct_free::has_defer(&body_stmts)
                && !super::returned_struct_free::has_transient_scope_control(&body_stmts);
            let empty_exempt = super::array_move::EscapeExempt::default();
            let empty_exprs = std::collections::HashSet::new();
            for &capture_local in captures.iter() {
                if !changed_captures.contains(&capture_local) || self.local_array_ty(capture_local)?.is_some() {
                    continue;
                }
                let capture_ty = self.capture_local_ty(capture_local)?;
                if capture_ty == TypeId::ANY || self.struct_param_is_read_only_leaf(&body_stmts, capture_local) {
                    continue;
                }
                if let Some((incoming, copy)) = self.copy_param_if_value_type(capture_local, capture_ty)? {
                    entry_copied_lambda_locals.insert(capture_local);
                    let can_free_on_exit = self.struct_releases
                        && plain_frame
                        && !super::array_move::local_escapes_except(&body_stmts, capture_local, &empty_exempt);
                    if can_free_on_exit {
                        let inner = if super::returned_struct_free::mentions_scalar_except(
                            &body_stmts,
                            capture_local,
                            &empty_exprs,
                        ) {
                            self.entry_copy_deep_value_fields(capture_ty)
                        } else {
                            Vec::new()
                        };
                        let unscoped = self.emit_object_unscoped_answer(copy)?;
                        self.lambda_param_copy_frees.push((
                            lambda_depth,
                            super::lowering_core::ParamCopyFree {
                                param: capture_local,
                                incoming,
                                copy,
                                unscoped,
                                ty: capture_ty,
                                inner,
                            },
                        ));
                    }
                }
            }
        }
        for &capture_local in captures.iter() {
            if !entry_copied_lambda_locals.contains(&capture_local)
                && !entry_copied_array_captures.contains(&capture_local)
            {
                if let Ok(capture_ty) = self.capture_local_ty(capture_local) {
                    if self.copies_as_value_struct(capture_ty)
                        || self.type_registry.is_some_and(|tr| {
                            tr.get_array_element(capture_ty).is_some()
                                || matches!(tr.get(capture_ty), Some(crate::hir::HirType::Dict { .. }))
                        })
                    {
                        self.uncopied_lambda_captures.insert(capture_local);
                    }
                }
            }
        }
        let body_reg = self
            .lower_expr(body)
            .and_then(|reg| self.emit_deferred_blocks_from(defer_depth, None).map(|()| reg));
        self.return_value_exprs = saved_return_value_exprs;
        self.uncopied_lambda_captures = saved_uncopied_lambda_captures;
        self.uncopied_struct_params = saved_uncopied_struct_params;
        let exit_free_res = if body_reg.is_ok() {
            self.emit_lambda_param_copy_frees(lambda_depth)
        } else {
            Ok(())
        };
        self.lambda_param_copy_frees.retain(|(d, _)| *d < lambda_depth);
        self.capture_copy_frees.retain(|(d, ..)| *d < lambda_depth);
        self.lambda_frames.pop();
        self.state.try_defer_stack_mut()?.truncate(defer_depth);
        self.lambda_param_types.truncate(outer_lambda_params);
        let body_reg = body_reg?;
        exit_free_res?;

        // HIR drops a lambda's locals (its params and any `val` in a block
        // body) once the body is lowered, so their indices can lie past the
        // enclosing function's local table. The backends infer "implicit param
        // slots" as `max(LocalAddr index) + 1 - (params + locals)`
        // (`codegen::shared::implicit_local_param_slots`), so one such index
        // shifted EVERY local of the enclosing function onto its neighbour's
        // Cranelift variable: `val s: f64 = e.reduce(0.0, \acc, x: x)` stored
        // into the `[f64]` local's i64 slot and read back 0.0, and an `[i64]`
        // local after an `[f32]` reduce read as 0. Declare the indices the
        // lambda's blocks use so the count stays exact.
        // doc/08_tracking/bug/array_reduce_f64_returns_box_bits_native_2026-12-01.md
        self.with_func(|func, _| {
            let max_index = func
                .blocks
                .iter()
                .filter(|block| block.id.0 >= body_block.0)
                .flat_map(|block| block.instructions.iter())
                .filter_map(|inst| match inst {
                    MirInst::LocalAddr { local_index, .. } => Some(*local_index),
                    _ => None,
                })
                .max();
            if let Some(max_index) = max_index {
                while func.params.len() + func.locals.len() <= max_index {
                    let index = func.params.len() + func.locals.len();
                    let ty = param_local_indices
                        .iter()
                        .position(|&p| p == index)
                        .map_or(TypeId::ANY, |i| params[i].1);
                    func.locals.push(crate::mir::function::MirLocal {
                        name: format!("$lambda_local_{index}"),
                        ty,
                        kind: crate::mir::effects::LocalKind::Local,
                        is_ghost: false,
                    });
                }
            }
        })?;

        // Add return terminator to body block
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.terminator = crate::mir::Terminator::Return(Some(body_reg));
        })?;

        // Switch back to original block
        self.set_current_block(original_block)?;

        // Each capture is 8 bytes (pointer-sized)
        let closure_size = 8 + (captures.len() as u32 * 8);
        let capture_offsets: Vec<u32> = (0..captures.len()).map(|i| 8 + (i as u32 * 8)).collect();
        let capture_types: Vec<TypeId> = captures.iter().map(|_| TypeId::I64).collect();

        // Load captured variables. Todo 1139: closures capture BY VALUE, so a
        // captured array the enclosing function writes after the closure
        // exists is snapshotted here (`rt_array_copy`); otherwise the closure
        // shares the buffer, which nothing can observe
        // (`capture_copy::CapturePlan`).
        let mut capture_regs = Vec::new();
        for &local_idx in captures.iter() {
            let copy_at_create = owned_captures || self.capture_plan.copy_at_creation(body, local_idx);
            let mut copy_fn = "rt_array_copy";
            let mut copy_ty = if copy_at_create {
                self.local_array_ty(local_idx)?
            } else {
                None
            };
            if owned_captures && copy_ty.is_none() {
                let ty = self.capture_local_ty(local_idx)?;
                if matches!(
                    self.type_registry.and_then(|tr| tr.get(ty)),
                    Some(crate::hir::HirType::Dict { .. })
                ) {
                    copy_fn = "rt_dict_copy";
                    copy_ty = Some(ty);
                }
            }
            // Inlined closures forward this load directly to the body.
            // Preserve nominal receiver identity so a user method cannot
            // turn into an integer or text builtin. The closure slot still
            // transports one machine word, including for float captures.
            let local_ty = self.capture_local_ty(local_idx)?;
            let load_ty = if matches!(
                self.type_registry.and_then(|tr| tr.get(local_ty)),
                Some(crate::hir::HirType::Struct { .. })
            ) {
                local_ty
            } else {
                copy_ty.unwrap_or(TypeId::I64)
            };
            let reg = self.with_func(|func, current_block| {
                let addr_reg = func.new_vreg();
                let val_reg = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: addr_reg,
                    local_index: local_idx,
                });
                block.instructions.push(MirInst::Load {
                    dest: val_reg,
                    addr: addr_reg,
                    ty: load_ty,
                });
                if copy_ty.is_none() {
                    return val_reg;
                }
                let copy_reg = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(copy_reg),
                    target: crate::mir::effects::CallTarget::from_name(copy_fn),
                    args: vec![val_reg],
                });
                copy_reg
            })?;
            let reg = if copy_at_create && copy_ty.is_none() && (self.snapshot_captured_arrays || owned_captures) {
                self.copy_if_value_type(reg, local_ty)?
            } else {
                reg
            };
            // The body must not hand its capture out: `val f = \: a` then
            // `out = f()` keeps the snapshot past the list end.
            if copy_ty.is_some()
                && self.capture_snapshot_release
                && !owned_captures
                && self.capture_plan.scoped(body)
                && super::capture_copy::copy_stays_private(body, local_idx)
            {
                let owner = self.emit_allocation_owner()?;
                self.capture_snapshot_frees
                    .entry(body_key)
                    .or_default()
                    .push(CaptureCleanup { value: reg, owner, release_fn: "rt_array_free" });
            }
            capture_regs.push(reg);
        }

        // Generate function name matching expand_with_outlined convention
        let parent_name = self
            .try_contract_ctx()
            .map(|ctx| ctx.func_name.clone())
            .unwrap_or_else(|_| "anonymous".to_string());
        let func_name = format!("{}_outlined_{}", parent_name, body_block.0);
        let lambda_params: Vec<LambdaParamBinding> = params
            .iter()
            .zip(param_local_indices.iter())
            .map(|((name, ty), local_index)| LambdaParamBinding {
                local_index: *local_index,
                name: name.clone(),
                ty: *ty,
            })
            .collect();

        let text_runtime_available = self.closure_text_borrow_runtime_available();
        let boundary_facts = self
            .struct_releases
            .then(|| lambda_boundary_facts(params, param_local_indices, body, self.borrow_summary.erased_operators_unshadowed(), text_runtime_available.then_some(&self.borrow_summary)));

        // A returned closure can pass through any number of aliases. Publish a
        // borrow on the closure itself only when the actual body proves it.
        let alias_length_available = text_runtime_available
            && matches!(params, [(_, TypeId::STRING)])
            && !self.borrow_summary.shadows("len")
            && self.fresh_text_runtime_result_ok("rt_len")
            && self.fresh_text_runtime_result_ok("rt_string_char_count");
        let closure = self.with_func(|func, current_block| {
            if let Some(mut facts) = boundary_facts {
                if alias_length_available && facts.borrowed_text_word == 0 {
                    if let [param] = param_local_indices {
                        if func.block(body_block).is_some_and(|entry| reads_aliased_text_length(entry, *param, captures)) {
                            facts.borrowed_text_word = crate::mir::LambdaBoundaryFacts::arity_field(1) as u16 | 1;
                        }
                    }
                }
                func.lambda_boundary_facts.insert(func_name.clone(), facts);
            }
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ClosureCreate {
                dest,
                func_name,
                closure_size,
                capture_offsets,
                capture_types,
                captures: capture_regs,
                lambda_params,
                body_block: Some(body_block),
                return_type: body.ty,
            });
            dest
        })?;
        if self.capture_snapshot_release && self.capture_plan.scoped_handle_releases.contains(&body_key) {
            let owner = self.emit_allocation_owner()?;
            self.capture_snapshot_frees.entry(body_key).or_default().push(CaptureCleanup {
                value: closure, owner, release_fn: "rt_closure_release_fresh",
            });
        }
        Ok(closure)
    }

    fn capture_array_length(
        &mut self,
        body: &HirExpr,
        captures: &[usize],
    ) -> MirLowerResult<Option<(HirExpr, [usize; 1])>> {
        let HirExprKind::MethodCall { receiver, method, args, generic_args, .. } = &body.kind else {
            return Ok(None);
        };
        let HirExprKind::Local(array) = receiver.kind else {
            return Ok(None);
        };
        if method != "len" || !args.is_empty() || !generic_args.is_empty() || body.ty != TypeId::I64 || !captures.contains(&array)
            || !self.capture_plan.snapshot_length(body, array)
            || self.local_array_ty(array)?.is_none()
        {
            return Ok(None);
        }
        let length = self.lower_expr(body)?;
        let local_index = self.with_func(|func, current_block| {
            let local_index = func.params.len() + func.locals.len();
            func.locals.push(crate::mir::function::MirLocal {
                name: "$captured_array_length".into(),
                ty: TypeId::I64,
                kind: crate::mir::effects::LocalKind::Local,
                is_ghost: false,
            });
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr { dest: addr, local_index });
            block.instructions.push(MirInst::Store { addr, value: length, ty: TypeId::I64 });
            local_index
        })?;
        Ok(Some((HirExpr { kind: HirExprKind::Local(local_index), ty: TypeId::I64 }, [local_index])))
    }

    /// Todo 1139: who owns an object allocated now (0: nobody -- no
    /// transient scope or session will free it, so the compiler may).
    pub(super) fn emit_allocation_owner(&mut self) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let owner = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(owner),
                target: crate::mir::effects::CallTarget::from_name("rt_allocation_owner_identity_v1"),
                args: vec![],
            });
            owner
        })
    }

    /// Release the registered value if no transient scope or session owned
    /// it at creation. A per-call array copy lives in the capture slot.
    pub(super) fn emit_capture_free(&mut self, allocation: CaptureCleanup, slot: Option<usize>) -> MirLowerResult<()> {
        let next = self.with_func(|func, current_block| {
            let zero = func.new_vreg();
            let unowned = func.new_vreg();
            let free_block = func.new_block();
            let next = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::BinOp {
                dest: unowned,
                op: crate::hir::BinOp::Eq,
                left: allocation.owner,
                right: zero,
            });
            block.terminator = crate::mir::Terminator::Branch {
                cond: unowned,
                then_block: free_block,
                else_block: next,
            };
            let value = match slot {
                Some(local_index) => {
                    let addr = func.new_vreg();
                    let value = func.new_vreg();
                    let fb = func.block_mut(free_block).unwrap();
                    fb.instructions.push(MirInst::LocalAddr { dest: addr, local_index });
                    fb.instructions.push(MirInst::Load {
                        dest: value,
                        addr,
                        ty: TypeId::I64,
                    });
                    value
                }
                None => allocation.value,
            };
            let fb = func.block_mut(free_block).unwrap();
            fb.instructions.push(MirInst::Call {
                dest: None,
                target: crate::mir::effects::CallTarget::from_name(allocation.release_fn),
                args: vec![value],
            });
            fb.terminator = crate::mir::Terminator::Jump(next);
            next
        })?;
        self.set_current_block(next)
    }

    fn capture_local_ty(&mut self, local_idx: usize) -> MirLowerResult<TypeId> {
        self.with_func(|func, _| {
            func.params
                .iter()
                .chain(func.locals.iter())
                .nth(local_idx)
                .map_or(TypeId::ANY, |l| l.ty)
        })
    }

    fn local_array_ty(&mut self, local_idx: usize) -> MirLowerResult<Option<TypeId>> {
        let ty = self.capture_local_ty(local_idx)?;
        Ok(self
            .type_registry
            .is_some_and(|tr| tr.get_array_element(ty).is_some())
            .then_some(ty))
    }

    pub(super) fn lower_yield_expr(&mut self, value: &HirExpr) -> MirLowerResult<VReg> {
        let value_reg = self.lower_expr(value)?;

        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Yield { value: value_reg });
            // Yield doesn't have a meaningful result, return the value register
            value_reg
        })
    }

    pub(super) fn lower_generator_create_expr(&mut self, body: &HirExpr) -> MirLowerResult<VReg> {
        // Save current block
        let original_block = self.with_func(|_, current_block| current_block)?;

        // Create body block and switch to it
        let body_block = self.with_func(|func, _| func.new_block())?;
        self.set_current_block(body_block)?;

        // Lower body expression INTO the body_block. It is outlined into its
        // own function, so an enclosing lambda's or inlined example's return
        // scope must not route a `return` in it (a jump to the example exit
        // would pull the parent's blocks into the outlined body).
        let body_reg = self.lower_outlined_body_expr(body)?;

        // Add return terminator to body_block
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.terminator = crate::mir::Terminator::Return(Some(body_reg));
        })?;

        // Switch back to original block
        self.set_current_block(original_block)?;

        // Emit GeneratorCreate in original block
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::GeneratorCreate { dest, body_block });
            dest
        })
    }

    pub(super) fn lower_future_create_expr(&mut self, body: &HirExpr) -> MirLowerResult<VReg> {
        // Save current block
        let original_block = self.with_func(|_, current_block| current_block)?;

        // Create body block and switch to it
        let body_block = self.with_func(|func, _| func.new_block())?;
        self.set_current_block(body_block)?;

        // Lower body expression INTO the body_block. It is outlined into its
        // own function, so an enclosing lambda's or inlined example's return
        // scope must not route a `return` in it (a jump to the example exit
        // would pull the parent's blocks into the outlined body).
        let body_reg = self.lower_outlined_body_expr(body)?;

        // Add return terminator to body_block
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.terminator = crate::mir::Terminator::Return(Some(body_reg));
        })?;

        // Switch back to original block
        self.set_current_block(original_block)?;

        // Emit FutureCreate in original block
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::FutureCreate { dest, body_block });
            dest
        })
    }

    pub(super) fn lower_await_expr(&mut self, future: &HirExpr) -> MirLowerResult<VReg> {
        let future_reg = self.lower_expr(future)?;

        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Await {
                dest,
                future: future_reg,
            });
            dest
        })
    }

    /// `spawn`: HIR lowering made the body a closure without parameters. Its
    /// captures are the thread's own from here on, so each one is copied now
    /// (`owned_captures`), also where the caller never writes it again: the
    /// caller goes on, and may return, while the thread still reads.
    /// `rt_actor_spawn(0, closure)` runs the closure on the new thread.
    pub(super) fn lower_actor_spawn_expr(&mut self, body: &HirExpr) -> MirLowerResult<VReg> {
        let HirExprKind::Lambda {
            params,
            param_local_indices,
            body: lambda_body,
            captures,
        } = &body.kind
        else {
            return Err(MirLowerError::Unsupported(
                "spawn of a body that is not a closure".to_string(),
            ));
        };
        for &capture in captures {
            self.own_spawn_argument_list(capture)?;
        }
        self.owned_captures = true;
        let closure = self.lower_lambda_expr(params, param_local_indices, lambda_body, captures);
        self.owned_captures = false;
        let closure = closure?;
        self.with_func(|func, current_block| {
            let no_function = func.new_vreg();
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt {
                dest: no_function,
                value: 0,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: crate::mir::effects::CallTarget::Io("rt_actor_spawn".to_string()),
                args: vec![no_function, closure],
            });
            dest
        })
    }

    /// An argument that is a list of structs: `rt_array_copy` copies the list
    /// only, so replace the list in the argument's own local by one whose
    /// structs are copies too.
    fn own_spawn_argument_list(&mut self, local_index: usize) -> MirLowerResult<()> {
        let is_argument = self.with_func(|func, _| {
            func.params
                .iter()
                .chain(func.locals.iter())
                .nth(local_index)
                .is_some_and(|l| l.name.starts_with(crate::hir::SPAWN_LOCAL_PREFIX))
        })?;
        let Some(ty) = self.local_array_ty(local_index)?.filter(|_| is_argument) else {
            return Ok(());
        };
        let Some(element) = self.type_registry.and_then(|tr| tr.get_array_element(ty)) else {
            return Ok(());
        };
        if !self.copies_as_value_struct(element) {
            return Ok(());
        }
        let copy = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let list = func.new_vreg();
            let copy = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.instructions.push(MirInst::Load { dest: list, addr, ty });
            block.instructions.push(MirInst::Call {
                dest: Some(copy),
                target: crate::mir::effects::CallTarget::from_name("rt_array_copy"),
                args: vec![list],
            });
            copy
        })?;
        self.emit_snapshot_struct_elements(copy, element, false)?;
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.instructions.push(MirInst::Store { addr, value: copy, ty });
        })
    }
}

impl<'a> MirLowerer<'a> {
    /// Lower a generator/future body with the enclosing return scopes hidden.
    fn lower_outlined_body_expr(&mut self, body: &HirExpr) -> MirLowerResult<VReg> {
        let lambda_frames = std::mem::take(&mut self.lambda_frames);
        let example_scopes = std::mem::take(&mut self.example_scopes);
        // A `for` loop of the enclosing body owns its entry array; a
        // `return` in the outlined body must not release it (todo 878).
        let for_entry_snapshots = std::mem::take(&mut self.for_entry_snapshots);
        // Same for the iteration strings of the enclosing text loops.
        let text_loop_char_drops = std::mem::take(&mut self.text_loop_char_drops);
        let result = self.lower_expr(body);
        self.lambda_frames = lambda_frames;
        self.example_scopes = example_scopes;
        self.for_entry_snapshots = for_entry_snapshots;
        self.text_loop_char_drops = text_loop_char_drops;
        result
    }
}

/// An outlined unary reader copies its text parameter into a private slot,
/// calls the builtin length on that slot, then returns the scalar result.
fn reads_aliased_text_length(block: &crate::mir::MirBlock, param: usize, captures: &[usize]) -> bool {
    let [
        MirInst::LocalAddr { dest: param_addr, local_index: source },
        MirInst::Load { dest: text, addr: from, ty: TypeId::STRING },
        MirInst::LocalAddr { dest: alias_addr, local_index: alias },
        MirInst::Store { addr: to, value: stored, ty: TypeId::STRING },
        MirInst::LocalAddr { dest: read_addr, local_index: read_slot },
        MirInst::Load { dest: receiver, addr: read, ty: TypeId::STRING },
        MirInst::MethodCallStatic { dest: Some(length), receiver: queried, func_name, args },
    ] = block.instructions.as_slice() else {
        return false;
    };
    *source == param && *alias != param && !captures.contains(alias) && !captures.contains(source)
        && param_addr == from && text == stored && alias_addr == to && alias == read_slot
        && read_addr == read && receiver == queried && func_name == "str.len" && args.is_empty()
        && matches!(block.terminator, crate::mir::Terminator::Return(Some(result)) if result == *length)
}

/// Todo 1124: what the boxed entry of a lambda with these parameters and body
/// does with the `f64` boxes a call hands it and answers (see
/// `crate::mir::LambdaBoundaryFacts`). Conservative: anything not proven
/// is `false`, which only keeps the box alive.
fn lambda_boundary_facts(
    params: &[(String, TypeId)],
    param_local_indices: &[usize],
    body: &HirExpr,
    erased_operators_unshadowed: bool,
    borrow: Option<&super::array_move::BorrowSummary>,
) -> crate::mir::LambdaBoundaryFacts {
    let consumed_params = params
        .iter()
        .zip(param_local_indices)
        .map(|((_, ty), local)| match *ty {
            // The boxed entry decodes the box (`unbox_arg`): the body only
            // ever sees the raw double.
            TypeId::F64 => true,
            TypeId::ANY => erased_operators_unshadowed && any_param_only_in_arithmetic(body, *local),
            _ => false,
        })
        .collect();
    let fresh_result = match body.ty {
        // `box_result` boxes the raw result: a box nothing else has seen.
        TypeId::F64 => true,
        TypeId::ANY if erased_operators_unshadowed => {
            let stmts = [crate::hir::HirStmt::Expr(body.clone())];
            super::array_move::return_leaves(&stmts)
                .is_some_and(|leaves| !leaves.is_empty() && leaves.iter().all(|leaf| is_fresh_arithmetic(leaf)))
        }
        _ => false,
    };
    // The only use of the actual parameter must be a scalar query or a direct
    // handoff to a named function whose entire body only borrows this argument.
    let borrowed_text_word = borrow.map_or(0, |borrow| {
        use crate::hir::{HirExprKind, HirStmt};
        let query = match &body.kind {
            HirExprKind::Block(stmts) => match stmts.as_slice() {
                [HirStmt::Expr(expr) | HirStmt::Return(Some(expr))] => expr,
                _ => return 0,
            },
            _ => body,
        };
        if params.len() > crate::mir::LambdaBoundaryFacts::MAX_PARAMS {
            return 0;
        }
        let argument = match &query.kind {
            HirExprKind::MethodCall { receiver, method, args, .. }
                if args.is_empty() && matches!(method.as_str(), "len" | "length" | "is_empty")
                    && !borrow.shadows(method) && !borrow.shadows("rt_len") => receiver.as_ref(),
            HirExprKind::Call { func, args } => {
                let (HirExprKind::Global(name), [arg]) = (&func.kind, args.as_slice()) else { return 0; };
                if !borrow.text_param_borrows(name, 0, 1) {
                    return 0;
                }
                arg
            }
            _ => return 0,
        };
        let HirExprKind::Local(idx) = argument.kind else { return 0; };
        let Some(pos) = param_local_indices.iter().position(|local| *local == idx) else { return 0; };
        if !matches!(params[pos].1, TypeId::STRING | TypeId::ANY) {
            return 0;
        }
        crate::mir::LambdaBoundaryFacts::arity_field(params.len()) as u16 | (1 << pos)
    });
    crate::mir::LambdaBoundaryFacts {
        borrowed_text_word,
        consumed_params,
        fresh_result,
    }
}

/// A number or an `any` value: the operand types whose `+ - * / %` and
/// ordering lower to native arithmetic or an `rt_any_*` helper, never a user
/// operator method.
fn is_arith_operand_type(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::ANY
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
}

/// `l op r` whose result is a NEW value: native arithmetic (boxed afresh for
/// an `any` result) or an `rt_any_{add,sub,mul,div,mod}` result, which never
/// returns an operand (`rt_any_add` of a text operand concatenates into a new
/// string, which `rt_float_release_fresh` refuses anyway).
fn is_fresh_arithmetic(e: &HirExpr) -> bool {
    use crate::hir::{BinOp, HirExprKind};
    matches!(
        &e.kind,
        HirExprKind::Binary { op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod, left, right }
            if is_arith_operand_type(left.ty) && is_arith_operand_type(right.ty)
    )
}

/// Every mention of the `any` parameter `p` in `body` is a direct operand of
/// `+ - * / %` or `< > <= >=` whose other operand is a number or `any` (so the
/// op is native arithmetic or an `rt_any_*` helper; none of them keeps an
/// operand). Any other mention -- returned, bound, stored, passed, captured
/// by a nested lambda, compared with `==` -- may let the box outlive the
/// call. Counted against the complete local-use census so a statement shape
/// this walk does not visit can only make the answer `false`.
fn any_param_only_in_arithmetic(body: &HirExpr, p: usize) -> bool {
    use crate::hir::{BinOp, HirExprKind};
    fn operand_mentions(e: &HirExpr, p: usize, safe: &mut usize) {
        match &e.kind {
            HirExprKind::Binary { op, left, right }
                if matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Mod
                        | BinOp::Lt
                        | BinOp::Gt
                        | BinOp::LtEq
                        | BinOp::GtEq
                ) =>
            {
                for (side, other) in [(left, right), (right, left)] {
                    if matches!(side.kind, HirExprKind::Local(q) if q == p) {
                        if is_arith_operand_type(other.ty) {
                            *safe += 1;
                        }
                    } else {
                        operand_mentions(side, p, safe);
                    }
                }
            }
            // A nested lambda capturing `p` keeps the box: never counted.
            HirExprKind::Lambda { .. } => {}
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts_mentions(stmts, p, safe)
            }
            _ => {
                let mut children = Vec::new();
                super::array_move::expr_children(e, &mut children);
                for child in children {
                    operand_mentions(child, p, safe);
                }
            }
        }
    }
    fn stmts_mentions(stmts: &[crate::hir::HirStmt], p: usize, safe: &mut usize) {
        for stmt in stmts {
            for e in super::array_move::stmt_direct_exprs(stmt) {
                operand_mentions(e, p, safe);
            }
            for list in super::array_move::child_stmt_lists(stmt) {
                stmts_mentions(list, p, safe);
            }
        }
    }
    let whole = crate::hir::HirStmt::Expr(body.clone());
    let total = super::array_move::count_mentions_stmt(&whole, p);
    let mut safe = 0;
    operand_mentions(body, p, &mut safe);
    safe == total
}
