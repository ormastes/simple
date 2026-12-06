//! Async/closure expression lowering: Lambda, Yield, GeneratorCreate, FutureCreate, Await, ActorSpawn.

use super::lowering_core::{MirLowerResult, MirLowerer};
use crate::hir::{HirExpr, TypeId};
use crate::mir::instructions::{LambdaParamBinding, MirInst, VReg};

impl<'a> MirLowerer<'a> {
    pub(super) fn lower_lambda_expr(
        &mut self,
        params: &[(String, TypeId)],
        param_local_indices: &[usize],
        body: &HirExpr,
        captures: &[usize],
    ) -> MirLowerResult<VReg> {
        // Save current block
        let original_block = self.with_func(|_, current_block| current_block)?;

        // Create body block and switch to it (like generators/futures)
        let body_block = self.with_func(|func, _| func.new_block())?;
        self.set_current_block(body_block)?;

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
        if params.iter().any(|(_, ty)| *ty != TypeId::ANY) {
            let body_stmts = [crate::hir::HirStmt::Expr(body.clone())];
            let plain_frame = !super::returned_struct_free::has_defer(&body_stmts)
                && !super::returned_struct_free::has_transient_scope_control(&body_stmts);
            let empty_exempt = super::array_move::EscapeExempt::default();
            let empty_exprs = std::collections::HashSet::new();
            for (&param_local, (_, param_ty)) in param_local_indices.iter().zip(params.iter()) {
                if *param_ty == TypeId::ANY || self.struct_param_is_read_only_leaf(&body_stmts, param_local) {
                    continue;
                }
                if let Some((incoming, copy)) = self.copy_param_if_value_type(param_local, *param_ty)? {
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
                        self.lambda_param_copy_frees.push((
                            lambda_depth,
                            super::lowering_core::ParamCopyFree {
                                param: param_local,
                                incoming,
                                copy,
                                ty: *param_ty,
                                inner,
                            },
                        ));
                    }
                }
            }
        }
        let body_reg = self
            .lower_expr(body)
            .and_then(|reg| self.emit_deferred_blocks_from(defer_depth, None).map(|()| reg));
        let exit_free_res = if body_reg.is_ok() {
            self.emit_lambda_param_copy_frees(lambda_depth)
        } else {
            Ok(())
        };
        self.lambda_param_copy_frees.retain(|(d, _)| *d < lambda_depth);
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

        // Load captured variables
        let mut capture_regs = Vec::new();
        for &local_idx in captures.iter() {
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
                    ty: TypeId::I64,
                });
                val_reg
            })?;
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

        self.with_func(|func, current_block| {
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
        })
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

    pub(super) fn lower_actor_spawn_expr(&mut self, body: &HirExpr) -> MirLowerResult<VReg> {
        // Lower the body expression first
        let _body_reg = self.lower_expr(body)?;

        // Create a new block for the actor body
        let body_block = self.with_func(|func, _| func.new_block())?;

        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ActorSpawn { dest, body_block });
            dest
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
