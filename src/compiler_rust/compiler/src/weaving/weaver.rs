//! Weaving execution logic for inserting advice calls into MIR.

use super::diagnostics::{DiagnosticLevel, WeavingDiagnostic};
use super::matcher::Weaver;
use super::types::*;
use crate::mir::{BlockId, CallTarget, MirBlock, MirFunction, MirInst, Terminator, VReg};
use crate::security::SecurityAdviceStep;
use std::collections::HashMap;

impl Weaver {
    /// Weave advice into a MIR function.
    pub fn weave_function(&self, function: &mut MirFunction) -> WeavingResult {
        self.weave_function_with_result_info(function, false)
    }

    /// Weave advice into a MIR function, specifying whether the target returns a `Result`.
    pub fn weave_function_with_result_info(
        &self,
        function: &mut MirFunction,
        target_returns_result: bool,
    ) -> WeavingResult {
        if !self.config.enabled {
            return WeavingResult::default();
        }

        let join_points = self.detect_join_points(function);
        let mut result = WeavingResult::default();

        // Track which advice rules were used
        let mut used_advice_rules: std::collections::HashSet<String> = std::collections::HashSet::new();

        // Group join points by block for efficient insertion
        let mut insertions: HashMap<BlockId, Vec<(usize, JoinPointKind, Vec<MatchedAdvice>)>> = HashMap::new();

        for join_point in join_points {
            let (advices, diagnostics) = self.match_advice(&join_point);

            // Collect diagnostics
            for diagnostic in diagnostics {
                result.add_diagnostic(diagnostic);
            }

            if !advices.is_empty() {
                result.join_points_woven += 1;
                result.advices_inserted += advices.len();

                // Record for debugging
                for advice in &advices {
                    result
                        .advice_calls
                        .push((join_point.kind.clone(), advice.advice_function.clone()));

                    // Track used advice rules
                    used_advice_rules.insert(advice.advice_function.clone());
                }

                // Group by block
                insertions.entry(join_point.block_id).or_default().push((
                    join_point.instruction_index,
                    join_point.kind,
                    advices,
                ));
            }
        }

        // Check for unused advice rules
        for rule in self.config.all_advices() {
            if !used_advice_rules.contains(&rule.advice_function) {
                result.add_diagnostic(
                    WeavingDiagnostic::warning(format!(
                        "Advice '{}' was never applied (predicate may be too specific or never matches)",
                        rule.advice_function
                    ))
                    .with_predicate(rule.predicate_text.clone())
                    .with_location(function.name.clone()),
                );
            }
        }

        // Add informational diagnostic about weaving summary
        if result.join_points_woven > 0 {
            result.add_diagnostic(
                WeavingDiagnostic::info(format!(
                    "Woven {} advice calls at {} join points",
                    result.advices_inserted, result.join_points_woven
                ))
                .with_location(function.name.clone()),
            );
        }

        // Insert advice calls into blocks
        // Process blocks in reverse order of instruction indices to avoid offset issues
        for (block_id, mut block_insertions) in insertions {
            // Sort by instruction index in descending order
            block_insertions.sort_by(|a, b| b.0.cmp(&a.0));

            if let Some(block_index) = function.blocks.iter().position(|b| b.id == block_id) {
                for (instruction_index, join_point_kind, advices) in block_insertions {
                    self.insert_advice_calls(
                        function,
                        block_index,
                        instruction_index,
                        &join_point_kind,
                        &advices,
                        target_returns_result,
                    );
                }
            }
        }

        result
    }

    /// Create a MIR instruction for calling an advice function.
    fn create_advice_call(&self, advice_function: &str, args: Vec<VReg>) -> MirInst {
        MirInst::Call {
            dest: None,                                          // Advice functions don't return values (for now)
            target: CallTarget::Io(advice_function.to_string()), // Use Io effect by default
            args,
        }
    }

    fn create_security_advice_insts(&self, function: &mut MirFunction, step: &SecurityAdviceStep) -> Vec<MirInst> {
        let (name, ids): (&str, Vec<u64>) = match step {
            SecurityAdviceStep::EnterGate { gate_id, .. } => ("rt_security_enter_gate", vec![*gate_id]),
            SecurityAdviceStep::RequirePolicy { policy_id, .. } => ("rt_security_require_policy", vec![*policy_id]),
            SecurityAdviceStep::EnterSandbox { sandbox_id, .. } => ("rt_security_enter_sandbox", vec![*sandbox_id]),
            SecurityAdviceStep::AuditStart { gate_id, audit_id, .. } => {
                ("rt_security_audit_start", vec![*gate_id, *audit_id])
            }
            SecurityAdviceStep::Proceed => return Vec::new(),
            SecurityAdviceStep::AuditSuccess { gate_id, .. } => ("rt_security_audit_success", vec![*gate_id]),
            SecurityAdviceStep::AuditFailure { gate_id, .. } => ("rt_security_audit_failure", vec![*gate_id]),
            SecurityAdviceStep::ExitSandbox { sandbox_id } => ("rt_security_exit_sandbox", vec![*sandbox_id]),
            SecurityAdviceStep::ExitGate { gate_id } => ("rt_security_exit_gate", vec![*gate_id]),
        };
        let mut insts = Vec::new();
        let mut args = Vec::new();
        for id in ids {
            let dest = function.new_vreg();
            insts.push(MirInst::ConstInt { dest, value: id as i64 });
            args.push(dest);
        }
        insts.push(self.create_advice_call(name, args));
        insts
    }

    /// Insert advice calls into a block at a specific instruction index.
    /// Returns the number of instructions inserted.
    fn insert_advice_calls(
        &self,
        function: &mut MirFunction,
        block_index: usize,
        instruction_index: usize,
        join_point_kind: &JoinPointKind,
        advices: &[MatchedAdvice],
        target_returns_result: bool,
    ) -> usize {
        let mut inserted = 0;
        let mut cur_block_idx = block_index;
        let mut cur_insert_idx = instruction_index;

        // Separate advices by form
        let before_advices: Vec<_> = advices.iter().filter(|a| a.form == AdviceForm::Before).collect();
        let after_success_advices: Vec<_> = advices.iter().filter(|a| a.form == AdviceForm::AfterSuccess).collect();
        let after_error_advices: Vec<_> = advices.iter().filter(|a| a.form == AdviceForm::AfterError).collect();

        // Insert Before advices before the join point instruction.
        // If a Before advice returns `Result` (or `Any`), check whether it
        // returned `Result::Err` using the runtime ABI (`enum_id = 2`,
        // `hash_variant_discriminant("Err")`). On `Err`, short-circuit by
        // returning the `Err` value (for `Result`-returning targets) or
        // panicking (for non-`Result` targets).
        for advice in before_advices.iter() {
            if self.config.result_returning_advices.contains(&advice.advice_function) {
                let res_reg = function.new_vreg();
                let enum_id_reg = function.new_vreg();
                let err_disc_reg = function.new_vreg();
                let is_err_reg = function.new_vreg();
                let err_disc = simple_runtime::value::hash_variant_discriminant("Err") as i64;
                let msg_reg = if target_returns_result {
                    None
                } else {
                    Some(function.new_vreg())
                };

                let deny_block_id = function.new_block();
                let cont_block_id = function.new_block();

                let (tail_insts, orig_term) = {
                    let cur_block = &mut function.blocks[cur_block_idx];
                    let tail = cur_block.instructions.split_off(cur_insert_idx);
                    cur_block.instructions.push(MirInst::Call {
                        dest: Some(res_reg),
                        target: CallTarget::Io(advice.advice_function.clone()),
                        args: Vec::new(),
                    });
                    cur_block.instructions.push(MirInst::ConstInt {
                        dest: enum_id_reg,
                        value: 2,
                    });
                    cur_block.instructions.push(MirInst::ConstInt {
                        dest: err_disc_reg,
                        value: err_disc,
                    });
                    cur_block.instructions.push(MirInst::Call {
                        dest: Some(is_err_reg),
                        target: CallTarget::from_name("rt_enum_check_variant"),
                        args: vec![res_reg, enum_id_reg, err_disc_reg],
                    });
                    let old_term = std::mem::replace(
                        &mut cur_block.terminator,
                        Terminator::Branch {
                            cond: is_err_reg,
                            then_block: deny_block_id,
                            else_block: cont_block_id,
                        },
                    );
                    (tail, old_term)
                };

                if let Some(deny_idx) = function.blocks.iter().position(|b| b.id == deny_block_id) {
                    let deny_block = &mut function.blocks[deny_idx];
                    if target_returns_result {
                        deny_block.terminator = Terminator::Return(Some(res_reg));
                    } else {
                        let m_reg = msg_reg.expect("msg_reg allocated for non-Result target");
                        deny_block.instructions.push(MirInst::ConstString {
                            dest: m_reg,
                            value: format!("before advice '{}' denied call to '{}'", advice.advice_function, function.name),
                        });
                        deny_block.instructions.push(MirInst::Call {
                            dest: None,
                            target: CallTarget::from_name("rt_panic"),
                            args: vec![m_reg],
                        });
                        deny_block.terminator = Terminator::Unreachable;
                    }
                }

                let cont_block_idx = function
                    .blocks
                    .iter()
                    .position(|b| b.id == cont_block_id)
                    .expect("cont_block exists");
                {
                    let cont_block = &mut function.blocks[cont_block_idx];
                    cont_block.instructions = tail_insts;
                    cont_block.terminator = orig_term;
                }

                cur_block_idx = cont_block_idx;
                cur_insert_idx = 0;
                inserted += 1;
            } else {
                let call_inst = self.create_advice_call(&advice.advice_function, Vec::new());
                function.blocks[cur_block_idx]
                    .instructions
                    .insert(cur_insert_idx, call_inst);
                cur_insert_idx += 1;
                inserted += 1;
            }
        }

        // Remaining after/around insertions operate on the continuation block
        // at `cur_insert_idx` (note: after a split, instructions that were
        // originally after `instruction_index` start at index 0 in `cur_block_idx`).
        let block_index = cur_block_idx;
        let instruction_index = cur_insert_idx;
        let inserted_in_cur = if cur_block_idx == block_index && cur_insert_idx >= inserted {
            inserted
        } else {
            0
        };

        // Insert AfterSuccess advices after the join point instruction
        // For execution join points (index 0 with no actual instruction),
        // insert at the current end of the block
        let after_index = if instruction_index == 0 && function.blocks[block_index].instructions.is_empty() {
            0
        } else if cur_block_idx != block_index {
            // Unreachable branch kept for clarity
            cur_insert_idx + 1
        } else if function.blocks[block_index].instructions.len() <= cur_insert_idx {
            // Execution join point - append after all before advices
            cur_insert_idx
        } else {
            // Regular join point - insert after the actual instruction
            let _ = inserted_in_cur;
            cur_insert_idx + 1
        };

        for (i, advice) in after_success_advices.iter().enumerate() {
            let call_inst = self.create_advice_call(&advice.advice_function, Vec::new());
            function.blocks[block_index]
                .instructions
                .insert(after_index + i, call_inst);
            inserted += 1;
        }

        // Insert AfterError advices at error handling points
        // For error join points (ResultErr, TryUnwrap), insert immediately after
        if !after_error_advices.is_empty() {
            let error_index = if instruction_index == 0 && function.blocks[block_index].instructions.len() <= inserted {
                // Execution join point - append after all other advices
                instruction_index + inserted
            } else {
                // Error join point - insert after the error instruction
                instruction_index + inserted + 1
            };

            for (i, advice) in after_error_advices.iter().enumerate() {
                let call_inst = self.create_advice_call(&advice.advice_function, Vec::new());
                function.blocks[block_index]
                    .instructions
                    .insert(error_index + i, call_inst);
                inserted += 1;
            }
        }

        // Handle Around advices
        // Note: Around advice uses the runtime proceed mechanism (rt_aop_invoke_around)
        // True compile-time around would require extracting the join point into a continuation,
        // which needs complex MIR transformations. For now, we document this limitation.
        let around_advices: Vec<_> = advices.iter().filter(|a| a.form == AdviceForm::Around).collect();

        if !around_advices.is_empty() {
            for advice in around_advices {
                let Some(plan) = &advice.security_plan else {
                    continue;
                };
                let is_error_join_point = matches!(join_point_kind, JoinPointKind::Error { .. });
                let security_insert_index = if is_error_join_point {
                    if instruction_index == 0 && function.blocks[block_index].instructions.len() <= inserted {
                        instruction_index + inserted
                    } else {
                        instruction_index + inserted + 1
                    }
                } else {
                    instruction_index + inserted
                };
                let mut offset = 0;
                for step in &plan.steps {
                    let should_materialize = if is_error_join_point {
                        matches!(
                            step,
                            SecurityAdviceStep::AuditFailure { .. }
                                | SecurityAdviceStep::ExitSandbox { .. }
                                | SecurityAdviceStep::ExitGate { .. }
                        )
                    } else {
                        !matches!(step, SecurityAdviceStep::AuditFailure { .. })
                    };
                    if !should_materialize {
                        continue;
                    }
                    let insts = self.create_security_advice_insts(function, step);
                    for inst in insts {
                        let insert_at =
                            (security_insert_index + offset).min(function.blocks[block_index].instructions.len());
                        function.blocks[block_index].instructions.insert(insert_at, inst);
                        offset += 1;
                    }
                }
                inserted += offset;
            }

            // Around advice requires wrapping the join point in a continuation
            // This is complex and requires MIR function extraction/closure creation
            // For now, around advice only works via the interpreter's runtime support
            //
            // Future implementation would:
            // 1. Extract instructions from join point to a new internal function (continuation)
            // 2. Insert call to rt_aop_invoke_around with:
            //    - target: pointer to continuation function
            //    - advices: array of advice function pointers
            //    - advice_len: number of advices
            //    - argc/argv: original function arguments
            // 3. Replace join point with the invoke_around call
            //
            // Limitation documented in doc/status/aop_implementation_status.md
        }

        inserted
    }
}
