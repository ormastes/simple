use std::collections::HashMap;

use crate::mir::{BlockId, CallTarget, LocalKind, MirBlock, MirFunction, MirInst, MirModule, Terminator, VReg};

pub fn inline_small_pure_functions(mir: &MirModule, functions: Vec<MirFunction>) -> Vec<MirFunction> {
    let mut functions = inline_in_pool(functions);
    devirtualize_closure_calls(&mut functions);
    let mut functions = inline_in_pool(functions);
    release_answered_boxes_after_use(&mut functions);
    release_direct_lambda_call_boxes(&mut functions);
    let mut functions = inline_outlined_lambda_calls(&mir.type_registry, functions);
    eliminate_dead_closures(&mut functions);
    functions
}

fn inline_in_pool(functions: Vec<MirFunction>) -> Vec<MirFunction> {
    // Build a name→index map for candidate callees; no body clones yet.
    let candidate_indices: HashMap<String, usize> = functions
        .iter()
        .enumerate()
        .filter(|(_, f)| is_inline_candidate(f))
        .map(|(idx, f)| (f.name.clone(), idx))
        .collect();

    // Wrap every function in an Option so we can take() a caller out while
    // still borrowing callees by index from the same pool.
    let mut pool: Vec<Option<MirFunction>> = functions.into_iter().map(Some).collect();

    for i in 0..pool.len() {
        // Quick scan: does this caller reference any inline candidate at all?
        let has_candidate = pool[i].as_ref().map_or(false, |f| {
            f.blocks.iter().any(|b| {
                b.instructions.iter().any(|inst| {
                    if let MirInst::Call { target, .. } = inst {
                        candidate_indices.contains_key(target.name())
                    } else {
                        false
                    }
                })
            })
        });
        if !has_candidate {
            continue;
        }

        // Take caller out of the pool so we can mutate it while borrowing
        // callees from other pool slots.
        let mut caller = pool[i].take().unwrap();
        inline_in_function_indexed(&mut caller, &pool, &candidate_indices);
        pool[i] = Some(caller);
    }

    pool.into_iter().map(|opt| opt.unwrap()).collect()
}

/// Shared SSA/slot binding tracker for `ClosureCreate` provenance within one `MirFunction`.
struct ClosureBindings {
    /// `(block_id, inst_idx, func_name, captures)` per `ClosureCreate` dest VReg.
    creates: HashMap<VReg, (BlockId, usize, String, Vec<VReg>)>,
    vreg_copy: HashMap<VReg, VReg>,
    vreg_load_slot: HashMap<VReg, usize>,
    addr_slot: HashMap<VReg, usize>,
    slot_store_vals: HashMap<usize, Vec<VReg>>,
    bad_slots: std::collections::HashSet<usize>,
    vreg_defs: HashMap<VReg, usize>,
}

impl ClosureBindings {
    fn collect(func: &MirFunction) -> Self {
        let mut creates = HashMap::new();
        let mut vreg_copy = HashMap::new();
        let mut vreg_load_slot = HashMap::new();
        let mut addr_slot = HashMap::new();
        let mut slot_store_vals: HashMap<usize, Vec<VReg>> = HashMap::new();
        let mut bad_slots = std::collections::HashSet::new();
        let mut vreg_defs = HashMap::new();

        for block in &func.blocks {
            for (inst_idx, inst) in block.instructions.iter().enumerate() {
                if let Some(d) = inst.dest() {
                    *vreg_defs.entry(d).or_insert(0) += 1;
                }
                match inst {
                    MirInst::ClosureCreate {
                        dest,
                        func_name,
                        captures,
                        ..
                    } => {
                        creates.insert(*dest, (block.id, inst_idx, func_name.clone(), captures.clone()));
                    }
                    MirInst::Copy { dest, src } => {
                        vreg_copy.insert(*dest, *src);
                    }
                    MirInst::LocalAddr { dest, local_index } => {
                        addr_slot.insert(*dest, *local_index);
                    }
                    MirInst::Store { addr, value, .. } => {
                        if let Some(&slot) = addr_slot.get(addr) {
                            slot_store_vals.entry(slot).or_default().push(*value);
                        }
                    }
                    MirInst::Load { dest, addr, .. } => {
                        if let Some(&slot) = addr_slot.get(addr) {
                            vreg_load_slot.insert(*dest, slot);
                        }
                    }
                    _ => {}
                }
            }
        }
        for block in &func.blocks {
            for inst in &block.instructions {
                match inst {
                    MirInst::Load { .. } | MirInst::Store { .. } | MirInst::LocalAddr { .. } => {}
                    _ => {
                        for u in inst.uses() {
                            if let Some(&slot) = addr_slot.get(&u) {
                                bad_slots.insert(slot);
                            }
                        }
                    }
                }
            }
            for u in block.terminator.uses() {
                if let Some(&slot) = addr_slot.get(&u) {
                    bad_slots.insert(slot);
                }
            }
        }
        for (slot, vals) in &slot_store_vals {
            if vals.len() != 1 {
                bad_slots.insert(*slot);
            }
        }

        Self {
            creates,
            vreg_copy,
            vreg_load_slot,
            addr_slot,
            slot_store_vals,
            bad_slots,
            vreg_defs,
        }
    }

    fn resolve(&self, start: VReg) -> Option<&(BlockId, usize, String, Vec<VReg>)> {
        let mut cur = start;
        for _ in 0..16 {
            if self.vreg_defs.get(&cur).copied().unwrap_or(0) > 1 {
                return None;
            }
            if let Some(info) = self.creates.get(&cur) {
                return Some(info);
            }
            if let Some(&src) = self.vreg_copy.get(&cur) {
                cur = src;
                continue;
            }
            if let Some(&slot) = self.vreg_load_slot.get(&cur) {
                if self.bad_slots.contains(&slot) {
                    return None;
                }
                if let Some(vals) = self.slot_store_vals.get(&slot) {
                    if vals.len() == 1 {
                        cur = vals[0];
                        continue;
                    }
                }
            }
            return None;
        }
        None
    }
}

/// Rewrite `MirInst::IndirectCall` to direct `MirInst::Call` when the callee VReg
/// resolves unambiguously to a single `MirInst::ClosureCreate` in the same function
/// (through `Copy` or single-store non-escaped local slots).
fn devirtualize_closure_calls(functions: &mut [MirFunction]) {
    #[derive(Clone)]
    struct LambdaSig {
        params: Vec<crate::hir::TypeId>,
        return_type: crate::hir::TypeId,
    }
    let lambda_sigs: HashMap<String, LambdaSig> = functions
        .iter()
        .filter(|f| !f.blocks.is_empty() && crate::codegen::closure_boxed_entry::is_outlined_lambda(f))
        .map(|f| {
            (
                f.name.clone(),
                LambdaSig {
                    params: f.params.iter().map(|p| p.ty).collect(),
                    return_type: f.return_type,
                },
            )
        })
        .collect();
    if lambda_sigs.is_empty() {
        return;
    }

    for func in functions.iter_mut() {
        let bindings = ClosureBindings::collect(func);

        let is_signed_or_int = |ty: crate::hir::TypeId| {
            matches!(
                ty,
                crate::hir::TypeId::I8
                    | crate::hir::TypeId::I16
                    | crate::hir::TypeId::I32
                    | crate::hir::TypeId::I64
                    | crate::hir::TypeId::U8
                    | crate::hir::TypeId::U16
                    | crate::hir::TypeId::U32
            )
        };

        // Pre-plan rewrites per block so we don't call func.new_vreg() while borrowing func.blocks.
        #[derive(Clone)]
        struct RewriteSite {
            block_idx: usize,
            inst_idx: usize,
            func_name: String,
            dest: Option<VReg>,
            callee: VReg,
            args: Vec<VReg>,
            box_arg_flags: Vec<bool>,
            unbox_ret: bool,
        }
        let mut sites = Vec::new();
        for (block_idx, block) in func.blocks.iter().enumerate() {
            for (inst_idx, inst) in block.instructions.iter().enumerate() {
                let MirInst::IndirectCall {
                    dest,
                    callee,
                    param_types,
                    return_type,
                    args,
                    ..
                } = inst
                else {
                    continue;
                };
                let Some((_, _, func_name, _)) = bindings.resolve(*callee) else {
                    continue;
                };
                let Some(sig) = lambda_sigs.get(func_name) else {
                    continue;
                };
                if sig.params.len() != 1 + args.len() {
                    continue;
                }
                let mut box_arg_flags = Vec::with_capacity(args.len());
                let mut compatible = true;
                for (i, &target_ty) in sig.params[1..].iter().enumerate() {
                    let caller_ty = param_types.get(i).copied().unwrap_or(crate::hir::TypeId::ANY);
                    if caller_ty == target_ty {
                        box_arg_flags.push(false);
                    } else if target_ty == crate::hir::TypeId::ANY && is_signed_or_int(caller_ty) {
                        box_arg_flags.push(true);
                    } else {
                        compatible = false;
                        break;
                    }
                }
                if !compatible {
                    continue;
                }
                let unbox_ret = if dest.is_none() || *return_type == sig.return_type || *return_type == crate::hir::TypeId::VOID {
                    false
                } else if sig.return_type == crate::hir::TypeId::ANY && *return_type == crate::hir::TypeId::I64 {
                    true
                } else {
                    continue;
                };
                sites.push(RewriteSite {
                    block_idx,
                    inst_idx,
                    func_name: func_name.clone(),
                    dest: *dest,
                    callee: *callee,
                    args: args.clone(),
                    box_arg_flags,
                    unbox_ret,
                });
            }
        }

        // Apply in reverse order per block so inst_idx remains valid.
        for site in sites.into_iter().rev() {
            let mut extra = Vec::new();
            let mut call_args = Vec::with_capacity(1 + site.args.len());
            call_args.push(site.callee);
            for (arg, need_box) in site.args.into_iter().zip(site.box_arg_flags.into_iter()) {
                if need_box {
                    let boxed = func.new_vreg();
                    extra.push(MirInst::BoxInt {
                        dest: boxed,
                        value: arg,
                    });
                    call_args.push(boxed);
                } else {
                    call_args.push(arg);
                }
            }
            if site.unbox_ret {
                let raw_ret = func.new_vreg();
                extra.push(MirInst::Call {
                    dest: Some(raw_ret),
                    target: CallTarget::from_name(&site.func_name),
                    args: call_args,
                });
                if let Some(orig_dest) = site.dest {
                    extra.push(MirInst::UnboxInt {
                        dest: orig_dest,
                        value: raw_ret,
                    });
                }
            } else {
                extra.push(MirInst::Call {
                    dest: site.dest,
                    target: CallTarget::from_name(&site.func_name),
                    args: call_args,
                });
            }
            let insts = &mut func.blocks[site.block_idx].instructions;
            insts.splice(site.inst_idx..=site.inst_idx, extra);
        }
    }
}

fn is_inline_candidate(func: &MirFunction) -> bool {
    if func.blocks.is_empty()
        || func.name == "main"
        || func.name.starts_with("rt_")
        || func.generator_states.is_some()
        || func.async_states.is_some()
        || crate::codegen::closure_boxed_entry::is_outlined_lambda(func)
    {
        return false;
    }
    let inst_count: usize = func.blocks.iter().map(|b| b.instructions.len()).sum();
    func.blocks.len() <= 8
        && inst_count <= 48
        && !has_back_edge(func)
        && func.blocks.iter().all(|b| {
            b.instructions.iter().all(is_supported_inline_inst) && is_supported_inline_terminator(&b.terminator)
        })
}

fn has_back_edge(func: &MirFunction) -> bool {
    let block_order: HashMap<BlockId, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(idx, block)| (block.id, idx))
        .collect();
    func.blocks.iter().any(|block| {
        let Some(from) = block_order.get(&block.id).copied() else {
            return false;
        };
        block
            .terminator
            .successors()
            .into_iter()
            .any(|successor| block_order.get(&successor).is_some_and(|to| *to <= from))
    })
}

fn is_supported_inline_inst(inst: &MirInst) -> bool {
    matches!(
        inst,
        MirInst::ConstInt { .. }
            | MirInst::ConstFloat { .. }
            | MirInst::ConstBool { .. }
            | MirInst::Copy { .. }
            | MirInst::BinOp { .. }
            | MirInst::UnaryOp { .. }
            | MirInst::Cast { .. }
            | MirInst::BoxInt { .. }
            | MirInst::UnboxInt { .. }
            | MirInst::Call { .. }
            | MirInst::IndirectCall { .. }
            | MirInst::MethodCallStatic { .. }
            | MirInst::LocalAddr { .. }
            | MirInst::Load { .. }
            | MirInst::Store { .. }
            | MirInst::Drop { .. }
            | MirInst::EndScope { .. }
    )
}

fn is_supported_inline_terminator(term: &Terminator) -> bool {
    matches!(
        term,
        Terminator::Return(_) | Terminator::Jump(_) | Terminator::Branch { .. }
    )
}

fn inline_in_function_indexed(
    caller: &mut MirFunction,
    pool: &[Option<MirFunction>],
    candidate_indices: &HashMap<String, usize>,
) {
    // Circuit breaker against runaway transitive inlining. `inline_call`
    // appends the callee's blocks (plus a continuation) to the caller, so the
    // `index < caller.blocks.len()` walk below also visits freshly-inlined
    // bodies and keeps inlining their calls. For densely interconnected small
    // pure functions (e.g. the Hindley-Milner helpers in
    // `10.frontend/core/type_inference.spl`, where unify_lookup → unify_is_bound,
    // type_subst_apply → unify_lookup, … all qualify) this cascades into
    // multiplicative MIR growth and made that file exceed the per-file compile
    // timeout (>300s) despite checking in <0.1s. Inlining is a pure
    // optimization — any call left un-inlined stays a correct `Call` — so we
    // simply stop once a caller has grown past these bounds.
    const MAX_CALLER_BLOCKS: usize = 512;
    const MAX_INLINES: usize = 256;
    let mut inlines_done = 0usize;
    let mut index = 0;
    while index < caller.blocks.len() {
        if inlines_done >= MAX_INLINES || caller.blocks.len() > MAX_CALLER_BLOCKS {
            break;
        }
        let Some((call_pos, dest, target, args)) = tail_call_in_block(&caller.blocks[index]) else {
            index += 1;
            continue;
        };
        let Some(&callee_idx) = candidate_indices.get(target.name()) else {
            index += 1;
            continue;
        };
        // Borrow callee by reference — no clone unless we actually inline.
        let Some(callee) = pool[callee_idx].as_ref() else {
            index += 1;
            continue;
        };
        if callee.name == caller.name || callee.params.len() != args.len() {
            index += 1;
            continue;
        }
        // Clone happens here, at the actual inline site.
        let callee = callee.clone();
        inline_call(caller, index, call_pos, dest, args, &callee);
        inlines_done += 1;
        index += 1;
    }
}

fn tail_call_in_block(block: &MirBlock) -> Option<(usize, Option<VReg>, &CallTarget, Vec<VReg>)> {
    block
        .instructions
        .iter()
        .enumerate()
        .rev()
        .find_map(|(idx, inst)| match inst {
            MirInst::Call { dest, target, args } => Some((idx, *dest, target, args.clone())),
            _ => None,
        })
}

fn collect_mutated_params(callee: &MirFunction) -> std::collections::HashSet<usize> {
    // Any parameter whose slot is written (via `Store`) or whose address
    // escapes (used by anything other than `Load`) cannot have its loads
    // forwarded to the entry call argument: doing so discards writes made to
    // the parameter inside the callee (e.g., `mut` array/dict writeback's
    // `current != incoming` check saw `incoming != incoming`).
    let mut param_addr_slots: HashMap<VReg, usize> = HashMap::new();
    for block in &callee.blocks {
        for inst in &block.instructions {
            if let MirInst::LocalAddr { dest, local_index } = inst {
                if *local_index < callee.params.len() {
                    param_addr_slots.insert(*dest, *local_index);
                }
            }
        }
    }
    let mut mutated_params = std::collections::HashSet::new();
    if !param_addr_slots.is_empty() {
        for block in &callee.blocks {
            for inst in &block.instructions {
                match inst {
                    MirInst::Load { .. } | MirInst::LocalAddr { .. } => {}
                    _ => {
                        for u in inst.uses() {
                            if let Some(&param_idx) = param_addr_slots.get(&u) {
                                mutated_params.insert(param_idx);
                            }
                        }
                    }
                }
            }
            for u in block.terminator.uses() {
                if let Some(&param_idx) = param_addr_slots.get(&u) {
                    mutated_params.insert(param_idx);
                }
            }
        }
    }
    mutated_params
}

fn inline_call(
    caller: &mut MirFunction,
    block_index: usize,
    call_pos: usize,
    call_dest: Option<VReg>,
    call_args: Vec<VReg>,
    callee: &MirFunction,
) {
    let original_terminator = caller.blocks[block_index].terminator.clone();
    let continuation_instructions = caller.blocks[block_index].instructions[call_pos + 1..].to_vec();
    let continuation = caller.new_block();
    caller.block_mut(continuation).unwrap().instructions = continuation_instructions;
    caller.block_mut(continuation).unwrap().terminator = original_terminator;

    let mut local_map = HashMap::new();
    for (idx, local) in callee.params.iter().chain(callee.locals.iter()).enumerate() {
        let new_index = caller.params.len() + caller.locals.len();
        let mut cloned = local.clone();
        cloned.kind = LocalKind::Local;
        caller.locals.push(cloned);
        local_map.insert(idx, new_index);
    }

    let mut block_map = HashMap::new();
    for block in &callee.blocks {
        block_map.insert(block.id, caller.new_block());
    }

    // Blocks the callee can actually reach. MIR lowering leaves an unreachable
    // block after an explicit `return`, and its implicit return carries a
    // stale value of any type; letting it define `call_dest` re-typed a float
    // result as that value (a compared `g() != 1.0` then read integer bits).
    let mut reachable = std::collections::HashSet::from([callee.entry_block]);
    let mut pending = vec![callee.entry_block];
    while let Some(id) = pending.pop() {
        let Some(block) = callee.blocks.iter().find(|block| block.id == id) else {
            continue;
        };
        for successor in block.terminator.successors() {
            if reachable.insert(successor) {
                pending.push(successor);
            }
        }
    }

    let mutated_params = collect_mutated_params(callee);

    let mut vreg_map = HashMap::new();
    for block in &callee.blocks {
        let new_block = block_map[&block.id];
        let mut instructions = Vec::new();
        if block.id == callee.entry_block {
            for (idx, arg) in call_args.iter().copied().enumerate() {
                let addr = caller.new_vreg();
                instructions.push(MirInst::LocalAddr {
                    dest: addr,
                    local_index: local_map[&idx],
                });
                instructions.push(MirInst::Store {
                    addr,
                    value: arg,
                    ty: callee.params[idx].ty,
                });
            }
        }
        remap_instructions(
            caller,
            &block.instructions,
            &mut instructions,
            &mut vreg_map,
            &local_map,
            &call_args,
            &callee.params,
            &mutated_params,
        );
        let terminator = remap_terminator(
            caller,
            &mut instructions,
            &block.terminator,
            &mut vreg_map,
            &block_map,
            call_dest.filter(|_| reachable.contains(&block.id)),
            continuation,
        );
        let target = caller.block_mut(new_block).unwrap();
        target.instructions = instructions;
        target.terminator = terminator;
    }

    let entry = block_map[&callee.entry_block];
    let block = &mut caller.blocks[block_index];
    block.instructions.truncate(call_pos);
    block.terminator = Terminator::Jump(entry);
}

fn remap_instructions(
    caller: &mut MirFunction,
    source: &[MirInst],
    out: &mut Vec<MirInst>,
    vreg_map: &mut HashMap<VReg, VReg>,
    local_map: &HashMap<usize, usize>,
    call_args: &[VReg],
    callee_params: &[crate::mir::MirLocal],
    mutated_params: &std::collections::HashSet<usize>,
) {
    let mut index = 0;
    while index < source.len() {
        if let Some(inst) = remap_param_load(caller, source, index, vreg_map, call_args, callee_params, mutated_params)
        {
            out.push(inst);
            index += 2;
            continue;
        }
        out.push(remap_inst(caller, &source[index], vreg_map, local_map));
        index += 1;
    }
}

fn remap_param_load(
    caller: &mut MirFunction,
    source: &[MirInst],
    index: usize,
    vreg_map: &mut HashMap<VReg, VReg>,
    call_args: &[VReg],
    callee_params: &[crate::mir::MirLocal],
    mutated_params: &std::collections::HashSet<usize>,
) -> Option<MirInst> {
    let MirInst::LocalAddr {
        dest: addr,
        local_index,
    } = source.get(index)?
    else {
        return None;
    };
    if mutated_params.contains(local_index) {
        return None;
    }
    let Some(arg) = call_args.get(*local_index).copied() else {
        return None;
    };
    // A narrow signed or float parameter must be read back from its slot:
    // the entry `Store` converts the argument to its declared width. Forwarding
    // the caller vreg directly made it cross into the inlined blocks as an
    // i64-coerced Variable (f64 bits), which a later float->int `Cast` read as
    // an integer: `floor(-0.41)` gave -1610612736 and bitmap text_bg glyphs
    // lost most of their coverage under the JIT.
    // doc/08_tracking/bug/jit_inlined_float_param_cast_reads_f64_bits_as_int_2026-10-05.md
    // Forwarding an i64 caller argument also loses an i8/i16/i32 or
    // u8/u16/u32/u64 parameter's declared width/signedness, so ops such as
    // unary negation, bitwise not, and shifts stop honoring the parameter type.
    if callee_params.get(*local_index).is_some_and(|param| {
        matches!(
            param.ty,
            crate::hir::TypeId::I8
                | crate::hir::TypeId::I16
                | crate::hir::TypeId::I32
                | crate::hir::TypeId::U8
                | crate::hir::TypeId::U16
                | crate::hir::TypeId::U32
                | crate::hir::TypeId::U64
                | crate::hir::TypeId::F32
                | crate::hir::TypeId::F64
        )
    }) {
        return None;
    }
    let MirInst::Load {
        dest, addr: load_addr, ..
    } = source.get(index + 1)?
    else {
        return None;
    };
    if load_addr != addr {
        return None;
    }
    Some(MirInst::Copy {
        dest: remap_vreg(caller, *dest, vreg_map),
        src: arg,
    })
}

fn remap_inst(
    caller: &mut MirFunction,
    inst: &MirInst,
    vreg_map: &mut HashMap<VReg, VReg>,
    local_map: &HashMap<usize, usize>,
) -> MirInst {
    match inst {
        MirInst::ConstInt { dest, value } => MirInst::ConstInt {
            dest: remap_vreg(caller, *dest, vreg_map),
            value: *value,
        },
        MirInst::ConstFloat { dest, value } => MirInst::ConstFloat {
            dest: remap_vreg(caller, *dest, vreg_map),
            value: *value,
        },
        MirInst::ConstBool { dest, value } => MirInst::ConstBool {
            dest: remap_vreg(caller, *dest, vreg_map),
            value: *value,
        },
        MirInst::Copy { dest, src } => MirInst::Copy {
            dest: remap_vreg(caller, *dest, vreg_map),
            src: remap_vreg(caller, *src, vreg_map),
        },
        MirInst::BinOp { dest, op, left, right } => MirInst::BinOp {
            dest: remap_vreg(caller, *dest, vreg_map),
            op: *op,
            left: remap_vreg(caller, *left, vreg_map),
            right: remap_vreg(caller, *right, vreg_map),
        },
        MirInst::UnaryOp { dest, op, operand } => MirInst::UnaryOp {
            dest: remap_vreg(caller, *dest, vreg_map),
            op: *op,
            operand: remap_vreg(caller, *operand, vreg_map),
        },
        MirInst::Cast {
            dest,
            source,
            from_ty,
            to_ty,
        } => MirInst::Cast {
            dest: remap_vreg(caller, *dest, vreg_map),
            source: remap_vreg(caller, *source, vreg_map),
            from_ty: *from_ty,
            to_ty: *to_ty,
        },
        MirInst::BoxInt { dest, value } => MirInst::BoxInt {
            dest: remap_vreg(caller, *dest, vreg_map),
            value: remap_vreg(caller, *value, vreg_map),
        },
        MirInst::UnboxInt { dest, value } => MirInst::UnboxInt {
            dest: remap_vreg(caller, *dest, vreg_map),
            value: remap_vreg(caller, *value, vreg_map),
        },
        MirInst::Call { dest, target, args } => MirInst::Call {
            dest: dest.map(|v| remap_vreg(caller, v, vreg_map)),
            target: target.clone(),
            args: args.iter().map(|v| remap_vreg(caller, *v, vreg_map)).collect(),
        },
        MirInst::IndirectCall {
            dest,
            callee,
            param_types,
            return_type,
            args,
            effect,
            signature_declared,
        } => MirInst::IndirectCall {
            dest: dest.map(|v| remap_vreg(caller, v, vreg_map)),
            callee: remap_vreg(caller, *callee, vreg_map),
            param_types: param_types.clone(),
            return_type: *return_type,
            args: args.iter().map(|v| remap_vreg(caller, *v, vreg_map)).collect(),
            effect: *effect,
            signature_declared: *signature_declared,
        },
        MirInst::MethodCallStatic {
            dest,
            receiver,
            func_name,
            args,
        } => MirInst::MethodCallStatic {
            dest: dest.map(|v| remap_vreg(caller, v, vreg_map)),
            receiver: remap_vreg(caller, *receiver, vreg_map),
            func_name: func_name.clone(),
            args: args.iter().map(|v| remap_vreg(caller, *v, vreg_map)).collect(),
        },
        MirInst::LocalAddr { dest, local_index } => MirInst::LocalAddr {
            dest: remap_vreg(caller, *dest, vreg_map),
            local_index: local_map[local_index],
        },
        MirInst::Load { dest, addr, ty } => MirInst::Load {
            dest: remap_vreg(caller, *dest, vreg_map),
            addr: remap_vreg(caller, *addr, vreg_map),
            ty: *ty,
        },
        MirInst::Store { addr, value, ty } => MirInst::Store {
            addr: remap_vreg(caller, *addr, vreg_map),
            value: remap_vreg(caller, *value, vreg_map),
            ty: *ty,
        },
        MirInst::Drop { value, ty } => MirInst::Drop {
            value: remap_vreg(caller, *value, vreg_map),
            ty: *ty,
        },
        MirInst::EndScope { local_index } => MirInst::EndScope {
            local_index: local_map[local_index],
        },
        _ => unreachable!("unsupported inline instruction"),
    }
}

fn remap_terminator(
    caller: &mut MirFunction,
    instructions: &mut Vec<MirInst>,
    term: &Terminator,
    vreg_map: &mut HashMap<VReg, VReg>,
    block_map: &HashMap<BlockId, BlockId>,
    call_dest: Option<VReg>,
    continuation: BlockId,
) -> Terminator {
    match term {
        Terminator::Return(Some(v)) => {
            if let Some(dest) = call_dest {
                let src = remap_vreg(caller, *v, vreg_map);
                instructions.push(MirInst::Copy { dest, src });
            }
            Terminator::Jump(continuation)
        }
        Terminator::Return(None) => Terminator::Jump(continuation),
        Terminator::Jump(target) => Terminator::Jump(block_map[target]),
        Terminator::Branch {
            cond,
            then_block,
            else_block,
        } => Terminator::Branch {
            cond: remap_vreg(caller, *cond, vreg_map),
            then_block: block_map[then_block],
            else_block: block_map[else_block],
        },
        _ => unreachable!("unsupported inline terminator"),
    }
}

fn remap_vreg(caller: &mut MirFunction, source: VReg, map: &mut HashMap<VReg, VReg>) -> VReg {
    *map.entry(source).or_insert_with(|| caller.new_vreg())
}

fn is_inlineable_outlined_lambda(func: &MirFunction) -> Option<Vec<usize>> {
    if func.blocks.is_empty()
        || func.generator_states.is_some()
        || func.async_states.is_some()
        || !crate::codegen::closure_boxed_entry::is_outlined_lambda(func)
    {
        return None;
    }
    let meta = func
        .outlined_bodies
        .values()
        .find(|m| m.is_lambda && m.name == func.name)?;
    let inst_count: usize = func.blocks.iter().map(|b| b.instructions.len()).sum();
    if func.blocks.len() > 8 || inst_count > 48 || has_back_edge(func) {
        return None;
    }
    let cap_locals: std::collections::HashSet<usize> = meta.lambda_capture_local_indices.iter().copied().collect();
    if cap_locals.contains(&0) {
        return None;
    }
    let declared = func.params.len() + func.locals.len();
    for block in &func.blocks {
        if !is_supported_inline_terminator(&block.terminator) {
            return None;
        }
        let mut cap_addrs: std::collections::HashSet<VReg> = std::collections::HashSet::new();
        for inst in &block.instructions {
            if !is_supported_inline_inst(inst) {
                return None;
            }
            match inst {
                MirInst::LocalAddr { dest, local_index } => {
                    if *local_index == 0 {
                        return None;
                    }
                    if cap_locals.contains(local_index) {
                        cap_addrs.insert(*dest);
                    } else if *local_index >= declared {
                        return None;
                    }
                }
                MirInst::EndScope { local_index } => {
                    if *local_index == 0 || cap_locals.contains(local_index) || *local_index >= declared {
                        return None;
                    }
                }
                // A capture is a raw word the parent loaded as `i64` (ClosureCreate
                // `capture_types`); inlining substitutes that vreg by `Copy`, so a
                // float read of it would reach float arithmetic as an INTEGER and
                // be converted numerically (`\x: x * k` with `k = 0.5` answered
                // 0.2 * bits(0.5) = 9.2e17). The outlined body reads the capture's
                // bits through its own float load, so keep the call instead.
                MirInst::Load { addr, ty, .. } if cap_addrs.contains(addr) => {
                    if matches!(*ty, crate::hir::TypeId::F32 | crate::hir::TypeId::F64) {
                        return None;
                    }
                }
                other => {
                    for u in other.uses() {
                        if cap_addrs.contains(&u) {
                            return None;
                        }
                    }
                }
            }
        }
        for u in block.terminator.uses() {
            if cap_addrs.contains(&u) {
                return None;
            }
        }
    }
    Some(meta.lambda_capture_local_indices.clone())
}

/// Reverse-postorder immediate dominators for checking `ClosureCreate` dominance across blocks.
fn compute_dominates(func: &MirFunction) -> HashMap<BlockId, BlockId> {
    let idx: HashMap<BlockId, usize> = func.blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect();
    let mut visited = std::collections::HashSet::new();
    let mut post = Vec::new();
    let mut stack = vec![(func.entry_block, false)];
    while let Some((id, expanded)) = stack.pop() {
        if expanded {
            post.push(id);
            continue;
        }
        if !visited.insert(id) {
            continue;
        }
        stack.push((id, true));
        if let Some(&bi) = idx.get(&id) {
            for succ in func.blocks[bi].terminator.successors() {
                if !visited.contains(&succ) && idx.contains_key(&succ) {
                    stack.push((succ, false));
                }
            }
        }
    }
    post.reverse();
    let rpo_num: HashMap<BlockId, usize> = post.iter().enumerate().map(|(i, b)| (*b, i)).collect();
    let mut preds: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
    for block in &func.blocks {
        for succ in block.terminator.successors() {
            preds.entry(succ).or_default().push(block.id);
        }
    }
    let mut idom = HashMap::new();
    idom.insert(func.entry_block, func.entry_block);
    let intersect = |mut a: BlockId, mut b: BlockId, idom: &HashMap<BlockId, BlockId>| -> Option<BlockId> {
        for _ in 0..(post.len() * 2 + 4) {
            if a == b {
                return Some(a);
            }
            let (na, nb) = (*rpo_num.get(&a)?, *rpo_num.get(&b)?);
            if na > nb {
                a = *idom.get(&a)?;
            } else {
                b = *idom.get(&b)?;
            }
        }
        None
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &b in &post {
            if b == func.entry_block {
                continue;
            }
            let Some(bp) = preds.get(&b) else { continue };
            let mut new_idom = None;
            for &p in bp {
                if !idom.contains_key(&p) {
                    continue;
                }
                new_idom = Some(match new_idom {
                    None => p,
                    Some(cur) => match intersect(p, cur, &idom) {
                        Some(v) => v,
                        None => return idom,
                    },
                });
            }
            if let Some(n) = new_idom {
                if idom.get(&b) != Some(&n) {
                    idom.insert(b, n);
                    changed = true;
                }
            }
        }
    }
    idom
}

fn block_dominates(idom: &HashMap<BlockId, BlockId>, a: BlockId, mut b: BlockId, limit: usize) -> bool {
    for _ in 0..=limit {
        if a == b {
            return true;
        }
        match idom.get(&b) {
            Some(&p) if p != b => b = p,
            _ => return false,
        }
    }
    false
}

/// Operations which cannot invoke user code or end a transient/session heap.
fn preserves_float_box_scope(inst: &MirInst) -> bool {
    match inst {
        MirInst::ConstInt { .. } | MirInst::ConstFloat { .. } | MirInst::ConstBool { .. }
        | MirInst::Copy { .. } | MirInst::BinOp { .. } | MirInst::UnaryOp { .. }
        | MirInst::Cast { .. } | MirInst::BoxInt { .. } | MirInst::BoxFloat { .. }
        | MirInst::UnboxInt { .. } | MirInst::UnboxFloat { .. } | MirInst::LocalAddr { .. }
        | MirInst::Load { .. } | MirInst::Store { .. } | MirInst::EndScope { .. }
        | MirInst::ClosureCreate { .. } => true,
        MirInst::Call { target, .. } => matches!(target.name(),
            "rt_any_add" | "rt_any_sub" | "rt_any_mul" | "rt_any_div" | "rt_any_mod"
            | "rt_any_lt" | "rt_any_gt" | "rt_any_le" | "rt_any_ge"
            | "rt_any_cast_float_checked"
            | "rt_enum_release_fresh"
            | "rt_float_unscoped_token" | "rt_float_release_fresh"
            | "rt_float_release_fresh_unless_returned" | "rt_closure_get_capture"
        ),
        _ => false,
    }
}

/// Operations that only read an erased argument.
const ANY_NON_RETAINING: [&str; 13] = [
    "rt_any_add",
    "rt_any_sub",
    "rt_any_mul",
    "rt_any_div",
    "rt_any_mod",
    "rt_any_lt",
    "rt_any_gt",
    "rt_any_le",
    "rt_any_ge",
    "print",
    "println",
    "rt_print_value",
    "rt_println_value",
];

/// A callee may answer the float box its caller made for an argument
/// (`x ?? d`), so lowering frees that box only when it is not the result. When
/// the result has one more use, a non-retaining one in the same block, the box
/// is dead after it: free it there, whether it was answered or not.
/// seed_jit_float_option_into_type_parameter_leaks_2026-12-24
fn release_answered_boxes_after_use(functions: &mut [MirFunction]) {
    // A replaced operator may keep its operand.
    if functions.iter().any(|f| crate::mir::ERASED_FLOAT_OPERATORS.contains(&f.name.as_str())) {
        return;
    }
    let guarded = |inst: &MirInst| match inst {
        MirInst::Call { dest: None, target, args } if target.name() == "rt_float_release_fresh_unless_returned" => {
            Some((args[0], args[1]))
        }
        _ => None,
    };
    for func in functions.iter_mut() {
        if !func.blocks.iter().flat_map(|b| &b.instructions).any(|inst| guarded(inst).is_some()) {
            continue;
        }
        let mut defs: HashMap<VReg, usize> = HashMap::new();
        let mut uses: HashMap<VReg, Vec<(usize, usize)>> = HashMap::new();
        for (bi, block) in func.blocks.iter().enumerate() {
            for (ii, inst) in block.instructions.iter().enumerate() {
                inst.for_each_def(|v| *defs.entry(v).or_insert(0) += 1);
                if guarded(inst).is_none() {
                    inst.for_each_use(|v| uses.entry(v).or_default().push((bi, ii)));
                }
            }
            for v in block.terminator.uses() {
                uses.entry(v).or_default().push((bi, usize::MAX));
            }
        }
        for (bi, block) in func.blocks.iter_mut().enumerate() {
            // Position and the token to free there; `None` removes the old release.
            let mut edits: Vec<(usize, Option<VReg>)> = Vec::new();
            for (ii, inst) in block.instructions.iter().enumerate() {
                let Some((token, result)) = guarded(inst) else {
                    continue;
                };
                let answered_here = defs.get(&result) == Some(&1)
                    && block.instructions[..ii]
                        .iter()
                        .any(|def| matches!(def, MirInst::Call { dest: Some(dest), .. } if *dest == result));
                let Some(&[(use_block, at)]) = uses.get(&result).map(Vec::as_slice) else {
                    continue;
                };
                if !answered_here || use_block != bi || at == usize::MAX || at <= ii {
                    continue;
                }
                let release_at = match &block.instructions[at] {
                    MirInst::UnboxFloat { .. } => Some(at),
                    MirInst::Call { target, .. } if ANY_NON_RETAINING.contains(&target.name()) => Some(at),
                    MirInst::Call {
                        dest: Some(checked),
                        target,
                        args,
                    } if target.name() == "rt_any_cast_float_checked" && args.first() == Some(&result) => {
                        if defs.get(checked) == Some(&1) {
                            match uses.get(checked).map(Vec::as_slice) {
                                Some(&[(ub2, at2)])
                                    if ub2 == bi
                                        && at2 != usize::MAX
                                        && at2 > at
                                        && matches!(&block.instructions[at2], MirInst::UnboxFloat { value, .. } if *value == *checked)
                                        && block.instructions[at + 1..at2]
                                            .iter()
                                            .all(preserves_float_box_scope) =>
                                {
                                    Some(at2)
                                }
                                _ => None,
                            }
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(release_at) = release_at {
                    edits.push((ii, None));
                    edits.push((release_at + 1, Some(token)));
                }
            }
            // Back to front, so that the earlier positions stay valid.
            edits.sort_by_key(|&(pos, freed)| (std::cmp::Reverse(pos), freed.is_some()));
            for (pos, freed) in edits {
                let Some(token) = freed else {
                    block.instructions.remove(pos);
                    continue;
                };
                block.instructions.insert(
                    pos,
                    MirInst::Call {
                        dest: None,
                        target: CallTarget::from_name("rt_float_release_fresh"),
                        args: vec![token],
                    },
                );
            }
        }
    }
}

/// Todo 1124 (a): free the `f64` boxes around a DIRECT call of a lambda
/// created in this function. `devirtualize_closure_calls` turns
/// `f(1.0)` on `val f = \x: x + k` into `Call L(closure, box)`, which skips
/// the indirect-call door that frees boundary boxes, and the caller then
/// unboxes the `rt_any_*` result it built from the answer. Three boxes per
/// call were never freed (1e7 calls: 1.1 GB).
///
/// Released, each with `rt_float_release_fresh` (which refuses anything but
/// an unshared registered `HeapFloat`), only on these proofs:
/// - an argument box: `BoxFloat` defined once, whose only use is this call,
///   in a parameter the lambda's boundary facts (`LambdaBoundaryFacts`,
///   recorded at the `ClosureCreate` in this function) mark consumed, and
///   that `L` takes as `any` (so the box is what the body sees);
/// - the answer: `L` returns `any`, its facts say every answer is fresh, and
///   the answer's only use, later in the same block, is an `UnboxFloat` or an
///   operand of a non-retaining `rt_any_*` arithmetic/comparison helper;
/// - an `rt_any_{add,sub,mul,div,mod}` result (always a new value) whose
///   only use, later in the same block, is an `UnboxFloat`;
/// - a `BoxFloat` made for one operand of such a helper, `rt_any_add`
///   excepted, or for a print;
/// - the answer of `a.reduce(init, f)` (see the arm).
/// The release goes right after that only use. A box that is bound to a
/// local, stored, pushed, returned, captured, passed elsewhere or read in
/// another block has another use and is kept. Off when the function may not
/// call release helpers (`closure_box_releases`: the JIT sandbox).
///
/// Ownership is decided at CREATION: right after the box is made (after the
/// `BoxFloat`, or after the call that answered it) `rt_float_unscoped_token`
/// answers the box itself when no transient scope or session is live, else
/// 0; the release frees the token. A box made inside a scope may be freed by
/// that scope's end before the release (a callee can end it) and its address
/// reused by a live float, which a release-time check cannot tell apart.
fn release_direct_lambda_call_boxes(functions: &mut [MirFunction]) {
    // Lowering withholds erased ownership when an operator is replaced. Do
    // not reconstruct that proof from a call's spelling after inlining.
    if functions.iter().any(|f| crate::mir::ERASED_FLOAT_OPERATORS.contains(&f.name.as_str())) {
        return;
    }
    const ANY_ARITH: [&str; 5] = ["rt_any_add", "rt_any_sub", "rt_any_mul", "rt_any_div", "rt_any_mod"];
    let signatures: HashMap<_, _> = functions
        .iter()
        .filter(|f| !f.blocks.is_empty() && crate::codegen::closure_boxed_entry::is_outlined_lambda(f))
        .map(|f| {
            let stable = f.blocks.iter().flat_map(|b| &b.instructions).all(preserves_float_box_scope);
            (f.name.clone(), (f.params.iter().map(|p| p.ty).collect::<Vec<_>>(), f.return_type, stable))
        })
        .collect();
    for func in functions.iter_mut().filter(|f| f.closure_box_releases) {
        let has_candidate = func.blocks.iter().flat_map(|b| b.instructions.iter()).any(|inst| match inst {
            MirInst::Call { target, .. } => {
                ANY_ARITH.contains(&target.name()) || func.lambda_boundary_facts.contains_key(target.name())
            }
            MirInst::MethodCallStatic { func_name, .. } => matches!(func_name.as_str(), "Array.reduce" | "Array.fold"),
            MirInst::BoxFloat { .. } => true,
            _ => false,
        });
        if !has_candidate {
            continue;
        }
        let bindings = ClosureBindings::collect(func);
        let mut defs: HashMap<VReg, usize> = HashMap::new();
        let mut uses: HashMap<VReg, Vec<(usize, usize)>> = HashMap::new();
        // Where each `BoxFloat` result is made: (block, instruction).
        let mut box_floats: HashMap<VReg, (usize, usize)> = HashMap::new();
        for (bi, block) in func.blocks.iter().enumerate() {
            for (ii, inst) in block.instructions.iter().enumerate() {
                inst.for_each_def(|v| *defs.entry(v).or_insert(0) += 1);
                inst.for_each_use(|v| uses.entry(v).or_default().push((bi, ii)));
                if let MirInst::BoxFloat { dest, .. } = inst {
                    box_floats.insert(*dest, (bi, ii));
                }
            }
            for v in block.terminator.uses() {
                uses.entry(v).or_default().push((bi, usize::MAX));
            }
        }
        // `v` is a box made in block `bi` before instruction `ii`, defined
        // once and used only by that instruction: a box made for one call,
        // never a value hoisted out of a loop or held by the caller.
        let box_only_for = |v: VReg, bi: usize, ii: usize| -> bool {
            box_floats.get(&v).is_some_and(|&(db, di)| db == bi && di < ii)
                && defs.get(&v).copied() == Some(1)
                && uses.get(&v).map(Vec::as_slice) == Some(&[(bi, ii)][..])
        };
        // The single use of `v`, if it is in block `bi` after `after`.
        let only_use_after = |v: VReg, bi: usize, after: usize| -> Option<usize> {
            if defs.get(&v).copied() != Some(1) {
                return None;
            }
            match uses.get(&v).map(Vec::as_slice) {
                Some(&[(ub, ui)]) if ub == bi && ui != usize::MAX && ui > after => Some(ui),
                _ => None,
            }
        };
        // (block, index of the instruction that makes the box, index of its
        // last use, box, optional result that may alias the box).
        let mut inserts: Vec<(usize, usize, usize, VReg, Option<VReg>)> = Vec::new();
        for (bi, block) in func.blocks.iter().enumerate() {
            let consumed_at = |v: VReg, at: usize, unbox_only: bool| -> Option<usize> {
                match &block.instructions[at] {
                    MirInst::UnboxFloat { value, .. } if *value == v => Some(at),
                    MirInst::Call {
                        dest: Some(checked),
                        target,
                        args,
                    } if target.name() == "rt_any_cast_float_checked" && args.first() == Some(&v) => {
                        if let Some(at2) = only_use_after(*checked, bi, at) {
                            if matches!(&block.instructions[at2], MirInst::UnboxFloat { value, .. } if *value == *checked)
                                && block.instructions[at + 1..at2].iter().all(preserves_float_box_scope)
                            {
                                return Some(at2);
                            }
                        }
                        None
                    }
                    MirInst::Call { target, args, .. }
                        if !unbox_only && ANY_NON_RETAINING.contains(&target.name()) && args.contains(&v) =>
                    {
                        Some(at)
                    }
                    _ => None,
                }
            };
            for (ii, inst) in block.instructions.iter().enumerate() {
                if let MirInst::MethodCallStatic {
                    dest: Some(answer),
                    func_name,
                    args,
                    ..
                } = inst
                {
                    // `a.reduce(init, f)`: Cranelift always lowers the
                    // qualified two-argument form to `rt_array_reduce`
                    // (`try_compile_builtin_method_call`, built-in first for
                    // an `Array.` receiver; only that backend runs this
                    // pass). The runtime frees its intermediate
                    // accumulators but never `init` or the answer, which is
                    // `init` (empty array) or `f`'s last result. With `f`
                    // created here and answering only fresh values, the
                    // answer dies once its only use (non-retaining, same
                    // block) has read it. Release a consumed initializer only
                    // when the result is a different tagged value.
                    if matches!(func_name.as_str(), "Array.reduce" | "Array.fold") && args.len() == 2 {
                        let facts = bindings
                            .resolve(args[1])
                            .filter(|(_, _, lambda, _)| signatures.get(lambda).is_some_and(|(_, _, stable)| *stable))
                            .and_then(|(_, _, lambda, _)| func.lambda_boundary_facts.get(lambda));
                        // `init` must be a box made only for this call: an
                        // empty array answers `init` itself, which must not
                        // be a value the caller still holds.
                        let own_init = box_only_for(args[0], bi, ii)
                            && block.instructions[box_floats[&args[0]].1 + 1..ii]
                                .iter().all(preserves_float_box_scope);
                        if let (true, Some(facts), Some(at)) = (own_init, facts, only_use_after(*answer, bi, ii)) {
                            if facts.consumed_params.len() == 2 && facts.fresh_result {
                                if let Some(release_at) = consumed_at(*answer, at, false) {
                                    inserts.push((bi, ii, release_at, *answer, None));
                                    if facts.consumed_params[0] {
                                        inserts.push((bi, box_floats[&args[0]].1, ii, args[0], Some(*answer)));
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
                if let MirInst::BoxFloat { dest, .. } = inst {
                    // Printing a raw float (e.g. the result of a lambda
                    // inferred `fn(f64) -> f64`, todo 1121) boxes it for
                    // `print`, and `x * 1.0` on an erased x boxes the 1.0. A box
                    // made in this block whose single use is such a
                    // non-retaining call dies right after that call. Addition
                    // also joins texts and is left out.
                    if let Some(at) = only_use_after(*dest, bi, ii) {
                        if matches!(
                            &block.instructions[at],
                            MirInst::Call { target, args, .. }
                                if ANY_NON_RETAINING.contains(&target.name())
                                    && target.name() != "rt_any_add"
                                    && args.contains(dest)
                        ) {
                            inserts.push((bi, ii, at, *dest, None));
                        }
                    }
                    continue;
                }
                let MirInst::Call { dest, target, args } = inst else {
                    continue;
                };
                let name = target.name();
                if ANY_ARITH.contains(&name) {
                    if let Some(r) = *dest {
                        if let Some(at) = only_use_after(r, bi, ii) {
                            if let Some(release_at) = consumed_at(r, at, true) {
                                inserts.push((bi, ii, release_at, r, None));
                            }
                        }
                    }
                    continue;
                }
                let (Some(facts), Some((params, ret, stable))) = (func.lambda_boundary_facts.get(name), signatures.get(name))
                else {
                    continue;
                };
                if args.len() != params.len() || args.len() != facts.consumed_params.len() + 1 {
                    continue;
                }
                for (i, &arg) in args.iter().enumerate().skip(1) {
                    if facts.consumed_params[i - 1] && params[i] == crate::hir::TypeId::ANY && box_only_for(arg, bi, ii)
                    {
                        inserts.push((bi, box_floats[&arg].1, ii, arg, None));
                    }
                }
                // A fresh return can have been created before callee cleanup.
                // A caller may sample ownership on return only when that
                // cleanup could not have changed the allocation scope.
                if let (Some(r), true, true) = (*dest, facts.fresh_result && *stable, *ret == crate::hir::TypeId::ANY) {
                    if let Some(at) = only_use_after(r, bi, ii) {
                        if let Some(release_at) = consumed_at(r, at, false) {
                            inserts.push((bi, ii, release_at, r, None));
                        }
                    }
                }
            }
        }
        // The token right after the box is made, the release of the token
        // right after the box's only use; back to front so indices stay valid.
        let mut edits: Vec<(usize, usize, MirInst)> = Vec::new();
        for (bi, made, at, v, returned) in inserts {
            let token = func.new_vreg();
            edits.push((
                bi,
                made + 1,
                MirInst::Call {
                    dest: Some(token),
                    target: CallTarget::from_name("rt_float_unscoped_token"),
                    args: vec![v],
                },
            ));
            let (release, args) = match returned {
                Some(result) => ("rt_float_release_fresh_unless_returned", vec![token, result]),
                None => ("rt_float_release_fresh", vec![token]),
            };
            edits.push((
                bi,
                at + 1,
                MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name(release),
                    args,
                },
            ));
        }
        edits.sort_by(|a, b| (b.0, b.1).cmp(&(a.0, a.1)));
        for (bi, pos, inst) in edits {
            func.blocks[bi].instructions.insert(pos, inst);
        }
    }
}

/// Inline devirtualized direct calls to outlined lambdas when the closure argument
/// traces cleanly back to a dominating `ClosureCreate`, substituting captured VRegs directly.
fn inline_outlined_lambda_calls(registry: &crate::hir::TypeRegistry, functions: Vec<MirFunction>) -> Vec<MirFunction> {
    let candidates: HashMap<String, (usize, Vec<usize>)> = functions
        .iter()
        .enumerate()
        .filter_map(|(idx, f)| is_inlineable_outlined_lambda(f).map(|caps| (f.name.clone(), (idx, caps))))
        .collect();
    if candidates.is_empty() {
        return functions;
    }

    // Move functions into an Option pool so callers can be taken out for mutation
    // while borrowing callees in place, avoiding whole-module MIR deep clones.
    let mut pool: Vec<Option<MirFunction>> = functions.into_iter().map(Some).collect();
    for i in 0..pool.len() {
        let Some(caller_ref) = pool[i].as_ref() else { continue };
        let has_lambda_call = caller_ref.blocks.iter().any(|b| {
            b.instructions
                .iter()
                .any(|inst| matches!(inst, MirInst::Call { target, .. } if candidates.contains_key(target.name())))
        });
        if !has_lambda_call {
            continue;
        }

        let mut caller = pool[i].take().unwrap();
        let mut inlines_done = 0usize;
        const MAX_LAMBDA_INLINES: usize = 128;
        const MAX_CALLER_BLOCKS: usize = 512;

        loop {
            if inlines_done >= MAX_LAMBDA_INLINES || caller.blocks.len() > MAX_CALLER_BLOCKS {
                break;
            }
            let bindings = ClosureBindings::collect(&caller);
            let idom = compute_dominates(&caller);
            let block_limit = caller.blocks.len();

            let mut matched: Option<(usize, usize, Option<VReg>, Vec<VReg>, usize, Vec<VReg>, Vec<usize>)> = None;
            'scan: for (block_idx, block) in caller.blocks.iter().enumerate() {
                for (inst_idx, inst) in block.instructions.iter().enumerate().rev() {
                    let MirInst::Call { dest, target, args } = inst else {
                        continue;
                    };
                    let Some((callee_idx, cap_locals)) = candidates.get(target.name()) else {
                        continue;
                    };
                    let Some(&closure_arg) = args.first() else {
                        continue;
                    };
                    let Some((create_block, create_inst, create_fn, captures)) = bindings.resolve(closure_arg) else {
                        continue;
                    };
                    if create_fn != target.name() || captures.len() != cap_locals.len() {
                        continue;
                    }
                    let dominates_site = if *create_block == block.id {
                        *create_inst < inst_idx
                    } else {
                        block_dominates(&idom, *create_block, block.id, block_limit)
                    };
                    if !dominates_site {
                        continue;
                    }
                    if !captures
                        .iter()
                        .all(|cap| bindings.vreg_defs.get(cap).copied().unwrap_or(0) == 1)
                    {
                        continue;
                    }
                    matched = Some((
                        block_idx,
                        inst_idx,
                        *dest,
                        args.clone(),
                        *callee_idx,
                        captures.clone(),
                        cap_locals.clone(),
                    ));
                    break 'scan;
                }
            }

            let Some((block_index, call_pos, call_dest, call_args, callee_idx, captures, cap_locals)) = matched else {
                break;
            };
            let Some(callee) = pool[callee_idx].as_ref() else {
                break;
            };
            if callee.name == caller.name || callee.params.len() != call_args.len() {
                break;
            }
            inline_lambda_call(
                registry,
                &mut caller,
                block_index,
                call_pos,
                call_dest,
                call_args,
                callee,
                &cap_locals,
                &captures,
            );
            inlines_done += 1;
        }
        pool[i] = Some(caller);
    }

    pool.into_iter().map(|opt| opt.unwrap()).collect()
}

#[allow(clippy::too_many_arguments)]
fn inline_lambda_call(
    registry: &crate::hir::TypeRegistry,
    caller: &mut MirFunction,
    block_index: usize,
    call_pos: usize,
    call_dest: Option<VReg>,
    call_args: Vec<VReg>,
    callee: &MirFunction,
    cap_locals: &[usize],
    captures: &[VReg],
) {
    let implicit_before = crate::codegen::shared::implicit_local_param_slots(caller);
    let capture_vregs: HashMap<usize, VReg> = cap_locals.iter().copied().zip(captures.iter().copied()).collect();
    let mutated_params = collect_mutated_params(callee);

    // Detect if any non-capture callee param/local actually needs a stack slot in caller.
    let mut non_elided_local_needed = false;
    for block in &callee.blocks {
        let mut idx = 0usize;
        while idx < block.instructions.len() {
            if let Some(MirInst::LocalAddr { local_index, .. }) = block.instructions.get(idx) {
                if capture_vregs.contains_key(local_index) {
                    idx += 1;
                    continue;
                }
            }
            if remap_param_load(
                caller,
                &block.instructions,
                idx,
                &mut HashMap::new(),
                &call_args,
                &callee.params,
                &mutated_params,
            )
            .is_some()
            {
                idx += 2;
                continue;
            }
            if matches!(
                block.instructions.get(idx),
                Some(MirInst::LocalAddr { .. } | MirInst::EndScope { .. })
            ) {
                non_elided_local_needed = true;
            }
            idx += 1;
        }
    }

    let original_terminator = caller.blocks[block_index].terminator.clone();
    let continuation_instructions = caller.blocks[block_index].instructions[call_pos + 1..].to_vec();
    let continuation = caller.new_block();
    caller.block_mut(continuation).unwrap().instructions = continuation_instructions;
    caller.block_mut(continuation).unwrap().terminator = original_terminator;

    let mut local_map = HashMap::new();
    if non_elided_local_needed {
        // Keep new slots strictly past `implicit_before` and `params + locals`.
        let base_new = implicit_before + caller.params.len() + caller.locals.len();
        for (idx, local) in callee.params.iter().chain(callee.locals.iter()).enumerate() {
            let mut cloned = local.clone();
            cloned.kind = LocalKind::Local;
            caller.locals.push(cloned);
            local_map.insert(idx, base_new + idx);
        }
    }

    let mut block_map = HashMap::new();
    for block in &callee.blocks {
        block_map.insert(block.id, caller.new_block());
    }
    let mut reachable = std::collections::HashSet::from([callee.entry_block]);
    let mut pending = vec![callee.entry_block];
    while let Some(id) = pending.pop() {
        let Some(block) = callee.blocks.iter().find(|b| b.id == id) else { continue };
        for succ in block.terminator.successors() {
            if reachable.insert(succ) {
                pending.push(succ);
            }
        }
    }

    let mut vreg_map = HashMap::new();
    for block in &callee.blocks {
        let new_block = block_map[&block.id];
        let mut instructions = Vec::new();
        if non_elided_local_needed && block.id == callee.entry_block {
            for (idx, arg) in call_args.iter().copied().enumerate().skip(1) {
                if let Some(&slot) = local_map.get(&idx) {
                    let addr = caller.new_vreg();
                    instructions.push(MirInst::LocalAddr {
                        dest: addr,
                        local_index: slot,
                    });
                    instructions.push(MirInst::Store {
                        addr,
                        value: arg,
                        ty: callee.params[idx].ty,
                    });
                }
            }
        }
        let mut cap_addrs: HashMap<VReg, VReg> = HashMap::new();
        let mut idx = 0usize;
        while idx < block.instructions.len() {
            if let Some(MirInst::LocalAddr { dest, local_index }) = block.instructions.get(idx) {
                if let Some(&cap_vreg) = capture_vregs.get(local_index) {
                    cap_addrs.insert(*dest, cap_vreg);
                    idx += 1;
                    continue;
                }
            }
            if let Some(MirInst::Load { dest, addr, ty }) = block.instructions.get(idx) {
                if let Some(&cap_vreg) = cap_addrs.get(addr) {
                    let dest = remap_vreg(caller, *dest, &mut vreg_map);
                    // Closure slots carry struct/class references as an unchanged word. Preserve
                    // the outlined Load's nominal type so a method call sees the real receiver.
                    let inst = if matches!(registry.get(*ty), Some(crate::hir::HirType::Struct { .. })) {
                        MirInst::Cast {
                            dest,
                            source: cap_vreg,
                            from_ty: crate::hir::TypeId::I64,
                            to_ty: *ty,
                        }
                    } else {
                        MirInst::Copy { dest, src: cap_vreg }
                    };
                    instructions.push(inst);
                    idx += 1;
                    continue;
                }
            }
            if let Some(inst) = remap_param_load(
                caller,
                &block.instructions,
                idx,
                &mut vreg_map,
                &call_args,
                &callee.params,
                &mutated_params,
            ) {
                instructions.push(inst);
                idx += 2;
                continue;
            }
            instructions.push(remap_inst(caller, &block.instructions[idx], &mut vreg_map, &local_map));
            idx += 1;
        }
        let terminator = remap_terminator(
            caller,
            &mut instructions,
            &block.terminator,
            &mut vreg_map,
            &block_map,
            call_dest.filter(|_| reachable.contains(&block.id)),
            continuation,
        );
        let target = caller.block_mut(new_block).unwrap();
        target.instructions = instructions;
        target.terminator = terminator;
    }

    let entry = block_map[&callee.entry_block];
    let block = &mut caller.blocks[block_index];
    block.instructions.truncate(call_pos);
    block.terminator = Terminator::Jump(entry);
}

/// Remove unused `ClosureCreate` allocations and dead stores/loads into their
/// non-escaped temporary local slots once lambda calls are devirtualized and inlined.
fn eliminate_dead_closures(functions: &mut [MirFunction]) {
    for func in functions.iter_mut() {
        // Identify local slots that ever receive a ClosureCreate value (transitively via Copy/Load)
        // and whose LocalAddr never escapes outside Load/Store.
        let bindings = ClosureBindings::collect(func);
        let mut closure_slots: std::collections::HashSet<usize> = std::collections::HashSet::new();
        for (slot, vals) in &bindings.slot_store_vals {
            if !bindings.bad_slots.contains(slot) && vals.iter().any(|v| bindings.resolve(*v).is_some()) {
                closure_slots.insert(*slot);
            }
        }
        // Check transitive closure-holding slots (e.g. inline `f` param slot storing reloaded closure).
        let mut expanded = true;
        while expanded {
            expanded = false;
            for block in &func.blocks {
                let mut local_addrs = HashMap::new();
                for inst in &block.instructions {
                    match inst {
                        MirInst::LocalAddr { dest, local_index } => {
                            local_addrs.insert(*dest, *local_index);
                        }
                        MirInst::Store { addr, value, .. } => {
                            if let Some(&dst_slot) = local_addrs.get(addr) {
                                if !bindings.bad_slots.contains(&dst_slot) && bindings.resolve(*value).is_some() {
                                    if closure_slots.insert(dst_slot) {
                                        expanded = true;
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        loop {
            let mut use_counts: HashMap<VReg, usize> = HashMap::new();
            let mut loaded_slots: std::collections::HashSet<usize> = std::collections::HashSet::new();
            let mut addr_slots: HashMap<VReg, usize> = HashMap::new();
            for block in &func.blocks {
                for inst in &block.instructions {
                    match inst {
                        MirInst::LocalAddr { dest, local_index } => {
                            addr_slots.insert(*dest, *local_index);
                        }
                        MirInst::Load { addr, .. } => {
                            if let Some(&slot) = addr_slots.get(addr) {
                                loaded_slots.insert(slot);
                            }
                        }
                        _ => {}
                    }
                    for u in inst.uses() {
                        *use_counts.entry(u).or_insert(0) += 1;
                    }
                }
                for u in block.terminator.uses() {
                    *use_counts.entry(u).or_insert(0) += 1;
                }
            }

            let mut changed = false;
            for block in &mut func.blocks {
                let before = block.instructions.len();
                block.instructions.retain(|inst| match inst {
                    MirInst::ClosureCreate { dest, .. } | MirInst::Copy { dest, .. } => {
                        use_counts.get(dest).copied().unwrap_or(0) > 0
                    }
                    MirInst::Load { dest, addr, .. } => {
                        if let Some(&slot) = addr_slots.get(addr) {
                            !closure_slots.contains(&slot) || use_counts.get(dest).copied().unwrap_or(0) > 0
                        } else {
                            true
                        }
                    }
                    MirInst::LocalAddr { dest, local_index } => {
                        !closure_slots.contains(local_index) || use_counts.get(dest).copied().unwrap_or(0) > 0
                    }
                    MirInst::Store { addr, .. } => {
                        if let Some(&slot) = addr_slots.get(addr) {
                            !(closure_slots.contains(&slot) && !loaded_slots.contains(&slot))
                        } else {
                            true
                        }
                    }
                    _ => true,
                });
                if block.instructions.len() != before {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::TypeId;
    use crate::mir::MirLocal;
    use simple_parser::ast::Visibility;

    fn call_target_remains(function: &MirFunction, expected: &str) -> bool {
        function.blocks.iter().any(|block| {
            block
                .instructions
                .iter()
                .any(|inst| matches!(inst, MirInst::Call { target, .. } if target.name() == expected))
        })
    }

    #[test]
    fn referenced_empty_extern_is_not_an_inline_candidate() {
        let mut extern_decl = MirFunction::new("external_used".to_string(), TypeId::I64, Visibility::Public);
        extern_decl.blocks.clear();

        let mut caller = MirFunction::new("caller".to_string(), TypeId::I64, Visibility::Private);
        let result = caller.new_vreg();
        caller.blocks[0].instructions.push(MirInst::Call {
            dest: Some(result),
            target: CallTarget::from_name("external_used"),
            args: vec![],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(result));

        let mut module = MirModule::new();
        module.functions.push(extern_decl);
        module.functions.push(caller);

        let functions = inline_small_pure_functions(&module, module.functions.clone());
        let external = functions.iter().find(|f| f.name == "external_used").unwrap();
        let caller = functions.iter().find(|f| f.name == "caller").unwrap();
        assert!(external.blocks.is_empty());
        assert!(call_target_remains(caller, "external_used"));
    }

    #[test]
    fn adjacent_unreferenced_empty_extern_is_unchanged() {
        let mut extern_decl = MirFunction::new("external_unused".to_string(), TypeId::I64, Visibility::Public);
        extern_decl.blocks.clear();

        let mut caller = MirFunction::new("caller".to_string(), TypeId::I64, Visibility::Private);
        caller.blocks[0].terminator = Terminator::Return(None);

        let mut module = MirModule::new();
        module.functions.push(extern_decl);
        module.functions.push(caller);

        let functions = inline_small_pure_functions(&module, module.functions.clone());
        let external = functions.iter().find(|f| f.name == "external_unused").unwrap();
        assert!(external.blocks.is_empty());
    }

    #[test]
    fn inlines_small_tail_call_and_removes_call_inst() {
        let mut callee = MirFunction::new("tiny".to_string(), TypeId::I64, Visibility::Private);
        callee.params.push(MirLocal {
            name: "x".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        let addr = callee.new_vreg();
        let loaded = callee.new_vreg();
        callee.blocks[0].instructions.push(MirInst::LocalAddr {
            dest: addr,
            local_index: 0,
        });
        callee.blocks[0].instructions.push(MirInst::Load {
            dest: loaded,
            addr,
            ty: TypeId::I64,
        });
        callee.blocks[0].terminator = Terminator::Return(Some(loaded));

        let mut caller = MirFunction::new("caller".to_string(), TypeId::I64, Visibility::Private);
        let arg = caller.new_vreg();
        let result = caller.new_vreg();
        caller.blocks[0]
            .instructions
            .push(MirInst::ConstInt { dest: arg, value: 7 });
        caller.blocks[0].instructions.push(MirInst::Call {
            dest: Some(result),
            target: CallTarget::from_name("tiny"),
            args: vec![arg],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(result));

        let mut module = MirModule::new();
        module.functions.push(callee);
        module.functions.push(caller);

        let functions = inline_small_pure_functions(&module, module.functions.clone());
        let inlined = functions.iter().find(|f| f.name == "caller").unwrap();

        assert!(inlined.blocks.iter().all(|block| {
            block
                .instructions
                .iter()
                .all(|inst| !matches!(inst, MirInst::Call { target, .. } if target.name() == "tiny"))
        }));
        assert!(inlined.blocks.len() > 1);
        assert!(inlined
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .all(|inst| !matches!(inst, MirInst::Load { .. })));
    }

    #[test]
    fn inlines_small_non_tail_call_and_preserves_continuation() {
        let mut callee = MirFunction::new("tiny".to_string(), TypeId::I64, Visibility::Private);
        callee.params.push(MirLocal {
            name: "x".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        let addr = callee.new_vreg();
        let loaded = callee.new_vreg();
        callee.blocks[0].instructions.push(MirInst::LocalAddr {
            dest: addr,
            local_index: 0,
        });
        callee.blocks[0].instructions.push(MirInst::Load {
            dest: loaded,
            addr,
            ty: TypeId::I64,
        });
        callee.blocks[0].terminator = Terminator::Return(Some(loaded));

        let mut caller = MirFunction::new("caller".to_string(), TypeId::I64, Visibility::Private);
        let arg = caller.new_vreg();
        let result = caller.new_vreg();
        let one = caller.new_vreg();
        let sum = caller.new_vreg();
        caller.blocks[0]
            .instructions
            .push(MirInst::ConstInt { dest: arg, value: 7 });
        caller.blocks[0].instructions.push(MirInst::Call {
            dest: Some(result),
            target: CallTarget::from_name("tiny"),
            args: vec![arg],
        });
        caller.blocks[0]
            .instructions
            .push(MirInst::ConstInt { dest: one, value: 1 });
        caller.blocks[0].instructions.push(MirInst::BinOp {
            dest: sum,
            op: crate::hir::BinOp::Add,
            left: result,
            right: one,
        });
        caller.blocks[0].terminator = Terminator::Return(Some(sum));

        let mut module = MirModule::new();
        module.functions.push(callee);
        module.functions.push(caller);

        let functions = inline_small_pure_functions(&module, module.functions.clone());
        let inlined = functions.iter().find(|f| f.name == "caller").unwrap();

        assert!(inlined.blocks.iter().all(|block| {
            block
                .instructions
                .iter()
                .all(|inst| !matches!(inst, MirInst::Call { target, .. } if target.name() == "tiny"))
        }));
        assert!(inlined.blocks.iter().any(|block| {
            block.instructions.iter().any(|inst| {
                matches!(
                    inst,
                    MirInst::BinOp {
                        dest,
                        op: crate::hir::BinOp::Add,
                        ..
                    } if *dest == sum
                )
            })
        }));
    }

    #[test]
    fn does_not_inline_loop_callees_without_licm() {
        let mut callee = MirFunction::new("looping".to_string(), TypeId::I64, Visibility::Private);
        let counter = callee.new_vreg();
        let one = callee.new_vreg();
        let next = callee.new_vreg();
        let loop_block = callee.new_block();
        callee.blocks[0].instructions.push(MirInst::ConstInt {
            dest: counter,
            value: 0,
        });
        callee.blocks[0].terminator = Terminator::Jump(loop_block);
        callee
            .block_mut(loop_block)
            .unwrap()
            .instructions
            .push(MirInst::ConstInt { dest: one, value: 1 });
        callee.block_mut(loop_block).unwrap().instructions.push(MirInst::BinOp {
            dest: next,
            op: crate::hir::BinOp::Add,
            left: counter,
            right: one,
        });
        callee.block_mut(loop_block).unwrap().terminator = Terminator::Jump(loop_block);

        let mut caller = MirFunction::new("caller".to_string(), TypeId::I64, Visibility::Private);
        let result = caller.new_vreg();
        caller.blocks[0].instructions.push(MirInst::Call {
            dest: Some(result),
            target: CallTarget::from_name("looping"),
            args: vec![],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(result));

        let mut module = MirModule::new();
        module.functions.push(callee);
        module.functions.push(caller);

        let functions = inline_small_pure_functions(&module, module.functions.clone());
        let inlined = functions.iter().find(|f| f.name == "caller").unwrap();

        assert!(inlined.blocks.iter().any(|block| {
            block
                .instructions
                .iter()
                .any(|inst| matches!(inst, MirInst::Call { target, .. } if target.name() == "looping"))
        }));
    }
    #[test]
    fn unreachable_callee_return_does_not_write_the_call_result() {
        // `return 1.0` followed by the lowering's unreachable trailing block,
        // whose implicit return carries a stale non-float value. Only the
        // reachable return may define the caller's result.
        let mut callee = MirFunction::new("early".to_string(), TypeId::F64, Visibility::Private);
        let stale = callee.new_vreg();
        let value = callee.new_vreg();
        callee.blocks[0].instructions.push(MirInst::ConstInt { dest: stale, value: 7 });
        callee.blocks[0]
            .instructions
            .push(MirInst::ConstFloat { dest: value, value: 1.0 });
        callee.blocks[0].terminator = Terminator::Return(Some(value));
        let dead = callee.new_block();
        callee.block_mut(dead).unwrap().terminator = Terminator::Return(Some(stale));

        let mut caller = MirFunction::new("caller".to_string(), TypeId::F64, Visibility::Private);
        let result = caller.new_vreg();
        caller.blocks[0].instructions.push(MirInst::Call {
            dest: Some(result),
            target: CallTarget::from_name("early"),
            args: vec![],
        });
        caller.blocks[0].terminator = Terminator::Return(Some(result));

        let mut module = MirModule::new();
        module.functions.push(callee);
        module.functions.push(caller);

        let functions = inline_small_pure_functions(&module, module.functions.clone());
        let caller = functions.iter().find(|f| f.name == "caller").unwrap();
        assert!(!call_target_remains(caller, "early"));
        let result_writes = caller
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .filter(|inst| matches!(inst, MirInst::Copy { dest, .. } if *dest == result))
            .count();
        assert_eq!(result_writes, 1);
    }

    #[test]
    fn closure_devirtualize_inlines_lambda_and_removes_dead_closure_create() {
        // An outlined lambda taking `(closure, x)` and reading 1 capture slot is called via `apply(f, i)`.
        // After devirtualization + inlining + dead closure cleanup, neither IndirectCall nor ClosureCreate remains.
        let mut lambda = MirFunction::new("caller_outlined_1".to_string(), TypeId::I64, Visibility::Private);
        lambda.params.push(MirLocal {
            name: "__closure".to_string(),
            ty: TypeId::ANY,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        lambda.params.push(MirLocal {
            name: "x".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        lambda.outlined_bodies.insert(
            lambda.entry_block,
            crate::mir::OutlinedBody {
                name: "caller_outlined_1".to_string(),
                live_ins: vec![],
                frame_slots: None,
                is_lambda: true,
                lambda_capture_local_indices: vec![7],
                lambda_returns_bool: false,
            },
        );
        let addr_x = lambda.new_vreg();
        let x_val = lambda.new_vreg();
        let addr_cap = lambda.new_vreg();
        let cap_val = lambda.new_vreg();
        let sum = lambda.new_vreg();
        lambda.blocks[0].instructions = vec![
            MirInst::LocalAddr { dest: addr_x, local_index: 1 },
            MirInst::Load { dest: x_val, addr: addr_x, ty: TypeId::I64 },
            MirInst::LocalAddr { dest: addr_cap, local_index: 7 },
            MirInst::Load { dest: cap_val, addr: addr_cap, ty: TypeId::I64 },
            MirInst::BinOp { dest: sum, op: crate::hir::BinOp::Add, left: x_val, right: cap_val },
        ];
        lambda.blocks[0].terminator = Terminator::Return(Some(sum));

        let mut caller = MirFunction::new("caller".to_string(), TypeId::I64, Visibility::Private);
        let cap = caller.new_vreg();
        let clo = caller.new_vreg();
        let slot_addr = caller.new_vreg();
        let clo_loaded = caller.new_vreg();
        let arg = caller.new_vreg();
        let res = caller.new_vreg();
        caller.locals.push(MirLocal {
            name: "f".to_string(),
            ty: TypeId::ANY,
            kind: LocalKind::Local,
            is_ghost: false,
        });
        caller.blocks[0].instructions = vec![
            MirInst::ConstInt { dest: cap, value: 7 },
            MirInst::ClosureCreate {
                dest: clo,
                func_name: "caller_outlined_1".to_string(),
                closure_size: 16,
                capture_offsets: vec![8],
                capture_types: vec![TypeId::I64],
                captures: vec![cap],
                body_block: None,
                lambda_params: vec![],
                return_type: TypeId::I64,
            },
            MirInst::LocalAddr { dest: slot_addr, local_index: 0 },
            MirInst::Store { addr: slot_addr, value: clo, ty: TypeId::ANY },
            MirInst::Load { dest: clo_loaded, addr: slot_addr, ty: TypeId::ANY },
            MirInst::ConstInt { dest: arg, value: 35 },
            MirInst::IndirectCall {
                dest: Some(res),
                callee: clo_loaded,
                param_types: vec![TypeId::I64],
                return_type: TypeId::I64,
                args: vec![arg],
                effect: crate::mir::Effect::Compute,
                signature_declared: true,
            },
        ];
        caller.blocks[0].terminator = Terminator::Return(Some(res));

        let mut module = MirModule::new();
        module.functions.push(lambda);
        module.functions.push(caller);

        let functions = inline_small_pure_functions(&module, module.functions.clone());
        let caller = functions.iter().find(|f| f.name == "caller").unwrap();
        let has_closure_or_indirect = caller.blocks.iter().flat_map(|b| b.instructions.iter()).any(|inst| {
            matches!(
                inst,
                MirInst::ClosureCreate { .. } | MirInst::IndirectCall { .. } | MirInst::Call { .. }
            )
        });
        assert!(!has_closure_or_indirect, "expected closure and call inlined away");
    }

    #[test]
    fn returned_closure_is_not_removed_by_dead_closure_cleanup() {
        let mut creator = MirFunction::new("make_adder".to_string(), TypeId::ANY, Visibility::Private);
        let cap = creator.new_vreg();
        let clo = creator.new_vreg();
        creator.blocks[0].instructions = vec![
            MirInst::ConstInt { dest: cap, value: 5 },
            MirInst::ClosureCreate {
                dest: clo,
                func_name: "make_adder_outlined_0".to_string(),
                closure_size: 16,
                capture_offsets: vec![8],
                capture_types: vec![TypeId::I64],
                captures: vec![cap],
                body_block: None,
                lambda_params: vec![],
                return_type: TypeId::I64,
            },
        ];
        creator.blocks[0].terminator = Terminator::Return(Some(clo));

        let mut module = MirModule::new();
        module.functions.push(creator);
        let functions = inline_small_pure_functions(&module, module.functions.clone());
        let creator = functions.iter().find(|f| f.name == "make_adder").unwrap();
        let has_closure = creator
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .any(|inst| matches!(inst, MirInst::ClosureCreate { .. }));
        assert!(has_closure, "escaped closure creation must be preserved");
    }

    /// Todo 1124: `release_direct_lambda_call_boxes` frees an argument box
    /// only when it is made in the call's own block. A box made before a
    /// loop and used once per iteration has one static def and one static
    /// use, but freeing it after the first call would hand the next
    /// iteration a dead box.
    #[test]
    fn direct_lambda_call_releases_only_a_box_made_in_its_block() {
        fn param(name: &str) -> MirLocal {
            MirLocal {
                name: name.to_string(),
                ty: TypeId::ANY,
                kind: LocalKind::Parameter,
                is_ghost: false,
            }
        }
        let mut lambda = MirFunction::new("c_outlined_1".to_string(), TypeId::ANY, Visibility::Private);
        lambda.params.push(param("__closure"));
        lambda.params.push(param("x"));
        lambda.outlined_bodies.insert(
            lambda.entry_block,
            crate::mir::OutlinedBody {
                name: "c_outlined_1".to_string(),
                live_ins: vec![],
                frame_slots: None,
                is_lambda: true,
                lambda_capture_local_indices: vec![],
                lambda_returns_bool: false,
            },
        );
        let nil = lambda.new_vreg();
        lambda.blocks[0].instructions = vec![MirInst::ConstInt { dest: nil, value: 0 }];
        lambda.blocks[0].terminator = Terminator::Return(Some(nil));

        let caller_with_box_in = |box_in_call_block: bool, opaque_cleanup: bool| {
            let mut caller = MirFunction::new("c".to_string(), TypeId::F64, Visibility::Private);
            caller.closure_box_releases = true;
            caller.lambda_boundary_facts.insert(
                "c_outlined_1".to_string(),
                crate::mir::LambdaBoundaryFacts {
                    borrowed_text_word: 0,
                    consumed_params: vec![true],
                    fresh_result: true,
                },
            );
            let (raw, bx, clo, res, out) = (
                caller.new_vreg(),
                caller.new_vreg(),
                caller.new_vreg(),
                caller.new_vreg(),
                caller.new_vreg(),
            );
            let body = caller.new_block();
            let make_box = MirInst::BoxFloat { dest: bx, value: raw };
            caller.blocks[0].instructions = vec![
                MirInst::ConstFloat { dest: raw, value: 1.0 },
                MirInst::ClosureCreate {
                    dest: clo,
                    func_name: "c_outlined_1".to_string(),
                    closure_size: 8,
                    capture_offsets: vec![],
                    capture_types: vec![],
                    captures: vec![],
                    body_block: None,
                    lambda_params: vec![],
                    return_type: TypeId::ANY,
                },
            ];
            caller.blocks[0].terminator = Terminator::Jump(body);
            let mut insts = Vec::new();
            if box_in_call_block {
                insts.push(make_box);
            } else {
                caller.blocks[0].instructions.push(make_box);
            }
            insts.push(MirInst::Call {
                dest: Some(res),
                target: CallTarget::from_name("c_outlined_1"),
                args: vec![clo, bx],
            });
            insts.push(MirInst::UnboxFloat { dest: out, value: res });
            caller.blocks[1].instructions = insts;
            caller.blocks[1].terminator = Terminator::Return(Some(out));
            let mut callee = lambda.clone();
            if opaque_cleanup {
                callee.blocks[0].instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("run_user_cleanup"),
                    args: Vec::new(),
                });
            }
            let mut functions = vec![callee, caller];
            release_direct_lambda_call_boxes(&mut functions);
            // Each release frees the ownership token taken where its box
            // was made; map it back to the box.
            let insts: Vec<&MirInst> = functions[1].blocks.iter().flat_map(|b| b.instructions.iter()).collect();
            let token_of: HashMap<VReg, VReg> = insts
                .iter()
                .filter_map(|inst| match inst {
                    MirInst::Call {
                        dest: Some(t),
                        target,
                        args,
                    } if target.name() == "rt_float_unscoped_token" => Some((*t, args[0])),
                    _ => None,
                })
                .collect();
            let released: Vec<VReg> = insts
                .iter()
                .filter_map(|inst| match inst {
                    MirInst::Call { target, args, .. } if target.name() == "rt_float_release_fresh" => {
                        Some(token_of[&args[0]])
                    }
                    _ => None,
                })
                .collect();
            assert_eq!(token_of.len(), released.len(), "one token per release");
            (released, bx, res)
        };
        let (released, bx, res) = caller_with_box_in(true, false);
        assert_eq!(released, vec![bx, res], "argument box and fresh answer are released");
        let (released, bx, res) = caller_with_box_in(false, false);
        assert!(
            !released.contains(&bx),
            "a box made in another block must not be released"
        );
        assert_eq!(released, vec![res]);
        let (released, bx, _) = caller_with_box_in(true, true);
        assert_eq!(released, vec![bx], "an opaque callee cannot confer an ownership token on return");
    }

    #[test]
    fn printed_box_float_releases_only_a_single_use_print_box() {
        let released_for = |sink: &str, same_block: bool| {
            let mut caller = MirFunction::new("p".to_string(), TypeId::I64, Visibility::Private);
            caller.closure_box_releases = true;
            let (raw, bx, other) = (caller.new_vreg(), caller.new_vreg(), caller.new_vreg());
            let body = caller.new_block();
            let make_box = MirInst::BoxFloat { dest: bx, value: raw };
            caller.blocks[0].instructions = vec![
                MirInst::ConstFloat { dest: raw, value: 1.5 },
                MirInst::ConstFloat { dest: other, value: 2.5 },
            ];
            caller.blocks[0].terminator = Terminator::Jump(body);
            let mut insts = Vec::new();
            if same_block {
                insts.push(make_box);
            } else {
                caller.blocks[0].instructions.push(make_box);
            }
            match sink {
                "return" => {
                    caller.blocks[1].instructions = insts;
                    caller.blocks[1].terminator = Terminator::Return(Some(bx));
                }
                "rt_any_add" | "rt_any_mul" => {
                    insts.push(MirInst::Call {
                        dest: Some(other),
                        target: CallTarget::from_name(sink),
                        args: vec![bx, other],
                    });
                    caller.blocks[1].instructions = insts;
                    caller.blocks[1].terminator = Terminator::Return(Some(other));
                }
                print_fn => {
                    insts.push(MirInst::Call {
                        dest: None,
                        target: CallTarget::from_name(print_fn),
                        args: vec![bx],
                    });
                    caller.blocks[1].instructions = insts;
                    caller.blocks[1].terminator = Terminator::Return(Some(other));
                }
            }
            let mut functions = vec![caller];
            release_direct_lambda_call_boxes(&mut functions);
            let insts: Vec<&MirInst> = functions[0].blocks.iter().flat_map(|b| b.instructions.iter()).collect();
            let token_of: HashMap<VReg, VReg> = insts
                .iter()
                .filter_map(|inst| match inst {
                    MirInst::Call {
                        dest: Some(t),
                        target,
                        args,
                    } if target.name() == "rt_float_unscoped_token" => Some((*t, args[0])),
                    _ => None,
                })
                .collect();
            let released = insts
                .iter()
                .filter_map(|inst| match inst {
                    MirInst::Call { target, args, .. } if target.name() == "rt_float_release_fresh" => {
                        Some(token_of[&args[0]])
                    }
                    _ => None,
                })
                .collect::<Vec<VReg>>();
            (released, bx)
        };
        let (released, bx) = released_for("print", true);
        assert_eq!(released, vec![bx]);
        let (released, bx) = released_for("rt_println_value", true);
        assert_eq!(released, vec![bx]);
        assert!(released_for("print", false).0.is_empty(), "cross-block box is kept");
        let (released, bx) = released_for("rt_any_mul", true);
        assert_eq!(released, vec![bx], "a product is a new value");
        assert!(released_for("rt_any_add", true).0.is_empty(), "any-arith operand may alias");
        assert!(released_for("return", true).0.is_empty(), "returned box escapes");
    }

    #[test]
    fn inline_does_not_forward_load_of_mutated_parameter_slot() {
        // Reproduces seed_jit_mut_list_parameter_handed_on_lost_2026-12-25 and
        // seed_jit_mut_f64_list_handed_on_replaced_2026-12-25: when an inlined
        // callee stores a new value into parameter 0 and then reloads parameter 0
        // (as `emit_mut_array_writeback_branch` does to compare `current != incoming`),
        // `remap_param_load` must NOT replace that Load with `Copy(entry_arg)`.
        use crate::hir::{BinOp, TypeId};
        use crate::mir::{MirLocal, Visibility};

        let mut inner = MirFunction::new("inner".to_string(), TypeId::VOID, Visibility::Private);
        inner.params.push(MirLocal {
            name: "r".to_string(),
            ty: TypeId::ANY,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        inner.params.push(MirLocal {
            name: "v".to_string(),
            ty: TypeId::ANY,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        let a0 = inner.new_vreg();
        let incoming = inner.new_vreg();
        let a1 = inner.new_vreg();
        let v_val = inner.new_vreg();
        let a0_w = inner.new_vreg();
        let a0_r = inner.new_vreg();
        let current = inner.new_vreg();
        let neq = inner.new_vreg();
        inner.blocks[0].instructions = vec![
            MirInst::LocalAddr { dest: a0, local_index: 0 },
            MirInst::Load { dest: incoming, addr: a0, ty: TypeId::ANY },
            MirInst::LocalAddr { dest: a1, local_index: 1 },
            MirInst::Load { dest: v_val, addr: a1, ty: TypeId::ANY },
            MirInst::LocalAddr { dest: a0_w, local_index: 0 },
            MirInst::Store { addr: a0_w, value: v_val, ty: TypeId::ANY },
            MirInst::LocalAddr { dest: a0_r, local_index: 0 },
            MirInst::Load { dest: current, addr: a0_r, ty: TypeId::ANY },
            MirInst::BinOp { dest: neq, op: BinOp::NotEq, left: current, right: incoming },
        ];
        inner.blocks[0].terminator = Terminator::Return(None);

        let mut outer = MirFunction::new("outer".to_string(), TypeId::VOID, Visibility::Public);
        outer.params.push(MirLocal {
            name: "r".to_string(),
            ty: TypeId::ANY,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        outer.params.push(MirLocal {
            name: "v".to_string(),
            ty: TypeId::ANY,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        let oa0 = outer.new_vreg();
        let or_val = outer.new_vreg();
        let oa1 = outer.new_vreg();
        let ov_val = outer.new_vreg();
        let call_res = outer.new_vreg();
        outer.blocks[0].instructions = vec![
            MirInst::LocalAddr { dest: oa0, local_index: 0 },
            MirInst::Load { dest: or_val, addr: oa0, ty: TypeId::ANY },
            MirInst::LocalAddr { dest: oa1, local_index: 1 },
            MirInst::Load { dest: ov_val, addr: oa1, ty: TypeId::ANY },
            MirInst::Call {
                dest: Some(call_res),
                target: CallTarget::from_name("inner"),
                args: vec![or_val, ov_val],
            },
        ];
        outer.blocks[0].terminator = Terminator::Return(None);

        let module = MirModule::new();
        let result = inline_small_pure_functions(&module, vec![inner, outer]);
        let inlined_outer = result.iter().find(|f| f.name == "outer").unwrap();
        let inlined_insts: Vec<&MirInst> = inlined_outer
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .collect();

        // Parameter 0 was mutated via Store, so the post-store reload must
        // remain a `Load` from the remapped slot, NOT `Copy { src: or_val }`.
        let binop = inlined_insts
            .iter()
            .find_map(|inst| match inst {
                MirInst::BinOp { op: BinOp::NotEq, left, right, .. } => Some((*left, *right)),
                _ => None,
            })
            .expect("inlined NotEq comparison");
        assert!(
            inlined_insts
                .iter()
                .any(|inst| matches!(inst, MirInst::Load { dest, .. } if *dest == binop.0)),
            "post-store reload of mutated parameter 0 must remain a Load, not a Copy of the entry arg: {inlined_insts:?}"
        );
        assert!(
            inlined_insts
                .iter()
                .any(|inst| matches!(inst, MirInst::Load { dest, .. } if *dest == binop.1)),
            "entry read of mutated parameter 0 must also read from its remapped slot: {inlined_insts:?}"
        );
    }
}
