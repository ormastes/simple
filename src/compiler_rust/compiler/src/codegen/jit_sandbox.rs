//! Sandbox lowering for hostile source compiled by the in-process JIT.
//!
//! A sandboxed module is an ordinary MIR module whose functions carry the
//! attribute `__jit_sandbox_state=<addr>`. Nothing else in the compiler sets
//! that attribute, so `simple run`, AOT and bootstrap lowering are unchanged.
//!
//! For a marked function the Cranelift lowering emits:
//! - at function entry: one fuel tick and a stack-limit check;
//! - before every retreating edge (an edge to an already translated block,
//!   which every CFG cycle contains): one fuel tick;
//! - before integer `/` and `%`: a zero-divisor check;
//! - before every codegen `trap`: a call that leaves the sandbox instead.
//!
//! All of them leave through `raise`, which unwinds to the entry trampoline
//! (`spl_jit_sandbox_enter`, runtime/csrc/jit_sandbox_trampoline.c). No signal
//! handler is involved.
//!
//! Design: doc/05_design/ui/web/simple_page_script_shared_execution.md

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{types, AbiParam, InstBuilder, MemFlags, Signature};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, Variable};

use crate::mir::MirFunction;

/// Attribute prefix that marks a MIR function as sandboxed.
pub const SANDBOX_ATTR_PREFIX: &str = "__jit_sandbox_state=";
/// Attribute marking the synthesized register-fuel inner body of a self-recursive sandboxed function.
pub const SANDBOX_REGFUEL_BODY_ATTR: &str = "__jit_sandbox_regfuel_body";
/// Attribute prefix on the public entry wrapper naming its register-fuel inner body.
pub const SANDBOX_REGFUEL_ENTRY_PREFIX: &str = "__jit_sandbox_regfuel_entry=";

/// Trap codes returned to the host. 0 is "no trap".
pub const TRAP_STEPS: i64 = 1;
pub const TRAP_DEADLINE: i64 = 2;
pub const TRAP_MEMORY: i64 = 3;
pub const TRAP_DIV_ZERO: i64 = 4;
pub const TRAP_STACK: i64 = 5;
pub const TRAP_CODE: i64 = 6;
pub const TRAP_DENIED_IMPORT: i64 = 7;
pub const TRAP_HOST: i64 = 8;

/// Fuel handed to compiled code between two deadline checks.
pub const FUEL_SLICE: i64 = 16384;

/// Per-instance budget state. Compiled code reads and writes `fuel` (offset 0)
/// and reads `stack_limit` (offset 8) through the address baked into it, so
/// the layout of the first two fields is ABI.
#[repr(C)]
pub struct SandboxState {
    /// Ticks left in the current slice. Compiled code decrements it and calls
    /// the slow path when it goes negative.
    pub fuel: i64,
    /// Lowest stack address compiled code may enter a function at.
    pub stack_limit: u64,
    /// Ticks not yet handed out to a slice.
    pub reserve: i64,
    /// Step limit of the running task.
    pub step_limit: i64,
    /// Monotonic deadline of the running task; `None` when unbounded.
    pub deadline: Option<std::time::Instant>,
    /// The same deadline on the `now_ticks` clock, read after every runtime
    /// call; 0 when unbounded.
    pub deadline_ticks: u64,
    /// Sticky budget trap of the running task (0 while it may run).
    pub stop: i64,
    /// Heap growth the running task may cause, in bytes; 0 when unbounded.
    pub memory_limit: usize,
    /// Live heap bytes (`mem_trace::live`) when the task began.
    pub memory_base: usize,
}

impl SandboxState {
    pub fn new() -> Self {
        Self {
            fuel: -1,
            stack_limit: u64::MAX,
            reserve: 0,
            step_limit: 0,
            deadline: None,
            deadline_ticks: 0,
            stop: TRAP_STEPS,
            memory_limit: 0,
            memory_base: 0,
        }
    }

    /// Start a task with `steps` ticks, an optional deadline and an optional
    /// heap-growth limit in bytes (0 = unbounded).
    pub fn begin_task(
        &mut self,
        steps: i64,
        deadline: Option<std::time::Instant>,
        memory_limit: usize,
        stack_limit: u64,
    ) {
        self.memory_limit = memory_limit;
        self.memory_base = crate::mem_trace::live();
        let steps = steps.max(0);
        let first = steps.min(FUEL_SLICE);
        self.step_limit = steps;
        self.fuel = first;
        self.reserve = steps - first;
        self.deadline = deadline;
        self.deadline_ticks = match deadline {
            Some(deadline) => {
                let left = deadline
                    .saturating_duration_since(std::time::Instant::now())
                    .as_micros() as u64;
                (now_ticks() + left.saturating_mul(ticks_per_second()) / 1_000_000).max(1)
            }
            None => 0,
        };
        self.stack_limit = stack_limit;
        self.stop = 0;
    }

    /// Ticks charged since `begin_task`.
    pub fn steps_used(&self) -> i64 {
        let unspent = self.reserve + self.fuel.max(0);
        (self.step_limit - unspent).clamp(0, self.step_limit)
    }
}

impl Default for SandboxState {
    fn default() -> Self {
        Self::new()
    }
}

extern "C" {
    fn spl_jit_sandbox_raise(code: i64) -> !;
}

/// Leave the sandbox with `code`. Never returns.
pub extern "C" fn sandbox_raise(code: i64) -> ! {
    // SAFETY: only compiled sandbox code and its helpers call this, and they
    // run below `spl_jit_sandbox_enter`. The C side aborts when no frame is
    // active.
    unsafe { spl_jit_sandbox_raise(code) }
}

/// Bound for every import a sandboxed module is not allowed to resolve.
pub extern "C" fn sandbox_denied_import() -> ! {
    sandbox_raise(TRAP_DENIED_IMPORT)
}

/// Called by compiled code when the slice is spent or the stack limit is hit.
///
/// # Safety
/// `state` is the address baked into the calling code, owned by a live
/// sandbox instance.
pub unsafe extern "C" fn sandbox_slow_path(state: *mut SandboxState) {
    let s = &mut *state;
    if s.fuel >= 0 {
        // The fuel branch was not taken, so the stack check was.
        sandbox_raise(TRAP_STACK);
    }
    if s.stop != 0 {
        sandbox_raise(s.stop);
    }
    if let Some(deadline) = s.deadline {
        if std::time::Instant::now() >= deadline {
            s.stop = TRAP_DEADLINE;
            sandbox_raise(TRAP_DEADLINE);
        }
    }
    // Sampled once per slice: the process-wide live heap, which the seed's
    // tracking allocator maintains. A single runtime call can overshoot.
    if s.memory_limit > 0 && crate::mem_trace::live().saturating_sub(s.memory_base) > s.memory_limit {
        s.stop = TRAP_MEMORY;
        sandbox_raise(TRAP_MEMORY);
    }
    let next = s.reserve.min(FUEL_SLICE);
    if next <= 0 {
        s.reserve = 0;
        s.stop = TRAP_STEPS;
        sandbox_raise(TRAP_STEPS);
    }
    s.reserve -= next;
    // This tick is the first one paid from the new slice.
    s.fuel = next - 1;
}

/// Sub-slice handed to a self-recursive register-fuel body between two stack/refill checks.
/// Bounded-frame candidates (`<= 6` params, `<= 16` locals, `<= 32` MIR instructions ->
/// worst-case frame with live spills + saved registers `<= 512` B, typically `32..64` B)
/// grow the stack by at most `512 * 512 B = 256 KiB` (`<= STACK_RESERVE_BYTES / 2`),
/// keeping at least a 2x margin (`>= 256 KiB`) inside `STACK_RESERVE_BYTES` (`512 KiB`)
/// for `sandbox_regfuel_refill` and trap teardown before the OS guard page.
pub const REGFUEL_SLICE: i64 = 512;

/// Carve the initial register-fuel sub-slice out of `state.fuel` and check
/// `sp < state.stack_limit` when entering a self-recursive register-fuel wrapper.
///
/// # Safety
/// `state` must point to the live `SandboxState` owned by the running call.
pub unsafe extern "C" fn sandbox_regfuel_enter(state: *mut SandboxState, sp: u64) -> i64 {
    let s = &mut *state;
    if sp < s.stack_limit {
        sandbox_raise(TRAP_STACK);
    }
    let take = s.fuel.clamp(0, REGFUEL_SLICE);
    s.fuel -= take;
    take
}

/// Refill a spent register-fuel sub-slice (when `reg_fuel` went negative to `-1`)
/// and check `sp < state.stack_limit` once per `REGFUEL_SLICE` ticks.
///
/// # Safety
/// `state` must point to the live `SandboxState` owned by the running call.
pub unsafe extern "C" fn sandbox_regfuel_refill(state: *mut SandboxState, sp: u64) -> i64 {
    let s = &mut *state;
    if s.stop != 0 {
        sandbox_raise(s.stop);
    }
    let take = if s.fuel > 0 {
        let take = s.fuel.min(REGFUEL_SLICE);
        s.fuel -= take;
        take
    } else {
        if let Some(deadline) = s.deadline {
            if std::time::Instant::now() >= deadline {
                s.stop = TRAP_DEADLINE;
                sandbox_raise(TRAP_DEADLINE);
            }
        }
        if s.memory_limit > 0 && crate::mem_trace::live().saturating_sub(s.memory_base) > s.memory_limit {
            s.stop = TRAP_MEMORY;
            sandbox_raise(TRAP_MEMORY);
        }
        let next = s.reserve.min(FUEL_SLICE);
        if next <= 0 {
            s.fuel = -1;
            s.reserve = 0;
            s.stop = TRAP_STEPS;
            sandbox_raise(TRAP_STEPS);
        }
        s.reserve -= next;
        let take = next.min(REGFUEL_SLICE);
        s.fuel = next - take;
        take
    };
    let remaining = take - 1;
    if sp < s.stack_limit {
        s.fuel += remaining.max(0);
        sandbox_raise(TRAP_STACK);
    }
    remaining
}
/// The sandbox state address of a marked function.
pub fn sandbox_state_addr(func: &MirFunction) -> Option<i64> {
    func.attributes
        .iter()
        .find_map(|attr| attr.strip_prefix(SANDBOX_ATTR_PREFIX))
        .and_then(|addr| addr.parse::<i64>().ok())
}

/// True when `func` is a synthesized self-recursive inner body carrying `(fuel, stack_limit)` in registers.
pub fn is_sandbox_regfuel_body(func: &MirFunction) -> bool {
    func.attributes.iter().any(|attr| attr == SANDBOX_REGFUEL_BODY_ATTR)
}

/// Target inner body name when `func` is the thin entry wrapper for a register-fuel function.
pub fn sandbox_regfuel_entry_target(func: &MirFunction) -> Option<&str> {
    func.attributes
        .iter()
        .find_map(|attr| attr.strip_prefix(SANDBOX_REGFUEL_ENTRY_PREFIX))
}

/// True when `inst` emits zero runtime work or calls (e.g. scalar `Drop` / `EndScope`).
#[inline]
fn is_noop_sandbox_mir_inst(inst: &crate::mir::MirInst) -> bool {
    use crate::mir::MirInst;
    match inst {
        MirInst::Drop { ty, .. } => super::instr::is_drop_scalar_type(*ty),
        MirInst::EndScope { .. } => true,
        _ => false,
    }
}

/// True when `op` lowers exclusively to inline scalar ALU/FP/comparison
/// Cranelift instructions (no runtime call, no trap branch, no inline loop)
/// when its operands are primitive scalars.
#[inline]
fn is_pure_inline_binop(op: crate::hir::BinOp) -> bool {
    use crate::hir::BinOp;
    matches!(
        op,
        BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::ShiftLeft
            | BinOp::ShiftRight
            | BinOp::Lt
            | BinOp::Gt
            | BinOp::LtEq
            | BinOp::GtEq
            | BinOp::Eq
            | BinOp::NotEq
            | BinOp::Is
            | BinOp::And
            | BinOp::AndSuspend
            | BinOp::Or
            | BinOp::OrSuspend
    )
}

/// True when `func` contains any call instruction (or runtime-backed `BinOp`)
/// that can grow the call stack. Leaf functions have a statically bounded frame
/// (`<= MAX_FUNCTION_SLOTS * 8` bytes, well inside `STACK_RESERVE_BYTES`) and
/// cannot recurse, so they need no stack check.
pub fn func_needs_stack_check(func: &MirFunction) -> bool {
    use crate::hir::BinOp;
    use crate::mir::MirInst;
    if !func.params.iter().all(|p| super::instr::is_drop_scalar_type(p.ty))
        || !func.locals.iter().all(|l| super::instr::is_drop_scalar_type(l.ty))
    {
        return true;
    }
    func.blocks.iter().any(|block| {
        block.instructions.iter().any(|inst| {
            !is_noop_sandbox_mir_inst(inst)
                && !matches!(
                    inst,
                    MirInst::ConstInt { .. }
                        | MirInst::ConstFloat { .. }
                        | MirInst::ConstBool { .. }
                        | MirInst::Copy { .. }
                        | MirInst::UnaryOp { .. }
                        | MirInst::Cast { .. }
                        | MirInst::LocalAddr { .. }
                        | MirInst::Load { .. }
                        | MirInst::Store { .. }
                        | MirInst::BinOp {
                            op: BinOp::Add
                                | BinOp::Sub
                                | BinOp::Mul
                                | BinOp::Div
                                | BinOp::Mod
                                | BinOp::BitAnd
                                | BinOp::BitOr
                                | BinOp::BitXor
                                | BinOp::ShiftLeft
                                | BinOp::ShiftRight
                                | BinOp::Lt
                                | BinOp::Gt
                                | BinOp::LtEq
                                | BinOp::GtEq
                                | BinOp::Eq
                                | BinOp::NotEq
                                | BinOp::Is
                                | BinOp::And
                                | BinOp::AndSuspend
                                | BinOp::Or
                                | BinOp::OrSuspend,
                            ..
                        }
                )
        })
    })
}

/// True when every block in `func.blocks` has a unique `BlockId` and every CFG
/// terminator edge points strictly forward in `func.blocks` order (`succ_idx > i`).
/// This is a strict topological order proof: the CFG is guaranteed acyclic (zero
/// loops or self-edges) and guaranteed to have zero retreating edges during
/// `compile_function_body`'s linear block translation.
fn cfg_has_strict_forward_block_order(func: &MirFunction) -> bool {
    let mut block_index = std::collections::HashMap::with_capacity(func.blocks.len());
    for (idx, block) in func.blocks.iter().enumerate() {
        if block_index.insert(block.id, idx).is_some() {
            return false;
        }
    }
    if !block_index.contains_key(&func.entry_block) {
        return false;
    }
    for (idx, block) in func.blocks.iter().enumerate() {
        for succ in block.terminator.successors() {
            if !block_index.get(&succ).is_some_and(|&succ_idx| succ_idx > idx) {
                return false;
            }
        }
    }
    true
}

/// Compute a strict topological ordering of all blocks reachable from
/// `func.entry_block` via 3-color DFS, returning `None` if:
/// - `func.blocks` has duplicate `BlockId`s or lacks `func.entry_block`,
/// - any reachable terminator targets an unknown `BlockId`, or
/// - the reachable CFG contains ANY cycle (back-edge or self-loop).
///
/// Unreachable dead blocks (such as a post-`return` merge stub left by `if`
/// lowering) are excluded from the returned topological order so they can be
/// pruned from the synthesized register-fuel body.
fn reachable_cfg_topological_order(func: &MirFunction) -> Option<Vec<crate::mir::BlockId>> {
    use crate::mir::BlockId;
    let mut block_index = std::collections::HashMap::with_capacity(func.blocks.len());
    for (idx, block) in func.blocks.iter().enumerate() {
        if block_index.insert(block.id, idx).is_some() {
            return None;
        }
    }
    let &entry_idx = block_index.get(&func.entry_block)?;

    // 0 = unvisited, 1 = on active DFS stack (gray), 2 = finished (black).
    let mut color = vec![0u8; func.blocks.len()];
    let mut postorder: Vec<BlockId> = Vec::with_capacity(func.blocks.len());

    enum Frame {
        Enter(usize),
        Exit(usize),
    }
    let mut stack = vec![Frame::Enter(entry_idx)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Enter(idx) => {
                if color[idx] == 2 {
                    continue;
                }
                if color[idx] == 1 {
                    // Already gray via another path on stack -> cycle.
                    return None;
                }
                color[idx] = 1;
                stack.push(Frame::Exit(idx));
                let succs = func.blocks[idx].terminator.successors();
                for succ in succs.into_iter().rev() {
                    let &succ_idx = block_index.get(&succ)?;
                    if color[succ_idx] == 1 {
                        // Back-edge or self-edge -> reachable loop! Reject.
                        return None;
                    }
                    if color[succ_idx] == 0 {
                        stack.push(Frame::Enter(succ_idx));
                    }
                }
            }
            Frame::Exit(idx) => {
                color[idx] = 2;
                postorder.push(func.blocks[idx].id);
            }
        }
    }

    postorder.reverse();
    // Belt-and-suspenders verification: every reachable edge goes strictly forward.
    let mut topo_pos = std::collections::HashMap::with_capacity(postorder.len());
    for (pos, &bid) in postorder.iter().enumerate() {
        topo_pos.insert(bid, pos);
    }
    if topo_pos.get(&func.entry_block) != Some(&0) {
        return None;
    }
    for (pos, &bid) in postorder.iter().enumerate() {
        let idx = block_index[&bid];
        for succ in func.blocks[idx].terminator.successors() {
            if !topo_pos.get(&succ).is_some_and(|&succ_pos| succ_pos > pos) {
                return None;
            }
        }
    }
    Some(postorder)
}

fn self_recursive_regfuel_plan(func: &MirFunction) -> Option<Vec<crate::mir::BlockId>> {
    use crate::mir::{MirInst, Terminator, VReg};
    if func.blocks.is_empty()
        || func.name == "main"
        || func.name.starts_with("__")
        || func.params.len() > 6
        || func.locals.len() > 16
        || !super::instr::is_drop_scalar_type(func.return_type)
        || !func.params.iter().all(|p| super::instr::is_drop_scalar_type(p.ty))
        || !func.locals.iter().all(|l| super::instr::is_drop_scalar_type(l.ty))
        || super::shared::implicit_local_param_slots(func) != 0
        || !func.outlined_bodies.is_empty()
        || func.generator_states.is_some()
        || func.async_states.is_some()
        || func.fresh_closure_call_ids.as_ref().is_some_and(|m| !m.is_empty())
    {
        return None;
    }
    let topo_blocks = reachable_cfg_topological_order(func)?;
    let block_index: std::collections::HashMap<crate::mir::BlockId, usize> =
        func.blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect();

    let mut local_addrs: std::collections::HashSet<VReg> = std::collections::HashSet::new();
    for &bid in &topo_blocks {
        for inst in &func.blocks[block_index[&bid]].instructions {
            if let MirInst::LocalAddr { dest, .. } = inst {
                local_addrs.insert(*dest);
            }
        }
    }

    let mut total_insts: usize = 0;
    let mut has_self_call = false;
    for &bid in &topo_blocks {
        let block = &func.blocks[block_index[&bid]];
        if !matches!(
            block.terminator,
            Terminator::Return(_) | Terminator::Jump(_) | Terminator::Branch { .. } | Terminator::Switch { .. }
        ) {
            return None;
        }
        for inst in &block.instructions {
            if is_noop_sandbox_mir_inst(inst) {
                continue;
            }
            total_insts += 1;
            if total_insts > 32 {
                return None;
            }
            match inst {
                MirInst::ConstInt { .. }
                | MirInst::ConstFloat { .. }
                | MirInst::ConstBool { .. }
                | MirInst::Copy { .. }
                | MirInst::UnaryOp { .. }
                | MirInst::LocalAddr { .. } => {}
                MirInst::Cast { from_ty, to_ty, .. }
                    if super::instr::is_drop_scalar_type(*from_ty)
                        && super::instr::is_drop_scalar_type(*to_ty) => {}
                MirInst::Load { addr, ty, .. } | MirInst::Store { addr, ty, .. }
                    if local_addrs.contains(addr) && super::instr::is_drop_scalar_type(*ty) => {}
                MirInst::BinOp { op, .. } if is_pure_inline_binop(*op) => {}
                MirInst::Call { target, args, .. }
                    if target.name() == func.name && args.len() == func.params.len() =>
                {
                    has_self_call = true;
                }
                _ => return None,
            }
        }
    }
    has_self_call.then_some(topo_blocks)
}

#[cfg(test)]
fn is_self_recursive_regfuel_candidate(func: &MirFunction) -> bool {
    self_recursive_regfuel_plan(func).is_some()
}

/// Mark every function as sandboxed against the state at `state_addr`, and
/// split pure self-recursive functions into a thin memory-syncing entry wrapper
/// plus a register-fuel inner body so recursive calls touch no memory for fuel
/// or stack-limit checks between slices.
pub fn mark_functions_sandboxed(functions: &mut Vec<MirFunction>, state_addr: i64) {
    use crate::mir::{BlockId, CallTarget, MirBlock, MirInst, Terminator, VReg};
    let attr = format!("{SANDBOX_ATTR_PREFIX}{state_addr}");
    for func in functions.iter_mut() {
        func.attributes.retain(|a| {
            !a.starts_with(SANDBOX_ATTR_PREFIX)
                && a != SANDBOX_REGFUEL_BODY_ATTR
                && !a.starts_with(SANDBOX_REGFUEL_ENTRY_PREFIX)
        });
        func.attributes.push(attr.clone());
    }
    let existing_names: std::collections::HashSet<String> = functions.iter().map(|f| f.name.clone()).collect();
    let mut synthesized: Vec<MirFunction> = Vec::new();
    for func in functions.iter_mut() {
        let Some(topo_blocks) = self_recursive_regfuel_plan(func) else {
            continue;
        };
        let body_name = format!("__sandbox_regfuel__{}", func.name);
        if existing_names.contains(&body_name) {
            continue;
        }
        let orig_name = func.name.clone();
        let mut body_func = func.clone();
        body_func.name = body_name.clone();
        body_func.visibility = simple_parser::ast::Visibility::Private;
        let block_map: std::collections::HashMap<BlockId, MirBlock> =
            body_func.blocks.drain(..).map(|b| (b.id, b)).collect();
        body_func.blocks = topo_blocks
            .into_iter()
            .filter_map(|bid| block_map.get(&bid).cloned())
            .collect();
        debug_assert!(cfg_has_strict_forward_block_order(&body_func));
        debug_assert_eq!(super::shared::implicit_local_param_slots(&body_func), 0);
        for block in &mut body_func.blocks {
            for inst in &mut block.instructions {
                if let MirInst::Call { target, .. } = inst {
                    if target.name() == orig_name {
                        *target = CallTarget::Pure(body_name.clone());
                    }
                }
            }
        }
        body_func.attributes.push(SANDBOX_REGFUEL_BODY_ATTR.to_string());

        // Replace `func`'s MIR blocks with a 1-block reference to `body_name` so
        // `referenced_call_names` keeps `body_name` declared; `compile_function_body`
        // lowers `SANDBOX_REGFUEL_ENTRY_PREFIX` directly to the load-call-store wrapper.
        let mut entry_block = MirBlock::new(BlockId(0));
        entry_block.instructions.push(MirInst::Call {
            dest: Some(VReg(0)),
            target: CallTarget::Pure(body_name.clone()),
            args: Vec::new(),
        });
        entry_block.terminator = Terminator::Return(Some(VReg(0)));
        func.blocks = vec![entry_block];
        func.entry_block = BlockId(0);
        func.locals.clear();
        func.attributes
            .push(format!("{SANDBOX_REGFUEL_ENTRY_PREFIX}{body_name}"));
        synthesized.push(body_func);
    }
    functions.extend(synthesized);
}

fn call_helper(builder: &mut FunctionBuilder, call_conv: CallConv, helper: usize, arg: cranelift_codegen::ir::Value) {
    let mut sig = Signature::new(call_conv);
    sig.params.push(AbiParam::new(types::I64));
    let sig_ref = builder.import_signature(sig);
    let callee = builder.ins().iconst(types::I64, helper as i64);
    builder.ins().call_indirect(sig_ref, callee, &[arg]);
}

/// Emit one fuel tick, plus the stack-limit check when `check_stack`.
/// Leaves the builder in a fresh sealed block that the caller continues in.
pub fn emit_tick(builder: &mut FunctionBuilder, call_conv: CallConv, state_addr: i64, check_stack: bool) {
    let flags = MemFlags::trusted();
    let state = builder.ins().iconst(types::I64, state_addr);
    let fuel = builder.ins().load(types::I64, flags, state, 0);
    let fuel = builder.ins().iadd_imm(fuel, -1);
    builder.ins().store(flags, fuel, state, 0);

    let cold = builder.create_block();
    let cont = builder.create_block();
    builder.set_cold_block(cold);
    let spent = builder.ins().icmp_imm(IntCC::SignedLessThan, fuel, 0);
    if check_stack {
        let stack_check = builder.create_block();
        builder.ins().brif(spent, cold, &[], stack_check, &[]);
        builder.switch_to_block(stack_check);
        builder.seal_block(stack_check);
        let sp = builder.ins().get_stack_pointer(types::I64);
        let limit = builder.ins().load(types::I64, flags, state, 8);
        let below = builder.ins().icmp(IntCC::UnsignedLessThan, sp, limit);
        builder.ins().brif(below, cold, &[], cont, &[]);
    } else {
        builder.ins().brif(spent, cold, &[], cont, &[]);
    }

    builder.switch_to_block(cold);
    builder.seal_block(cold);
    let state_cold = builder.ins().iconst(types::I64, state_addr);
    call_helper(
        builder,
        call_conv,
        sandbox_slow_path as *const () as usize,
        state_cold,
    );
    builder.ins().jump(cont, &[]);

    builder.switch_to_block(cont);
    builder.seal_block(cont);
}

/// True when no instruction of `func` can run other sandboxed code (a call
/// into the module, a closure, a host function, or a runtime comparison/pow
/// call), so nothing but this function's own ticks changes the fuel cell while
/// it runs. Its loops may then carry the fuel in a register: a
/// load-decrement-store on the cell at every back-edge is a loop-carried
/// dependency through memory, which costs more than the body of a small loop.
pub fn fuel_in_register(func: &MirFunction) -> bool {
    !func_needs_stack_check(func)
}

/// Set `fuel_var` from the fuel cell (after the entry tick, and after the
/// slow path refilled the cell).
pub fn emit_load_fuel(builder: &mut FunctionBuilder, state_addr: i64, fuel_var: Variable) {
    let state = builder.ins().iconst(types::I64, state_addr);
    let fuel = builder.ins().load(types::I64, MemFlags::trusted(), state, 0);
    builder.def_var(fuel_var, fuel);
}

/// Flush `fuel_var` back to the fuel cell `[state + 0]` on function exit or cold trap.
pub fn emit_store_fuel(builder: &mut FunctionBuilder, state_addr: i64, fuel_var: Variable) {
    let fuel = builder.use_var(fuel_var);
    let state = builder.ins().iconst(types::I64, state_addr);
    builder.ins().store(MemFlags::trusted(), fuel, state, 0);
}

/// Entry tick for a `SANDBOX_REGFUEL_BODY_ATTR` function: pure 2-instruction
/// register decrement + branch (`subs fuel, fuel, #1; b.lt cold`), with zero
/// memory accesses and stack-limit check amortized once per `REGFUEL_SLICE` in `cold`.
pub fn emit_regfuel_entry_tick(
    builder: &mut FunctionBuilder,
    call_conv: CallConv,
    state_addr: i64,
    fuel_var: Variable,
) {
    let fuel = builder.use_var(fuel_var);
    let fuel = builder.ins().iadd_imm(fuel, -1);
    builder.def_var(fuel_var, fuel);

    let cold = builder.create_block();
    let cont = builder.create_block();
    builder.set_cold_block(cold);

    let spent = builder.ins().icmp_imm(IntCC::SignedLessThan, fuel, 0);
    builder.ins().brif(spent, cold, &[], cont, &[]);

    builder.switch_to_block(cold);
    builder.seal_block(cold);
    let state_cold = builder.ins().iconst(types::I64, state_addr);
    let sp = builder.ins().get_stack_pointer(types::I64);
    let mut sig = Signature::new(call_conv);
    sig.params.push(AbiParam::new(types::I64));
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
    let sig_ref = builder.import_signature(sig);
    let callee = builder.ins().iconst(types::I64, sandbox_regfuel_refill as *const () as usize as i64);
    let call = builder.ins().call_indirect(sig_ref, callee, &[state_cold, sp]);
    let refilled = builder.inst_results(call)[0];
    builder.def_var(fuel_var, refilled);
    builder.ins().jump(cont, &[]);

    builder.switch_to_block(cont);
    builder.seal_block(cont);
}

/// A back-edge tick for a `fuel_in_register` function: decrement the
/// register copy with no memory store on the hot path; the fuel cell is synced
/// only in the cold refill block, on cold trap exits, and on function return.
/// Leaves the builder in a fresh sealed block.
pub fn emit_tick_in_register(builder: &mut FunctionBuilder, call_conv: CallConv, state_addr: i64, fuel_var: Variable) {
    let flags = MemFlags::trusted();
    let fuel = builder.use_var(fuel_var);
    let fuel = builder.ins().iadd_imm(fuel, -1);
    builder.def_var(fuel_var, fuel);

    let cold = builder.create_block();
    let cont = builder.create_block();
    builder.set_cold_block(cold);
    let spent = builder.ins().icmp_imm(IntCC::SignedLessThan, fuel, 0);
    builder.ins().brif(spent, cold, &[], cont, &[]);

    builder.switch_to_block(cold);
    builder.seal_block(cold);
    let state_cold = builder.ins().iconst(types::I64, state_addr);
    builder.ins().store(flags, fuel, state_cold, 0);
    call_helper(
        builder,
        call_conv,
        sandbox_slow_path as *const () as usize,
        state_cold,
    );
    emit_load_fuel(builder, state_addr, fuel_var);
    builder.ins().jump(cont, &[]);

    builder.switch_to_block(cont);
    builder.seal_block(cont);
}

/// Emit a call that leaves the sandbox with `code`. The caller still emits its
/// own terminating `trap` after it.
pub fn emit_raise(builder: &mut FunctionBuilder, call_conv: CallConv, code: i64) {
    let code = builder.ins().iconst(types::I64, code);
    call_helper(builder, call_conv, sandbox_raise as *const () as usize, code);
}

/// `emit_raise(TRAP_CODE)` when `func` is sandboxed; nothing otherwise. Placed
/// before every codegen `trap` so a sandboxed module never executes `ud2`.
pub fn emit_raise_before_trap(builder: &mut FunctionBuilder, func: &MirFunction, call_conv: CallConv) {
    if sandbox_state_addr(func).is_some() {
        emit_raise(builder, call_conv, TRAP_CODE);
    }
}

/// Guard a struct receiver before an inline field access: a nil receiver
/// (which masks to a null pointer) or any other value below the first mapped
/// page leaves the sandbox with `TRAP_CODE` instead of faulting. This does
/// NOT validate a forged non-null pointer. Leaves the builder in a fresh
/// sealed block.
pub fn emit_low_pointer_guard(
    builder: &mut FunctionBuilder,
    call_conv: CallConv,
    receiver: cranelift_codegen::ir::Value,
) {
    let trap_block = builder.create_block();
    let ok_block = builder.create_block();
    builder.set_cold_block(trap_block);
    let pointer = builder.ins().band_imm(receiver, !0x7i64);
    let is_low = builder.ins().icmp_imm(IntCC::UnsignedLessThan, pointer, 65536);
    builder.ins().brif(is_low, trap_block, &[], ok_block, &[]);

    builder.switch_to_block(trap_block);
    builder.seal_block(trap_block);
    emit_raise(builder, call_conv, TRAP_CODE);
    builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(16));

    builder.switch_to_block(ok_block);
    builder.seal_block(ok_block);
}

/// Guard an integer divisor: a zero divisor leaves the sandbox with
/// `TRAP_DIV_ZERO`. Leaves the builder in a fresh sealed block.
pub fn emit_div_zero_guard(builder: &mut FunctionBuilder, call_conv: CallConv, divisor: cranelift_codegen::ir::Value) {
    emit_div_zero_guard_with_fuel(builder, call_conv, divisor, None);
}

/// Like [`emit_div_zero_guard`], also flushing a register-carried `fuel_var`
/// to `[state + 0]` in the cold trap block before leaving the sandbox.
pub fn emit_div_zero_guard_with_fuel(
    builder: &mut FunctionBuilder,
    call_conv: CallConv,
    divisor: cranelift_codegen::ir::Value,
    flush_fuel: Option<(i64, Variable)>,
) {
    let trap_block = builder.create_block();
    let ok_block = builder.create_block();
    builder.set_cold_block(trap_block);
    let is_zero = builder.ins().icmp_imm(IntCC::Equal, divisor, 0);
    builder.ins().brif(is_zero, trap_block, &[], ok_block, &[]);

    builder.switch_to_block(trap_block);
    builder.seal_block(trap_block);
    if let Some((state_addr, fuel_var)) = flush_fuel {
        emit_store_fuel(builder, state_addr, fuel_var);
    }
    emit_raise(builder, call_conv, TRAP_DIV_ZERO);
    builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(15));

    builder.switch_to_block(ok_block);
    builder.seal_block(ok_block);
}

// ---------------------------------------------------------------------------
// Thread state while compiled sandbox code runs
// ---------------------------------------------------------------------------

extern "C" {
    fn spl_jit_sandbox_install_fault_guard() -> i64;
    fn spl_jit_sandbox_arm(armed: i64, stack_low: u64) -> i64;
    fn spl_jit_sandbox_active() -> i64;
    fn spl_jit_sandbox_set_panic_pending(pending: i64);
}

thread_local! {
    /// Budget cell of the sandboxed call running on this thread; null while
    /// the thread runs host code (also inside a host function called from
    /// compiled code).
    static ACTIVE_STATE: std::cell::Cell<*mut SandboxState> = const { std::cell::Cell::new(std::ptr::null_mut()) };
}

/// What `enter_compiled` or `suspend_compiled` replaced; hand it back to
/// `leave_compiled`.
pub struct CompiledScope {
    state: *mut SandboxState,
    armed: i64,
    guard: (usize, usize),
    /// `simple_runtime::sandbox_exit` thread mark (long runtime calls poll).
    polling: bool,
}

/// Runtime sites that would end the process leave the sandbox instead while
/// compiled code runs on this thread (runtime/src/sandbox_exit.rs). A size the
/// guest chose that cannot be allocated is a memory-budget trap.
extern "C" fn sandbox_fatal_hook(kind: i64) {
    let state = ACTIVE_STATE.with(|s| s.get());
    if state.is_null() {
        return;
    }
    if kind == simple_runtime::sandbox_exit::FATAL_MEMORY {
        // SAFETY: set by `enter_compiled` for the call running on this thread.
        unsafe { (*state).stop = TRAP_MEMORY };
        sandbox_raise(TRAP_MEMORY);
    }
    if kind == simple_runtime::sandbox_exit::FATAL_DIV_ZERO {
        sandbox_raise(TRAP_DIV_ZERO);
    }
    sandbox_raise(TRAP_CODE);
}

/// Long runtime calls poll here (runtime/src/sandbox_exit.rs): leave the
/// sandbox once the task is past its deadline.
extern "C" fn sandbox_poll_hook() {
    let state = ACTIVE_STATE.with(|s| s.get());
    if !state.is_null() {
        // SAFETY: set by `enter_compiled` for the call running on this thread.
        unsafe { check_deadline(&mut *state) };
    }
}

/// Leave the sandbox with `TRAP_DEADLINE` when `state`'s task is past it.
#[inline]
fn check_deadline(state: &mut SandboxState) {
    if state.deadline_ticks != 0 && now_ticks() >= state.deadline_ticks {
        state.stop = TRAP_DEADLINE;
        sandbox_raise(TRAP_DEADLINE);
    }
}

/// Poll the active sandbox task's deadline on this thread (used by linear
/// sandbox runtime wrappers).
#[inline]
pub fn poll_active_deadline() {
    let state = ACTIVE_STATE.with(|s| s.get());
    if !state.is_null() {
        // SAFETY: `state` is valid while compiled sandbox code runs on this thread.
        unsafe { check_deadline(&mut *state) };
    }
}

/// Charge one fuel tick to the running sandbox task, for a helper that compiled
/// code calls instead of an inline instruction. A spent slice takes the same
/// slow path as compiled code, so the step limit, the deadline and the memory
/// limit are all read at least once per `FUEL_SLICE` ticks. The caller must hold
/// no lock: this may leave the sandbox. Only for code that keeps its fuel in the
/// cell, which `func_needs_stack_check` ensures for every function with a call.
#[inline]
pub fn tick_active_task() {
    let state = ACTIVE_STATE.with(|s| s.get());
    if !state.is_null() {
        // SAFETY: `state` is valid while compiled sandbox code runs on this thread.
        unsafe {
            (*state).fuel -= 1;
            if (*state).fuel < 0 {
                sandbox_slow_path(state);
            }
        }
    }
}

/// True when allocating `extra_bytes` more would exceed the active sandbox
/// task's `memory_limit` on this thread (without raising yet, allowing callers
/// to drop temporary Rust buffers before trapping).
#[inline]
pub fn would_exceed_active_memory_allowance(extra_bytes: usize) -> bool {
    let state = ACTIVE_STATE.with(|s| s.get());
    if state.is_null() {
        return false;
    }
    // SAFETY: `state` is valid while compiled sandbox code runs on this thread.
    let s = unsafe { &*state };
    if s.memory_limit == 0 {
        return false;
    }
    let live_growth = crate::mem_trace::live().saturating_sub(s.memory_base);
    live_growth.saturating_add(extra_bytes) > s.memory_limit
}

/// Record `TRAP_MEMORY` on the active `SandboxState` (if any) and leave the sandbox.
pub fn raise_active_memory_limit() -> ! {
    let state = ACTIVE_STATE.with(|s| s.get());
    if !state.is_null() {
        // SAFETY: `state` is valid while compiled sandbox code runs on this thread.
        unsafe { (*state).stop = TRAP_MEMORY };
    }
    sandbox_raise(TRAP_MEMORY)
}

/// Check whether allocating `extra_bytes` more (on top of `extra_non_transient`
/// C-heap bytes already allocated during this task) would exceed the active
/// sandbox task's `memory_limit`; if so, leave immediately with `TRAP_MEMORY`.
#[inline]
pub fn check_active_memory_allowance(extra_bytes: usize) {
    if would_exceed_active_memory_allowance(extra_bytes) {
        raise_active_memory_limit();
    }
}

// ---------------------------------------------------------------------------
// Active host Cranelift JIT table (hybrid `simple run` sandbox callbacks)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostJitArgKind {
    Int,
    Float,
    Bool,
    Text,
    Void,
    Any,
    Unsupported,
}

impl HostJitArgKind {
    pub fn from_type_id(ty: crate::hir::TypeId) -> Self {
        use crate::hir::TypeId;
        match ty {
            TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::I64
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::U64 => Self::Int,
            TypeId::F64 => Self::Float,
            TypeId::BOOL => Self::Bool,
            TypeId::STRING => Self::Text,
            TypeId::VOID | TypeId::NIL => Self::Void,
            TypeId::ANY => Self::Any,
            _ => Self::Unsupported,
        }
    }
}

#[derive(Clone, Debug)]
pub struct HostJitFnEntry {
    pub ptr: usize,
    pub params: Vec<HostJitArgKind>,
    pub ret: HostJitArgKind,
}

thread_local! {
    static ACTIVE_HOST_JITS: std::cell::RefCell<Vec<*const std::collections::HashMap<String, HostJitFnEntry>>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

pub struct ActiveHostJitScope<'a> {
    _marker: std::marker::PhantomData<&'a std::collections::HashMap<String, HostJitFnEntry>>,
}

impl Drop for ActiveHostJitScope<'_> {
    fn drop(&mut self) {
        let _ = ACTIVE_HOST_JITS.try_with(|stack| {
            stack.borrow_mut().pop();
        });
    }
}

/// Push `table` as the active host JIT function directory on this thread while
/// the returned guard lives. The `'a` lifetime ties the returned guard to the
/// borrow of `table` so `table` cannot be dropped or mutated before `Drop` pops
/// its pointer from `ACTIVE_HOST_JITS`.
pub fn enter_active_host_jit<'a>(
    table: &'a std::collections::HashMap<String, HostJitFnEntry>,
) -> ActiveHostJitScope<'a> {
    let ptr = table as *const std::collections::HashMap<String, HostJitFnEntry>;
    ACTIVE_HOST_JITS.with(|stack| stack.borrow_mut().push(ptr));
    ActiveHostJitScope {
        _marker: std::marker::PhantomData,
    }
}

/// True when a host `JitCompiler` scope is active on this thread.
pub fn has_active_host_jit() -> bool {
    ACTIVE_HOST_JITS.with(|stack| !stack.borrow().is_empty())
}

/// Look up a compiled host function in the innermost active host JIT on this thread.
pub fn lookup_active_host_jit_fn(name: &str) -> Option<HostJitFnEntry> {
    ACTIVE_HOST_JITS.with(|stack| {
        for &table_ptr in stack.borrow().iter().rev() {
            if !table_ptr.is_null() {
                // SAFETY: `table_ptr` is pushed by `enter_active_host_jit` and popped on Drop.
                if let Some(entry) = unsafe { (*table_ptr).get(name) } {
                    return Some(entry.clone());
                }
            }
        }
        None
    })
}

thread_local! {
    /// The message of a panic that left the sandbox, for the instance error.
    static PANIC_MESSAGE: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// A panic in sandboxed code reaches an `extern "C"` edge (every runtime
/// function is one), where Rust aborts the process. While compiled code or
/// the sandboxed compiler runs on this thread, record the panic and mark the
/// thread; the abort that follows leaves the sandbox with `TRAP_CODE`
/// (`spl_sandbox_abort`, csrc/jit_sandbox_trampoline.c). Host functions run
/// disarmed and keep the previous hook.
///
/// The hook returns rather than leaving from here: std holds its hook lock
/// while a hook runs, and an exit from inside would leave it taken (every
/// later `set_hook`, and every panic queued behind it, would block). The
/// thread keeps a non-zero panic count afterwards, so
/// `std::thread::panicking()` stays true on it.
fn install_panic_hook() {
    let previous = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        // SAFETY: thread-local reads.
        if simple_runtime::sandbox_exit::thread_armed() && unsafe { spl_jit_sandbox_active() } != 0 {
            // The first panic carries the message; the "cannot unwind" panic
            // at the `extern "C"` edge follows it.
            let message = info
                .payload()
                .downcast_ref::<&str>()
                .map(|s| s.to_string())
                .or_else(|| info.payload().downcast_ref::<String>().cloned())
                .unwrap_or_else(|| "panic".to_string());
            let _ = PANIC_MESSAGE.try_with(|m| {
                m.borrow_mut().get_or_insert(message);
            });
            // SAFETY: thread-local flag update.
            unsafe { spl_jit_sandbox_set_panic_pending(1) };
            return;
        }
        previous(info)
    }));
}

/// The message of the panic that left the sandbox on this thread, if one
/// did; also clears the pending mark (a panic caught inside the runtime
/// never reached the abort).
pub fn take_panic_message() -> Option<String> {
    // SAFETY: thread-local flag update.
    unsafe { spl_jit_sandbox_set_panic_pending(0) };
    PANIC_MESSAGE.try_with(|m| m.take()).ok().flatten()
}

/// Install the process-wide hooks once: the runtime fatal hook, the panic hook and the
/// SIGSEGV/SIGBUS fault guard. Returns false when the fault guard is not
/// available on this platform.
pub fn install_process_hooks() -> bool {
    static INSTALLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *INSTALLED.get_or_init(|| {
        simple_runtime::sandbox_exit::set_sandbox_fatal_hook(sandbox_fatal_hook);
        simple_runtime::sandbox_exit::set_sandbox_poll_hook(sandbox_poll_hook);
        install_panic_hook();
        // SAFETY: plain sigaction setup, done once.
        unsafe { spl_jit_sandbox_install_fault_guard() == 1 }
    })
}

/// Arm or disarm only the fault guard on this thread (used around the
/// compiler, which has no budget cell). Returns the previous state for
/// `restore_fault_guard`.
pub fn arm_fault_guard(armed: bool, stack_low: u64) -> i64 {
    // SAFETY: thread-local flag update.
    unsafe { spl_jit_sandbox_arm(armed as i64, stack_low) }
}

pub fn restore_fault_guard(previous: i64) {
    // SAFETY: thread-local flag update.
    unsafe { spl_jit_sandbox_arm(previous, 0) };
}

/// Mark this thread as running compiled code of `state`: arm the fault guard
/// and the heap guard, and make the budget visible to runtime thunks.
///
/// # Safety
/// `state` must stay valid until the matching `leave_compiled`.
pub unsafe fn enter_compiled(state: *mut SandboxState, stack_low: u64) -> CompiledScope {
    let (limit, base) = ((*state).memory_limit, (*state).memory_base);
    CompiledScope {
        state: ACTIVE_STATE.with(|s| s.replace(state)),
        armed: spl_jit_sandbox_arm(1, stack_low),
        guard: crate::mem_trace::sandbox_guard_set(limit, base),
        polling: simple_runtime::sandbox_exit::set_thread_armed(true),
    }
}

/// Mark this thread as running host code again (a host function called from
/// compiled code): nothing may unwind through its frames.
pub fn suspend_compiled() -> CompiledScope {
    CompiledScope {
        state: ACTIVE_STATE.with(|s| s.replace(std::ptr::null_mut())),
        // SAFETY: thread-local flag update.
        armed: unsafe { spl_jit_sandbox_arm(0, 0) },
        guard: crate::mem_trace::sandbox_guard_set(0, 0),
        polling: simple_runtime::sandbox_exit::set_thread_armed(false),
    }
}

/// Restore what `enter_compiled` or `suspend_compiled` replaced.
pub fn leave_compiled(scope: CompiledScope) {
    ACTIVE_STATE.with(|s| s.set(scope.state));
    // SAFETY: thread-local flag update.
    unsafe { spl_jit_sandbox_arm(scope.armed, 0) };
    crate::mem_trace::sandbox_guard_set(scope.guard.0, scope.guard.1);
    simple_runtime::sandbox_exit::set_thread_armed(scope.polling);
}

// ---------------------------------------------------------------------------
// Deadline at runtime-call boundaries
// ---------------------------------------------------------------------------

/// A cheap monotonic counter and its frequency in ticks per second.
#[inline]
pub fn now_ticks() -> u64 {
    #[cfg(target_arch = "aarch64")]
    // SAFETY: CNTVCT_EL0 is readable from user space on Linux, macOS and FreeBSD.
    unsafe {
        let ticks: u64;
        std::arch::asm!("mrs {t}, cntvct_el0", t = out(reg) ticks, options(nomem, nostack, preserves_flags));
        ticks
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        static EPOCH: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
        EPOCH.get_or_init(std::time::Instant::now).elapsed().as_nanos() as u64
    }
}

pub fn ticks_per_second() -> u64 {
    #[cfg(target_arch = "aarch64")]
    // SAFETY: CNTFRQ_EL0 is readable from user space.
    unsafe {
        let frequency: u64;
        std::arch::asm!("mrs {f}, cntfrq_el0", f = out(reg) frequency, options(nomem, nostack, preserves_flags));
        frequency.max(1)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        1_000_000_000
    }
}

/// Runtime functions wrapped by `runtime_thunk`: slot -> real address.
const RUNTIME_THUNK_SLOTS: usize = 320;
static RUNTIME_THUNK_TARGETS: [std::sync::atomic::AtomicUsize; RUNTIME_THUNK_SLOTS] =
    [const { std::sync::atomic::AtomicUsize::new(0) }; RUNTIME_THUNK_SLOTS];
static RUNTIME_THUNK_NAMES: std::sync::Mutex<Vec<&'static str>> = std::sync::Mutex::new(Vec::new());

/// A sandboxed module calls an allow-listed runtime function through this:
/// the deadline is read before the call and when it returns (a 64 MB
/// `contains` never ticks the fuel cell). Inside the call, functions whose
/// cost is not one pass over the memory budget poll it themselves
/// (runtime/src/sandbox_exit.rs).
extern "C" fn runtime_thunk<const SLOT: usize>(a0: i64, a1: i64, a2: i64, a3: i64, a4: i64, a5: i64) -> i64 {
    let target = RUNTIME_THUNK_TARGETS[SLOT].load(std::sync::atomic::Ordering::Relaxed);
    let state = ACTIVE_STATE.with(|s| s.get());
    if !state.is_null() {
        // SAFETY: set by `enter_compiled` for the call running on this thread.
        check_deadline(unsafe { &mut *state });
    }
    // SAFETY: the slot was filled by `runtime_thunk_for` with a runtime
    // function of at most six integer-class parameters and one integer-class
    // result; unused argument registers are ignored by the callee.
    let real: extern "C" fn(i64, i64, i64, i64, i64, i64) -> i64 = unsafe { std::mem::transmute(target) };
    let result = real(a0, a1, a2, a3, a4, a5);
    if !state.is_null() {
        // SAFETY: `real` is a language-runtime function (never a host callback),
        // so `ACTIVE_STATE` on this thread is unchanged across `real`.
        check_deadline(unsafe { &mut *state });
    }
    result
}

macro_rules! runtime_thunk_table {
    ($($slot:literal)*) => {
        [$(runtime_thunk::<$slot> as *const u8),*]
    };
}

/// True when runtime function `name` can be linked through `runtime_thunk`:
/// at most six integer-class parameters and one integer-class result, on
/// record in `RUNTIME_FUNCS`.
pub fn runtime_thunk_supported(name: &str) -> bool {
    use cranelift_codegen::ir::types::{F32, F64};
    let Some(spec) = super::runtime_sffi::RUNTIME_FUNCS.iter().find(|spec| spec.name == name) else {
        return false;
    };
    let is_float = |ty: &cranelift_codegen::ir::Type| *ty == F32 || *ty == F64;
    spec.params.len() <= 6
        && spec.returns.len() <= 1
        && !spec.params.iter().any(is_float)
        && !spec.returns.iter().any(is_float)
}

/// The thunk to link in place of runtime function `name` at `real`, or
/// `None` when its ABI cannot go through the thunk (float or more than six
/// parameters, more than one result, or no signature on record).
pub fn runtime_thunk_for(name: &'static str, real: *const u8) -> Option<*const u8> {
    if !runtime_thunk_supported(name) {
        return None;
    }
    let table: [*const u8; RUNTIME_THUNK_SLOTS] = runtime_thunk_table!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66 67 68 69 70 71 72 73 74 75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 113 114 115 116 117 118 119 120 121 122 123 124 125 126 127 128 129 130 131 132 133 134 135 136 137 138 139 140 141 142 143 144 145 146 147 148 149 150 151 152 153 154 155 156 157 158 159 160 161 162 163 164 165 166 167 168 169 170 171 172 173 174 175 176 177 178 179 180 181 182 183 184 185 186 187 188 189 190 191 192 193 194 195 196 197 198 199 200 201 202 203 204 205 206 207 208 209 210 211 212 213 214 215 216 217 218 219 220 221 222 223 224 225 226 227 228 229 230 231 232 233 234 235 236 237 238 239 240 241 242 243 244 245 246 247 248 249 250 251 252 253 254 255 256 257 258 259 260 261 262 263 264 265 266 267 268 269 270 271 272 273 274 275 276 277 278 279 280 281 282 283 284 285 286 287 288 289 290 291 292 293 294 295 296 297 298 299 300 301 302 303 304 305 306 307 308 309 310 311 312 313 314 315 316 317 318 319);
    let mut names = RUNTIME_THUNK_NAMES.lock().unwrap_or_else(|e| e.into_inner());
    let slot = match names.iter().position(|known| *known == name) {
        Some(slot) => slot,
        None => {
            if names.len() >= RUNTIME_THUNK_SLOTS {
                return None;
            }
            names.push(name);
            names.len() - 1
        }
    };
    RUNTIME_THUNK_TARGETS[slot].store(real as usize, std::sync::atomic::Ordering::Relaxed);
    Some(table[slot])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn budget_hands_out_exactly_the_step_limit() {
        let mut s = SandboxState::new();
        s.begin_task(FUEL_SLICE * 2 + 5, None, 0, 0);
        assert_eq!(s.steps_used(), 0);
        assert_eq!(s.fuel, FUEL_SLICE);
        assert_eq!(s.reserve, FUEL_SLICE + 5);
        s.fuel -= 10;
        assert_eq!(s.steps_used(), 10);
    }

    #[test]
    fn budget_clamps_negative_steps_and_tracks_exact_exhaustion() {
        let mut s = SandboxState::new();
        s.begin_task(-50, None, 0, 0);
        assert_eq!(s.step_limit, 0);
        assert_eq!(s.fuel, 0);
        assert_eq!(s.reserve, 0);
        assert_eq!(s.steps_used(), 0);

        s.begin_task(FUEL_SLICE + 3, None, 0, 0);
        assert_eq!(s.fuel, FUEL_SLICE);
        assert_eq!(s.reserve, 3);
        // Simulate spending the first slice down to 0, then paying the refill tick.
        s.fuel = 0;
        assert_eq!(s.steps_used(), FUEL_SLICE);
        s.fuel = -1;
        let next = s.reserve.min(FUEL_SLICE);
        assert_eq!(next, 3);
        s.reserve -= next;
        s.fuel = next - 1;
        assert_eq!(s.steps_used(), FUEL_SLICE + 1);
        s.fuel = 0;
        assert_eq!(s.steps_used(), FUEL_SLICE + 3);
        // An overspent negative fuel never reports more than step_limit.
        s.fuel = -10;
        assert_eq!(s.steps_used(), FUEL_SLICE + 3);
    }

    #[test]
    fn regfuel_candidate_accepts_acyclic_self_recursion_and_rejects_loops() {
        use crate::hir::{BinOp, TypeId};
        use crate::mir::{BlockId, CallTarget, MirBlock, MirInst, MirLocal, Terminator, VReg};
        use simple_parser::ast::Visibility;

        assert_eq!(REGFUEL_SLICE, 512);

        let make_param = |name: &str| MirLocal {
            name: name.to_string(),
            ty: TypeId::I64,
            kind: crate::mir::LocalKind::Parameter,
            is_ghost: false,
        };

        // Acyclic fib-like DAG: Block(0) -> Branch(Block(1), Block(2)), both return.
        let mut dag_fn = MirFunction::new("fib_dag".to_string(), TypeId::I64, Visibility::Public);
        dag_fn.params.push(make_param("n"));
        dag_fn.blocks.clear();
        let mut b0 = MirBlock::new(BlockId(0));
        b0.instructions.push(MirInst::ConstInt {
            dest: VReg(1),
            value: 1,
        });
        b0.terminator = Terminator::Branch {
            cond: VReg(1),
            then_block: BlockId(1),
            else_block: BlockId(2),
        };
        let mut b1 = MirBlock::new(BlockId(1));
        b1.terminator = Terminator::Return(Some(VReg(0)));
        let mut b2 = MirBlock::new(BlockId(2));
        b2.instructions.push(MirInst::BinOp {
            dest: VReg(2),
            op: BinOp::Sub,
            left: VReg(0),
            right: VReg(1),
        });
        b2.instructions.push(MirInst::Call {
            dest: Some(VReg(3)),
            target: CallTarget::Pure("fib_dag".to_string()),
            args: vec![VReg(2)],
        });
        b2.terminator = Terminator::Return(Some(VReg(3)));
        dag_fn.blocks = vec![b0, b1, b2];
        assert!(is_self_recursive_regfuel_candidate(&dag_fn));

        // Self-recursive function with an internal loop back-edge Block(2) -> Block(1) MUST be rejected.
        let mut loop_fn = dag_fn.clone();
        loop_fn.name = "rec_with_loop".to_string();
        loop_fn.blocks[2].instructions[1] = MirInst::Call {
            dest: Some(VReg(3)),
            target: CallTarget::Pure("rec_with_loop".to_string()),
            args: vec![VReg(2)],
        };
        loop_fn.blocks[1].terminator = Terminator::Jump(BlockId(2));
        loop_fn.blocks[2].terminator = Terminator::Branch {
            cond: VReg(1),
            then_block: BlockId(1),
            else_block: BlockId(3),
        };
        let mut b3 = MirBlock::new(BlockId(3));
        b3.terminator = Terminator::Return(Some(VReg(3)));
        loop_fn.blocks.push(b3);
        assert!(!is_self_recursive_regfuel_candidate(&loop_fn));

        // Self-loop Block(1) -> Block(1) MUST also be rejected.
        let mut self_loop_fn = dag_fn;
        self_loop_fn.blocks[1].terminator = Terminator::Jump(BlockId(1));
        assert!(!is_self_recursive_regfuel_candidate(&self_loop_fn));
    }

    #[test]
    fn active_host_jit_scope_tracks_lifetime_and_pops_in_lifo_order() {
        let mut outer = std::collections::HashMap::new();
        outer.insert(
            "host_f".to_string(),
            HostJitFnEntry {
                ptr: 0x1111,
                params: vec![HostJitArgKind::Int],
                ret: HostJitArgKind::Int,
            },
        );
        assert!(!has_active_host_jit());
        {
            let _outer_guard = enter_active_host_jit(&outer);
            assert!(has_active_host_jit());
            assert_eq!(lookup_active_host_jit_fn("host_f").unwrap().ptr, 0x1111);
            {
                let mut inner = std::collections::HashMap::new();
                inner.insert(
                    "host_f".to_string(),
                    HostJitFnEntry {
                        ptr: 0x2222,
                        params: vec![HostJitArgKind::Int],
                        ret: HostJitArgKind::Int,
                    },
                );
                let _inner_guard = enter_active_host_jit(&inner);
                assert_eq!(lookup_active_host_jit_fn("host_f").unwrap().ptr, 0x2222);
            }
            assert_eq!(lookup_active_host_jit_fn("host_f").unwrap().ptr, 0x1111);
        }
        assert!(!has_active_host_jit());
    }

    #[test]
    fn regfuel_candidate_accepts_lowered_simple_fib_and_rejects_non_scalar_or_pow() {
        let fib_src = "fn fib(n: i64) -> i64:\n    if n < 2:\n        return n\n    fib(n - 1) + fib(n - 2)\n";
        let fib_ast = simple_parser::Parser::new(fib_src).parse().unwrap();
        let fib_hir = crate::hir::lower(&fib_ast).unwrap();
        let mut fib_mir = crate::mir::lower_to_mir_sandbox(&fib_hir).unwrap();
        assert!(is_self_recursive_regfuel_candidate(&fib_mir.functions[0]));
        mark_functions_sandboxed(&mut fib_mir.functions, 0x1000);
        let body = fib_mir
            .functions
            .iter()
            .find(|f| f.name == "__sandbox_regfuel__fib")
            .expect("lowered Simple fib must synthesize __sandbox_regfuel__fib");
        assert!(is_sandbox_regfuel_body(body));
        assert!(cfg_has_strict_forward_block_order(body));
        assert_eq!(crate::codegen::shared::implicit_local_param_slots(body), 0);
        let wrapper = fib_mir
            .functions
            .iter()
            .find(|f| f.name == "fib")
            .expect("public fib wrapper");
        assert_eq!(sandbox_regfuel_entry_target(wrapper), Some("__sandbox_regfuel__fib"));

        // Non-scalar (`text`) parameter comparison calls `rt_string_eq` and MUST NOT use regfuel.
        let text_src =
            "fn cmp_rec(n: i64, a: text, b: text) -> i64:\n    if n <= 0:\n        if a == b:\n            return 1\n        return 0\n    cmp_rec(n - 1, a, b)\n";
        let text_ast = simple_parser::Parser::new(text_src).parse().unwrap();
        let text_hir = crate::hir::lower(&text_ast).unwrap();
        let text_mir = crate::mir::lower_to_mir_sandbox(&text_hir).unwrap();
        assert!(!is_self_recursive_regfuel_candidate(&text_mir.functions[0]));

        // Exponentiation (`**`) can trap on negative exponents or call `rt_math_pow` and MUST NOT use regfuel.
        let pow_src = "fn pow_rec(n: i64) -> i64:\n    if n <= 0:\n        return 2 ** n\n    pow_rec(n - 1)\n";
        let pow_ast = simple_parser::Parser::new(pow_src).parse().unwrap();
        let pow_hir = crate::hir::lower(&pow_ast).unwrap();
        let pow_mir = crate::mir::lower_to_mir_sandbox(&pow_hir).unwrap();
        assert!(!is_self_recursive_regfuel_candidate(&pow_mir.functions[0]));
    }
}
