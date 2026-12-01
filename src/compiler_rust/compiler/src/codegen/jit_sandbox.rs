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
        s.stop = TRAP_STEPS;
        sandbox_raise(TRAP_STEPS);
    }
    s.reserve -= next;
    // This tick is the first one paid from the new slice.
    s.fuel = next - 1;
}

/// The sandbox state address of a marked function.
pub fn sandbox_state_addr(func: &MirFunction) -> Option<i64> {
    func.attributes
        .iter()
        .find_map(|attr| attr.strip_prefix(SANDBOX_ATTR_PREFIX))
        .and_then(|addr| addr.parse::<i64>().ok())
}

/// Mark every function as sandboxed against the state at `state_addr`.
pub fn mark_functions_sandboxed(functions: &mut [MirFunction], state_addr: i64) {
    let attr = format!("{SANDBOX_ATTR_PREFIX}{state_addr}");
    for func in functions {
        func.attributes.retain(|a| !a.starts_with(SANDBOX_ATTR_PREFIX));
        func.attributes.push(attr.clone());
    }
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
    call_helper(builder, call_conv, sandbox_slow_path as usize, state_cold);
    builder.ins().jump(cont, &[]);

    builder.switch_to_block(cont);
    builder.seal_block(cont);
}

/// True when no instruction of `func` can run other sandboxed code (a call
/// into the module, a closure, or a host function), so nothing but this
/// function's own ticks changes the fuel cell while it runs. Its loops may
/// then carry the fuel in a register: a load-decrement-store on the cell at
/// every back-edge is a loop-carried dependency through memory, which costs
/// more than the body of a small loop.
pub fn fuel_in_register(func: &MirFunction) -> bool {
    use crate::mir::MirInst;
    func.blocks.iter().all(|block| {
        block.instructions.iter().all(|inst| {
            matches!(
                inst,
                MirInst::ConstInt { .. }
                    | MirInst::ConstFloat { .. }
                    | MirInst::ConstBool { .. }
                    | MirInst::Copy { .. }
                    | MirInst::BinOp { .. }
                    | MirInst::UnaryOp { .. }
                    | MirInst::Cast { .. }
                    | MirInst::LocalAddr { .. }
                    | MirInst::Load { .. }
                    | MirInst::Store { .. }
            )
        })
    })
}

/// Set `fuel_var` from the fuel cell (after the entry tick, and after the
/// slow path refilled the cell).
pub fn emit_load_fuel(builder: &mut FunctionBuilder, state_addr: i64, fuel_var: Variable) {
    let state = builder.ins().iconst(types::I64, state_addr);
    let fuel = builder.ins().load(types::I64, MemFlags::trusted(), state, 0);
    builder.def_var(fuel_var, fuel);
}

/// A back-edge tick for a `fuel_in_register` function: decrement the
/// register copy and store it, so the cell stays current for the slow path
/// and for the caller. Leaves the builder in a fresh sealed block.
pub fn emit_tick_in_register(builder: &mut FunctionBuilder, call_conv: CallConv, state_addr: i64, fuel_var: Variable) {
    let flags = MemFlags::trusted();
    let fuel = builder.use_var(fuel_var);
    let fuel = builder.ins().iadd_imm(fuel, -1);
    builder.def_var(fuel_var, fuel);
    let state = builder.ins().iconst(types::I64, state_addr);
    builder.ins().store(flags, fuel, state, 0);

    let cold = builder.create_block();
    let cont = builder.create_block();
    builder.set_cold_block(cold);
    let spent = builder.ins().icmp_imm(IntCC::SignedLessThan, fuel, 0);
    builder.ins().brif(spent, cold, &[], cont, &[]);

    builder.switch_to_block(cold);
    builder.seal_block(cold);
    let state_cold = builder.ins().iconst(types::I64, state_addr);
    call_helper(builder, call_conv, sandbox_slow_path as usize, state_cold);
    emit_load_fuel(builder, state_addr, fuel_var);
    builder.ins().jump(cont, &[]);

    builder.switch_to_block(cont);
    builder.seal_block(cont);
}

/// Emit a call that leaves the sandbox with `code`. The caller still emits its
/// own terminating `trap` after it.
pub fn emit_raise(builder: &mut FunctionBuilder, call_conv: CallConv, code: i64) {
    let code = builder.ins().iconst(types::I64, code);
    call_helper(builder, call_conv, sandbox_raise as usize, code);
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
    let trap_block = builder.create_block();
    let ok_block = builder.create_block();
    builder.set_cold_block(trap_block);
    let is_zero = builder.ins().icmp_imm(IntCC::Equal, divisor, 0);
    builder.ins().brif(is_zero, trap_block, &[], ok_block, &[]);

    builder.switch_to_block(trap_block);
    builder.seal_block(trap_block);
    emit_raise(builder, call_conv, TRAP_DIV_ZERO);
    builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(15));

    builder.switch_to_block(ok_block);
    builder.seal_block(ok_block);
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
}
