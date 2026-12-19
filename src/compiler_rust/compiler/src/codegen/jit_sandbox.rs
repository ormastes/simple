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
fn check_deadline(state: &mut SandboxState) {
    if state.deadline_ticks != 0 && now_ticks() >= state.deadline_ticks {
        state.stop = TRAP_DEADLINE;
        sandbox_raise(TRAP_DEADLINE);
    }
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
    let state = ACTIVE_STATE.with(|s| s.get());
    if !state.is_null() {
        // SAFETY: as above.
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
}
