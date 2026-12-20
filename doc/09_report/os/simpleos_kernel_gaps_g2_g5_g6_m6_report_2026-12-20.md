# SimpleOS Foundational Kernel Wiring Report — G2, G5, G6 & M6

**Date:** 2026-12-20  
**Target branch:** `release/1.0.0`  
**Host:** `thor` (`aarch64-unknown-linux-gnu`)  
**Verification engine:** Rust bootstrap seed interpreter (`/home/yoon/dev/simple/bin/local/simple`, `1.0.0-rc.1`) — **seed-interpreter diagnostic on `thor`, MC/DC absent**  
**Source audit reference:** [simpleos_missing_os_subsystems_report.md](../../03_plan/agent_tasks/simpleos_missing_os_subsystems_report.md)

## 1. Merged Parallel Lanes (4/4 Landed)

| Lane | Scope | PR | Merge SHA | Summary |
|---|---|---|---|---|
| **K1** | G2 — Per-process kernel stack pool & x86 `TSS.RSP0` switch hook | [#18816](https://github.com/ormastes/simple/pull/18816) | `f70cf488348a54d9cb4054a26511c0737a31e000` | Added guarded 64-slot `kernel_stack_pool.spl` (`KSTACK_SIZE=16384`, `KSTACK_GUARD_SIZE=4096`); replaced `kernel_stack: 0` across `scheduler_task_mgmt.spl`, `scheduler_exec.spl` (4 sites + distinct child kstack in fork), and `scheduler_arm_bootstrap.spl`; released stacks on reap; added `x86_tss_rsp0_set` hook in `arch/x86_64/scheduler_dispatch.spl`. |
| **K2** | G5 — Page-fault error-code dispatch, COW wiring & stack auto-grow | [#18854](https://github.com/ormastes/simple/pull/18854) (re-land of [#18818](https://github.com/ormastes/simple/pull/18818)) | `34fc78812e44b5def7447a1904d11b60ac453ab2` | Added `PF_ERR_*` constants, `VMM_STACK_GROW_MAX_BYTES` (8 MiB), `VmmFaultDispatchResult`, and `vmm_dispatch_page_fault` in `vmm_vma.spl` (re-exported via `vmm.spl`); routed `idt.spl` through `idt_dispatch_page_fault_with_error` (preserving swap check first); routes present write faults on COW VMAs to `vmm_handle_cow_fault`, rejects non-COW RO writes with `-13 EACCES` (no fallthrough to anon handler), rejects user faults on kernel addresses with `-14 EFAULT`, and supports bounded downward anon stack auto-grow. Original #18818 was dropped by a branch rewrite and re-landed cleanly as #18854. |
| **K3** | G6 — Kernel credentials, VFS DAC enforcement & per-process signals/PGID | [#18815](https://github.com/ormastes/simple/pull/18815) | `785f1d018f9093e40d1739a1a8a3be8968d6150a` | Added `credential_types.spl` (`TaskCredentials`, permanent privilege drop, POSIX `dac_check_access`); added `uid`/`gid`/`euid`/`egid` to `TaskSecurity` with fork inheritance; enforced VFS `open()` DAC checks in `vfs.spl` when `active_cred` is set; added bounded 128-process `signal_table_v1.spl` (`sigaction`, `sigprocmask`, `send`, `deliver_next`, `setpgid`/`getpgid`/`setsid`/`kill_pgid`, `SIGKILL`/`SIGSTOP` invariants); updated `posix_server_contract.spl` honestly. |
| **K4** | M6 — RV64 socket syscalls 70–76, syscall 77 `net_if_config` & `clock_service` repair | [#18817](https://github.com/ormastes/simple/pull/18817) | `3c5c99f75dcc44e7d46a577bd9b6e1fdf3273349` | Added 16-interface `NetIfConfigRecord` table and wired `_handle_net_if_config` ops `0..4` in `syscall_net.spl` (replacing `-38 ENOSYS`, keeping `net_isolation_allows` -> `-13 EACCES`); routed RV64 syscalls `33`, `70..76` through checked portable network owner and `77` through `_handle_net_if_config_checked` in `arch/riscv64/syscall.spl`; repaired all 4 localized drifts in `clock_service.spl` and `clock_service_spec.spl`. |

## 2. Verification Receipts (Seed-Interpreter Diagnostic on `thor`, MC/DC Absent)

| Suite / Gate | Lane | Result |
|---|---|---|
| `test/01_unit/os/kernel/scheduler/kernel_stack_pool_spec.spl` | K1 | **6/6 PASS** |
| `test/03_system/os/kernel/kernel_g2_kstack_spec.spl` | K1 | **3/3 PASS** |
| `test/01_unit/os/kernel/scheduler/scheduler_spec.spl` | K1 | **61/69 PASS** (all 7 kstack exhaustion issues fixed by `before_each: kstack_reset_for_test()`; 8 pre-existing failures) |
| `test/01_unit/os/kernel/memory/vmm_page_fault_dispatch_spec.spl` | K2 | **12/12 PASS** |
| `test/01_unit/os/kernel/memory/vmm_cow_spec.spl` | K2 | **18/18 PASS** |
| `test/01_unit/os/kernel/memory/vmm_vma_spec.spl` | K2 | **18/18 PASS** |
| `test/03_system/os/kernel/kernel_g5_cow_demand_paging_spec.spl` | K2 | **4/4 PASS** |
| `test/01_unit/os/kernel/security/cred_dac_signal_spec.spl` | K3 | **10/10 PASS** |
| `test/01_unit/os/kernel/scheduler/scheduler_security_contract_spec.spl` | K3 | **10/10 PASS** |
| `test/03_system/os/kernel/kernel_g6_cred_dac_signals_spec.spl` | K3 | **3/3 PASS** |
| `test/01_unit/os/posix/posix_server_contract_spec.spl` | K3 | **19/19 PASS** |
| `test/01_unit/os/services/vfs/container_lookup_enforcement_spec.spl` | K3 | **13/13 PASS** |
| `test/01_unit/os/kernel/ipc/syscall_net_if_rv64_spec.spl` | K4 | **5/5 PASS** |
| `test/03_system/os/kernel/kernel_m6_net_syscalls_spec.spl` | K4 | **3/3 PASS** |
| `test/01_unit/os/kernel/arch/riscv64_syscall_net_parity_spec.spl` | K4 | **9/9 PASS** (improved from 7/9) |
| `test/01_unit/os/services/clock_service_spec.spl` | K4 | **15/15 PASS** (improved from 12/16) |
| `test/01_unit/os/kernel/ipc/container_quota_enforcement_spec.spl` | K4 | **5/5 PASS** |
| `test/01_unit/os/kernel/arch/riscv64_syscall_write_spec.spl` | K4 | **3/3 PASS** |
| `test/01_unit/os/kernel/arch/riscv64_ipc_destroy_port_spec.spl` | K4 | **2/2 PASS** |
| `test/01_unit/os/kernel/ipc/portable_net_shim_capability_spec.spl` | K4 | **3/3 PASS** |
| `test/01_unit/os/kernel/ipc/generic_syscall_net_portable_route_spec.spl` | K4 | **5/5 PASS** |
| SPipe manuals generated (`doc/06_spec/03_system/os/kernel/kernel_{g2_kstack,g5_cow_demand_paging,g6_cred_dac_signals,m6_net_syscalls}_spec.md`) | K1–K4 | **4/4 complete, 0 stubs** |
| `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0` | Closure | **PASS — 16 pack(s) UP_TO_DATE, rebuild=0, relink_only=0, version_bump_required=0** |
| `find doc/06_spec -name '*_spec.spl' | wc -l` | Closure | **0** |
| `sh scripts/audit/direct-env-runtime-guard.shs --working` | Closure | **STATUS: PASS** |
| `sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD` | K1–K4 | **4/4 PASS (0 public primitives added)** |

## 3. Honest Remaining Gaps & Pre-Existing Failures

### Remaining Live Baremetal / Boot-Path Work (Not Claimed Here)
- **M0 / G3 (Production x86-64 trap runtime):** `_isr_page_fault` currently passes `err_code: u64 = 0` because `@repr(C) struct TaskContext` and the x86-64 ISR assembly stub do not yet forward the hardware-pushed `#PF` error code; `idt_dispatch_page_fault_with_error` is wired and ready once the stub passes it.
- **M1 / G1 & M2 / G4 (Live ring-3 FS-launched process & preemptive timer):** All verification above ran on the Rust bootstrap seed interpreter on `thor`. Live baremetal QEMU/hardware execution of multi-process ring-3 scheduling, hardware `TSS.RSP0` reloads, COW fork across real `CR3` switches, signal trampoline invocation from `signal_table_v1.spl`, and RV64 NIC hardware traps remain open release gates.
- **`vmm_vma.spl` pre-existing items:** file is at 799 lines (1 below the 800-line ceiling) and retains 3 duplicate `vmm_munmap_result` definitions; `vmm_handle_cow_fault` calls `vmm_read_pte` rather than `vmm_read_pte_in(as_handle, ...)`.
- **`authority_runtime.spl` pre-existing size:** was 926 lines prior to K3, now 943 lines.
- **`posix_server_contract.spl`:** `process_groups` remains honestly marked `status: "unsupported", implemented: false` until `signal_table_v1.spl` is wired to kernel syscalls and C libc.

### Pre-Existing Unrelated Failures Observed (Left Untouched)
- `test/01_unit/os/kernel/scheduler/authority_runtime_value_semantics_spec.spl`: **1/3 PASS** (`parent.id.id` / `child.id.id` on `TaskId`)
- `test/01_unit/os/kernel/scheduler/scheduler_spec.spl`: **61/69 PASS** (includes pre-existing duplicate `scheduler_next_task_lifecycle_identity_take_v1()` call at `scheduler_task_mgmt.spl:183-193` and `simpleos_syscall` extern gap in seed interpreter)
- `test/01_unit/os/kernel/scheduler/sched_class_queue_preempt_spec.spl`: **0/1 PASS** (`@tag:in-development` bug-pinning test)
- `test/01_unit/os/kernel/scheduler/scheduler_physical_root_gate_spec.spl`: **0/11 PASS**
- `test/01_unit/os/kernel/arch/riscv64_syscall_ipc_spec.spl`: **5/9 PASS** (IPC create/connect/send/recv state tests)
- `test/01_unit/os/apps/file_manager/file_manager_spec.spl`: **7/49 PASS** (legacy API drift marked `Known defect (2026-09-05)`, superseded by Wave 4b's `sysmon_logviewer_filemanager_live_spec.spl`)
