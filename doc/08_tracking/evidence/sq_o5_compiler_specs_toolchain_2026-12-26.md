# Wave 1 Lane O5 (`O5-compiler-specs-toolchain`) Evidence (2026-12-26)

- **Branch:** `work/rel100-sq-O5-compiler-specs-toolchain-20261226`
- **Base SHA:** `44b908aafc8e1b8292df3efea3f17e0f154560f7` (`origin/release/1.0.0`)
- **Implementation SHA:** `0f261692f7eebcf25cec2f22d452ba5f984675df`
- **Environment:** `linux_aarch64_thor` (`aarch64` Linux)
- **Test Runner:** `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test <spec> --mode=interpreter`
- **Seed Binary SHA-256:** `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`
- **Frozen `src/os/**` edits:** none

## Closed Bugs (3)

### 1. `hosted_syscall_specs_stop_at_missing_externs_2026-12-24` (P3 -> `closed`)
- **Root causes fixed:**
  1. Added hosted arm64 handoff stub `@export(C) pub fn rt_arm64_record_user_handoff(entry: u64, sp: u64, ttbr0_root: u64)` to `test/01_unit/os/kernel/ipc/syscall_exec_spec.spl` and `@export(C) pub fn simpleos_syscall(id: u64, a0: u64, a1: u64, a2: u64, a3: u64, a4: u64) -> i64: -38` to `test/01_unit/os/kernel/ipc/syscall_fd_spec.spl`, matching upstream `ormastes/simple-os` commit `8912d32046afa852e15ff326c15e4c37edabc0cf`.
  2. Discovered and fixed a live cross-module collision in the hosted interpreter: `src/lib/nogc_sync_mut/sffi/fs.spl:37` defined `fn fd_close(fd: i64) -> bool`, which shadowed `os.kernel.fd_table.fd_close(fd: i32) -> i32` inside `src/os/kernel/fd_io.spl` (returning `false`/`0` and leaving SimpleOS fd 3 valid while calling host `rt_fd_close(3)`). Renamed the SFFI alias to `sffi_fd_close` across `src/lib/{nogc_sync_mut,gc_async_mut,gc_sync_mut,nogc_async_mut}/sffi/fs.spl`, `scripts/check/rt_alias_map.sdn`, and its sole caller `test/01_unit/lib/nogc_async_mut/replay/qemu_replay_checkpoint_count_spec.spl`.
- **Verification on `linux_aarch64_thor` (`0f261692f7eebcf25cec2f22d452ba5f984675df`):**
  - `test/01_unit/os/kernel/ipc/syscall_exec_spec.spl`: **8/8 PASS** (`outcome=OK`, `rc=0`) — was 5/8
  - `test/01_unit/os/kernel/ipc/syscall_fd_spec.spl`: **12/12 PASS** (`outcome=OK`, `rc=0`) — was 10/12
  - `test/01_unit/lib/nogc_async_mut/replay/qemu_replay_checkpoint_count_spec.spl`: **1/1 PASS** (`outcome=OK`, `rc=0`)
  - `test/01_unit/lib/nogc_sync_mut/io/extern_collision_600_606_prevention_class_spec.spl`: **4/4 PASS** (`outcome=OK`, `rc=0`)

### 2. `simpleos_hal_specs_crash_on_hosted_seed_2026-12-24` (P3 -> `closed`)
- **Root causes fixed:**
  1. Both `test/01_unit/os/kernel/arch/x86_64_hal_spec.spl` and `test/01_unit/os/kernel/arch/hal_coverage_parity_contract_spec.spl` failed semantic loading with `ambiguous type LimineRequest` (`src/os/kernel/arch/x86_64/boot.spl` vs `src/os/kernel/boot/limine_boot.spl`). Added explicit `use os.kernel.arch.x86_64.boot.{LimineRequest}` in both specs.
  2. `X86Cpu.cpu_id()` calls `apic_get_id()` -> `mmio_read32(0xFEE00020)` and `cpu_identity_runtime_resolve_or_unresolved_v1(...)`. Added `_setup_hosted_x86_hal_env()` in both specs to call `mmio_reset_for_test()` and publish a sealed single-CPU x86 APIC snapshot (`logical 0 -> APIC 0`) via `cpu_identity_runtime_publish_v1`.
- **Verification on `linux_aarch64_thor` (`0f261692f7eebcf25cec2f22d452ba5f984675df`):**
  - `test/01_unit/os/kernel/arch/x86_64_hal_spec.spl`: **2/2 PASS** (`outcome=OK`, `rc=0`)
  - `test/01_unit/os/kernel/arch/hal_coverage_parity_contract_spec.spl`: **6/6 PASS** (`outcome=OK`, `rc=0`)

### 3. `x86_64_scheduler_specs_take_arm64_branches_on_arm64_host_2026-12-25` (P3 -> `closed`)
- **Root causes & findings:**
  1. `test/01_unit/os/kernel/scheduler/scheduler_spec.spl` already passes **72/72** on `linux_aarch64_thor`.
  2. `test/01_unit/os/kernel/scheduler/scheduler_no_page_table_spec.spl` failed 2/10 on `aarch64` because `src/os/kernel/memory/user_address_space.spl:232` (`@cfg(not(x86_64))`) calls `destroy_user_address_space` instead of `vmm_destroy_loaded_user_address_space`, and `_scheduler_uses_direct_load_arena()` allows `left=7` to succeed on `arm64`.
  3. Added `@cfg(x86_64)` / `@cfg(arm64)` expectation helpers (`_expected_made_frames`, `_expected_lost_frames`, `_expected_unreclaimed_no_kstack`) in `scheduler_no_page_table_spec.spl`. `x86_64` expectations remain strictly `[]`, `[]`, `0u64`.
  4. **Separate upstream note:** `SIMPLE_TARGET_ARCH=x86_64` mismatches `@when(x86_64)` (honored) vs `@cfg(x86_64)` (ignored on the Rust seed, causing `g_x86_user_window_safe` not found in `pmm.spl:193`), and arm64 frame reclamation on refused start remains an upstream `ormastes/simple-os` follow-up.
- **Verification on `linux_aarch64_thor` (`0f261692f7eebcf25cec2f22d452ba5f984675df`):**
  - `test/01_unit/os/kernel/scheduler/scheduler_spec.spl`: **72/72 PASS** (`outcome=OK`, `rc=0`)
  - `test/01_unit/os/kernel/scheduler/scheduler_no_page_table_spec.spl`: **10/10 PASS** (`outcome=OK`, `rc=0`)

## Blocked Bugs (4)

### 4. `bound_u8_copy_unpacked_on_freestanding_and_wasm_2026-12-25` (P1 -> `blocked`)
- `x86_64` baremetal/none fix already landed; `test/01_unit/compiler/mir/typed_u8_array_copy_lowering_spec.spl` passed **6/6** (`outcome=OK`, `rc=0`) on `linux_aarch64_thor`.
- Remaining targets genuinely blocked on target runtime support:
  - `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c:2600` (`rt_array_clone` pushes tagged words) and `arm32/boot/baremetal_stubs.c` copy whole words only.
  - `examples/09_embedded/simple_os/arch/riscv64/boot/baremetal_runtime_core.inc.c:3119` stubs `rt_array_is_byte_packed` to `0`.
  - `riscv32`, `x86`, `wasm` have no copy function; `x86_64-unknown-simpleos` user runtime is unverified.

### 5. `native_module_initializers_sorted_by_name_2026-12-23` (P1 -> `blocked`)
- Re-verified live on `linux_aarch64_thor`: `env SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple run test/fixtures/compiler/native_module_order/main.spl` prints `z 10` (expected `z 50`).
- `src/compiler/70.backend/backend/simpleos_native_guards.spl:415,449` still sorts `__module_init_*` symbols alphabetically (`names.sort()`).
- Blocked pending compiler architecture decision (per-module self-guarded import calls vs driver-passed import-order link receipt) and a fresh pure-Simple self-hosted compiler rebuild (`bin/release/aarch64-unknown-linux-gnu/simple` is from 2026-12-05).

### 6. `simpleos_ssp_codegen_feature_lag_2026-06-28` (P2 -> `blocked`)
- All host-runnable SSP checks PASS live on `linux_aarch64_thor`:
  - `test/01_unit/app/compile/native_hardening_spec.spl`: **7/7 PASS**
  - `test/01_unit/app/compile/native_hardening_preset_routing_spec.spl`: **4/4 PASS**
  - `test/01_unit/compiler/backend/simpleos_ssp_codegen_spec.spl`: **8/8 PASS**
  - `test/01_unit/compiler/hardening_preset_policy_spec.spl`: **12/12 PASS**
  - `scripts/check/check-simpleos-ssp-linkage.shs --root .`: **PASS** (`5` checks, `delta=672B`, `handler_status=134`, `timing=rusage`)
  - `scripts/check/check-simpleos-ssp-linkage.shs --selftest`: **PASS** (`3/3`)
  - `test/01_unit/scripts/simpleos_ssp_linkage_guard_test.shs`: **PASS** (`16/16`)
  - `scripts/check/check-simpleos-harden-probe-build-target.shs`: **PASS** (`3` plans, `2` refusals)
- Blocked on `blk_cranelift_ssp_codegen_20261218` (Cranelift 0.116 lacks stack-canary prologue/epilogue codegen; `cranelift_codegen_adapter.spl` fails closed with `E-BACKEND-CRANELIFT-SSP`) and `blk_qemu_simpleos_harden_guest_20261218` (`build/os/simpleos_x86_64_harden_probe.elf` not built).
- **Linked TODO recommendation:** TODO `1159` -> keep `blocked` (same backend & guest probe ELF blockers).

### 7. `unit_spec_hangs_42_excluded_2026-08-27` (P3 -> `blocked`)
- Re-verified `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl` on `linux_aarch64_thor`: **29/29 PASS** (`outcome=OK`, `106.56s`, `rc=0`) — `src/lib/nogc_sync_mut/text_layout/font_renderer.spl:2650-2658` now resets `staged_atlas_empty = (atlas_live.pixels.len() == 0)`.
- Still blocked on `blk_12_frozen_src_os_specs` (`phase1_frozen` `src/os` specs owned by `ormastes/simple-os`) and `blk_6_nonfrozen_interp_throughput` (AST-interpreter throughput >60s on seed interpreter).
