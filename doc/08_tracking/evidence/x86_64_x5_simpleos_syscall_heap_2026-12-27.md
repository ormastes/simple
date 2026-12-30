# Linux x86_64 Lane X5 Evidence — `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` (`2026-12-27`)

- **Lane:** Carbon Lane X5 (`work/rel100-x86-x5-simpleos-syscall-heap-20261227`)
- **Base commit (`origin/release/1.0.0`):** `9b3724ab974f66584090ddaa87e454b2aef3bca0`
- **Bug ID:** `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` (`P1`)
- **Status transition:** `verification_pending` -> **`verification_pending`** (honestly held; `crit_qemu_syscall_heap_growth` still lacks a live post-`#341` / self-hosted `qemu-system-x86_64` + `OVMF` boot run)
- **Host environment:** `Linux amd-amd-128gb x86_64` (`clang-23` / `ld.lld` / `llvm-nm` / `llvm-objdump` at `/usr/lib/llvm-23/bin`; **`qemu-system-x86_64` and `OVMF` / `edk2-x86_64-code.fd` NOT installed on this host**)
- **Compiler binary:** `rc-1.0.0-rc.87` `linux-x86_64` (`PHASE=1` slim-core)
  - Wrapper `bin/simple` SHA-256: `8a2f63868a1690926265d9ba2e2363e33e92aeceae5a81f45b25572589b8b618`
  - Runtime `bin/simple-runtime` SHA-256: `55e1303c464c2fba48e42ff93d42c61c0e8c6be304ea3d6ad8e024b710bbd55c`
  - All `simple` invocations executed strictly sequentially with `SIMPLE_FILE_WORKERS=1`.

---

## 1. Upstream `ormastes/simple-os` & GitHub Actions Audit

1. **GitHub Actions workflows (`ormastes/simple` and `ormastes/simple-os`):**
   - `ormastes/simple-os` `.github/workflows/ci.yml` (`Manifest, Build & No-Crash Test (simple-os)`, e.g. run `52102030840`) only compiles `apps/archive_manager/archive_model.spl` and runs native smoke `test/04_smoke/archive_model_smoke.spl`; it prints `Specs (*_spec.spl): NOT RUN` and never runs `test/03_system/os/syscall_records/syscall_records.shs` or boots QEMU.
   - Neither `ormastes/simple-os` `.github/workflows/release.yml` nor any workflow in `ormastes/simple/.github/workflows/` invokes `syscall_records.shs` or boots `syscall_records_probe_entry.spl`.
2. **Upstream `ormastes/simple-os` bug & PR history:**
   - Upstream PR `#327` (`50b8cb56`, forward-ported to `ormastes/simple` `release/1.0.0` in `6cf721f842f` / PR `#21015`) added `rt_syscall_result` and `rt_syscall_end` in `baremetal_stubs.c` + `syscall_shim_state.spl` and `current_slot` fast-path in `spl_slice_settle` (`desktop_launch_shim.spl`). Its boot check used the **Rust seed compiler (Cranelift)** (`interim evidence only` per `x86_64_image.shs`) on the v1 97-line probe, and upstream left `x86_64_system_calls_leave_records_2026-12-26.sdn` as `verification_pending` and `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24.sdn` as `open`.
   - Upstream PR `#341` (`5294a811` / `be5c904e`, forward-ported to `ormastes/simple` `release/1.0.0` in `fcf254b4512`, Option-guarded in W7-B) added in-place capability/task record updates and expanded `syscall_records_probe_entry.spl` to 255 lines (`_single_calls`, `_two_tasks`), verified by 10 hosted unit specs + `osci.sh` without a post-`#341` self-hosted QEMU boot receipt.

---

## 2. Live `linux_x86_64` Host C Freestanding & ASan+UBSan Reclamation Proof

1. **Freestanding `x86_64-unknown-elf` compilation & disassembly (`clang-23 -O2 -ffreestanding -nostdlib -mno-red-zone`):**
   - `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` compiled cleanly (`EXIT=0`, zero errors) and exports strong `T` definitions for `rt_alloc`, `rt_free`, `rt_syscall_result`, and `rt_syscall_end`.
   - `llvm-objdump -d` verified:
     - `rt_syscall_result`: strips low 3 tag bits (`andq $-0x8, %rdi`), loads `SyscallResult.value` (`movq (%rdi), %rax`) **before** reclamation, validates `simpleos_reclaim_block(&_heap_state, p)`, saves `%rax` across `callq simpleos_reclaim_free`, and returns `value`.
     - `rt_syscall_end`: saves `value` (`movq %rsi, %rax`), strips low 3 tag bits on `SyscallArgs` (`andq $-0x8, %rdi`), validates `simpleos_reclaim_block(&_heap_state, p)`, calls `simpleos_reclaim_free`, and returns `value`.
2. **Host `clang-23 -fsanitize=address,undefined` live reclamation test on extracted `baremetal_stubs.c` functions + `simpleos_reclaim_heap.h`:**
   - Simulated **1,000** calls (`syscall 69`) followed by **1,001,000** calls (`syscall 95`) allocating tagged `SyscallArgs` + `SyscallResult` records via `rt_alloc` and reclaiming them via `rt_syscall_end(args, rt_syscall_result(res))` inside a **65,536-byte (`64 KiB`)** `SimpleosReclaimHeap` (which without reclamation exhausts in `<450` calls):
     - `PASS x86_64 rt_syscall_result/rt_syscall_end ASan+UBSan: 1000_delta=0 1001000_delta=0 heap_cap=65536` (`0` ASan/UBSan violations, `0` leaked bytes, `0` leaked registry objects).
   - Companion boot heap tests under `CC=/usr/lib/llvm-23/bin/clang`:
     - `sh test/01_unit/os/kernel/boot/x86_64_rt_string_free_test.shs`: **`PASS x86_64 rt_string_free`** (`EXIT=0`)
     - `sh test/01_unit/os/kernel/boot/reclaim_heap_counters_test.shs`: **`PASS: 200000 steps, 11313 objects`** (`EXIT=0`)

---

## 3. Live `linux_x86_64` SSpec Unit Verification (`SIMPLE_FILE_WORKERS=1`, `rc.87`)

1. **New reproducer/contract spec `test/01_unit/os/kernel/abi/syscall_records_reclamation_repro_spec.spl`:**
   - Command: `SIMPLE_FILE_WORKERS=1 SIMPLE_LIB="$PWD/src" /tmp/rc87-linux-x86_64/unpacked/simple-bootstrap-1.0.0-rc.87-linux-x86_64/bin/simple run test/01_unit/os/kernel/abi/syscall_records_reclamation_repro_spec.spl`
   - Result: **`4/4 PASS`** (`outcome=OK declared>=4 executed=4 passed=4 failed=0`, HIR `elapsed_ms=71205`).
   - Covers: per-caller FD table activation & isolation across 1,000 simulated syscall switches (`_make_args` / `fd_activate_task`), shared initial `CapabilitySet` isolation & zero record growth across 100 `unveil` + 100 `pledge` updates (`_two_tasks` / `_single_calls`), `SyscallArgs`/`SyscallResult` ABI ordinals (`69`, `95`), and `syscall_shim_state.spl` / `baremetal_stubs.c` / `desktop_launch_shim.spl` x86_64 reclamation wiring.
2. **Existing prevention spec `test/01_unit/os/kernel/ipc/capability_inplace_update_prevention_spec.spl`:**
   - Command: `SIMPLE_FILE_WORKERS=1 SIMPLE_LIB="$PWD/src" /tmp/rc87-linux-x86_64/unpacked/simple-bootstrap-1.0.0-rc.87-linux-x86_64/bin/simple run test/01_unit/os/kernel/ipc/capability_inplace_update_prevention_spec.spl`
   - Result: **`4/4 PASS`** (`outcome=OK declared>=4 executed=4 passed=4 failed=0`, HIR `elapsed_ms=66652`).
3. **Diagnostic finding on `test/01_unit/os/kernel/abi/syscall_shim_fd_owner_spec.spl` (`rc.87` `PHASE=1` slim-core):**
   - Running via `simple run` on `linux_x86_64` resolved the earlier `test.helpers.syscall_fixture ... empty or excluded` snapshot exclusion and lowered all **595/595** modules through HIR with **0 HIR/typecheck errors** (`elapsed_ms=404273`), then failed at module init in the `PHASE=1` slim-core interpreter with `unbound extern function: spl_mutex_create (no runtime binding)` in `os.services.vfs.vfs_immutable_include_tree_state_v1._include_tree_mutex_v1`. Both specs above avoid `vfs_immutable_include_tree_state_v1` and pass 4/4 on `PHASE=1` and Stage-4 alike, providing the two distinct `*_spec.spl` files required by `check-bug-close-evidence.shs` once QEMU passes.

---

## 4. Full 605-Module `syscall_records_probe_entry.spl` LLVM `native-build` Findings on `linux_x86_64`

On `linux_aarch64_thor` (Wave 9 `W9-A`), `syscall_records_probe_entry.spl` timed out at **HIR 34/601** (`240s`). On `linux_x86_64`, running the full sequential build:

```sh
PATH="/usr/lib/llvm-23/bin:$PATH" SIMPLE_FILE_WORKERS=1 SIMPLE_BOOTSTRAP=1 \
  SIMPLE_LIB="$PWD/src" SIMPLE_OS_LOG_MODE=off SIMPLE_NATIVE_BUILD_TARGET=x86_64-unknown-none \
  /tmp/rc87-linux-x86_64/unpacked/simple-bootstrap-1.0.0-rc.87-linux-x86_64/bin/simple native-build \
  --source src/os --source src/lib --source src/app --source examples/09_embedded/simple_os \
  --backend llvm --cpu x86-64-v1 --opt-level=aggressive --log off --entry-closure \
  --cache-dir /tmp/x5-syscall-records-probe/cache \
  --entry examples/09_embedded/simple_os/arch/x86_64/syscall_records_probe_entry.spl \
  --target x86_64-unknown-none \
  --linker-script examples/09_embedded/simple_os/arch/x86_64/linker.ld \
  -o /tmp/x5-syscall-records-probe/kernel.elf
```

completed **all 605/605 HIR modules (`0` HIR errors)**, emitted **468 / 605 ELF64 `.o` LLVM object files** (`7/9` file-worker shards succeeded cleanly; peak worker commit `6.18 GiB`), confirmed **zero compile/MIR errors in any syscall, capability, scheduler, or `syscall_records_probe_entry.spl` module**, and isolated **3 unrelated pre-existing MIR/borrow errors** in the remaining 2 shards blocking final `ld.lld` link:

1. `src/os/kernel/arch/x86_64/context.spl:145:5` (`os.kernel.arch.x86_64.context.X86ContextSwitch.switch`, MIR point `108`):
   - `short borrow escapes: call argument requires a checked non-retaining short contract` on `rt_x86_64_context_switch((&from_ctx) as u64, (&to_ctx) as u64)`.
2. `src/os/kernel/interrupts/gdt.spl:181:5` and `220:1` (`gdt_init` MIR point `83`, `_gdt_load` MIR point `3`):
   - `short borrow escapes: stored in module global` (`base: &gdt_entries as u64`) and `short borrow escapes: call argument requires a checked non-retaining short contract` (`rt_lgdt(&gdt_pointer as u64)`).
3. `src/os/kernel/fs/fat32_capsule_mount_owner_v1.spl:12`:
   - `MIR lowering error: enum construction: missing runtime identity for 'os.kernel.fs.fat32_atomic_replace.AtomicReplaceRecoveryLevel'` (already resolved upstream in `ormastes/simple-os` `kernel/fs/fat32_capsule_mount_owner_v1.spl` by importing `AtomicReplaceRecoveryCaps, AtomicReplaceRecoveryLevel, fat32_atomic_replace_caps_probe` directly from `os.kernel.fs.fat32_atomic_replace` rather than via `os.kernel.fs.fat32`).

Per repository freeze ownership (`config/check/frozen_migrated_sources.sdn`: `simple-os -> src/os`, `phase1_frozen`), these 3 unrelated kernel modules were not modified in this lane.

---

## 5. Exact Remaining Closure Checklist (One-Shot Ready)

1. Forward-port/fix the 3 unrelated kernel MIR/borrow items above (`fat32_capsule_mount_owner_v1.spl` import split from `ormastes/simple-os`, plus checked non-retaining pointer/address helpers for `context.spl:145` and `gdt.spl:181,220`) with `Allow-Frozen-Legacy-Update: simple-os` + upstream references so `syscall_records_probe_entry.spl` links `kernel.elf`.
2. On a host with **`qemu-system-x86_64` + `OVMF` (`OVMF_CODE_4M.fd` + `OVMF_VARS_4M.fd` / `edk2-x86_64-code.fd`)** and an admitted Stage-3/4 compiler, boot `syscall_records_probe_entry.spl` via Limine/UEFI (`syscall_records.shs`), confirm `[records] end` and identical heap bytes after `1,000` vs `1,001,000` calls for `own-id` and `processors`, attach the `crit_qemu_syscall_heap_growth` receipt, and close with:
   - `close_evidence reproducer=test/01_unit/os/kernel/abi/syscall_records_reclamation_repro_spec.spl prevention=test/01_unit/os/kernel/ipc/capability_inplace_update_prevention_spec.spl`
