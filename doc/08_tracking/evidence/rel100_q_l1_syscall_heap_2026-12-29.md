# Release 1.0.0 Lane 1 (`L1-syscall-heap`) Evidence — `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` (`2026-12-29`)

- **Lane:** `L1-syscall-heap` (`work/rel100-q-l1-syscall-heap-20261229`)
- **Worktree:** `/home/yoon/dev/wt-rel100-q-l1` at base commit `5a71a1847f1fe3b7fcbd0630b417725ff68811bf`
- **Bug ID:** `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` (`P1`)
- **Status transition:** `verification_pending` -> **`verification_pending`** (honestly held; live QEMU/OVMF boot of `syscall_records_probe_entry.spl` blocked by 2 reproduced MIR short-borrow errors in `phase1_frozen` `src/os/**` paths — NOT edited per lane frozen-source boundary)
- **Host environment:** `Linux thor 6.8.12-1021-tegra aarch64` (14 cores, 109–112 GiB RAM free, 359 GiB disk free)
- **Compiler binary:** `/tmp/w21-stage2-fresh/simple` (`Simple v1.0.2`, SHA-256 `4b197bd8aad00127ce6f90a4957c5493e35f8eeb7f8a54082b39c102daecae0a`, built from `de849af4a9e504635864e8cdd05b9ae0075d5598`)
- **Toolchain & boot assets confirmed present on `thor`:**
  - `/home/yoon/.local/simpleos-tools/bin/clang-18` (Ubuntu clang 18.1.3)
  - `/home/yoon/.local/simpleos-tools/bin/ld.lld` (Ubuntu LLD 18.1.3)
  - `/home/yoon/.local/simpleos-tools/bin/llvm-nm`
  - `/home/yoon/.local/simpleos-tools/bin/qemu-system-x86_64`
  - `/home/yoon/.local/simpleos-tools/root/usr/share/OVMF/OVMF_CODE_4M.fd` and `OVMF_VARS_4M.fd`
  - `/home/yoon/dev/simple-os-foundation/vendor/limine/BOOTX64.EFI`
  - `/usr/sbin/mkfs.fat`

---

## 1. Upstream `ormastes/simple-os` Reference Check

Fetched via `env -u GITHUB_TOKEN -u GH_TOKEN gh api`:
- `test/03_system/os/syscall_records/syscall_records.shs` and `scripts/qemu/x86_64_image.shs` confirmed Limine config (`protocol: multiboot1`, `path: boot():/kernel.elf`) and serial acceptance checks (`[records] end`, equal `bytes=` for `own-id` and `processors` at `times=1000` and `times=1001000`).
- Confirmed **both** reproduced frozen-source MIR short-borrow errors **already have upstream fixes in `ormastes/simple-os`**:
  1. `kernel/arch/x86_64/context.spl` — commit **`8237f69b5d`** (`2026-12-27T02:28:27Z`, `fix(kernel): unblock rc.78 native-build in syscall_spm and x86_64 context`): replaces `rt_x86_64_context_switch((&from_ctx) as u64, (&to_ctx) as u64)` with persistent raw 160-byte staging buffers (`_ctx_from_buf`, `_ctx_to_buf`) written via `mmio_write64`.
  2. `kernel/interrupts/gdt.spl` — commit **`b50430f52c`** (`2026-12-27T01:34:02Z`, `x86_64/fat32: remove dead gdt_init and duplicate SharedFat32Driver trait methods`): removes dead `gdt_init`, `_gdt_load`, `_tss_load`, and `gdt_pointer` (the CPU uses the GDT built and loaded by `crt0.s`).
- Confirmed locally in `/home/yoon/dev/wt-rel100-q-l1` via `grep`: `gdt_init` / `_gdt_load` / `gdt_pointer` have zero callers outside `src/os/kernel/interrupts/gdt.spl`.

---

## 2. `syscall_records_probe_entry.spl` LLVM `native-build` Runs

Command (both runs, strictly `SIMPLE_FILE_WORKERS=1`, `SIMPLE_BOOTSTRAP=1`, `SIMPLE_OS_LOG_MODE=off`, `SIMPLE_NATIVE_BUILD_TARGET=x86_64-unknown-none`, `SIMPLE_LIB=/home/yoon/dev/wt-rel100-q-l1/src`, `PATH=/home/yoon/.local/simpleos-tools/bin:$PATH`):

```sh
/tmp/w21-stage2-fresh/simple native-build \
  --source src/os --source src/lib --source src/app --source examples/09_embedded/simple_os \
  --backend llvm --cpu x86-64-v1 --opt-level=aggressive --log off \
  --entry-closure --threads 3 \
  --cache-dir /tmp/rel100-q-l1/kcache \
  --entry examples/09_embedded/simple_os/arch/x86_64/syscall_records_probe_entry.spl \
  --target x86_64-unknown-none \
  -o /tmp/rel100-q-l1/kernel.elf \
  --linker-script examples/09_embedded/simple_os/arch/x86_64/linker_128mb.ld
```

- **Run 1 (`/tmp/rel100-q-l1/build.log`, `timeout 2400`):** `BUILD_RC=124` (40m0s). Lowered cold HIR cache (`574` `.hir` files), emitted `94` `.o` files (`failed=0`, zero MIR/borrow errors reached before timeout).
- **Run 2 (`/tmp/rel100-q-l1/build2.log`, warm cache, `timeout 3600`):** `BUILD2_RC=1` (24m31s).
  - `904` `.hir` files, **`518` `.o` files emitted**, `completed_workers=2 failed_workers=1 failed_modules=32 unfinished=0 claims=542 link blocked`.
  - **`fat32_capsule_mount_owner_v1.spl`**: zero errors (confirmed resolved since `0a996f3d6055`).
  - **9 of 11 MIR shards passed 100%** (`owner=0/3` `50+50+50`, `owner=1/3` `50+50`, `owner=2/3` `50+50+50+50`, all `sealed_failed=0 borrow_failed=false`).
  - **Only 2 frozen-source MIR short-borrow errors** aborted the remaining 2 batches (`fork-m2` `batch-2` and `fork-m3` `batch-2`, accounting for all `32` `failed_modules` = `14` + `18`):

```text
[first-compile-error] 145:5: short borrow escapes: call argument requires a checked non-retaining short contract [fn os.kernel.arch.x86_64.context.X86ContextSwitch.switch, mir point 120]
[ERROR] [staged-codegen] batch-abort batch=2 EXIT_1 modules=[os.kernel.arch.user_entry_bridge, os.kernel.arch.user_handoff_result_v2, os.kernel.arch.x86_64.context, os.kernel.arch.x86_64.user_entry, os.kernel.arch.x86_64.user_entry_validation, os.kernel.arch_adapt.arch_surface, os.kernel.arch_adapt.user_entry, os.kernel.arch_adapt.x86_64_user_entry_validation, os.kernel.hal.mod, os.kernel.hal.reset, os.kernel.hal.user_entry, os.kernel.ipc.spm_claim] diag=.simple/build/diagnostics/staged-batch-abort-c152aec85991165e.log
[ERROR] MIR shard error: 145:5: short borrow escapes: call argument requires a checked non-retaining short contract [fn os.kernel.arch.x86_64.context.X86ContextSwitch.switch, mir point 120]

[first-compile-error] 181:5: short borrow escapes: stored in module global [fn os.kernel.interrupts.gdt.gdt_init, mir point 83]
[ERROR] [staged-codegen] batch-abort batch=2 EXIT_1 modules=[os.kernel.arch.x86_64.topology, os.kernel.arch_adapt.hardening_types, os.kernel.arch_adapt.x86_64_hardening_probe, os.kernel.boot.limine_boot, os.kernel.interrupts.apic, os.kernel.interrupts.gdt, os.kernel.interrupts.idt, os.kernel.interrupts.pic, os.kernel.loader.authenticated_fs_exec_submission_service_v1, os.kernel.loader.fs_exec_child_shim, os.kernel.loader.kernel_start, os.kernel.loader.x86_64_fs_exec_spawn] diag=.simple/build/diagnostics/staged-batch-abort-57d0988d779f63ff.log
[ERROR] MIR shard error: 181:5: short borrow escapes: stored in module global [fn os.kernel.interrupts.gdt.gdt_init, mir point 83]
[ERROR] MIR shard error: 220:1: short borrow escapes: call argument requires a checked non-retaining short contract [fn os.kernel.interrupts.gdt._gdt_load, mir point 3]
```

No `kernel.elf` was linked, so ESP packaging and live QEMU/OVMF boot were not executed.

---

## 3. Why Held `verification_pending` (Exact Next Step)

1. Both `src/os/kernel/arch/x86_64/context.spl` and `src/os/kernel/interrupts/gdt.spl` are `phase1_frozen` paths (`src/os/**`). Per lane instructions, no frozen-source edit was made on this branch.
2. Backporting the two confirmed upstream `ormastes/simple-os` fixes (with `Allow-Frozen-Legacy-Update: simple-os` trailer and upstream commit references) is the exact prerequisite to linking `kernel.elf`:
   - `src/os/kernel/arch/x86_64/context.spl` <- `ormastes/simple-os` `8237f69b5d`
   - `src/os/kernel/interrupts/gdt.spl` <- `ormastes/simple-os` `b50430f52c`
3. Once those two files are updated, re-running `native-build` against the warm cache (`/tmp/rel100-q-l1/kcache`, 518 `.o` files already emitted) should finish linking `kernel.elf` quickly and allow Limine + OVMF QEMU boot on `thor` (all QEMU/OVMF/Limine assets are already installed).
