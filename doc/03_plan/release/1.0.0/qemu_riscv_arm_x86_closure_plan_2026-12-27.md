# Wave 15 QEMU RISC-V, ARM, x86 & Shared-OS Fix and Closure Ledger (`release/1.0.0`, 2026-12-27)

- **Branch:** `release/1.0.0`
- **Base SHA:** `d79c435f3f6` (post-`C14-Sync` PR `#21696`)
- **Host:** `thor` (`linux_aarch64`, 14 CPUs, 122 GiB RAM, **0 B swap** — strict 1 active child/lane, `timeout -k 5 180`/`300`, QEMU `-m 256M`/`-m 512M`, `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=16777216`)
- **Toolchain:** `FRESH_SIMPLE=/tmp/carbon-selfhost-w13b/phase3-a/simple` (`sha256: e20aa7ff2f7a7c5149fe6e2a2561536ff281a491af5f98daeefe632f97c658cf`, strict `file -> obj`), `/usr/lib/llvm-23/bin/clang`, QEMU 8.2.2 (`x86_64`, `i386`, `aarch64`, `arm`, `riscv64`, `riscv32`), OVMF (`simpleos-tools`), AAVMF (`/usr/share/AAVMF/`), OpenSBI RV64/RV32 (`simpleos-tools`).

## Merged Wave 15 PRs

| Lane | PR | Key Code Fixes & Verified Evidence |
|---|---|---|
| `W15-x86` | **`#21701`** | Fixed `_bare_exec_handle` in `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` (anonymous `mmap`/`munmap`/`mprotect`/`brk` fall through to per-program CR3 `handle_program_memory` when `_user_heap_base == 0`; added `_user_heap_clear()` on top-level exec-token exit/cancel). Added `x86_64_bare_exec_memory_fallback_test.shs` and fixed/extended `x86_64_exec_token_result_v2_test.{shs,c}` (PASS `-Wall -Wextra -Werror`). Confirmed `capability.spl` passes cleanly on `rc.87`. Honest receipts on all 9 x86 bugs + TODOs `[1246, 1367, 1159, 1160]`. |
| `W15-ARM` | **`#21703`** | Upgraded ARM64 `rt_arm64_dcache_clean_range` to `dc civac` + `dsb sy` with dynamic `CTR_EL0` `DminLine`, size-0 & overflow guards (`arm64/boot/baremetal_stubs.c`, `aarch64/boot/freestanding_runtime.c`). Added ARM32 `DCCIMVAC` clean-invalidate + exported missing `rt_arm32_dcache_{clean,invalidate}_range` wrappers (`arm32/boot/baremetal_stubs.c`). Added `arm64_dma_cache_clean_spec.spl` (**3/3 PASS**), verified `dma_clear_cache_clean_spec.spl` (**2/2 PASS**), and booted live QEMU ARM64 AAVMF real-firmware (**10/10 markers**, `[probe] SIMPLEOS-ARM64-REALFW-BOOT-OK`). Honest receipts on all 4 ARM bugs + TODO `[1190]`. |
| `W15-Shared-OS` | **`#21708`** | Fixed 5 concrete `keepalive` `src/os` compile errors (`fat32_capsule_mount_owner_v1.spl` imports, `scheduler_exec.spl` unused import, `syscall_proc_ext.spl:83`, `scheduler_lifecycle.spl:466`, `scheduler_task_mgmt.spl:262/285` Option unwraps) plus 2 real `[E-RETURN-TYPE]` bugs in `mount_and_read.spl:324,625`. Verified `fat32_capsule_mount_owner_v1.spl check` **PASS (RC=0, 0 errors)**. Left `executable_admission_pipeline.spl` untouched (bogus pre-`#21672` `FRESH_SIMPLE` diagnostic). Documented exact two-binary gap blocking FAT32 closure (`FRESH_SIMPLE` predates `#21672`; `rc.87` predates C12b). Honest receipts on 14 shards + TODOs `[1276, 1397, 1583, 187, 191]`. |
| `W15-RISCV` | **`#21714`** | Added `-fuse-ld=lld` to `scripts/os/build-simpleos-riscv64-hello-kernel.shs` so `clang --target=riscv64-unknown-elf` links cleanly on `aarch64` Linux (`--selftest` 3/3 PASS). Built `hello.o` in `1.96s` via `FRESH_SIMPLE` and **booted live on `qemu-system-riscv64` + OpenSBI v3.0** (`HELLO_NATIVE_SIMPLEOS_RISCV64_OK hello world from Simple`, `rc=0`). Verified `check-freestanding-utf8-raw-index-qemu.shs` (5/5), `riscv_formal_lib_overlay_spec.spl` (5/5), `riscv_bf7_rtl_and_kv260_contract_spec.spl` (4/4), and all 6 QEMU/TCG probes. Honest receipts on all 10 RISC-V bugs + TODOs `[1162, 1203, 1424]`. |
| `W15-Sync` | (this PR) | Appends Wave 15 TODO receipts to `doc/08_tracking/todo/todo_db.sdn` (resealed, 1 sidecar), adds this ledger, and updates `carbon_remaining_bug_todo_closure_replan_2026-12-27.md`. |

## Final Live Tally on `release/1.0.0` (4,647 shards, `UNPARSED=0`)

| Status | Pre-`#21628` (`4,645`) | Post-Wave-14 (`4,647`) | Post-Wave-15 (`4,647`) |
|---|---:|---:|---:|
| `closed` | 3,288 | 3,437 | **3,528** (+240) |
| `verification_pending` | 593 | 539 (`VP_P01=212`) | **447** (`VP_P01=156`) |
| `fixed` | 333 | 273 (`FIXED_P01=67`) | **278** (`FIXED_P01=67`) |
| `open` | 381 | 366 (`OPEN_P01=21`) | **362** (`OPEN_P01=21`) |
| `blocked` | 42 | 26 | **26** |
| `in_progress` | 6 | 5 | **5** |
| `verification` | 1 | 1 | **1** |

- **TODO DB (`1,344` rows):** `886 closed`, `224 open`, `136 blocked`, `98 verification_pending`.

## Concrete Out-of-Scope Follow-Ups Discovered (Honest Next Steps)
1. **Rebuild pure-Simple Phase 3a compiler from post-`#21672` + post-Wave-15 `release/1.0.0`:** Resolves the two-binary gap blocking FAT32 (`fat32_directory_ops.spl:251`, `capability.spl:973`, `executable_admission_pipeline.spl:139`, `riscv_formal_overlay_regression_spec.spl`, `inline_asm_new_always_x86_64`) and allows re-running `syscall_shim_init_keepalive` with W15-Shared-OS's 6 `src/os` fixes.
2. **`mmd`/`mcopy`/`nasm` + `rt_pci_enable_memory_bus_master`:** Needed for live x86_64 OVMF UEFI ESP builds (`program_memory.shs`, `ring3` exit token) and HDA hardware IRQ delivery.
3. **`src/os/kernel/memory/` fork page-table refcounting & `riscv64` user-mode 5-file gap:** Remaining blocked memory/user-mode items outside Wave 15 scope.
4. **`src/verification/riscv_product/riscv_product.byl`:** Still uses `formal_gate = "rvfi+sby"` instead of `formal_flow = "rvfi+sby"` expected by `check-riscv-formal-dual-track.shs`.
5. **`check-rv64-real-fs-exec-wiring.shs`:** Still greps for superseded unauthenticated `/FSEXEC.ELF` instead of `riscv64_authenticated_media_acceptance_v1`.
6. **Physical hardware / external tools:** Real non-coherent ARM64/RISC-V DMA cache proof, KV260/A9/UP Squared boards, `ghdl`/`openocd`/`vivado`, and `rv32` Linux sysroot.

---

## Wave 16 QEMU / SimpleOS / FAT32 / ARM / RISC-V / x86 Closure Ledger (`release/1.0.0`, 2026-12-28)

- **Toolchain:** `FRESH_SIMPLE_W16=/tmp/carbon-selfhost-w16/phase3-a/simple` (`sha256: 4dc73a3528808a78c20189c8486a87eddb7f181c022b0a1bfb2fc16c39a0b113`, strict `file -> obj` ONLY, relinked with fresh LLVM-23 XRay runtime objects + all **330** `__module_init_*_dynamic()` calls; includes BOTH PR `#21672` and C12b!).
- **Host:** `thor` (`linux_aarch64`, 14 CPUs, 122 GiB RAM, **0 B swap** — strict 1 active child/lane, `timeout -k 5 180`/`300`, QEMU `-m 256M`/`-m 512M`, `SIMPLE_FILE_WORKERS=1`, `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=16777216`).

### Merged Wave 16 PRs

| Lane | PR | Key Code Fixes & Verified Evidence |
|---|---|---|
| `W16-x86-OVMF` | **`#21767`** | Added stdlib-only `scripts/os/x86_fat32_tool.py` (no `mmd`/`mcopy`/`nasm` needed) + OVMF `simpleos-tools` discovery fallback. Booted live QEMU x86_64 `check-simpleos-x86_64-bare-exec-file-permission.shs` **PASS** (owner + `-DNO_OWNER`). Implemented `rt_pci_enable_memory_bus_master` (`examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c`). Implemented fork page-table refcounting & COW privatization (`src/os/kernel/memory/vmm_address_space.spl`, `vmm_vma.spl`) + `x86_64_fork_cow_refcount_spec.spl`. Verified 6 host C selftests + TODOs `[1246, 1367, 1159, 1160]`. Honest receipts on all 9 assigned x86 shards (0 forced closures). |
| `W16-RISCV` | **`#21771`** | Aligned `src/verification/riscv_product/riscv_product.byl` (`rv32` + `rv64`) to `readiness = "contract-not-ready"`, `formal_flow = "rvfi+sby"`, `formal_gate = "placeholder-rejected"`. Updated `scripts/check/check-rv64-real-fs-exec-wiring.shs` to `riscv64_authenticated_media_acceptance_v1` (`--self-test` PASS). Implemented `rv64_exact_device_lease_allows` (`src/os/kernel/arch/riscv64/syscall.spl`) and boot-arena fallback + SATP readback verification (`src/os/kernel/arch/riscv64/paging.spl`; RV64 `paging.o` PASS on `FRESH_SIMPLE_W16`). Verified live QEMU RV64 OpenSBI v1.7/SBI 3.0 boot, `starfive_dtb_policy_rv64_link_test.shs`, `check-freestanding-utf8-raw-index-qemu.shs` (5/5), and 6/6 QEMU/TCG probes. Honest receipts on all 10 assigned RISC-V shards + TODOs `[1162, 1203, 1424]`. |
| `W16-FAT32-Keepalive` | **`#21783`** | **CLOSED 4 verified FAT32 bugs** on `FRESH_SIMPLE_W16` (`w16_fat32_probe` native LLVM, **3,420 checks, 0 failures**): `fat32_clusters_lost_open_handle_2026-12-25`, `fat32_directory_handle_after_rmdir_2026-12-24`, `fat32_directory_memory_use_2026-12-24`, `fat32_short_name_field_unchecked_2026-12-26`. Implemented write-generation / mount-table cache invalidation for `arm64_mount_table_shows_old_data_2026-12-24` across `fat32_core.spl`, `fat32_stub.spl`, `mount_table.spl`, `src/os/kernel/fs/`, and `src/os/services/vfs/` + `fat32_cache_invalidation_spec.spl` (kept honestly `blocked` until `arm64_one_writer.shs` judges `'kernel file through the table=accepted'`). Bumped & resealed `config/build/carbon_lib_packs.sdn` (`simple_nogc_async_mut` `1.170.0 -> 1.171.0`, preserving upstream `simple_nogc_sync_mut 1.196.0`). Honest receipts on 8 other Shared-OS shards. |
| `W16-ARM` | **`#21787`** | Re-verified **PASS**: `check-simpleos-direct-lfb-blend-contract.shs`, `check-simpleos-arm64-wm-qemu-readiness.shs` (`ready`, `ramfb_device=true`), `check-engine2d-simd-c-kernels.shs` (`3559424` px), `check-simpleos-qemu-engine2d-simd-kernels.shs`, `check-simpleos-arm64-unified-live.shs --self-test`, `check-simpleos-three-arch-qemu-bundle.shs --self-test` (7/7), `check-smf-host-symbol-table.shs` (1,544 names), and `FRESH_SIMPLE_W16 check` on `smf_header.spl` + `smf_group_object_adapter.spl`. Verified `FRESH_SIMPLE_W16` emits valid AArch64 `.smf` files in `check-smf-image-native.shs` (slim-core lacks optional `simple_smf_run`). Honest receipts on all 11 assigned shards + TODO `[1190]`. |
| `W16-Sync` | (this PR) | Appends 8 executed Wave 16 TODO receipts (`[1159, 1160, 1162, 1190, 1203, 1246, 1367, 1424]`) to `doc/08_tracking/todo/todo_db.sdn` (resealed, 1 sidecar) and records final live Wave 16 tallies. |

### Final Live Tally on `release/1.0.0` at `94f3eae0aae` (`4,647` shards, `UNPARSED=0`)

| Status | Post-Wave-15 (`4,647`) | Pre-Wave-16 (`0b3afc2750a`) | Post-Wave-16 (`94f3eae0aae`) |
|---|---:|---:|---:|
| `closed` | 3,528 | 3,662 | **3,671** (+9 since W16 start, +143 since W15) |
| `verification_pending` | 447 (`VP_P01=156`) | 353 (`VP_P01=121`) | **353** (`VP_P01=121`) |
| `fixed` | 278 (`FIXED_P01=67`) | 282 (`FIXED_P01=67`) | **284** (`FIXED_P01=66`) |
| `open` | 362 (`OPEN_P01=21`) | 321 (`OPEN_P01=15`) | **312** (`OPEN_P01=15`) |
| `blocked` | 26 | 26 | **26** (`P0/P1=7`) |
| `in_progress` | 5 | 2 | **0** |
| `verification` | 1 | 1 | **1** |

- **TODO DB (`1,332` rows):** `891 closed`, `218 open`, `133 blocked`, `90 verification_pending`.

### Remaining Blockers (Honest Next Steps)
1. **Kernel ELF & `simple_smf_run`:** Build full SimpleOS `build/os/aarch64_limine/kernel.elf` (for `arm64_one_writer.shs`, `efi-real-firmware-boot.shs`, direct-LFB/WM gates) and ship non-slim `simple_smf_run` for AArch64 SMF execution.
2. **Syscall 57 & IDT/IRQ:** Re-enable syscall 57 + run dual-exit-order QEMU boot for `simpleos_x86_64_fork_shares_page_tables_uncounted_2026-12-24`; wire `src/os/kernel/interrupts/idt.spl` + `crt0.s` + HDA driver for `simpleos_x86_64_hardware_interrupts_not_delivered_2026-12-24`.
3. **Shared `riscv64` user-mode files:** `scheduler/`, `memory/user_address_space.spl`, `interrupts/irq_routing.spl`, `ipc/syscall_device.spl`, and `boot.spl` `os_main_prepare_pid1`.
4. **Physical hardware / external tools:** Real non-coherent ARM64/RISC-V DMA cache proof, StarFive JH7110, KV260/A9/UP Squared boards, `grub-efi-amd64-bin`, `sshpass`, `lean`/`lake`, `ghdl`/`openocd`/`vivado`, and `rv32` Linux sysroot.
