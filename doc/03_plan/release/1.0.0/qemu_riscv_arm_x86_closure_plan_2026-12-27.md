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
