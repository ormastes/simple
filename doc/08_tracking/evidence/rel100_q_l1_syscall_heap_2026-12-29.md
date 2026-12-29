# Release 1.0.0 Lane 1 (`L1-syscall-heap`) Evidence — `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` (`2026-12-29`)

- **Lane:** `L1-syscall-heap` (`work/rel100-q-l1-syscall-heap-20261229`)
- **Worktree:** `/home/yoon/dev/wt-rel100-q-l1` (rebased cleanly onto `origin/release/1.0.0` `deb855c22ec`, which includes PR #22192, PR #22252, and PR #22257)
- **Bug ID:** `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` (`P1`)
- **Status transition:** `verification_pending` -> **`verification_pending`** (honestly held; ALL 10 `status_zero_callers_left_alone_2026-12-23` symbols are now **0**, and all `541/541` modules compile cleanly with zero HIR/MIR/borrow errors, leaving `phase=link` refused by the shrink-only `task #97` `simpleos_fabricated_rt_baseline.sdn` guard on `131` unimplemented/trivial `rt_*` symbols — notably `rt_strlen` missing from `x86_64/boot/baremetal_stubs.c` and cross-arch `rt_rv32_*`/`rt_arm_virtio_*`/`rt_riscv64_virtio_*`/`rt_simd_*`)
- **Host environment:** `Linux thor 6.8.12-1021-tegra aarch64` (14 cores, `qemu-system-x86_64`, `OVMF_CODE_4M.fd`/`OVMF_VARS_4M.fd`, `clang-18`/`ld.lld`/`llvm-nm`, `mkfs.fat`, and Limine `BOOTX64.EFI` all present)
- **Compiler binary:** `/tmp/w21-stage2-fresh/simple` (`Simple v1.0.2`, SHA-256 `4b197bd8aad00127ce6f90a4957c5493e35f8eeb7f8a54082b39c102daecae0a`, built from `de849af4a9e504635864e8cdd05b9ae0075d5598`)

---

## 1. Upstream `ormastes/simple-os` Reference Check & Forward-Ports

- Fetched `test/03_system/os/syscall_records/syscall_records.shs` and `scripts/qemu/x86_64_image.shs` via `gh api`: confirmed Limine config (`protocol: multiboot1`, `path: boot():/kernel.elf`) and serial acceptance checks (`[records] end`, equal `bytes=` for `own-id` and `processors` at `times=1000` and `times=1001000`, `wait-wake` < 2048 bytes/round, `every-right`, `pipeline`).
- Upstream fixes merged onto `origin/release/1.0.0`:
  - **PR #22192** (`4ef4cc5b89c`): `src/os/kernel/arch/x86_64/context.spl` (`8237f69b5d1f`) and `src/os/kernel/interrupts/gdt.spl` (`b50430f52caf`)
  - **PR #22252** (`3ce55775091`): `src/lib/nogc_sync_mut/db/dbfs_driver/device_commit_owner.spl` -> `std.sffi.platform.platform_name_raw`
  - **PR #22257**: removed dead `use std.io_runtime` from `src/lib/nogc_sync_mut/db/dbfs_engine/txn.spl:9` and `src/lib/nogc_sync_mut/storage/shared/wal.spl:7`

---

## 2. `syscall_records_probe_entry.spl` LLVM `native-build` Progression

Command (`SIMPLE_FILE_WORKERS=1`, `SIMPLE_BOOTSTRAP=1`, `SIMPLE_OS_LOG_MODE=off`, `SIMPLE_NATIVE_BUILD_TARGET=x86_64-unknown-none`, `SIMPLE_LIB=/home/yoon/dev/wt-rel100-q-l1/src`, `PATH=/home/yoon/.local/simpleos-tools/bin:$PATH`):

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

| Run | Log | Tree | Exit | Result |
|-----|-----|------|------|--------|
| Run 1 | `/tmp/rel100-q-l1/build.log` | `5a71a1847f1` | `124` (40m0s) | Warmed `574` `.hir` + `94` `.o` (`failed=0`) |
| Run 2 | `/tmp/rel100-q-l1/build2.log` | `5a71a1847f1` | `1` (24m31s) | `518` `.o`; reproduced ONLY `context.spl:145:5` and `gdt.spl:181:5,220:1` |
| Run 3 | `/tmp/rel100-q-l1/build3.log` | `7db05e85859` (PR #22192) | `124` (60m0s) | `6/6` shards passed (`392` modules, `347` new `.o`, `0` borrow errors) |
| Run 4 | `/tmp/rel100-q-l1/build4.log` | `7db05e85859` (PR #22192) | `1` (35m09s) | `606/606` modules (`545` `.o`); `phase=link` refused by `10` `status_zero_callers_left_alone_2026-12-23` symbols |
| Run 5 | `/tmp/rel100-q-l1/build5.log` | `e6f9d1710ce` (PR #22252) | cancelled | Confirmed closure was still `866` files / `606` modules due to dead `use std.io_runtime` in `txn.spl:9` and `wal.spl:7` |
| Run 6 | `/tmp/rel100-q-l1/build6.log` | `73b8ec4e632` (= PR #22252 + #22257) | `1` (30m44s) | Closure dropped **`866 -> 728` files (`606 -> 541` modules, `487` `.o`, `54` objectless)**; **`0` HIR/MIR/borrow errors**; **`0` `status_zero` symbols**; `phase=link` refused by `task #97` `simpleos_fabricated_rt_baseline.sdn` (`131` fabricated `rt_*` symbols for entry key `kernel.elf`) |

---

## 3. Exact `phase=link` Blocker (`task #97` — `131` Fabricated `rt_*` Symbols)

Verbatim refusal from `/tmp/rel100-q-l1/build6.log` (exit `1`):

```text
[mir-shard] link modules=541 objects=487 objectless=54
[build] phase=link state=running unit_kind=objects done=487 total=487 remaining=0 succeeded=487 cached=0 failed=0 task_done=5 task_total=6 elapsed_ms=3633 dt_ms=0 current=/tmp/rel100-q-l1/kernel.elf.simple-native-build-2483860-1798554528496776.tmp

error: LLVM native linking failed: SimpleOS freestanding link refused for entry 'kernel.elf': 131 rt_* extern(s) are newly fabricated -- they resolve to a zero/nil-returning stub (auto_stubs.c's weak NIL_VALUE definition, or a hand-written constant-return body) and would silently return nil at runtime instead of failing here (task #97): rt_any_cast_int_checked, rt_arm_virtio_blk_dma_base, rt_arm_virtio_blk_request_owner_compare_exchange, rt_arm_virtio_blk_request_owner_load, rt_arm_virtio_blk_request_owner_store, rt_arm_virtq_used_idx, rt_dma_cache_line_size, rt_dma_free, rt_dma_sync_for_cpu, rt_dma_sync_for_device, rt_hlt, rt_is_interpreter_runtime, rt_is_jit_runtime, rt_mem_attr_enabled, rt_mem_attr_set_owner, rt_mem_guard_stats, rt_mem_harden_check_native, rt_mem_snapshot_open, rt_mlkem_ntt_simd_backend, rt_mlkem_ntt_simd_batch, rt_mlkem_ntt_simd_hits, rt_mlkem_ntt_simd_observed_rvv_vlen_bits, rt_mlkem_ntt_simd_reset, rt_num_box_rc_release, rt_num_box_rc_retain, rt_package_host_evidence, rt_phase_cell_wait_u32_v1, rt_phase_cell_wake_v1, rt_progress_clock_now_nanos, rt_progress_tls_clear, rt_progress_tls_is_initialized, rt_progress_tls_start_nanos, rt_progress_tls_store_start_nanos, rt_raw_bool_to_string, rt_reload_segments, rt_riscv64_virtio_blk_fat32_capacity_sectors, rt_riscv64_virtio_blk_fat32_init, rt_riscv64_virtio_blk_fat32_read_sector_bytes, rt_rv32_csrr_satp, rt_rv32_csrr_scause, rt_rv32_csrr_sepc, rt_rv32_csrr_sie, rt_rv32_csrr_sip, rt_rv32_csrr_sstatus, rt_rv32_csrr_stval, rt_rv32_csrr_stvec, rt_rv32_csrw_satp, rt_rv32_csrw_sepc, rt_rv32_csrw_sie, rt_rv32_csrw_sstatus, rt_rv32_csrw_stvec, rt_rv32_sfence_vma, rt_rv32_sfence_vma_all, rt_rv32_wfi, rt_simd_add_f32x4, rt_simd_add_f32x8, rt_simd_add_f64x4, rt_simd_add_i32x4, rt_simd_add_i32x8, rt_simd_add_i64x4, rt_simd_add_i32x8, ...
```

### Category Breakdown & Representative Owners (`llvm-nm` on `kcache/s8ab73bf312f48b1f615bd5d66b64d6ad/*.o`)

| Category | Count | Representative Caller / Finding |
|----------|------:|-------------------------------|
| `rt_simd_*` | 58 | `lib.nogc_sync_mut.simd.Vec4d.from_array` |
| `rt_mlkem_ntt_simd_*` | 5 | `lib.nogc_sync_mut.simd.Vec4d.from_array` |
| `rt_rv32_*` | 16 | `__module_init_os_kernel_arch_riscv32_cpu_dynamic` (cross-arch module in `x86_64` closure) |
| `rt_{arm,riscv64}_virtio_*` | 8 | `__module_init_os_drivers_virtio__VirtioBlk_driver_class_dynamic`, `os.services.vfs.riscv64_virtio_blk_adapter.Riscv64VirtioBlkAdapter.flush` |
| `rt_progress_*` | 5 | progress clock/TLS helpers |
| `rt_dma_*` | 4 | DMA sync/cache/free helpers |
| `rt_mem_*` | 5 | memory hardening/attr/snapshot helpers |
| `rt_simpleos_file_*` | 4 | `__module_init_os_userlib_fs_dynamic` |
| String / value / unit / boot | 26 | `rt_any_cast_int_checked`, `rt_hlt`, `rt_is_interpreter_runtime`, `rt_is_jit_runtime`, `rt_num_box_rc_release`, `rt_num_box_rc_retain`, `rt_package_host_evidence`, `rt_phase_cell_wait_u32_v1`, `rt_phase_cell_wake_v1`, `rt_raw_bool_to_string`, `rt_reload_segments`, `rt_string_builder_free`, `rt_string_char_count`, `rt_string_index_char`, `rt_strlen`, `rt_text_is_ascii`, `rt_transient_array_scope_begin`, `rt_transient_array_scope_end`, `rt_transient_array_scope_state_v1`, `rt_typed_bytes_u32_le_at`, `rt_typed_bytes_u64_le_at`, `rt_typed_words_u64_at`, `rt_unit_inner`, `rt_value_is_unit`, `rt_value_u64_compact`, `rt_write_fill_u32s_to_raw_checksum` |

Key findings:
- **`rt_strlen`** is called directly by `syscall_records_probe_entry._call` (plus `crypto`, `path_pure`, `string_builder`, `os.kernel.ipc.*`, `os.kernel.loader.*`), yet **`examples/09_embedded/simple_os/arch/x86_64/boot/` has NO definition of `rt_strlen`** (whereas `riscv64/boot/rv64_llvm_text.inc.h:52`, `arm64/boot/baremetal_stubs.c:9472`, and `x86_32/boot/baremetal_stubs.c:3152` all define it).
- **`rt_is_interpreter_runtime`** is defined in `baremetal_stubs.c:19653` as `return 0;`, which Channel 2 (`simpleos_trivial_body_rt_symbols`) flags as a constant-return stub; **`rt_reload_segments`** is `__attribute__((weak)) void rt_reload_segments(void) {}` (`baremetal_stubs.c:18046`).
- Only `11` of the `131` symbols appear in `simpleos_wm_production_desktop.elf`'s baseline in `config/simpleos_fabricated_rt_baseline.sdn`; `kernel.elf` has `0` baseline rows (and the baseline is shrink-only).
- No guard was bypassed, no baseline rows were added, and no `phase1_frozen` files were edited during this hold.

---

## 4. Exact Next Step to Close

1. Implement real freestanding definitions for the core string/value/boot helpers missing from `examples/09_embedded/simple_os/arch/x86_64/boot/` (starting with `rt_strlen`, `rt_string_index_char`, `rt_string_char_count`, `rt_string_builder_free`, `rt_text_is_ascii`, etc. — upstream in `ormastes/simple-os` with `Allow-Frozen-Legacy-Update: simple-os`).
2. Gate cross-arch modules (`os.kernel.arch.riscv32.cpu`, `os.drivers.virtio._VirtioBlk`, `os.services.vfs.riscv64_virtio_blk_adapter`) and optional `lib.nogc_sync_mut.simd` out of the `x86_64-unknown-none` closure (or mark genuinely optional AOT predicates like `rt_is_interpreter_runtime` / `rt_is_jit_runtime` in `simpleos_rt_symbol_is_optional_backend` with written rationales).
3. Re-run `native-build` against the warm cache (`/tmp/rel100-q-l1/kcache/s8ab73bf312f48b1f615bd5d66b64d6ad`, `487` `.o` files), link `kernel.elf` cleanly, package with Limine `BOOTX64.EFI` (`protocol: multiboot1`) + OVMF (`OVMF_CODE_4M.fd`/`OVMF_VARS_4M.fd`), boot in `qemu-system-x86_64` on `thor`, verify all `syscall_records.shs` checks (`[records] end`, `own-id`, `processors`, `wait-wake`, `every-right`, `pipeline`), record `crit_qemu_syscall_heap_growth` PASS receipt, and close.
