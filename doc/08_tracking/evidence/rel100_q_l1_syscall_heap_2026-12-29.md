# Release 1.0.0 Lane 1 (`L1-syscall-heap`) Evidence — `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` (`2026-12-29`)

- **Lane:** `L1-syscall-heap` (`work/rel100-q-l1-syscall-heap-20261229`)
- **Worktree:** `/home/yoon/dev/wt-rel100-q-l1` (base `5a71a1847f1fe3b7fcbd0630b417725ff68811bf` + cherry-pick of PR #22192 `4ef4cc5b89c` -> `7db05e85859`)
- **Bug ID:** `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` (`P1`)
- **Status transition:** `verification_pending` -> **`verification_pending`** (honestly held; all 606/606 modules now compile with zero HIR/MIR/borrow errors, and `phase=link` is refused by the non-bypassable `status_zero_callers_left_alone_2026-12-23` freestanding link guard)
- **Host environment:** `Linux thor 6.8.12-1021-tegra aarch64` (14 cores, `qemu-system-x86_64`, `OVMF_CODE_4M.fd`/`OVMF_VARS_4M.fd`, `clang-18`/`ld.lld`/`llvm-nm`, `mkfs.fat`, and Limine `BOOTX64.EFI` all present)
- **Compiler binary:** `/tmp/w21-stage2-fresh/simple` (`Simple v1.0.2`, SHA-256 `4b197bd8aad00127ce6f90a4957c5493e35f8eeb7f8a54082b39c102daecae0a`, built from `de849af4a9e504635864e8cdd05b9ae0075d5598`)

---

## 1. Upstream `ormastes/simple-os` Reference Check & PR #22192

- Fetched `test/03_system/os/syscall_records/syscall_records.shs` and `scripts/qemu/x86_64_image.shs` via `gh api`: confirmed Limine config (`protocol: multiboot1`, `path: boot():/kernel.elf`) and serial acceptance checks (`[records] end`, equal `bytes=` for `own-id` and `processors` at `times=1000` and `times=1001000`).
- Confirmed both frozen-source MIR short-borrow errors matched upstream `ormastes/simple-os` fixes:
  - `src/os/kernel/arch/x86_64/context.spl` <- `ormastes/simple-os` `8237f69b5d1f`
  - `src/os/kernel/interrupts/gdt.spl` <- `ormastes/simple-os` `b50430f52caf`
- Cherry-picked PR #22192 (`4ef4cc5b89c` -> `7db05e85859`, with `Allow-Frozen-Legacy-Update: simple-os`) onto the local branch.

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

| Run | Log | Commit | Exit | Result |
|-----|-----|--------|------|--------|
| Run 1 | `/tmp/rel100-q-l1/build.log` | `5a71a1847f1` | `124` (40m0s) | Warmed `574` `.hir` + `94` `.o` (`failed=0`) |
| Run 2 | `/tmp/rel100-q-l1/build2.log` | `5a71a1847f1` | `1` (24m31s) | `518` `.o` emitted; **reproduced ONLY** `context.spl:145:5` (`mir point 120`) and `gdt.spl:181:5,220:1` (`mir point 83, 3`); zero `fat32_capsule_mount_owner_v1` errors |
| Run 3 | `/tmp/rel100-q-l1/build3.log` | `7db05e85859` (PR #22192) | `124` (60m0s) | Snapshot `5f54dd9f...`; `6/6` shards passed (`392` modules, `347` new `.o`, `sealed_failed=0 borrow_failed=false`, **zero borrow errors**) |
| Run 4 | `/tmp/rel100-q-l1/build4.log` | `7db05e85859` (PR #22192) | `1` (35m09s) | **ALL `606/606` modules compiled** (`545` `.o` objects, `61` objectless, **0 HIR/MIR/borrow errors**); reached `phase=link` and was **refused by `status_zero_callers_left_alone_2026-12-23` guard** |

---

## 3. Exact `phase=link` Blocker (`status_zero_callers_left_alone_2026-12-23`)

Verbatim refusal from `/tmp/rel100-q-l1/build4.log`:

```text
[mir-shard] link modules=606 objects=545 objectless=61
[build] phase=link state=running unit_kind=objects done=545 total=545 remaining=0 succeeded=545 cached=0 failed=0 task_done=5 task_total=6 elapsed_ms=3334 dt_ms=0 current=/tmp/rel100-q-l1/kernel.elf.simple-native-build-2412378-1798551793157294.tmp

error: LLVM native linking failed: SimpleOS freestanding link refused for entry 'kernel.elf': 10 status-zero rt_* symbol(s) have no real implementation and can never be stubbed or baselined because a fabricated 0 return silently reports success (status_zero_callers_left_alone_2026-12-23): rt_file_mode, rt_linux_group_cancel_v1, rt_linux_group_parent_release_v1, rt_linux_group_stream_admit_profiled_v3, rt_linux_group_stream_admit_v2, rt_linux_group_stream_collect_no_child_v2, rt_linux_group_stream_release_inherited_v2, rt_linux_group_stream_verify_broker_profiled_v3, rt_process_validate_piped_owned_v2, rt_process_validate_piped_ref_v1.
```

Guard location: `src/compiler/70.backend/backend/simpleos_native_guards.spl:245`. Per `status_zero_callers_left_alone_2026-12-23`, these 10 symbols can **never** be stubbed or baselined.

### Root-Cause Trace via `llvm-nm` on `kcache/s1207746e3a850a3cbf7c5bd459a5223b/*.o`

1. **`rt_file_mode`** <- `lib.nogc_sync_mut.sffi.fs` (`aot-2cbbed31...o`) and `lib.nogc_sync_mut.io.file_ops` (`aot-0a9ae200...o`)
2. **`rt_process_validate_piped_owned_v2`, `rt_process_validate_piped_ref_v1`** <- `lib.nogc_sync_mut.io.process_ops` (`aot-b592657f...o`)
3. **`rt_linux_group_*` (7 symbols)** <- `lib.nogc_sync_mut.io.linux_process_owner` (`aot-3ff926e5...o`)
4. **Why those host-only Linux/FS modules entered the bare-metal `kernel.elf` closure:**
   - `lib.nogc_sync_mut.io.linux_process_owner` <- `lib.nogc_sync_mut.io.process_ops`
   - `lib.nogc_sync_mut.io.process_ops` <- `lib.nogc_sync_mut.io_runtime` (`aot-aeb28e7e...o`)
   - `lib.nogc_sync_mut.io.file_ops` / `lib.nogc_sync_mut.sffi.fs` <- `lib.nogc_sync_mut.io_runtime`, `lib.nogc_sync_mut.io.file_text_session` (`aot-64b55314...o`), `lib.nogc_sync_mut.io.external_file` (`aot-de42d9e0...o`), `lib.nogc_sync_mut.io.group_process_owner` (`aot-14f6cec1...o`)
   - `lib.nogc_sync_mut.io_runtime` (`platform_name`) <- `lib.nogc_sync_mut.db.dbfs_driver.device_commit_owner` (`aot-90300cef...o`) — and `src/os/apps/shell/{host_runtime,shell_host}.spl` and `src/os/kernel/verify/{evidence_taxonomy,kernel_proof_model,verify_status}.spl` also import `std.io_runtime`.

No `kernel.elf` was linked (and no guard bypass / stub fabrication was attempted), so ESP packaging and live QEMU/OVMF boot were not executed.

---

## 4. Exact Next Step to Close

1. Decouple/gate hosted `std.io_runtime` (and `lib.nogc_sync_mut.db.dbfs_driver.device_commit_owner`'s `io_runtime.platform_name` import + any `os.apps.shell` / `os.kernel.verify` `std.io_runtime` import reachable from `syscall_records_probe_entry.spl`) out of the bare-metal `x86_64-unknown-none` closure so the 10 Linux/host status-zero `rt_*` symbols are never referenced by `kernel.elf`.
2. Re-run `native-build` against the warm cache (`/tmp/rel100-q-l1/kcache`, 545 `.o` files already compiled), package `kernel.elf` with Limine `BOOTX64.EFI` (`protocol: multiboot1`) + `OVMF_CODE_4M.fd`/`OVMF_VARS_4M.fd`, boot in `qemu-system-x86_64` on `thor`, confirm `[records] end` and equal heap-in-use bytes at `times=1000` and `times=1001000`, record `crit_qemu_syscall_heap_growth` PASS receipt, and close.
