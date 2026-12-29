# Lane W1-B Evidence — SimpleOS `x86_64` OVMF / QEMU VP Verification (`2026-12-29`)

- **Lane:** W1-B (`work/w1-simpleos-x86-ovmf-vp-close-20261229`)
- **Base ref (`origin/release/1.0.0`):** `838b21d4924c18970c9bc32a0f872831f8be3c84`
- **Host:** `Linux spark-f0ce 6.17.0-1032-nvidia aarch64` (20 CPUs, 152G disk available)
- **Tools verified on host:**
  - QEMU: `/home/yoon/.local/bin/qemu-system-x86_64` (`QEMU emulator version 11.1.1 (v11.1.1)`)
  - OVMF firmware: `/home/yoon/.local/share/qemu/edk2-x86_64-code.fd` (3,653,632 bytes) and `/home/yoon/.local/share/qemu/edk2-i386-vars.fd` (540,672 bytes), descriptor `/home/yoon/.local/share/qemu/firmware/60-edk2-x86_64.json`
  - Compiler (Stage 2 pure-Simple): `/home/yoon/.cache/carbon-lp1-bin/stage2-wave2/simple` (`Simple v1.0.1`, sha256 `6067e68c0068c917dc4c9b1bf20b69a7a813db32ffe7d15f5a7be13a5db7d7f2`)
  - Rust seed: `/home/yoon/dev/simple/bin/local/simple` (`v1.0.0-rc.1`, sha256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`)
  - LLVM: `/home/yoon/dev/llvm/install/bin/clang`, `ld.lld`, `llvm-objcopy`
  - Absent on host: `/usr/lib/grub/x86_64-efi` (`grub-efi-amd64-bin`), `mmd`, `mcopy`, `nasm`, `limine` CLI, `ormastes/simple-os` checkout (`program_memory.shs`, `syscall_records.shs`)
  - Prebuilt Limine EFI bootloader present in cache: `/home/yoon/.cache/l29-out-land-desk/tree/vendor/limine/BOOTX64.EFI` (PE32+ x86-64 EFI, `protocol: multiboot1`)

## Summary

| Bug ID | Decision | Remaining Honest Blocker(s) |
|---|---|---|
| `simpleos_x86_64_nvme_start_depends_on_heap_layout_2026-12-23` | **HELD `verification_pending`** | `crit_x86_64_fv_contract` requires native `x86_64` host (`inb`/`outb` asm); `crit_x86_64_ovmf_nvme_boot` requires linking 1,331-module desktop kernel + OVMF pflash boot (`build-simpleos-x86-64-desktop-engine2d-kernel.shs` exceeds single-wave aarch64 budget; `grub-efi-amd64-bin` absent) |
| `simpleos_x86_64_mmap_call_maps_into_kernel_table_2026-12-24` | **HELD `verification_pending`** | `crit_program_memory_refusals` already PASS 6/6 on `linux_x86_64`; `crit_x86_64_qemu_boot_and_exec_token` still requires `program_memory.shs` (absent in `ormastes/simple`) boot testing call 10 and call 15 read/write both with and without exec token |
| `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` | **HELD `verification_pending`** | `syscall_records_probe_entry.spl` passed all **606/606 HIR modules (`failed=0`)** on `stage2-wave2/simple` and emitted **393 `.o` files** with zero MIR/borrow errors seen, but timed out (`RC=124` at 900s) in `phase=native_staged` before reaching `ld.lld` link / OVMF boot; `fat32_capsule_mount_owner_v1.spl` is already fixed in `0a996f3d6055` |

**Zero bugs closed without complete passing acceptance evidence.**

## 1. OVMF Discovery Fallback Fix

Added clean, non-breaking OVMF discovery helpers in `scripts/check/lib/simpleos-qemu-host.shs` (`simpleos_qemu_ovmf_descriptor_field` and `simpleos_qemu_resolve_x86_64_ovmf`), resolving QEMU-adjacent `edk2-x86_64-code.fd` / `edk2-i386-vars.fd`, then `${HOME}/.local/share/qemu/firmware/60-edk2-x86_64.json` (`executable` / `nvram-template`), then `${HOME}/.local/share/qemu/edk2-{x86_64-code,i386-vars}.fd`. Wired into:

- `scripts/os/build-simpleos-x86-64-efi-esp.shs`
- `scripts/os/run_x86_64_fs_exec_ovmf.shs`
- `scripts/check/check-baremetal-efi-boot.shs`

Verification:
- `sh scripts/check/lib/simpleos-qemu-host.shs --selftest`: **`PASS — 20 selftest check(s)`**
- `sh scripts/os/build-simpleos-x86-64-efi-esp.shs --selftest`: **`selftest OK`**
- `simpleos_qemu_resolve_x86_64_ovmf qemu-system-x86_64 code` -> `/home/yoon/.local/bin/../share/qemu/edk2-x86_64-code.fd`
- `simpleos_qemu_resolve_x86_64_ovmf qemu-system-x86_64 vars` -> `/home/yoon/.local/bin/../share/qemu/edk2-i386-vars.fd`
- `simpleos_qemu_ovmf_descriptor_field "$HOME/.local/share/qemu/firmware/60-edk2-x86_64.json" executable` -> `/home/yoon/.local/share/qemu/edk2-x86_64-code.fd`
- `simpleos_qemu_ovmf_descriptor_field "$HOME/.local/share/qemu/firmware/60-edk2-x86_64.json" nvram-template` -> `/home/yoon/.local/share/qemu/edk2-i386-vars.fd`
- `sh -n` syntax check on all 3 edited scripts: **PASS**
- `sh scripts/check/check-simpleos-x86-64-wm-qemu-readiness.shs`: resolves `ovmf_code` and `ovmf_vars_src` cleanly (`QEMU 11.1.1`, `tcg`, `qemu64`).

## 2. Live QEMU `x86_64` & Host Contract Checks Executed

### 2.1 `scripts/check/check-simpleos-x86_64-bare-exec-file-permission.shs` (`RC=0`)
Command:
```sh
CLANG=/home/yoon/dev/llvm/install/bin/clang \
QEMU_SYSTEM_X86_64=/home/yoon/.local/bin/qemu-system-x86_64 \
OUT_DIR=build/os/w1_bare_exec_perm \
sh scripts/check/check-simpleos-x86_64-bare-exec-file-permission.shs
```
Output: `PASS x86_64 bare-exec file permissions` (`BARE_EXEC_RC=0`, both owner and `-DNO_OWNER` builds).

Real serial log excerpt (`build/os/w1_bare_exec_perm/run.cRsCgK/serial.log`):
```text
[BOOT32] entry
[BOOT64] entry
[BOOT64] idt
[BOOT64] call _start
[tss] rsp0 installed sel=0x30
[nvme-c] BAR0=0xfebf8000
[nvme-c] CAP=0x4008200f0107ff
[nvme-c] Admin queues configured: SQ=0x802b000 CQ=0x802c000
[nvme-c] NS1: sectors=131072, sector_size=512
[nvme-c] Sector 0 read OK, first bytes: EB 58 90 6D 6B 66 73 2E 66 61 74 00 02 01 20 00
[nvme-c] FAT32 signature at offset 510: 0x0xaa55
ABC[sc] n=30 a0=0x80000015ee a1=0x9 a2=0x0
[sc] open refused path=/OK/A.TXT
[sc] n=30 a0=0x800000161e a1=0x7 a2=0x41
[sc] open refused path=/OK/OUT
[sc] n=34 a0=0x800000159a a1=0x1 a2=0x8000010100
[sc] n=34 a0=0x80000015ee a1=0x9 a2=0x8000010100
[sc] n=39 a0=0x80000015ee a1=0x9 a2=0x0
[sc] n=44 a0=0x80000015ee a1=0x9 a2=0x8000001618
[sc] n=30 a0=0x80000015f8 a1=0xc a2=0x0
[sc] n=0 a0=0x0 a1=0x0 a2=0x0
[syscall] exit status=0
BARE_EXEC_FILE_PERMISSION_OK rc=0
```
Note: This uses QEMU `-kernel` on the bare-exec C harness, so it does NOT satisfy the desktop engine2d OVMF pflash boot criterion (`crit_x86_64_ovmf_nvme_boot`) or the full `program_memory.shs` call 10/15 read/write criterion (`crit_x86_64_qemu_boot_and_exec_token`).

### 2.2 Unit / Cross-Compile Contract Tests
- `clang --target=x86_64-unknown-none -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone -fno-pic -std=c11 -Wall -Wextra -Werror -I examples/09_embedded/simple_os/arch/common/boot -c examples/09_embedded/simple_os/arch/x86_64/boot/freestanding_value_registry.c -o /tmp/w1_fv_reg.o`: **PASS** (`6864` bytes).
- `CC=/home/yoon/dev/llvm/install/bin/clang sh test/01_unit/os/kernel/arch/x86_64_enum_variant_result_contract_test.shs`: **FAIL (`RC=1`, expected on `aarch64`)**: `freestanding_value_registry.c:15-16`: `invalid output constraint '=a' in asm` / `invalid input constraint 'a' in asm` (`inb`/`outb`).
- `CC=/home/yoon/dev/llvm/install/bin/clang sh test/01_unit/os/kernel/arch/x86_64_bare_exec_memory_fallback_test.shs`: **PASS** (`PASS x86_64 bare-exec memory fallback (per-program page table handoff + heap reset)`).
- `CC=/home/yoon/dev/llvm/install/bin/clang sh test/01_unit/os/kernel/arch/x86_64_exec_token_result_v2_test.shs`: **PASS** (`PASS x86_64 native token v2 lifecycle (serialized; no ring-3 execution)`).
- `CC=/home/yoon/dev/llvm/install/bin/clang sh test/01_unit/os/kernel/boot/reclaim_heap_counters_test.shs`: **PASS** (`PASS: 200000 steps, 11313 objects`).
- `CC=/home/yoon/dev/llvm/install/bin/clang sh test/01_unit/os/kernel/boot/x86_64_rt_string_free_test.shs`: GNU awk regex error (`Unmatched ( or \(: /^RuntimeValue rt_string_new(/`).

## 3. `syscall_records_probe_entry.spl` LLVM `native-build` Progress (`stage2-wave2/simple` v1.0.1)

Target: `x86_64-unknown-none`, linker script: `examples/09_embedded/simple_os/arch/x86_64/linker_128mb.ld`, `--backend llvm --cpu x86-64-v1 --opt-level=aggressive --entry-closure --cache-dir build/os/w1_syscall_records/kcache`.

1. **Run 1 (`build.log`, `SIMPLE_FILE_WORKERS=1`, `timeout 600`):** `RC=124`. Lowered `402/606` HIR modules (`succeeded=338 cached=64 failed=0`).
2. **Run 2 (`build2.log`, `SIMPLE_FILE_WORKERS=1`, `timeout 900`):** `RC=124`. Hit `402` cached HIR modules, completed **all `606/606` HIR modules (`failed=0`)**, entered `phase=native_staged`, emitted 40 `.o` files (`batch-1..5`, `failed=0`).
3. **Run 3 (`build3.log`, `SIMPLE_FILE_WORKERS=4`):** `RC=2` (`SIMPLE_FILE_WORKERS` is boolean `1`; worker count uses `--threads` / `SIMPLE_NATIVE_BUILD_THREADS`).
4. **Run 4 (`build4.log`, `SIMPLE_FILE_WORKERS=1 SIMPLE_NATIVE_BUILD_THREADS=8`, `timeout 900`):** `RC=124`. Cached HIR finished in `78.1s`; `mir-shard` `0/8`..`2/8` completed with `sealed_failed=0 borrow_failed=false`; `284` unique `.o` files emitted in `kcache`; zero `short borrow` / `missing runtime identity` / `MIR lowering error` diagnostics observed before timeout.
5. **Run 5 (`build5.log`, `SIMPLE_FILE_WORKERS=1 SIMPLE_NATIVE_BUILD_THREADS=8`, `timeout 900`):** `RC=124`. `393` unique `.o` files emitted in `kcache` (`failed=0`, `sealed_failed=0 borrow_failed=false`), zero `short borrow` / `missing runtime identity` errors observed; timed out in `phase=native_staged` (`batch-2` at `446s` alongside concurrent host build `wt-phase-d-stage3`), so `ld.lld` link and Limine+OVMF QEMU boot could not complete.

Note on the 3 prior MIR/borrow blockers from `x86_64_x5_simpleos_syscall_heap_2026-12-27.md`:
- `src/os/kernel/fs/fat32_capsule_mount_owner_v1.spl:12` (`AtomicReplaceRecoveryLevel`): **already fixed** at `838b21d4924c` (commit `0a996f3d6055`).
- `src/os/kernel/arch/x86_64/context.spl:145:5` and `src/os/kernel/interrupts/gdt.spl:181:5,220:1`: untouched since `0a996f3d6055` and not yet reached/reproduced inside `build4.log`/`build5.log` before `timeout 900` (so no speculative frozen-source edit was made).

## 4. Exact Next Steps to Close

1. Run `syscall_records_probe_entry.spl` `native-build` on an idle or faster `x86_64` host (with `timeout >= 1800` or `--threads 8`) to reach `ld.lld` link; fix `context.spl:145` / `gdt.spl:181,220` only if they still reproduce, then boot `kernel.elf` via Limine `BOOTX64.EFI` + `edk2-x86_64-code.fd` pflash and verify `[records] end` + equal heap bytes at `1000` and `1001000`.
2. For `simpleos_x86_64_nvme_start_depends_on_heap_layout_2026-12-23`: execute `sh test/01_unit/os/kernel/arch/x86_64_enum_variant_result_contract_test.shs` on an `x86_64` host, and build/boot `gui_entry_desktop.spl` under OVMF pflash (via `grub-efi-amd64-bin` or Limine `BOOTX64.EFI`) confirming serial continues past NVMe start-up with no `[PANIC] freestanding value registry`.
3. For `simpleos_x86_64_mmap_call_maps_into_kernel_table_2026-12-24`: run `simple-os test/03_system/os/program_memory/program_memory.shs` (or an equivalent in-tree OVMF boot probe linked against `syscall_program_memory.spl` and `_bare_exec_handle`) verifying call 10 and call 15 read/write both with and without an exec token.
