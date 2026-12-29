# Lane L2 (`L2-mmap-ovmf`) Evidence — `simpleos_x86_64_mmap_call_maps_into_kernel_table_2026-12-24` (`2026-12-29`)

- **Lane:** `L2-mmap-ovmf` (`work/rel100-q-l2-mmap-ovmf-20261229`)
- **Initial base (`release/1.0.0`):** `5a71a1847f1fe3b7fcbd0630b417725ff68811bf`
- **Rebased onto (`origin/release/1.0.0`):** `47e2cbe3ebd` (includes PR **#22192**, PR **#22252**, and PR **#22257**)
- **Upstream reference (`ormastes/simple-os`):** `c8f36462fb5598d60ef081c9b91ac792494cb439`
- **Compiler (Stage 2 pure-Simple):** `/tmp/w21-stage2-fresh/simple` (`Simple v1.0.2`, sha256 `4b197bd8aad00127ce6f90a4957c5493e35f8eeb7f8a54082b39c102daecae0a`)
- **Toolchain:** `/home/yoon/.local/simpleos-tools/bin/{qemu-system-x86_64,clang-18,ld.lld,llvm-ar,llvm-objcopy,llvm-nm}`, `OVMF_{CODE,VARS}_4M.fd`, Limine `BOOTX64.EFI`
- **Kernel ELF (linked via `ld.lld --gc-sections`, `auto_stubs.c` empty):** `/tmp/rel100-q-l2/run1/kernel.elf` (3.2 MiB, sha256 `cf7e3ab7922ee25ceaa73f4239e1966be7213f7e713291c8ade42970513d28fc`)
- **Probe entry:** `/tmp/rel100-q-l2/run1/tree/examples/09_embedded/simple_os/arch/x86_64/program_memory_probe_entry.spl` (sha256 `b77e8e7ef9661e22f98b9b6ef9a6f621ec788cf4310b9ef7da93e45b14c65b43`)
- **Verdict:** **HELD `verification_pending`** — Diagnostic OVMF QEMU boot proved `handle_program_memory` + `_bare_exec_handle` work for both non-exec-token and exec-token `mmap` (10) / `brk` (15) / `vma` (103) / `mprotect` (12) / `munmap` (11/104), **but three real blockers prevent honest closure today** (zero edits made to `phase1_frozen` `src/os/**` or `examples/09_embedded/simple_os/**`).

## 1. Build Progression (589 -> 524 Modules, All Compiled Cleanly)

| Step | Result |
|---|---|
| Run 1–2 (unmodified `5a71a1847f`) | `failed_modules=31`, `link blocked` on `context.spl:145:5` and `gdt.spl:181:5,220:1` short-borrow-escape errors. Fixed on `origin/release/1.0.0` by **PR #22192**. |
| Run 3–5 (after PR #22192) | **589/589 modules compiled** (`objects=532 objectless=57`, 0 compile errors); `phase=link` refused on 10 `status_zero_callers_left_alone_2026-12-23` symbols (`rt_file_mode`, `rt_linux_group_*`, `rt_process_validate_piped_*`). |
| PR **#22252** + PR **#22257** | Removed `std.io_runtime` from `device_commit_owner.spl` (#22252) and dead `use std.io_runtime` from `src/lib/nogc_sync_mut/db/dbfs_engine/txn.spl:9` and `src/lib/nogc_sync_mut/storage/shared/wal.spl:7` (#22257). |
| Run 7–9 (after #22252 + #22257) | Closure dropped **65 modules** (`589` -> **`524`**, `objects=474 objectless=50`); `io_runtime` / `group_process_owner` / `linux_process_owner` / `build_manager/*` completely eliminated; **0 compile errors**, **0 `status_zero_callers_left_alone` refusals**. |
| `native-build` `phase=link` (Run 9 & 11) | Refused on unlinked-object `config/simpleos_fabricated_rt_baseline.sdn` gate for 130 dead `rt_rv32_*`/`rt_arm_*`/`rt_simd_*` symbols in `program_memory_probe_entry.spl` (not in baseline). |
| Direct `ld.lld --gc-sections` (`auto_stubs.c` empty) | Linked cleanly (`LINK3_RC=0`) once `/tmp/rel100-q-l2/run1/l2_link_shim.c` supplied 12 missing Stage-2 v1.0.2 `rt_*` helpers + `mmio_write8` forwarder + `spl_start()` calling 175 `__module_init_*` functions. |

Strong symbols verified in `/tmp/rel100-q-l2/run1/kernel.elf`:
- `000000000823d680 T os.kernel.ipc.syscall_program_memory.handle_program_memory`
- `0000000008064890 T rt_x86_exec_token_install`
- `0000000008085090 T spl_start`

## 2. Live OVMF QEMU Boot Results (Limine `BOOTX64.EFI`, `OVMF_{CODE,VARS}_4M.fd`, `q35`, `-cpu max`, `-m 2G`)

### 2.1 Unmodified `spl_syscall_admit` (`task-268`, `/tmp/rel100-q-l2/serial.log`, 16s to `[pm] end`)
Every ring-3 memory call (10, 11, 12, 15, 103) returned `-1` (`SYSCALL_EPERM`) before reaching `_bare_exec_handle` or `handle_program_memory`, while syscall `0` (`exit`) passed (`[tr] admit n=0 -> 0`, `[syscall] exit status=0`).

Trace (`task-284` + `task-314`):
```text
[ad] check=0
[pm] mmap: given=false nonzero=0 read=false unmap=0 before=0 after=0 quota=true lost=0
[ad] check=0
[ad] has=0
[ad] check=0
[pm] brk: base=false grown=false nonzero=0 again=false more_nonzero=0 read=false done=0 quota=true lost=0
```
`CapabilityManager.check` returned `0` and `CapabilitySet.has` returned `0` (without calling `capability_kind_is_reserved`) for tasks created with `CapabilitySet.full()` (`caps: [], is_pledged: false`).

### 2.2 Diagnostic Boot Bypassing `spl_syscall_admit` (`task-289`, `/tmp/rel100-q-l2/serial_noadmit.log`, 17s to `[pm] end`)
```text
[pm] no-table: mmap=-1 brk=-1 vma=-1
[pm] run mmap
[fault] user program vector=14 rip=0x80000000bd error=0x4 cr2=0x10000001000 status=139
[pm] mmap: given=true nonzero=0 read=true unmap=0 before=1 after=0 quota=true lost=0
[pm] run brk
[fault] user program vector=6 rip=0x80000000f0 error=0x0 cr2=0x10000001000 status=139
[pm] brk: base=true grown=true nonzero=0 again=true more_nonzero=0 read=true done=1 quota=true lost=0
[pm] run vma
[fault] user program vector=14 rip=0x80000000db error=0x4 cr2=0x10000001000 status=139
[pm] vma: given=true nonzero=0 read=true unmap=0 before=1 after=0 quota=true lost=0
[pm] run low
[fault] user program vector=14 rip=0x80000000bd error=0x4 cr2=0x48001000 status=139
[pm] low: given=true nonzero=0 read=true unmap=0 before=1 after=0 quota=true lost=0
[pm] run read-only
[fault] user program vector=14 rip=0x80000000aa error=0x7 cr2=0x10000000000 status=139
[pm] read-only: given=true protect=0 read=true before=1 after=0 quota=true lost=0
[pm] run first
[fault] user program vector=6 rip=0x8000000084 error=0x0 cr2=0x10000000000 status=139
[pm] run second
[fault] user program vector=6 rip=0x8000000084 error=0x0 cr2=0x10000000000 status=139
[pm] run stranger
[fault] user program vector=14 rip=0x8000000023 error=0x4 cr2=0x18000000000 status=139
[pm] first: here=true nonzero=0 read=true
[pm] second: here=true nonzero=0 read=true first_kept=true
[pm] stranger: before=1 got=0 quota=true lost=0
[pm] run refused
[fault] user program vector=6 rip=0x8000000343 error=0x0 cr2=0x18000000000 status=139
[pm] refused: refused=14 over_own=1 kept=true there=2 wx=0 done=1 quota=true lost=0 let_through:
[pm] run fork-parent
[fault] user program vector=6 rip=0x800000005f error=0x0 cr2=0x18000000000 status=139
[pm] run fork-child
[fault] user program vector=6 rip=0x800000048a error=0x0 cr2=0x18000000000 status=139
[pm] run fork-after
[fault] user program vector=6 rip=0x800000085b error=0x0 cr2=0x18000000000 status=139
[pm] run fork-look
[fault] user program vector=14 rip=0x8000000c0a error=0x4 cr2=0x20000002000 status=139
[pm] fork: given=true child=true parent_near=0 parent_kept=true child_kept=false
[pm] run round
[fault] user program vector=6 rip=0x8000000113 error=0x0 cr2=0x20000002000 status=139
[pm] round: unmapped=0 done=1 charged=0 quota=true lost=0 used=13 heap=24496
[pm] run rounds
[fault] user program vector=6 rip=0x8000000113 error=0x0 cr2=0x20000002000 status=139
[pm] rounds: unmapped=0 done=1 charged=0 quota=true lost=0 used=13 heap=21986512
[pm] frames: same=true
[pm] run exec-mmap token_installed=1
[pm] exec-mmap: installed=1 rc=0 given=true nonzero=0 read=true unmap=0 done=1 quota=true lost=0
[pm] run exec-brk token_installed=1
[pm] exec-brk: installed=1 rc=0 base=true grown=true nonzero=0 again=true more_nonzero=0 read=true done=1 quota=true lost=0
[pm] run exec-stale-heap token_installed=1
[pm] run exec-after-heap token_installed=1
[pm] exec-after-heap: prev_inst=1 prev_rc=0 installed=1 rc=0 not_stale=true mmap_nonzero=0 mmap_read=true unmap=0 brk_base=true brk_grown=true brk_read=true done=1 quota=true lost=0
[pm] end
```

All non-exec-token and exec-token `mmap` (10), `brk` (15), `vma` (103), `munmap` (11/104), `mprotect` (12), isolation, refusal (14/14, `over_own=1`, `wx=0`), and 1000-round frame-accounting (`used=13`, `same=true`) checks **PASSED**.

### 2.3 Confirmed P0 Stage-2 `Simple v1.0.2` Miscompile in `_forked`
At `fork-after` entry (`task-304`), `vmm_cow_clone_pages` had properly set `PTE_SHARED_TABLE` and cleared `PTE_WRITABLE`:
```text
[d2] fork-after pml4[4]=0x000000002a5ab227 pdpt[0]=0x000000002a5ac227 pd[0]=0x000000002a5ad227 pt[0]=0x800000002a5aa065
```
Yet `fork-after` printed `child_kept=false` and ended by vector `6` (`ud2`) instead of `14` (`#PF`). Disassembly of `os.kernel.ipc.syscall_program_memory._forked` in `kernel.elf` shows Stage-2 `Simple v1.0.2` miscompiled the `while slot <= (start + bytes - 1) >> 39:` loop condition to constant-exit immediately and always return `false`:
```asm
 823b613: 48 c1 eb 27                  shrq    $0x27, %rbx
 823b617: 48 89 5c 24 18               movq    %rbx, 0x18(%rsp)
 823b61c: 40 b5 01                     movb    $0x1, %bpl
 823b61f: 4c 8d 35 2a 07 ad 20         leaq    0x20ad072a(%rip), %r14  # PTE_SHARED_TABLE
 823b626: 40 84 ed                     testb   %bpl, %bpl
 823b629: 75 53                        jne     0x823b67e <..._forked+0x10e>  # xorl %eax, %eax; ret
```

## 3. Exact Remaining Blockers (Why Held `verification_pending`)

1. **Stage-2 `Simple v1.0.2` `_forked` loop-bound miscompile** (`os.kernel.ipc.syscall_program_memory._forked` at `0x823b61c`–`0x823b629` always returns `false`, causing `fork` `child_kept=false` and `fork-after` vector `6` instead of `14`).
2. **`spl_syscall_admit` returns `-1` for memory syscalls (10/11/12/15/103)** on `CapabilitySet.full()` tasks (`CapabilityManager.check=0`, `CapabilitySet.has=0`, without calling `capability_kind_is_reserved`).
3. **`phase1_frozen` `baremetal_stubs.c` missing 12 `rt_*` helpers** emitted by Stage-2 `Simple v1.0.2`: `rt_num_box_rc_release`, `rt_num_box_rc_retain`, `rt_raw_bool_to_string`, `rt_string_char_count`, `rt_string_index_char`, `rt_strlen`, `rt_typed_bytes_u32_le_at`, `rt_typed_bytes_u64_le_at`, `rt_typed_words_u64_at`, `rt_unit_inner`, `rt_value_is_unit`, `rt_value_u64_compact` (plus bare `mmio_write8` reference from unreachable `sosix_io_rw`/`fd_io`).
4. **`native-build` unlinked-object `simpleos_fabricated_rt_baseline.sdn` gate** rejects 130 dead `rt_rv32_*`/`rt_arm_*`/`rt_simd_*` symbols on `program_memory_probe_entry.spl`.
