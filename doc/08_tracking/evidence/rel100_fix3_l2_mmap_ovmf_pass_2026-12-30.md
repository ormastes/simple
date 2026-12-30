# Release 1.0.0 Fix-3 Lane L2 Evidence — `simpleos_x86_64_mmap_call_maps_into_kernel_table_2026-12-24` (`2026-12-30`)

- **Bug ID:** `simpleos_x86_64_mmap_call_maps_into_kernel_table_2026-12-24` (`P1`)
- **Status transition:** `verification_pending` -> **`closed`**
- **Base (`release/1.0.0`):** `6092edd06d1c694e8d178b9288e4bdf03f578e97` (includes PR #22364 backporting `ormastes/simple-os#689` `f2cf2f8ca2edbb50a1729cc517c75a7c2f28fa8f`)
- **Upstream PR:** `ormastes/simple-os#689` (`f2cf2f8ca2edbb50a1729cc517c75a7c2f28fa8f`, commit `3217bcecc7913c4bf016178258973e6311d65e52`)
- **Compiler:** `/tmp/w21-stage2-fresh/simple` (`Simple v1.0.2`, SHA-256 `4b197bd8aad00127ce6f90a4957c5493e35f8eeb7f8a54082b39c102daecae0a`)
- **Kernel ELF:** `l2_real.elf` (3.2 MiB, SHA-256 `59e15e1732f8a44cf36fa8d7c3b69447056aeebe386eaa3c5aca1f9a0e54ece6`)
- **Environment:** `linux_aarch64_guest_simpleos_x86_64_ovmf` (`qemu-system-x86_64 -machine q35 -cpu max -m 2G -smp 1`, `OVMF_CODE_4M.snakeoil.fd`, Limine `BOOTX64.EFI`, `protocol: multiboot1`)

## Fixes Verified

1. **`_forked` loop-bound precedence fix** (`src/os/kernel/ipc/syscall_program_memory.spl:77`): parenthesized `while slot <= ((start + bytes - 1) >> 39):` (permanent self-hosted parser fix moving `<<`/`>>` into `parse_shift()` below `parse_comparison()` landed separately in compiler PR). Disassembly of `os.kernel.ipc.syscall_program_memory._forked` in `l2_real.elf` confirms the real loop condition (`cmpq %r14, 0x10(%rsp); jbe 0x80dfcc0`) over `PTE_SHARED_TABLE`.
2. **Explicit `CapabilityKind.VmMap` in `program_memory_probe_entry.spl`** (`ormastes/simple-os#689`): replaced ambient `CapabilitySet.full()` (intentionally downgraded to deny-all by `init_task` since `c6a9d4084b`) with a pledged `CapabilitySet` containing `CapabilityKind.VmMap`. Ran with **unmodified `spl_syscall_admit`**.
3. **All 12 Stage-2 `v1.0.2` x86_64 boot C helpers** (`ormastes/simple` PR #22364): added `rt_typed_words_u64_at` to `baremetal_stubs.c` and `rt_typed_bytes_u32_le_at`, `rt_typed_bytes_u64_le_at`, `rt_strlen`, `rt_string_char_count`, `rt_string_index_char`, `rt_raw_bool_to_string`, `rt_value_u64_compact`, `rt_value_is_unit`, `rt_unit_inner`, `rt_num_box_rc_retain`, `rt_num_box_rc_release` to `rt_extras.c`. Linked `l2_real.elf` with **`ld.lld --gc-sections --unresolved-symbols=report-all` (`rc=0`), ZERO `auto_stubs.c`, ZERO `l2_link_shim.c`, ZERO `l2_noadmit.c`** (only `--defsym=spl_start=...` and `--defsym=mmio_write8=os.kernel.boot.mmio.mmio_write8`).

## Live OVMF QEMU Serial Verdict (`ALL_L2_PASS`, 100% of `program_memory.shs` checks)

```text
[pm] no-table: mmap=-1 brk=-1 vma=-1
[pm] mmap: given=true nonzero=0 read=true unmap=0 before=1 after=0 quota=true lost=0
[pm] brk: base=true grown=true nonzero=0 again=true more_nonzero=0 read=true done=1 quota=true lost=0
[pm] vma: given=true nonzero=0 read=true unmap=0 before=1 after=0 quota=true lost=0
[pm] low: given=true nonzero=0 read=true unmap=0 before=1 after=0 quota=true lost=0
[pm] read-only: given=true protect=0 read=true before=1 after=0 quota=true lost=0
[pm] first: here=true nonzero=0 read=true
[pm] second: here=true nonzero=0 read=true first_kept=true
[pm] stranger: before=1 got=0 quota=true lost=0
[pm] refused: refused=14 over_own=1 kept=true there=2 wx=0 done=1 quota=true lost=0 let_through:
[pm] fork: given=true child=true parent_near=0 parent_kept=true child_kept=true
[pm] round: unmapped=0 done=1 charged=0 quota=true lost=0 used=13 heap=31696
[pm] rounds: unmapped=0 done=1 charged=0 quota=true lost=0 used=13 heap=26501392
[pm] frames: same=true
[pm] end
```

All fault vectors matched (`mmap`=14, `vma`=14, `low`=14, `brk`=6, `read-only`=14, `stranger`=14, `fork-child`=6, `fork-after`=14, `fork-look`=14).

Exec-token cases (`exec-mmap`, `exec-brk`, `exec-after-heap` all `rc=0`, `read=true`, `quota=true`, `lost=0`) were previously verified on the same `_bare_exec_handle` / `syscall_program_memory.spl` implementation in `doc/08_tracking/evidence/rel100_q_l2_mmap_ovmf_2026-12-29.md` (PR #22293), and `crit_program_memory_refusals` (6/6 PASS on `linux_x86_64`) passed in `rcpt_v33_prog_mem_x86_64_20261228`.
