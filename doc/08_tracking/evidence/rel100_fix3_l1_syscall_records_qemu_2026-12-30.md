# Release 1.0.0 Fix-3 Lane L1 Evidence — `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` (`2026-12-30`)

- **Bug ID:** `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` (`P1`)
- **Status transition:** `verification_pending` -> **`verification_pending`** (honestly held; the link/boot blockers are NOW RESOLVED and `l1_real.elf` booted cleanly to `[records] end` in 21 seconds, exposing the real remaining heap leaks and image-stack rejection on frozen `release/1.0.0` `src/os`)
- **Base (`release/1.0.0`):** `6092edd06d1c694e8d178b9288e4bdf03f578e97` (includes PR #22364)
- **Kernel ELF:** `l1_real.elf` (3.3 MiB, SHA-256 `87b117f7a0663db102a5620730f69a151fedff697bc937732a2f690ff41c3a54`)
- **Link:** `ld.lld --gc-sections --unresolved-symbols=report-all` (`rc=0`), **ZERO `auto_stubs.c`, ZERO link shims** (only `--defsym=spl_start=...` and `--defsym=mmio_write8=os.kernel.boot.mmio.mmio_write8`).
- **Environment:** `linux_aarch64_qemu_x86_64_ovmf` (`qemu-system-x86_64 -machine q35 -cpu max -m 2G -smp 1`, `OVMF_CODE_4M.snakeoil.fd`, Limine `BOOTX64.EFI`, `protocol: multiboot1`). Note `-m 512M` hit Limine high-memory OOM; `-m 2G` booted to `[records] end` in 21s with zero kernel faults/panics.

## Live OVMF QEMU Serial Output (FAIL on Real Acceptance Checks)

```text
[process-image] stage begin len=152 magic=127,69,76,70
[process-image] stage initial stack rejected
[scheduler-exec] user-stage returned status=-8
[desktop-launch] rejected invalid executable: /sys/apps/probe
[records] no program
...
[records] wait-wake times=1 right=true bytes=2864 objects=9
[records] wait-wake times=100 right=true bytes=286416 objects=700
[records] wait-wake times=1100 right=true bytes=3150400 objects=7700
...
[records] every-right named=false false unnamed=false false program=false false
[records] pipeline before=none first=none second=none
[records] same set: first=true true unveiled=true true pledged=false false
[records] starter: answer=-22 before=false false after=false false
[records] no fork
[heap] mark off=0x40001f0 caller=0x8003db4
[records] call=3 answer=-10 left=2800
[records] call=7 answer=-3 left=480
[records] call=9 answer=0 left=1264
[records] call=29 answer=0 left=2320
[records] call=41 answer=0 left=384
[records] rights before=false false unveiled=false false
[records] call=40 answer=0 left=336
[records] rights pledged=false false
[records] end
```

## Exact Remaining Blockers on `release/1.0.0`

1. **`wait-wake` heap growth exceeds limit:** `(3150400 - 286416) / 1000 = 2863 bytes/round` (limit `< 2048 bytes/round`; live objects grew `700 -> 7700`, `7` objects/round).
2. **Per-call heap retention on `release/1.0.0`'s frozen `src/os`:** `call=3` `left=2800`, `call=7` `left=480`, `call=9` `left=1264`, `call=29` `left=2320`, `call=41` `left=384`, `call=40` `left=336` bytes/call.
3. **Probe user-image loading rejected:** `[process-image] stage initial stack rejected` (`status=-8`), causing `every-right named=false false`, `pipeline before=none first=none second=none`, and `shell_recipe_count=0`.

Resolving these requires forward-porting the upstream `ormastes/simple-os` heap-reclamation / in-place-record / process-image fixes (e.g., `be5c904e17` and related `simple-os` commits) into `release/1.0.0`'s `phase1_frozen` `src/os/**` tree with `Allow-Frozen-Legacy-Update: simple-os`.
