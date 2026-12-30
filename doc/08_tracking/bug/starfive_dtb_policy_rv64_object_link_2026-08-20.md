# StarFive DTB policy RV64 freestanding object emission is unavailable

Status: BLOCKED (2026-12-26, sq-V5-compiler-linker-ci). Emit and link pass with an admitted Stage 2; missing physical StarFive JH7110 board (blk_vpl2_starfive_board).

The Rust bootstrap seed can emit and execute the exported policy as a hosted
x86-64 shared object, and the mixed C/Simple harness passes all six production
branch outcomes. Its `compile --native --shared --target
riscv64-unknown-simpleos` route nevertheless invokes a hosted link and fails
with `unable to find library -lc`; the legacy compile command has no
relocatable-object option. The newer pure-Simple `native-build --emit-object`
source route, executed by the currently deployed source-mismatched Rust-hosted
Simple binary, reaches code generation but fails with `semantic: type mismatch:
cannot convert object to int`. No admitted source-matched pure-Simple compiler
evidence exists yet.

Acceptance requires a source-matched admitted pure-Simple compiler to emit a
freestanding RV64 relocatable object containing `starfive_dtb_policy_select`,
then link it with the compiled `starfive_runtime.c` object and the board linker
script without libc. Hosted mixed-link evidence is diagnostic only.

The source candidate removes the policy's `bool as u64` conversion, replacing
it with explicit outcome-index control flow. A fresh minimal projection using
only `src/os/kernel/arch/riscv64/starfive/boot` nevertheless still reaches the
same `semantic: type mismatch: cannot convert object to int` diagnostic after
parsing and lowering with that source-mismatched Rust-hosted binary. This
proves the remaining failure is not caused by source-closure breadth, but does
not localize the stale compiler defect further. The C runtime now reads only
candidate and fallback magic
scalars and delegates the selection decision to the unchanged exported
`starfive_dtb_policy_select` ABI. Final RV64 object/link acceptance remains
deferred until a source-matched admitted pure-Simple compiler exists.

## Verification 2026-11-05 (riscv-sweep lane, work/riscv-sweep-20261105)

Re-checked at tip `origin/release/1.0.0` @ `bc3e9b48cb4`: no source-matched
admitted pure-Simple compiler RV64 freestanding object-emission path exists
yet; the acceptance criterion (admitted pure-Simple compiler emits the
freestanding RV64 relocatable containing `starfive_dtb_policy_select`, linked
with the compiled `starfive_runtime.c` object and board linker script without
libc) is unchanged. No new evidence this pass. Status: OPEN, blocked on the
admitted self-hosted compiler lane.

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with the 2026-11-05 re-verification: still blocked on the admitted pure-Simple compiler; RV64 freestanding object emission needs the sanctioned toolchain grant. No in-lane change.

## 2026-12-11 (lane H, work/rel100-ss2-lane-h-20261211, base ba39f22f819)

Re-run on aarch64 Linux with the deployed self-hosted bootstrap CLI
(`simple-bootstrap 1.0.0-rc.1`, `bin/release/aarch64-unknown-linux-gnu/simple-runtime`),
clang/LLD 23.1.0:

- `native-build starfive_dtb_policy.spl --emit-object --target
  riscv64-unknown-simpleos` now succeeds: ELF64 REL RISC-V (RVC, double-float
  ABI) defining `T starfive_dtb_policy_select`. The earlier `cannot convert
  object to int` diagnostic does not reproduce.
- A second defect was hiding behind it: `starfive_runtime.c` did not compile
  for riscv64 at all (`symbol '_start' is already defined`). It sets
  `SIMPLE_FREESTANDING_RUNTIME_NO_ENTRY`, but the `#ifndef` around the generic
  `_start` stub in `src/os/kernel/arch/riscv64/boot/freestanding_runtime.c`
  was dropped by the stale-snapshot merge `e274cd33719` (present in
  `e274cd33719~1`, absent after). The guard is restored.
- New check `test/02_integration/os/kernel/arch/riscv64/starfive_dtb_policy_rv64_link_test.shs`
  emits the object, compiles the runtime, and links both with
  `starfive_jh7110_linker.ld` and no libc: `PASS — ... 0 undefined symbols`,
  `_start` at `0x40200000`. Without the guard it reports `FAIL —
  starfive_runtime.c does not compile for riscv64`.

Limits: the link aliases the kernel main `starfive_boot_main` to
`rt_starfive_resolve_dtb` so only the policy closure is live; it is not a
kernel image and nothing booted. Whether this deployed binary counts as the
"source-matched admitted" compiler the acceptance names was not established
here, and there is no board run.
