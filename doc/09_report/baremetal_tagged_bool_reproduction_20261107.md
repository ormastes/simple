# Baremetal boolean consumer reproduction — 2026-11-07

**Not fixed in release `6b9613f2d27594f25da3443c4e3c30ad473cafb3`.** This test-only change adds a runnable C ABI reproducer and adjacent prevention cases; it does not land the candidate production repair or close #7319.

| Exact source | Owner | Assertions | Failed | Exit |
|---|---|---:|---:|---:|
| release `6b9613f2d27594f25da3443c4e3c30ad473cafb3` | x86_64 | 190 | 25 | 1 |
| same release | ARM64 | 190 | 25 | 1 |
| candidate #7319 `41fb5530ad3d49924f560a86abe29544a42cb4f5` | x86_64 | 190 | 0 | 0 |
| same candidate | ARM64 | 190 | 0 | 0 |

The first assertion proves `rt_not(19)` incorrectly returns 19 instead of 11 on release. Other failures include `rt_to_bool(11)`, boolean recognition and false-valued logical operands. The identical 190-assertion fixture passes with each candidate's complete production object. Both objects are compiled for their actual architecture and linked into freestanding static ELFs; QEMU user mode executes those ELFs. Production definitions are not extracted or replaced.

Original/adjacent case details and commands: [fixture README](../../test/fixtures/runtime/baremetal_tagged_bool_repro/README.md). Full failure output, compile warnings, source/binary/tool digests and exit receipts: [.spipe evidence](../../.spipe/bug_repro_review_20261107/). The original x86 run preceded adding tool digests to the wrapper; its receipt binds owner, fixture, startup, object and executable. ARM64 has an existing unrelated negative-shift compile warning; it does not execute that function. The first x86 harness link attempt collided with production `_start`; the fixture now has its own `repro_start` and changes no production symbol.

## Admission boundary

This is C ABI integration evidence, not a Simple compiler-generated caller, device boot, end-to-end fix admission, or 100% owner branch coverage. Heap conversion branches are untested. The original #7319 preconditions remain outstanding. No green compiler/lib/MCP result or bug closure is inferred from these passes. #7294 and #7337 exhausted-budget failures were not rerun. No new bootstrap was attempted.

Astra reviews the final test/evidence diff before it lands. Token usage and comparable-cohort usage are unavailable; no invented usage ratio or fixed-bug receipt is recorded.

## Astra review and provenance correction

Astra confirmed the oracle, case count, real-owner linkage and scope, and requested one fix: the default runner must archive HEAD rather than compile potentially dirty working-tree headers. The final runner now always archives the exact revision and records its own hash, the full source archive and lld identity. Original run artifacts are retained without rewriting them as post-review executions; the prior wrapper is preserved as `runner_before_provenance_fix.shs.txt` (used for ARM64 release and both candidate runs). The earlier x86 wrapper identity was not recorded, as noted above. Production input files were unchanged in this isolated worktree. These metadata changes do not claim a new compiler or system acceptance run.

## ARM64 execution after the source archive repair, 2026-12-22

The stock ARM64 fixture ran once at release
`2dbb8329fa7e5e5c13b7c59af6e8e6d1d8c2da32` after PR #19385 restored the
VirtIO array header to its source archive. On WSL2 Ubuntu x86-64, Clang and
LLD 18.1.3 built the freestanding AArch64 ELF. QEMU user mode 8.2.2 returned
exit 0 and printed `checked=190 failed=0`.

Run from the exact checkout with the same LLVM and QEMU user-mode binaries.

```sh
run=$(mktemp -d /dev/shm/arm64-tagged-bool.XXXXXX)
mkdir "$run/tmp"
PATH=/usr/lib/llvm-18/bin:/usr/bin:/bin TMPDIR="$run/tmp" \
  CC=/usr/lib/llvm-18/bin/clang QEMU_AARCH64=/usr/bin/qemu-aarch64-static \
  sh test/fixtures/runtime/baremetal_tagged_bool_repro/run.shs \
    arm64 "$run/result" 2dbb8329fa7e5e5c13b7c59af6e8e6d1d8c2da32
```

The wrapper took 34.16 s and 432,660 KiB peak RSS, including source
materialization, compilation, linking, and QEMU execution. Git reported an
unavailable FAT32 source object outside this archive. An independent check
matched the modes and raw blobs of all 332 archived files to the selected
Git tree, including the ARM64 C owner and restored header.

The retained `C:/dev/wt/langref-probes/astra-arm64-tagged-bool-2dbb8329`
directory holds the stock logs, archive inventory, ELF, command and tool
digests. The archive SHA-256 is
`1aaaf459d00d28e72704aecafd7912409fc8e239f131f320c8721ec81f459a34`.
The ELF SHA-256 is
`520046fd93a224f898eef34d978281874e7a4a408b57cff063673a977295f7e9`.
The receipt and artifact manifest SHA-256 values are
`253a6570d4aa1592bf13fb025b1b5f85092975cc5eb6cc6e48fefe5e7e5d7d38`
and `30514a2a7f3371fbfaa637b966efe28b7e44a2d4bbae113c1adff625d2542640`.

This covers the repaired archive and reachable baremetal C boolean
operations. FAT32 recovery, the VirtIO network behavior, a Simple caller,
and guest or board boot each need separate execution evidence.
