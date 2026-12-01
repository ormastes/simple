# JIT/loader plan and first-slice status

Date: 2026-12-01, Asia/Seoul. Target branch: `release/1.0.0`.

**STATUS: WARN — runtime and optimization acceptance blocked.** The complete
user-supplied architecture is saved verbatim with an appended Astra review.
The documentation milestone does not claim implementation of the full program.

## Saved design

Source: `C:/Users/yoon/Downloads/simple_jit_loader_hotspot_optimization_plan_design_architecture_2026-12-01.md`.
Original size: 105,763 bytes. Original SHA-256:
`4fd903e5408c806b95c73940e3281cd4edcff9265e66141b77be9d01e697baf2`.
The saved architecture begins with exactly those bytes; the dated update follows.
Historical review baseline: `ebfbdb137b53164332cf076e97df76fe6a82baf3`.
Astra source review: `ff25730c46f64d6198a15596eacd6f9ca413fb65`.
Integration base: `2cabf707dd7f6e6ed023117cf544e4c10ef5cfec`.
The relevant source owners were unchanged between the latter two revisions.

## Candidate implementation, not accepted

- Loader: allocation-free validation of an ordered disjoint symbol table,
  upper-bound lookup and original exhaustive fallback. Proposed ordered cost
  O(S + R log S) versus O(R*S); no measured runtime improvement is asserted.
- JIT: append existing variable facts directly in both consumers, preserving
  public fact-list API, exact fact order, rejection reasons and admission.
- SPipe: 9 loader and 5 JIT scenarios authored; **0 executed** in this session.
  Their manuals are authored, not generator-certified.
- Supplemental deterministic algorithm-model comparison: 100,036 cases,
  zero mismatches. This compares old/new algorithm models and supplies no
  Simple execution, backend or native test credit.
- Astra reviewed the restored source/spec candidates against the baseline:
  no P0/P1 found. Source remains local pending qualified execution and paired
  measurements; only documentation files enter this milestone PR.

## Runtime evidence and blockers

The normal `bin/release/<triple>/simple` executable was not installed. The first
inspected `C:/dev/keep/p4/bin/simple.exe` explicitly identified itself as a Rust
seed; it was not used for test or optimization evidence.

A pure-Simple Stage 2 compiler was located in the retained phase4 evidence:
`.../build_root/stage2/x86_64-pc-windows-msvc/simple.exe`, SHA-256
`658d1176189bcc0f07798c4498c157b95b6e19357818f465e4242f2c2f1607ee`.
Its accompanying provenance/admission/sanity receipts were inspected and its
actual bytes matched the recorded digest. It exposes `compile` and `native-build`,
not a full CLI test/check/optimizer runner. Its old source/runtime lineage is
separate from qualification of the current release source.

The explicit-source native Hello probe completed parse/MIR workers (one unit,
two workers, no failed modules) but codegen exited 1. Clang verification reported
`fatal error: 'stdlib.h' file not found` for both discovered generic Clang paths.
The log also reports workaround-ledger refresh rejection at
`scripts/bootstrap/run-retained-manual-command.shs:2` because the annotation does
not immediately precede the affected block. No Hello executable/run was obtained.

The host has an installed LLVM-MinGW toolchain with `include/stdlib.h`; no MSVC
SDK was found in the standard locations. A separate explicit-CC GNU-target probe
used its own preserved cache. After more than 12 minutes it still had no native
executable: parse/MIR completed, the log reported incomplete workaround coverage,
and codegen delegated to the source worker without further phase completion.
The supervisor stopped the owned process tree and preserved the cache and logs.
Outcome: TIMED_OUT, no native Hello output run and no qualification credit.

Raw attempts and caches are retained under the isolated lane's
`build/jit-loader-evidence/`; they are not release artifacts. The first interrupted
probe used incomplete checkout source roots and has no verification credit.
The concrete [toolchain/inventory blocker](../../08_tracking/bug/jit_loader_selfhosted_hello_toolchain_2026-12-01.md)
retains the reproducer and next evidence requirements.

The working and staged direct-env runtime guards passed. The tracked
`doc/06_spec` inventory contains zero executable `*_spec.spl` files. The SPipe
Simple review-capabilities tool reported not-yet-ported; its packaged Node
planner created a non-mutating review request (digest
`a83416b0d81184c8de92c1856db8c0d95407b567320db42be7e7183f5e17c698`).
This planning receipt is not protected review admission or a runtime PASS.

Required SPipe execution, optimizer guidance, compiler/lib/MCP/LSP checks,
interpreter integration smoke, docgen and paired time/RSS cohorts remain blocked
by a runnable qualified full toolchain/runner. No universal CPU/OS capability,
native tier promotion, cache correctness or Bun/HotSpot win is claimed.

## Integration boundary

Land the complete plan, TLDR and this candid status as documentation. Keep the
source/spec candidates local until real execution and paired measurements can
justify acceptance. Release tags/publication are outside this milestone.
The full requested optimization and CPU/OS program remains open.
