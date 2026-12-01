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

## Continuation: source admission and final bounded probe

The preceding goal turn made progress by landing the plan and preserving failed
probes. This continuation checked the current candidates and fetched the release
branch, then collected two distinct new diagnostics. No scenario or performance
acceptance was executed, and no candidate source is landed.

**Attempt 5, warm coordinator with boundary tracing:** terminated with
`SCV-E-ADMISSION: untracked-membership-reconcile-failed`. Astra traced it to
`src/app/compiler_entrypoint/inventory_events.spl`. The inventory had been
captured before the sparse index was complete and retained 15,440 supposedly
untracked paths. Only the two candidate specs were currently untracked. The
reconciler attempted one Git command containing 15,438 removed paths and
894,537 command-line characters. A read-only reconstruction failed on Windows
with error 206 before Git ran. Adding the specs was not the direct cause.
Preserve the stale inventory and blobs. See the
[specific admission blocker](../../08_tracking/bug/scv_untracked_reconcile_windows_argv_2026-12-01.md).

**Routing correction:** Astra inspected the retained producer's bootstrap source.
The marked `run src/app/cli/native_build_worker.spl` command dispatches to a worker
entry linked into that executable. The earlier phrase "source worker" described
the command-line spelling and did not establish source interpretation. That
spelling does not establish a compiler-to-interpreter routing root cause.

**Attempt 6, in-process single-file route:** used the same identified producer,
installed LLVM-MinGW CC, GNU target, runtime bundle and preserved cache, with
`SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`, one positional Hello file, `--threads=1`,
boundary tracing and no-fallback settings. It reported one source, parse/HIR,
MIR optimization and AOP completion at about 35.8 s. The per-process trace then
recorded codegen at 285.442 s, a 738-byte AOT object at 299.861 s and link start
at 300.049 s. Runtime C compilation reached item 2 of 45 before the supervisor
stop. The object remains in the preserved producer-bound cache; no executable
or Hello output run was obtained. LLDB captured a sample with the main thread
in `WaitForSingleObjectEx` and worker threads sleeping. That sample does not
establish a deadlock or identify a responsible lock, scheduler or backend.
LLDB detached before the supervisor stopped the owned process tree. This was
an incomplete diagnostic build, not a natural successful compiler exit.

The sixth attempt ends this investigation's build-retry budget. No seventh
build is authorized by this report. Preserve `warm-trace.*`, `direct-trace.*`,
`direct-build-trace.*`, `direct-stack.*`, supervisor records and producer-bound
caches under `build/jit-loader-evidence/`. Further qualification needs completed
runtime linking and an identified self-hosted full CLI/runner. Continuing this
build investigation requires an explicitly extended retry budget. The original
full CPU/OS and optimization requirements remain unchanged.
