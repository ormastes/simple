# Stage 3 MIR lowering SIGSEGV after RuntimeError call trace

Status: VERIFICATION_PENDING (P3) — 2026-12-20 wave-c3b: shrunk RuntimeError constructor + method-dispatch MIR reproducer & prevention specs + Stage-2 native LLVM probe (rc=42) pass; awaiting >8 GiB integrated Stage-3 self-host build

The final bounded Stage 3 retry used admitted Stage 2 compiler
`042b35c2ef8c2f74f2b1f2497ba2c8acd3830e035cccdc3a6feac342b3ba5844`
and the exact staged runtime authority. It completed source closure 604/604,
parse 604/604, and HIR with zero recorded failures. The earlier
`current_core_lexer` and `_expr_13` unresolved-static diagnostics did not
recur.

The compiler then terminated with SIGSEGV status 139 during MIR lowering. The
outer controller recorded only:

```text
Segmentation fault (core dumped)
```

No core, instruction pointer, candidate, sanity receipt, or Stage 3 cache
object was retained. Elapsed time was 11:08.09 and peak RSS was
14,189,260 KiB. The Stage 3 native log ends after repeated successful trace
markers for `RuntimeError` method-call lowering (including
`method-dispatch-after`, `impl-return`, and span restoration) with local IDs
20, 57, and 62. That establishes the last observed work only; it does not
prove that `RuntimeError`, method dispatch, or the next unlogged operation is
the crashing owner.

Retained evidence:

- controller/status/time:
  `build/native_probe/stage4-owner-20260815/canonical-stage3-top-level-expr-final.{log,status,time}`
- native log:
  `build/bootstrap/logs/x86_64-unknown-linux-gnu/stage3-native-build.log`
- progress:
  `build/bootstrap/bootstrap-build-progress.events`
- controller SHA-256:
  `26d422b0a44e4f756144e1c3fde97aaeb3b0e308dc74279a303e17249c0bfa25`
- native-log SHA-256:
  `0cce4b9fd7155e8d5ef125026bcd39011027ebfac5fd2e8e3a55706be310b252`
- progress SHA-256:
  `6b5c9b6c4e4e7f93497a90518cec1e999c33796382c3ee6dae174f8d7f063034`

Do not retry or patch from the trailing method name alone. The next session
must begin with a bounded diagnostic that retains the crash IP/registers or an
equivalent exact MIR function/expression owner, then add a focused reproducer
before changing code. Stage 3, tools-only Stage 4, local deployment, rebase,
and push remain blocked.

## Triage 2026-11-11 (lane boot20) — BLOCKED, kept OPEN

Verdict: **BLOCKED** (stage-chain diagnostic, per this record's own standing
instruction: "The next session must begin with a bounded diagnostic that
retains the crash IP/registers or an equivalent exact MIR function/expression
owner"). Reproducing requires the admitted Stage 2 Linux binary +
`--resume-stage3-from-admitted` chain plus core/IP capture — not runnable on
this Windows lane host (known native-build success-path hang; no admitted
stage2 Linux binary on this host). No source change attempted; the three-cycle
cap still stands.

Grant needed (verbatim): a Linux x86_64 host with the admitted Stage 2
candidate `042b35c2ef8c…` restored and core-pattern (`ulimit -c` / gdb
batch `-ex run -ex bt`) wired into the stage3 command snapshot, so the crash
IP/registers are retained on the first retry.

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with the recorded triage: the stage-3 MIR RuntimeError trace SIGSEGV remains tracked in the stage-3 cluster; reproduction requires the sanctioned native-stage build path unavailable in this lane. No in-lane change.

## Triage 2026-12-11 (subsystem plan 4 bootstrap-gated, a10fa9d4/sub4, base release/1.0.0 9646b50035e)

Verdict: **needs-artifact:stage3**. Left open. No admitted Stage 3 or Stage 4 artifact exists on this host, and a concurrent bootstrap blocked starting one.

Datapoint only, not admission evidence: on aarch64-unknown-linux-gnu, the admitted Stage 2 of pin `35861602ee8f` (an ancestor of this base) ran an UNSANCTIONED, unreceipted direct replay of the official Stage 3 argv/env. It used LLVM, dynload, `--threads 1`, `MemoryMax=48G` and entry closure `src/app/cli/main.spl`, and finished with rc=0 on 2026-12-08. It produced `/home/yoon/dev/stage3-direct-20261208/simple` (48,796,568 B, sha256 `6d4214e8b462d5c7…`; `--version` prints `Simple v1.0.0-rc.1`). Its build.log has 0 SEGV lines and complete load_sources/parse/hir/MIR phase markers. It completed MIR lowering, on a different arch and pin.

Artifact needed to settle this record: an x86_64 Stage 3 retry from an admitted Stage 2 with core capture wired into the stage3 command snapshot (grant above).

## 2026-12-20 — Wave C3-B Verification (`linux_aarch64_gb10`, `source_sha=7cbc4ffcdb93b9dddb6fdd909ce924fb137cd935`)

- Verified in-tree MIR `MethodCall` lowering in `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` and `static_enum_receiver_owner.spl` (`try_lower_declared_enum_static_call` intercepts `CompileResult.RuntimeError(...)` enum constructors in its own frame without nested enum matching inside outer `MethodCall`).
- Added and verified distinct unit specs plus a 1-file native Dec-18 Stage-2 LLVM probe under `MemoryMax=8G`:
  - Reproducer: `test/01_unit/compiler/mir/stage3_mir_runtime_error_call_trace_reproducer_spec.spl` (`1/1 PASS`).
  - Prevention: `test/01_unit/compiler/mir/stage3_mir_runtime_error_method_dispatch_prevention_spec.spl` (`2/2 PASS`, `>64` locals).
  - Native Stage-2 LLVM 1-file probe (`test/01_unit/compiler/mir/stage3_mir_runtime_error_and_values_equal_native.spl`): `BUILD_RC=0` (`peak_kib=7721928`, `swap_kib=0`), executed natively with `NATIVE_RUN_RC=42`.
- Moved `open -> verification_pending` (`confidence=reviewed`) awaiting integrated full-closure Stage-3 self-host build (`>8 GiB` RSS). Evidence: `doc/08_tracking/evidence/wave_c3b_2026-12-20.md`.
