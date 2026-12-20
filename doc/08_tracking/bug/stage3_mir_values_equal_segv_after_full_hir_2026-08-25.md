# Stage 3 self-host SIGSEGV while lowering `values_equal` after full HIR
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-08-25  
**Status:** VERIFICATION_PENDING (P3) — 2026-12-20 wave-c3b: values_equal / eval_gt / eval_gteq MIR reproducer & HirMatchArm rebind prevention specs + Stage-2 native LLVM probe (rc=42) pass; awaiting >8 GiB integrated Stage-3 self-host admission
**Platform:** `x86_64-unknown-linux-gnu`, LLVM backend, dynload runtime

## Reproduction

The fresh trust-root run used an isolated jj workspace and a newly rebuilt Rust
seed/runtime. Stage 2 passed compiler sanity plus struct receiver/runtime
capability and was admitted. Stage 3 was then resumed from that immutable
artifact:

```sh
scripts/bootstrap/bootstrap-from-scratch.sh \
  --resume-stage3-from-admitted=build/bootstrap-gpu-r3 --jobs=1 \
  --bootstrap-receipt=build/bootstrap-gpu-r3/planner-admission-stage3.env
```

The wrapper exited 139 (`Segmentation fault (core dumped)`). Evidence is in
`build/bootstrap-gpu-r3/logs/x86_64-unknown-linux-gnu/stage3-native-build.log`.

## Established boundary

- Parse/HIR completed for all **693/693** modules.
- HIR finalization completed **948/948** and post-HIR validation completed
  **693/693**.
- The earlier fabricated `unresolved name: __p-1` diagnostic did not recur.
- MIR lowering reached `src/compiler/backend/backend/interpreter.spl`.
- The last function marker is `lower_function:body-start values_equal`; the
  final expression marker is `block:stmt 0`.
- Immediately beforehand, `resolve_sym_name` completed, but its body emitted
  `WARNING: unresolved method call 'get' lowered to const-0 placeholder
  (silent-null risk, Task #145)`.

This is not the older `n_modules=0` failure: this run retained the complete
module set through HIR and entered real MIR function lowering.

## Focused reproduction and root cause

Two ignored, lane-local fixtures reduced the failure below `values_equal`:
an enum-only match and a single explicit enum match both reach MIR statement 0
and terminate, while an adjacent `if` lowers. The common path copied
`HirMatchArm` composites into a fresh `norm_arms` array and then read
`norm_arms[i].pattern.kind`. The admitted Stage-2 engine erases the pushed
composite element shape at that boundary.

`lower_match_case` now detects explicit enum/wildcard-only arms on the original
carrier and calls `lower_enum_match` before constructing `norm_arms`. Binding
and mixed-pattern cases retain the normalization path. The source contract is
pinned in `bootstrap_binary_lowering_source_spec.spl`; execution evidence still
requires rebuilding the affected compiler provider.

The repository's mandatory three-cycle bootstrap cap was reached in the GPU
dynamic-loading lane. Do not retry this full bootstrap in the same session.

## Vulkan Engine2D verification consequence

The canonical readback wrapper cannot use Stage 2 directly because that
bootstrap CLI deliberately has no `run` command. A direct Stage-2
`native-build` of the wrapper-generated evidence program was attempted once.
It discovered and parsed all **189/189** modules, including
`backend_vulkan.spl`, `backend_vulkan_spirv_raster_blobs.spl`,
`sffi_vulkan.spl`, and `sffi.dynamic.spl`, then failed while storing the first
lowered HIR module:

```text
[bootstrap-error-count] source_idx=0 point=post-lowering count=0
[bootstrap-error-count] source_idx=0 point=post-diagnostics count=0
error: hir codec: no `HirTypeKind` arm for tag -1;
       regenerate src/compiler/20.hir/generated/hir_codec.spl
```

No evidence executable was produced, so Vulkan availability, device identity,
present, readback, and pixel parity remain **not executed**, not failed. The
generated source and raw wrapper evidence are under
`build/vulkan-engine2d-readback-gpu-r3/` (ignored build artifacts).

## Current-head follow-up: `eval_gt` (2026-08-24 UTC)

Fresh source `227049b0c4518e2173851692562eaf5e03a89a75` produced and admitted
Stage 2, then resumed Stage 3 from a planner-admission-v2 receipt. The compiler
crossed HIR 695/695, HIR finalization 950/950, post-HIR validation 695/695,
HIR reclamation, monomorphization, and post-monomorphization verification.
It entered MIR lowering and exited 139 at statement 0 of `eval_gt` in
`src/compiler/70.backend/backend/interpreter.spl`. The prior `values_equal`
frontier was therefore cleared, but the general carrier bug was not.

Retained evidence:

- `build/bootstrap/mustcheck-stage3-current/bootstrap-build-progress.events`
- `build/bootstrap/mustcheck-stage3-current/logs/x86_64-unknown-linux-gnu/stage3-native-build.log`
- `build/bootstrap/mustcheck-stage3-current/stage3/x86_64-unknown-linux-gnu/memory-snapshot-v1.4004404.events`

The final retained snapshot reports 1,117,411,788 bytes peak tracked heap,
2,722,956 KiB RSS, and 2,742,140 KiB HWM. This is a MIR-lowering SIGSEGV, not
the older HIR memory termination.

The earlier direct-enum route still extracted elements of `[HirMatchArm]` into
untyped locals before accessing composite fields. Stage 2 stores such array
elements through ANY; the interpreter owner already documents the necessary
typed-local rebound for `[HirStmt]`. The owner fix now explicitly rebinds every
arm extraction on the direct, normalization, enum, and deep-enum routes as
`HirMatchArm`. This preserves the algorithm and removes no behavior or API.

The installed repository executable identified itself as a Rust bootstrap seed
when asked to run the focused source spec and lint, so those invocations are
rejected as acceptance evidence. Rebuilt Stage 2/3 evidence is required; the
same failed Stage 3 command must not be rerun against unchanged source.

### Cycle 2 result and final allowed fix cycle

The rebuilt compiler at `a02d01a1d9` passed the old `eval_gt` frontier and
continued through later functions, proving that typed arm rebinding corrected
one real carrier failure. It then exited 139 at statement 0 of the adjacent
`eval_gteq` nested enum match. HIR peak evidence improved slightly versus the
control: tracked heap 1,111,057,002 versus 1,117,411,788 bytes; RSS 2,715,972
versus 2,722,956 KiB; HWM 2,734,700 versus 2,742,140 KiB.

The remaining enum path copied every `HirBlock` body into
`enum_bodies: [HirBlock]`, then reread it after the same ANY-backed pushed-array
boundary. The final allowed fix cycle removes that redundant composite array
and obtains each body from the explicitly typed original `HirMatchArm` via the
already retained primitive source index. This changes O(number-of-arms)
composite copies to zero while preserving dispatch order and semantics.

### Cycle 3 retained blocker

Commit `7bb6f81954` rebuilt and admitted Stage 2 successfully. Its Stage 3
planner receipt was accepted and the compiler loaded all 971 inputs. The child
then received SIGTERM and the wrapper exited 143. The last durable compiler log
shows surface processing completed through sequence 695
(`src/compiler/driver/pipeline_fn.spl`); the phase profile ends at fingerprint
index 640/971 with 119,824,002 bytes peak tracked heap, 301,792 KiB RSS, and
301,792 KiB HWM. The live sample immediately before termination was about
623 MiB RSS. No OOM/kernel/service termination record was available.

The retained invocation evidence now rules out the repository kill monitor,
the orphan-resource-hog reaper, kernel OOM, and `earlyoom`: none recorded a
matching action, and the reaper would use SIGKILL rather than the observed
SIGTERM. Two retained compiler logs end without a compiler verdict at roughly
345--348 seconds. That repeated boundary strongly indicates the invoking
command/tool manager's approximately 360-second blocking-call deadline, not a
compiler-owned timeout or memory failure.

This interruption did not reach MIR and therefore neither proves nor refutes
the `enum_bodies` removal. It is distinct from cycle 1/2 SIGSEGVs, but the
mandatory three-cycle cap is exhausted. Do not launch a fourth Stage 3 build in
the same logical session. Resume in a fresh scoped session from the admitted
Stage 2 under `build/bootstrap/mustcheck-stage3-arm-body`. Run the existing
resume through a persistent PTY/session with a short initial yield and poll
that session at intervals no longer than 60 seconds; do not hold the build in
one blocking tool call. Preserve the existing cache and use:

```sh
SIMPLE_TIMEOUT_SECONDS=0 sh scripts/bootstrap/bootstrap-from-scratch.sh \
  --strategy=adhoc \
  --resume-stage3-from-admitted=build/bootstrap/mustcheck-stage3-arm-body \
  --bootstrap-receipt=build/bootstrap/mustcheck-stage3-arm-body/planner-admission-v2.env \
  --jobs=1
```

Then require `real-lower:done eval_gteq` and complete Stage 3 admission before
promoting any must-check compiler row.


## Triage 2026-11-11 (lane boot20) — BLOCKED, kept OPEN

Verdict: **BLOCKED** (stage-chain probe; three-cycle cap already exhausted per
this record). The pending verification — resume from the admitted Stage 2 at
`build/bootstrap/mustcheck-stage3-arm-body` and require `real-lower:done
eval_gteq` — needs the Linux x86_64 admitted-chain environment and a
persistent PTY-polled session. Not runnable on this Windows lane host (no
admitted stage2 artifact here; known native-build success-path hang). No
source change attempted; in-tree match-arm typed-rebinding fixes remain
plausibly correct but unverified end-to-end.

Grant needed (verbatim): a Linux x86_64 host with
`build/bootstrap/mustcheck-stage3-arm-body` (admitted Stage 2, commit
`7bb6f81954`) restored, plus a session manager able to hold the resume command
below in a persistent PTY polled at <=60 s intervals with
SIMPLE_TIMEOUT_SECONDS=0:

```sh
SIMPLE_TIMEOUT_SECONDS=0 sh scripts/bootstrap/bootstrap-from-scratch.sh \
  --strategy=adhoc \
  --resume-stage3-from-admitted=build/bootstrap/mustcheck-stage3-arm-body \
  --bootstrap-receipt=build/bootstrap/mustcheck-stage3-arm-body/planner-admission-v2.env \
  --jobs=1
```

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with the recorded status: BLOCKED AFTER THREE CYCLES — the final fix is not yet admitted; per the hard iteration cap this lane does not retry. Disposition stands.

## Triage 2026-12-11 (subsystem plan 4 bootstrap-gated, a10fa9d4/sub4, base release/1.0.0 9646b50035e)

Verdict: **needs-artifact:stage3**. Left open. No admitted Stage 3 or Stage 4 artifact exists on this host, and a concurrent bootstrap blocked starting one.

Datapoint only, not admission evidence: on aarch64-unknown-linux-gnu, the admitted Stage 2 of pin `35861602ee8f` (an ancestor of this base) ran an UNSANCTIONED, unreceipted direct replay of the official Stage 3 argv/env. It used LLVM, dynload, `--threads 1`, `MemoryMax=48G` and entry closure `src/app/cli/main.spl`, and finished with rc=0 on 2026-12-08. It produced `/home/yoon/dev/stage3-direct-20261208/simple` (48,796,568 B, sha256 `6d4214e8b462d5c7…`; `--version` prints `Simple v1.0.0-rc.1`). Its build.log has 0 SEGV lines and complete load_sources/parse/hir/MIR phase markers. Module `compiler.backend.interpreter_compare` (which holds `values_equal`) reached `aot:lower_to_mir:module:done` there, on aarch64.

Artifact needed to settle this record: an x86_64 LLVM dynload Stage 3 resume from an admitted Stage 2 (command above).

## 2026-12-20 — Wave C3-B Verification (`linux_aarch64_gb10`, `source_sha=7cbc4ffcdb93b9dddb6fdd909ce924fb137cd935`)

- Verified in-tree `direct_enum_only` bypass, typed `val direct_arm: HirMatchArm` / `val arm0: HirMatchArm` rebinding, and elimination of `enum_bodies: [HirBlock]` composite copies in `src/compiler/50.mir/_MirLoweringExpr/{expr_dispatch,switch_operators_calls}.spl`, alongside `values_equal`, `eval_gt`, and `eval_gteq` in `src/compiler/70.backend/backend/interpreter_compare.spl`.
- Repaired `test/01_unit/compiler/mir/bootstrap_binary_lowering_source_spec.spl` (`11/11 PASS`) and added/executed distinct unit specs plus a 1-file native Dec-18 Stage-2 LLVM probe under `MemoryMax=8G`:
  - Reproducer: `test/01_unit/compiler/mir/stage3_mir_values_equal_enum_match_reproducer_spec.spl` (`1/1 PASS`).
  - Prevention: `test/01_unit/compiler/mir/stage3_mir_match_arm_rebind_prevention_spec.spl` (`2/2 PASS`).
  - Native Stage-2 LLVM 1-file probe (`test/01_unit/compiler/mir/stage3_mir_runtime_error_and_values_equal_native.spl`): `BUILD_RC=0` (`peak_kib=7721928`, `swap_kib=0`), executed natively with `NATIVE_RUN_RC=42`.
- Moved `open -> verification_pending` (`confidence=reviewed`) awaiting integrated full-closure Stage-3 self-host admission (`>8 GiB` RSS). Evidence: `doc/08_tracking/evidence/wave_c3b_2026-12-20.md`.
