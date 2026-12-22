# diagnosis_09 — P3b FAIL: P3a-producer MIR lowering rejects erased-generic field access (2026-12-22, lane wb8)

## Symptom

`--phase=p3` detached invocation (attempt 4, pid 1808, wb4 launch 08:40 KST):
P3a PASS 13:11:52 KST; P3b (same producer binary recompiling the identical
SCV snapshot closure) FAILED ~13:41 KST (~29 min into P3b). Wrapper transcript
`/d/tmp/wb4/p4_run.log` has no `[P3b] FAIL` banner — the wrapper exited with
the build's exit=1 without printing a phase verdict; wrapper pid 1808 dead,
no `simple.exe` processes remain. P4a/P4b never started.

## Exact failure

stage3-b.log final lines (16202-16203):

```
[file-worker] aggregate failure exit=1 failed_modules=1749 blocked=incomplete worker or ledger publication: owner=0/4@2 exit=1 claimed=0 sealed=0 finished=false; link blocked
error: file-worker pool first-error [owner=0/4@0 unit exit=1 hir_claimed=64 mir_claimed=64 closure_incomplete=false orphan_picks=0]; exit=1 failed_modules=1749 claims=128 ...
```

First-error unit `owner=0/4@0` (64 modules) died in MIR shard sealing:

```
[mir-shard] done owner=0/4@0+fork-m0 claimed=64 passed=0 sealed_failed=24 borrow_failed=false
[file-worker] owner=0/4@0 unit exit=1 ... status=BLOCKED exit=1 claimed=64 sealed=0 finished=false
```

with 12 `[ERROR] MIR shard error: MIR lowering error: field '<f>' on erased
generic value '<T>': no record identity could be inferred at this call site`
per shard round. 67 such errors total across 7 files:

| errors | file |
|---|---|
| 22 | src/lib/nogc_async_mut/async/cancellation.spl |
| 14 | src/lib/nogc_sync_mut/io/tcp_socket.spl |
| 8  | src/lib/common/process/observation_v4.spl |
| 5  | src/lib/nogc_async_mut/async/task.spl |
| 4  | src/lib/nogc_sync_mut/sffi/io.spl |
| 4  | src/lib/common/encoding/external_text.spl |
| 1  | src/lib/nogc_sync_mut/io/process_ops.spl |

Affected generic types named in errors: `ExternalChar`, `ExternalText`
(external_text.spl:205/293), `ProcessObservationFrozenReceiptV4`,
`ProcessObservationCleanupFrozenReceiptV4` (observation_v4.spl:1109-1123).

The failed-modules=1749 count is a CASCADE: hir was healthy
(done=115/1789 cached=131 failed=0 at 13:40, one round before the end); one
unit's sealed MIR ledger never published (`blocked=incomplete worker or ledger
publication: owner=0/4@2`), so the pool reported the remaining closure as
failed and blocked the link. The genuinely-defective set is the unit(s) whose
MIR shard could not seal (24 sealed_failed in the first-error unit).

## Why this is a stage-3 compiler defect, not an environment/transient issue

1. **Identical inputs**: P3a and P3b compiled the SAME SCV snapshot
   (`scv-revision-v2-40902a2315ea4...459f4315`, verified by grep in both logs).
2. **Stage-2 producer was clean**: stage3-a.log has **0** `MIR shard error`
   and **0** `no record identity could be inferred` lines; P3a compiled all
   1789 modules with 0 failed objects (wb7 receipt).
3. **The failing producer is the P3a binary itself**: P3b = P3a binary
   (`phase3-a/simple.exe`, sha256
   `9361e103...51e0`) recompiling the same tree. The P3a compiler's MIR
   lowering mis-handles erased-generic record field access that the stage-2
   compiler lowered correctly → self-host divergence introduced between
   stage-2 and stage-3.
4. **Deterministic within the run**: the in-run retry path (unit-tldr /
   interface-hir advice re-load, visible as `[tldr-fallback]` /
   `[unit-tldr] import interface-hir hit`) re-attempted the same units and hit
   the same error class again (mirerr grew 12 → 67 across 13:30–13:40 polls
   with distinct files each round). This is NOT the wb4 diagnosis_07
   transient llc tool-probe cascade (zero `llc not found` / tool-probe events
   in stage3-b.log; host was calm).
5. **No restart made**: unlike the diagnosis_07 transient, retrying the same
   producer on the same tree is expected to reproduce (see 4), so no attempt-5
   was launched by this lane; escalation to a compiler fix (or a
   shard-sealing fallback) is required before P3b can be re-run.

## Relation to todo:1302 history

Different class. todo:1302 (aarch64) was blocked by a HIR readoption memory
failure and the aarch64 stage-3 story; the G-P4A-DYN-SPY-SANITY gate named in
the campaign watch points was never reached here — the run died in P3b
compile, before any P4a sanity. No carry-over diagnosis applies; this is a
new, Windows-x86_64-observed stage-3 MIR lowering defect.

## Follow-ups (NOT done by this lane)

- File a bug against the stage-3 MIR lowering path: "erased generic value:
  no record identity could be inferred at this call site" reproduces when the
  P3a binary lowers field access on `ExternalChar`/`ExternalText`/
  `ProcessObservation(Frozen|CleanupFrozen)ReceiptV4` etc.; stage-2 compiler
  lowers the same sources clean. Minimal repro: compile
  src/lib/common/encoding/external_text.spl or
  src/lib/common/process/observation_v4.spl with the P3a binary in file mode.
- Only after the fix lands and a new P3a binary is admitted, re-run P3b →
  P4a (`=== [P4a] PASS (G-P4A-DYN-SPY-SANITY) ===`) → P4b from `/d/wb`
  (keep ALL caches; do NOT clean; keep diagnosis_05/06 env exports).

## Evidence

- stage3-b.log fail snapshot: `/d/tmp/wb8/stage3-b.log.fail-snapshot`
  (16203 lines, 1,753,582 bytes, sha256
  `181cbc8261a2c4de5a44c5222c84d212f2ecc8cae0ba674207c395b0cc85805f`)
- wrapper transcript: `/d/tmp/wb4/p4_run.log` (sha256
  `13b6aacb3b561db8dd8db15f72eea7efb02e6b955cbeba2e3abd056a8f358f57`)
- poll snapshots: `/d/tmp/wb8/poll_all.log` (polls 13:30–13:49)
- P3a binary receipts: `doc/08_tracking/evidence/win_bootstrap_2026-12-22f/`
