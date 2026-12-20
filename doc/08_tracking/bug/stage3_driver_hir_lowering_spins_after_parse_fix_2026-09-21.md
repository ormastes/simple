# Stage 3 makes no observable progress in driver HIR lowering once the parse phase passes

- **Status:** VERIFICATION_PENDING (P3) — 2026-12-20 wave-c3b: HIR import-resolution progress & observability specs verified; awaiting >8 GiB planner-admitted Stage-3 self-host replay (previously BLOCKED 2026-11-11 lane p3-comp9; first triaged BLOCKED by lane boot19
  same day) — disposition re-verified: reaches the identical infra wall, no
  seed-binary or source-only settlement possible; boot19 verbatim grant intact
  (re-recorded in the dated addendum below). Header flipped from "OPEN".
- **Found:** 2026-09-21, aarch64-unknown-linux-gnu, `origin/main` 63fdcd9ea57
  plus the `bind` rename (`work/elf-bind-reserved-word-20260921`)
- **Blocks:** Stage 3 self-host, and therefore Stage 4 and any redeploy

## Symptom

With the Stage 3 parse errors fixed (three locals named `bind`, a reserved word
the Rust seed does not reserve), Stage 3 parses all 1196 files with zero
`parser_error` and advances into HIR. It then stops making progress while
lowering the first module:

```
[build] phase=hir state=running unit_kind=modules done=1 total=841 remaining=840
        succeeded=1 cached=0 failed=0 task_done=2 task_total=6
        elapsed_ms=1081698 current=compiler.driver.driver
[BOOTSTRAP-PHASE] phase3:hir:imports:start src/compiler/80.driver/driver.spl
```

That is the last line written to `stage3-native-build.log`.

## What was measured (and what it does NOT establish)

Sampled every 2 minutes over 8 minutes, 62+ minutes after the last log write:

| time | RSS (KB) | CPU time | log size |
|---|---|---|---|
| 06:12:11 | 43600224 | 01:20:18 | 737606 |
| 06:14:11 | 43600224 | 01:22:18 | 737606 |
| 06:16:11 | 43600224 | 01:24:18 | 737606 |
| 06:18:11 | 43600224 | 01:26:18 | 737606 |

CPU time advances exactly 2:00 per 2:00 of wall clock — the process is `R` at
99.9% and genuinely burning a core. Across that window RSS is identical **to the
byte** and the log does not grow.

**This is NOT proof of a non-terminating spin, and an earlier draft of this
record overstated it.** When the process was killed at 06:37 (1h45m CPU) its RSS
had **dropped to 38,262,216 KB** — 5.3 GB below the flat value. A process stuck
in a tight loop does not release 5 GB. The drop is more consistent with a
collection or a phase boundary inside a stretch of work that happens to emit no
log lines.

What is established: **no forward progress was observable for 60+ minutes** — the
module counter stayed at `done=1`, the log did not grow, and a full core was
consumed throughout. What is NOT established: that the phase would never
terminate. It was killed, not observed to fail.

Discriminator for whoever picks this up: the FreeBSD QEMU lane on fixed `main`
reaches the same phase. If it also stalls there, the claim is two-host and much
stronger; if it completes, this was a very slow phase and the bug is a
performance/observability one, not a hang.

## Not caused by the parse fix

The change that got Stage 3 this far renames three mutable locals (`bind` ->
`sym_bind`) in `src/compiler/70.backend/linker/elf/{elf_static_link,
synthetic_sections,elf_boot_link}.spl`. It is 9 lines, locals only, and touches
nothing in `src/compiler/80.driver/`. The hang is in driver HIR lowering. It was
simply unreachable before, because the build died in the parse phase with
`[ERROR] phase 2 FAILED (2 recorded error(s))`.

## Reproduction

```sh
git checkout work/elf-bind-reserved-word-20260921    # or main + the 3-file rename
SIMPLE_CACHE_SCOPE=<lane> sh scripts/bootstrap/bootstrap-from-scratch.sh \
  --full-bootstrap --stop-after-stage2 \
  --produce-stage3-receipt=verify-landed-compiler-fix \
  --output=build/bootstrap-<lane>
SIMPLE_CACHE_SCOPE=<lane> sh scripts/bootstrap/bootstrap-from-scratch.sh \
  --resume-stage3-from-admitted=<abs output> \
  --bootstrap-receipt=<abs output>/stage3-planner-admission.receipt
```

Stage 2 admits in ~13m38s at 16 jobs. Stage 3 reaches `phase3:hir:imports` in
about 18 minutes and does not leave it.

## Notes for whoever picks this up

- Stage 3 resume pins `--threads 1` unless `SIMPLE_NATIVE_BUILD_THREADS` is set,
  so this is single-threaded; it is not a deadlock between workers.
- Peak RSS before the spin was **43.6 GB**. The FreeBSD guest lane recorded
  28.4 GB as its peak and the QEMU wrapper still defaults to `QEMU_MEM=8G`; any
  in-guest repro needs far more than that.
- `signal=none` on the earlier parse failure and a live `R` state here both rule
  out the OOM killer.
- The phase emits no progress line between `phase3:hir:imports:start` and the
  next module, so "no log growth" cannot by itself distinguish slow from stuck.
  That observability gap is worth closing independently of the root cause.

## 2026-11-11 addendum (lane boot19) — BLOCKED (needs the sanctioned bootstrap; first status stays OPEN)

Verdict: BLOCKED. This row cannot be settled with the Rust seed
`bin/simple.exe`; it needs a self-hosted stage3 candidate to replay against.
The 2026-11-04 bootstrap triage in `doc/08_tracking/bug/bug_db.sdn:8422`
already adjudicated exactly this and prescribed the close-out procedure;
boot19 re-confirms the routing and adds no new diagnosis.

Exact grant command (from the 2026-11-04 adjudication, verbatim):

1. Fresh worktree rebased on origin/release/1.0.0 with no other bootstrap running.
2. `SIMPLE_NO_STUB_FALLBACK=1 sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --deploy`
   (sanctioned bootstrap; yields `build/bootstrap/stage3/<triple>/simple` and
   `stage3-command.transcript`).
3. Replay the Symptom/Reproduction section of this doc with that stage3 binary
   under a timeout (stage3 cmd form: `build/bootstrap/stage3/<triple>/simple
   native-build <entry> ...`, or replay `stage3-command.transcript`) and
   capture rc plus last 50 log lines.
4. Append the observed rc and log here (and in `bug_db.sdn`) and set status
   closed if it no longer reproduces.

Context for the granted lane: several stage-2/3 blockers behind this
record's snapshot have since been fixed (entry-closure char/byte import drop —
`13d7746adc0e`; `local_symbol_index_slots` reset — merge `9e7e7a526edb`/PR
#7597; SSA duplicate-def slotting —
`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:206-228`;
checked unwrap lowering — `e569d40037c7`), so there is a reasonable chance
the spin no longer reproduces. Per the adjudication, that is for the granted
bootstrap run to establish — not for seed-smoke or source inspection to
claim. The observability gap this doc notes (no progress line between
`phase3:hir:imports:start` and the next module) remains a legitimate
follow-up for the same lane.

## 2026-11-11 addendum (lane comp9) — BLOCKED confirmed, boot19 grant intact

Lane comp9 re-verified this row during the P3 essential campaign and reached
the identical infra wall as boot19 (same day): the spin lives in the
self-hosted Stage-3 binary's driver HIR lowering; replaying it requires the
sanctioned full bootstrap to produce `build/bootstrap/stage3/<triple>/simple`,
which is forbidden in this lane (entry-closure native builds; ~10 min spec
cap; no stage3 dir exists in the lane worktree). The tracked Rust seed
`bin/simple.exe` cannot exercise this path — interpreter mode never runs the
self-hosted stage3 driver, so no seed-smoke or source-only settlement is
possible. Per campaign routing this is not re-litigated.

Grant integrity check: boot19 addendum (commit fa4314444bef, ancestor of the
lane base 77be2266752d) is present and complete; the 2026-11-04 adjudication
it quotes (bug_db.sdn) is unchanged. No absorber commit exists
(`git log --all --grep` for this bug id finds only the boot19 doc commit;
adjacent stage2/3 fixes 13d7746adc0e / 9e7e7a526edb / e569d40037c7 named by
boot19 remain the same context, none claims the spin).

Verbatim grant (from the 2026-11-04 adjudication via boot19, re-recorded intact):

1. Fresh worktree rebased on origin/release/1.0.0 with no other bootstrap running.
2. `SIMPLE_NO_STUB_FALLBACK=1 sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --deploy`
   (sanctioned bootstrap; yields `build/bootstrap/stage3/<triple>/simple` and
   `stage3-command.transcript`).
3. Replay the Symptom/Reproduction section of this doc with that stage3 binary
   under a timeout (stage3 cmd form: `build/bootstrap/stage3/<triple>/simple
   native-build <entry> ...`, or replay `stage3-command.transcript`) and
   capture rc plus last 50 log lines.
4. Append the observed rc and log here (and in `bug_db.sdn`) and set status
   closed if it no longer reproduces.

Disposition: BLOCKED. Header flipped OPEN → BLOCKED 2026-11-11 (lane p3-comp9).

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with lanes boot19/p3-comp9: BLOCKED — grant integrity verified (fa4314444bef ancestor of base); reproduction needs the sanctioned bootstrap path. No in-lane change.

## Triage 2026-12-11 (subsystem plan 4 bootstrap-gated, a10fa9d4/sub4, base release/1.0.0 9646b50035e)

Verdict: **needs-artifact:stage3 (close candidate)**. Left open. No admitted Stage 3 or Stage 4 artifact exists on this host, and a concurrent bootstrap blocked starting one.

Datapoint only, not admission evidence: on aarch64-unknown-linux-gnu, the admitted Stage 2 of pin `35861602ee8f` (an ancestor of this base) ran an UNSANCTIONED, unreceipted direct replay of the official Stage 3 argv/env. It used LLVM, dynload, `--threads 1`, `MemoryMax=48G` and entry closure `src/app/cli/main.spl`, and finished with rc=0 on 2026-12-08. It produced `/home/yoon/dev/stage3-direct-20261208/simple` (48,796,568 B, sha256 `6d4214e8b462d5c7…`; `--version` prints `Simple v1.0.0-rc.1`). Its build.log has 0 SEGV lines and complete load_sources/parse/hir/MIR phase markers. It passed HIR on the same arch (34020 hir file start/done markers). A receipted Stage 3 run on a rebased tip (per the grant) is what keeps this open.

Artifact needed to settle this record: one receipted Stage 3 replay (`resume-stage3-from-admitted.sh --jobs=1` or the sanctioned `stage3-command.transcript`) on aarch64 that passes HIR. The step-3 replay criterion recorded above would then close this record.

## 2026-12-20 — Wave C3-B Verification (`linux_aarch64_gb10`, `source_sha=7cbc4ffcdb93b9dddb6fdd909ce924fb137cd935`)

- Verified in-tree HIR import-resolution observability markers (`phase3:hir:imports:start`, `phase3:hir:imports:item`, `phase3:hir:imports:siblings:start`, `phase3:hir:imports:done`, `phase3:hir:declare:start` in `src/compiler/20.hir/hir_lowering/_Items/{module_build,module_import_resolution}.spl`) and `imported_type_methods_in_progress` re-entrancy protection in `module_reexport_materialization.spl`.
- Added and verified distinct unit specs under `MemoryMax=8G` (`SIMPLE_PHASE_RSS=1`, `SIMPLE_COMPILER_PHASE_PROFILE=1`):
  - Reproducer: `test/01_unit/compiler/driver/stage3_driver_hir_imports_progress_reproducer_spec.spl` (`1/1 PASS`, `rss_kib=2705268..2743184`, `peak_kib=2754644`, `swap_kib=0`).
  - Prevention: `test/01_unit/compiler/driver/stage3_driver_hir_imports_observability_prevention_spec.spl` (`2/2 PASS`).
  - Neighbor decoupling contract: `test/01_unit/compiler/driver/driver_hir_closure_decouple_spec.spl` (`3/3 PASS`).
- Moved `open -> verification_pending` (`confidence=reviewed`) awaiting planner-admitted full-closure Stage-3 self-host replay with `SIMPLE_PHASE_RSS=1` (`>8 GiB` RSS). Evidence: `doc/08_tracking/evidence/wave_c3b_2026-12-20.md`.
