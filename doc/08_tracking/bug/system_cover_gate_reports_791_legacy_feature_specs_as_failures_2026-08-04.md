# The `# @cover` gate reports 791 un-annotated legacy feature specs as test FAILURES
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** verification_pending (2026-12-17 linux_aarch64: seed cover admission 11/11, preservation 3/3, and 6-case script PASS; held pending Stage-3 `simple-p3` sequential runner `rc=143` / exit `124`, TODO 1294)
**Found:** 2026-08-04
**Severity:** high · **Area:** test runner / legacy feature suite
**Found during:** legacy-feature-test triage (`test/03_system/feature/**`)

## Symptom

Running any `test/03_system/feature/**` subdirectory reports every spec in it as
a *failed test* without executing a single example:

```
$ SIMPLE_TIMEOUT_SECONDS=0 bin/simple test test/03_system/feature/language
ERROR: System test(s) missing required # @cover annotation:
  test/03_system/feature/language/async_default_spec.spl
  ... (16 files)
Found 16 system test(s) without # @cover.
Results: 16 total, 0 passed, 16 failed
```

Actual: `16 total, 0 passed, 16 failed`, nothing executed.
Expected: either the tests run, or the policy violation is reported as a *lint /
gate* verdict that is not counted in the `Results:` line as failed tests.

With the gate bypassed the same directory is almost entirely green:

```
$ ... bin/simple test test/03_system/feature/language --no-cover-check
Results: 261 total, 256 passed, 5 failed
```

So the reported "failure" count for the legacy feature tree is dominated by a
missing annotation, not by broken behaviour.

## Root cause

Two separate things, both proved:

1. **The tests are the stale side of the policy.** The policy is intentional and
   documented — `doc/07_guide/infra/testing/coverage.md:337`: *"Canonical
   `test/03_system/**` specs require at least one annotation unless
   `--no-cover-check` is explicitly selected."* The legacy feature specs predate
   it. Measured 2026-08-04 (non-helper `*_spec.spl` / `*_test.spl`):

   | tree | files | with `# @cover` | missing |
   |------|-------|-----------------|---------|
   | `test/03_system/**` | 3893 | 1758 | 2135 |
   | `test/03_system/feature/**` | 1046 | 255 | **791** |

2. **The gate mis-reports itself as test failures and aborts the whole run.**
   `src/lib/nogc_sync_mut/test_runner/test_runner_main.spl:155-168` returns
   `TestRunResult(files: [], total_passed: 0, total_failed: missing_covers.len(), ...)`
   and returns immediately. Consequences:
   - a policy violation is indistinguishable from a real assertion failure in
     the authoritative `Results:` line;
   - **one** un-annotated file suppresses execution of every *annotated* spec in
     the same directory, so specs that do satisfy the policy never run either.
   The predicate itself is
   `validate_system_test_covers` at
   `src/lib/nogc_sync_mut/test_runner/test_runner_files.spl:151-162`.
   The same pair exists in the second entrypoint,
   `src/app/test_runner_new/test_runner_main.spl`.

## Why not fixed now

Item 1 needs 791 *truthful, per-spec* `# @cover <src path> <pct>` annotations.
The target file and percentage are a per-spec judgement — existing annotations
are specific (e.g. `# @cover src/lib/common/math_repr.spl 90%`), and under
`--coverage` a wrong path or an unmet percentage *fails the run*
(`check_cover_annotation_thresholds`, `test_runner_main.spl:834`). Bulk-adding a
generic annotation would fabricate a coverage claim and convert this gate
failure into a coverage failure — strictly worse. It needs a per-directory
migration pass, one owner module at a time.

Item 2 is a small runner change (report the gate as its own verdict rather than
as `total_failed`, and let annotated files still run), but it changes the
meaning of the `Results:` line that other lanes and CI parse, so it should land
deliberately and not as a side effect of a test-triage session.

## Workaround

`--no-cover-check` gives the real behavioural verdict for the legacy tree.

## 2026-08-10 re-verification

Re-read `src/lib/nogc_sync_mut/test_runner/test_runner_main.spl:154-168` —
the early `return TestRunResult(files: [], total_passed: 0,
total_failed: missing_covers.len(), ...)` on a non-empty `missing_covers`
list is byte-for-byte unchanged from the original report. Root cause and
scope assessment both still hold:

- Item 1 (791 missing `# @cover` annotations) is a per-spec, per-owner-module
  content migration, not a code fix — out of scope for a single session.
- Item 2 (gate mis-reported as `total_failed`, aborting the whole directory)
  is a real, fixable defect, but the fix changes the meaning of the
  `Results:` line that other lanes/CI parse as the authoritative verdict
  (`testing.md` "Results line is authoritative" rule). Landing it requires
  auditing every consumer of that line first; doing so as a drive-by inside
  an unrelated 4-doc sweep in a shared working copy risks a silent,
  wide-blast-radius change to CI semantics. Left OPEN and
  architectural/deferred, not silently downgraded.

No code changed for this doc; only this confirmation note.

## Triage 2026-09-13
Reconfirmed: architectural, root cause unchanged per the 2026-08-10
re-verification. Test-runner/legacy-feature-suite annotation gap. Left
as-is, no code change attempted.
## Triage 2026-09-13 (BUGFIX-12 shard 22)

Still a large-scale annotation backlog (791 files) plus a runner-reporting
policy question (gate violations counted as failed tests vs. a separate
verdict category) — architectural, not a shard-scale fix. No change made.
Leaving OPEN.


## 2026-11-03 bounded checkpoint continuation repair

Current source already contains c8bf2505768: strict default admission aborts,
while explicit `--unstable` excludes rejected files and appends named admission
failures to daemon, parallel and sequential results. The library entry is a
facade, not a second divergent runner. Historical unchanged-source descriptions
above do not describe this current implementation.

A remaining early return was found: `--resume --unstable` with all admitted
files checkpoint-complete returned the checkpoint totals before appending
current missing-cover failures. This could report a passing checkpoint despite
rejected files. The return now uses the same admission combiner; the combiner
preserves `carried_from_checkpoint`, including the clean no-rejection case.
Strict-default refusal, exit-failure policy and Results counters are unchanged.
No legacy annotations or percentages are fabricated.

Spec-first commit: 35a348796ad. Two focused combiner regressions plus a real
`run_tests` fixture cover mixed rejected/resumed, clean resumed and strict
refusal paths. Fixture: test/fixtures/test_runner/cover_resume_admission/main.spl.
Run it only in a fresh scratch cwd with marker `cover-resume-isolated-root`,
no existing checkpoint, and an admitted runner resolving the repository module
closure. Expected stdout ends `cover-resume-admission-ok`, exit0. The fixture
creates its own files/checkpoint, and deliberate failing child bodies detect
accidental execution of checkpoint-complete or rejected files.

AUTHORED_UNRUN: no admitted runtime was available; no baseline RED, fixed GREEN,
compiled fixture, docgen or full-run coverage result is claimed. Original bug
remains OPEN. The 791 legacy annotations require truthful owner-by-owner work;
this narrow checkpoint fix neither resolves that backlog nor changes the
existing accounting of policy failures as named failed-file rows. No compiler
rebuild or seed execution was attempted.

## 2026-11-03 source repair candidate — execution pending

Policy rejection is now represented separately from executed test failures:
`ADMISSION` rows have zero example counters and a named coverage-gate verdict.
The command remains nonzero (usage/gate exit 2 unless a real execution failure
has a stronger outcome); SDN success remains false through the canonical result
classifier. Annotated files run in normal mode even when neighboring files are
rejected. Checkpoint figures are preserved without admitting rejected paths.
No legacy coverage annotations or thresholds were fabricated or bypassed.

Exact and adjacent regressions live in
`test/01_unit/app/test_runner_new/cover_admission_spec.spl` and
`scripts/check/check-test-runner-cover-admission.shs`.
Status remains OPEN / TEST_BLOCKED pending execution with a qualified self-hosted
CLI. No new behavioral PASS is claimed.

## 2026-11-25 verification (P2 fleet, release/1.0.0 @ d1b74b3fa1d)

Item 2 (gate mis-reported as test failures / whole-directory abort) — the
2026-11-03 "source repair candidate" IS in-tree at HEAD, confirmed by
inspection:

- `src/app/test_runner_new/cover_admission.spl:21` emits the named
  `COVER ADMISSION FAILED ... test not executed` row;
- `src/app/test_runner_new/test_runner_main.spl:419` prints per-file admission
  failures and `:1386` classifies results via
  `test_file_result_outcome_class(r) == "ADMISSION"` — policy rejection is a
  separate outcome class from executed test failures, as the 2026-11-03 note
  describes;
- the regression spec `test/01_unit/app/test_runner_new/cover_admission_spec.spl`
  and checker `scripts/check/check-test-runner-cover-admission.shs` both exist.

Execution of that spec remains environment-blocked on this host: the tracked
release/1.0.0 binary rejects the `@representation_boundary` decorator carried
by release/1.0.0 source, so `bin/simple.exe test` aborts before any spec runs
(known seed/source inconsistency, not this bug). Status therefore stays
OPEN / TEST_BLOCKED exactly as the 2026-11-03 note left it — no new PASS is
claimed.

Item 1 (791 missing `# @cover` annotations) remains an owner-by-owner content
migration program, out of scope for a single lane; nothing here fabricates
annotations.

## Resume refusal follow-up

A legacy parallel checkpoint refusal returned before attaching current
coverage rejections. The runner now preserves the refusal and each rejected
file in discovery order. The resume fixture now checks that stable and
unstable runs preserve valid checkpoint counts, reject missing coverage
with status 2, and preserve an unbound checkpoint with status 5. Neither
case adds assertion failures.

Direct Cranelift probes of the production refusal branch, combiner and
classifier with reduced request and checkpoint types passed with zero and
two rejections. The full isolated runner fixture remains unrun. No cover
annotations, exemption entries or gate criteria changed.

## Test database follow-up

The runner preserved admission failures separately, but the database
projection converted rejected rows to failed test executions. It now
excludes unexecuted coverage rows and counts only retained database rows.
A fully rejected selection skips ordinary database publication. Explicit
trace requests still require validation. The gate and exemption list are
unchanged. Admission helpers are public so the independent fixture can
import them.

Direct compiler-library evaluation reproduced the private import error
and the extra database row. With the fix, a mixed record round-tripped
with the real failures intact and a rejected selection produced zero
database rows and exit status 2. The full runner fixture remains unrun.

## 2026-12-14 Linux Stage 2 resume evidence

The isolated resume fixture initially failed reading the absent optional
exemption list, then stopped on the two-argument text index lookup in the
checkpoint reader. With both repairs, retained Stage 2 bccfa45a5d89 ran
the production runner and checkpoint owner from a fresh directory without
a repository configuration. The fixture printed `cover-resume-admission-ok`
and exited 0. Three resume paths preserved 7 passed, 0 failed and 2 skipped.
The unbound parallel checkpoint was refused and retained. The admitted
fixture name includes `completed_files` to exercise the array-header fix.

All four system_cover_scope_spec cases passed on the same compiler.
The separate CLI contract stopped at its first invocation before dispatch.
A minimal probe returned zero arguments from sys_get_args and process status
0 despite returning 2 from main. The source has sys_get_args forwarding
in interpreter_run_abi.spl. TODO 1294 requires a source-matched CLI and
the legacy owner coverage migration. No exemptions were added.


## 2026-12-17 Verification (`linux_aarch64`, `carbon-p2w4`)

- **Source SHA:** `9b4f461d5d9ab2ed55ca5d013fa1585342665f9d`
- **Verified on `simple-seed-tip` (`706bbc9d`):**
  - `sh scripts/check/check-test-runner-cover-admission.shs --root /tmp/carbon-p2w4-20261217`: PASS — 6 coverage-admission policy cases checked (exit 0)
  - `test/01_unit/app/test_runner_new/cover_admission_spec.spl`: 11/11 PASS
  - `test/01_unit/app/test_runner_new/cover_admission_preservation_spec.spl`: 3/3 PASS
- **Remaining Stage-3 blocker (held `verification_pending`, TODO 1294):**
  - `SIMPLE_BIN=/dev/shm/plan15-p3p4/bin/simple-p3 sh scripts/check/check-test-runner-cover-admission.shs --root /tmp/carbon-p2w4-20261217`: failed (`exit 124`) with `ERROR — nothing was checked (sequential runner failed to execute, rc=143)`.

## 2026-12-22 Wave S4 Verification (`linux_aarch64`, `source_sha=f9cad8f87e6452e170d8f3ae1db2c0830dd396a1`)

- **Disposition:** Held `verification_pending` (P2); `tracking close --dry-run` refused (`rc=1`, `verification_pending`).
- Verified on frozen bootstrap seed `<tip-seed>` (SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`):
  - `test/01_unit/app/test_runner_new/cover_admission_spec.spl`: `PASS` (`11/11`, `rc=0`).
  - `test/01_unit/app/test_runner_new/cover_admission_preservation_spec.spl`: `PASS` (`3/3`, `rc=0`).
  - `SIMPLE_BIN=<tip-seed> SIMPLE_LIB=src sh scripts/check/check-test-runner-cover-admission.shs --root <worktree>`: `PASS` (`6 coverage-admission policy cases checked`, `rc=0`).
- **Remaining blocker:** Stage-3 `simple-p3` binary is unavailable on this lane; `crit_cover_gate_stage3` (`not_run` receipt) and `blk_p2w4_b7_stage3_cover` (TODO 1294) remain open.
