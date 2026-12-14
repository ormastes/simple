# Bootstrap diagnostic sweep missing-child preflight

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.
## Closed 2026-09-16 — ...e` before launching parallel work. ## Fix and evidence The harness now rejects a missing o

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

## Reproduction

A canonical diagnostic sweep in a fresh worktree dispatched all selected files
with the Rust bootstrap seed, but the ignored deployed `bin/simple` target was
absent. Every sampled worker failed with `/bin/sh: 1: exec: bin/simple: not
found`, producing no source diagnostics.

## Root cause

The sweep validated its explicit seed compiler but not the seed's canonical
pure-Simple child at `bin/simple` before launching parallel work.

## Fix and evidence

The harness now rejects a missing or non-executable `bin/simple` with exit 2
before creating worker state. The integration test covers that exact fail-fast
case and the adjacent admitted-child aggregation/cache-preservation path.


## Verification 2026-11-25 (work/p3-bao-20261125)

Closed status confirmed on current source by inspection. The preflight is in
`scripts/check/bootstrap-diagnostic-sweep.shs:57-65`: the harness resolves the
canonical child at `<runner_repo>/bin/simple` and exits 2 with
`error: diagnostic child compiler is not executable: ...` before any worker
state is created. The integration test
`test/02_integration/bootstrap_diagnostic_sweep_test.shs:53-64` covers exactly
that fail-fast case (asserts exit status 2, the error message, and that no
worker invocation file was created). Not re-run here (shell harness spawns
parallel workers; the fail-fast path is fully covered by the committed test).
