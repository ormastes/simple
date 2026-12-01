# Test runner skipped summaries and admission reasons

Status: independent Astra review accepted the four P1 behavioral scenarios.
Base: `c60563f04f7e09988fa0560543398866ac622f33`.

An all-body-skipped selection classified every file `SKIP` and exited neutrally,
but its summary could claim “All tests passed!”. The summary now counts all
`SKIP` files and emits an explicit no-passing verdict when aggregate passes are
zero. Positive checkpoint-carried passes retain the ordinary passing verdict.
Failure, unverified, blocked, admission and feature-only verdict priorities and
exit classification remain unchanged.

Both normal-completion and timeout collection already stopped admission after
a receipt persistence failure, but pending siblings inherited the default
`NATIVE-CACHE-CLEANUP-FAILED` reason. Both branches now retain the actual
collection error, including its infrastructure prefix and detail. A genuine
reserved cleanup diagnostic retains its original classification.

The four-scenario [behavior spec](../../../test/02_integration/app/test_runner/reporting_closeout_spec.spl)
renders eight actual summary shapes and exercises the real parallel owner.
Receipt refusal uses a directory collision within a uniquely identified owned
invocation. The timeout case additionally requires `timed_out=true`; normal
completion requires false. The cleanup control exercises the reserved parser
protocol; it does not claim an actual native-cache defect.

Evidence is retained under
`build/verify/windows-whole-tests-20261130/astra-followup/`:

- Attempt 1: 24.91 seconds, exit 2, coverage-header admission refusal; zero
  scenarios executed. This remains failed admission evidence.
- Attempt 2: root explicitly authorized `--no-cover-check` for P1 behavioral
  diagnostics. Actual exit 0, 100.16 seconds; unchanged source/runtime pins;
  no deadline or controller error. The exact selected-file canonical verdict
  reports `declared>=4 executed=4 passed=4 failed=0 in_development=0 blocked=0 dropped=0`.
- The original controller reconciliation remains `INCOMPLETE`: aggregate
  output suppresses its four expected named scenario rows. No green replay
  was performed. The mandatory `--assert-ran` route authenticates structured
  child evidence before emitting that canonical verdict, then deletes it.
  The final raw child receipt was **not retained**. Supplemental reconciliation
  records the canonical verdict, frozen four-scenario inventory and pinned
  authentication boundary. Independent Astra review accepted that evidence:
  matching raw/spec/authentication-code hashes, actual `--assert-ran`, four
  passes without debt, one discovered/executed file, clean terminal status,
  unchanged source/producer pins, and the mandatory fresh fail-closed
  structured sidecar followed by deletion. This acceptance does not rewrite
  the original controller result or claim the final raw receipt was retained.

The reviewer persisted the independent acceptance and its limits in
[Astra's attempt-2 review](../../../build/verify/windows-whole-tests-20261130/astra-followup/astra-reporting-attempt-2-review.md).

Producer: `C:/dev/keep/seeds/simple-local-20261130-lazy5.exe`, SHA-256
`6a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b`.
Frozen spec SHA-256:
`94f3ed5400440b8f4a9106a12c9581d34fc9bf7909488c16e6d8833de55ca407`.
This is the historically executed identity. Current authored spec SHA-256 is
`4c07e0debc74382727902ba7d529468f93bb22dd00accb0e6d0f7cbbdb8a4b83`.
Only comment requirement bindings and the header docstring changed; executable
text equality and original bytes are retained in
`build/verify/windows-whole-tests-20261130/astra-followup/nonsemantic-manual-metadata/body-equivalence.sdn`.
The new full-file bytes were not replayed as runtime evidence.

The historically tested path was
`test/03_system/app/test_runner/feature/reporting_closeout_spec.spl`. Final review
moved the byte-identical authored file to the integration path above: these
tests exercise library rendering and async collection, rather than an end-to-end
CLI system boundary. This also removes the inappropriate default system-test
coverage-header admission requirement without adding a coverage exemption.
Exact path/hash lineage is retained in `astra-followup/reporting-path-lineage.sdn`;
the previous system manual was preserved externally before removal.

The [canonical manual](../../06_spec/02_integration/app/test_runner/reporting_closeout_spec.md)
now matches authored SHA `4c07e0de...b8a4b83`; its SHA-256 is
`a9256e57dc6708c9c3cc102164bebedc77669e37ca78eafb8a0763b50800182c`.
Canonical `sspec-maintain documentize` actually generated one complete manual
with zero stubs and embedded current source provenance. The subsequent
read-only, uncached, blocker-denying scan exited 0 in 19.18 seconds: score 92,
five findings, zero blockers, current mirror. It did not change manual bytes.
The retained findings are two presentation/negative-scenario advice items and
three missing retained-capture warnings; none is silently suppressed.

`manual-metadata-2/` retains both documentize/scan pairs: all four actual exits
0, no controller/deadline errors, unchanged shared source fingerprint, 301.63
seconds overall. Prior `docgen-1` lacked provenance/scorecards despite generating
two complete manuals; `manual-metadata-1` correctly stopped on the checkpoint
spec's unbound-requirement blocker. Both failed metadata gates remain retained.
Only comments/docstrings resolved that binding before canonical regeneration;
no passing runtime scenario was replayed.

After the byte-identical path move, `manual-metadata-reporting-move-1/` retains
only the required moved reporting documentize/scan pair: both actual exits 0,
99.66 seconds overall, no controller/deadline error, unchanged shared source
fingerprint. The completed unit manual and passing runtime tests were not
replayed. Independent Astra final source/evidence/manual review accepted the
final scope with zero P0/P1/P2 findings; its note is
`build/verify/windows-whole-tests-20261130/astra-followup/astra-final-source-evidence-review.md`.

This evidence supplies no branch/MC/DC coverage, self-hosted/native CLI,
whole-suite qualification, or release admission. Final merge review remains
separate from these focused behavioral and manual checks.

Provider usage, comparable cohort and usage ratio are unavailable: session
tools expose no trustworthy per-bug provider usage or comparable cohort
measurements. No estimates substitute for those missing metrics.
