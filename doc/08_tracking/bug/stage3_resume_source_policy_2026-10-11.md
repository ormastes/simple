# Stage3 resume loses authenticated source policy

Status: fix-implemented-verification-pending. Severity: P1. GitHub: https://github.com/ormastes/simple/issues/3114.
Canonical ID: `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011`.

This inherited defect was independently identified in candidate tree
`9a95f2ae00ec3080ef9bbfaf9508e8a8d4fc2c56`. The resume wrapper reconstructs
Stage2 transcript argv at lines 450–456 and authenticates its argument digest
through parent admission at lines 553–559. Its Stage3 argument digest at
lines 866–895 and worker command at lines 99–102 then omit all explicit
sources and entry-closure policy. Default source discovery can replace
selected K1, disabled/dynamic CUDA and plugin overlays, and change the
entry-closure versus all-objects compilation policy.

The source repair extracts only ordered `--source` pairs and optional
`--entry-closure` from the authenticated in-memory Stage2 argv. The same
vector enters the Stage3 digest, all four worker launches, and the actual
compiler command. Missing explicit roots, malformed options and invalid
trailing worker policy refuse rather than discover defaults. The worker keeps
its 32-field control prefix, then validates a typed RSS mode and versioned
source-policy tail. RSS and ABI checks, and source-before/source-after guards
remain in place. No ambient manifest selects replacement roots.

Six source-only controls in
`scripts/bootstrap/tests/stage3-source-policy-test.py [deleted 2026-11-26]` passed after the final
worker ABI update: exact
order/optional closure, malformed refusal, production reconstruction,
production digest/worker argv equality, all four launch branches, and
worker prefix policy/RSS validation. Shell syntax checks also passed.
These use shell recorder functions and do not invoke a compiler.

Two existing direct-worker fixtures were adapted for the source-policy tail
and helper, also correcting their inherited missing typed RSS argument.
Both changed fixtures now PASS with shell recorders and exact-base
prerequisites. The inherited HIR extractor defect is repaired and tracked
separately in #3116; its negative real-engine boundary mutation refuses.
The ABI fixture validates the transcript owner's single positive reserved
budget row before comparing the original env/argv vector, with four refusal
controls.

## Coupled RSS mode transport found in review

Review of the source-only fix found that the launcher resolved the selected
`enforce` or `monitor` mode for its watchdog path, but the worker did not
receive that mode for the nested `command-snapshot.shs` watchdog. After the
service boundary, the nested watchdog could use its default when ambient state
was absent or stale. The worker ABI now carries the already-resolved mode at
field 33, validates the canonical values, and exports it before loading the
command snapshot owner. All four launcher routes send the same value before
the versioned source-policy marker.

The actual-worker RSS control now sources the production authority and command
snapshot helper and substitutes only a recording watchdog executable. It
checks monitor with stale enforce ambient state, enforce with stale monitor,
and enforce with no ambient value; it verifies the requested watchdog flag,
unchanged cap arguments, monitor/enforce shard-budget behavior, session
transport, and absence of a compiler environment assignment for the reserved
mode. Launcher controls cover default, enforce, and monitor on every route.
The compiler-ceiling/observation, RSS, HIR-cache and ABI-forwarding fixtures
were migrated and passed. No compiler or Stage3 build ran.

Independent source review remains required. Native/build/runtime
qualification is UNEXECUTED; no Stage3 admission or release PASS is claimed.
The bug remains OPEN until corrected-producer native qualification is
completed. Database registration is owned by the final composition lane.

**Revalidated 2026-11-02: still plausible because OPEN. Severity: P1. GitHub: https://github.com/ormastes/simple/issues/3114; no merged fix commit with a passing regression is cited in this doc.**

## Status 2026-11-03: fix-implemented-verification-pending

Source repair landed in 5990e2b0eb6 (`scripts/bootstrap/lib/stage3-source-policy.shs`, wired at
resume-stage3-from-admitted.sh:607). Repro: `python scripts/bootstrap/tests/stage3-source-policy-test.py [deleted 2026-11-26]`
on Linux (5/6 pass on Windows; `test_all_four_launches...` differs only in tmp/path env fields), then a
stage3 resume run showing identical `--source` order in digest and worker argv.

## Reconciliation (2026-12-07)

- Document header reconciled from `OPEN` to `fix-implemented-verification-pending` to match canonical `doc/08_tracking/bug/bug_db.sdn` (`fix-implemented-verification-pending`). Source repair `5990e2b0eb6` is merged in `scripts/bootstrap/lib/stage3-source-policy.shs` and `scripts/bootstrap/resume-stage3-from-admitted.sh`; native Stage3 resume qualification remains pending.

## Verification

Verification: `sh scripts/check/check-stage3-resume-source-policy.shs` (runs now; no native binary needed for the transfer contract). It runs the real `bootstrap_stage3_source_policy` helper (ordered `--source` roots and `--entry-closure` transferred, malformed/duplicate/sourceless argv rejected with 64) and requires `resume-stage3-from-admitted.sh` to source the helper and forward `--stage3-source-policy-v1` in all four worker branches. Self-test (dropped sources, dropped closure, dropped forwarding must each FAIL): `sh scripts/check/check-stage3-resume-source-policy.shs --selftest`. Native Stage 3 resume qualification remains the separate native gate.

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `check-stage3-resume-source-policy.shs --selftest` (4/4 PASS) and full (9/9 PASS); `bootstrap_stage3_resume_source_spec.spl` hits `rc.71` HIR error. Remains `verification_pending` awaiting live Stage 3 resume.

## 2026-12-19 Windows x86_64 Verification (p5-laneb Wave 4)

- Verification (`28ec703731e9`, `windows_x86_64`, MinGW Phase 1 seed `c843a8b703e7`): `check-stage3-resume-source-policy.shs --selftest` (`4/4 PASS`, `rc=0`), full (`9/9 PASS`, `rc=0`), and `test/01_unit/compiler/driver/bootstrap_stage3_resume_source_spec.spl` (`1/1 PASS`, `rc=0`). Remains `verification_pending` under `blk_w4_stage3_resume_live` awaiting live Stage 3 resume qualification.
