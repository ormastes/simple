# Stage 2 CLI entry/version contract regression — 2026-12-07

**Status:** reproduced diagnostic; qualification and repair remain open. No protected script was changed for this report.

## Actual evidence

| Item | Exact observation |
|---|---|
| Failed source | `df2241f87a61130aa77be608ef6cda950267c1c6` (checkpoint PR #14990) |
| Isolated Linux smoke | [Run 47690283043, job 146210961750](https://github.com/ormastes/simple/actions/runs/47690283043/job/146210961750), all three diagnostic/continuation flags, full default |
| Failure boundary | Stage 2 bootstrap compiler sanity before the compiler-test matrix; wrapper exit 1, `VERDICT — ABORTED: stage=stage2` |
| Version | Actual `Simple v1.0.0-rc.1`, expected `simple-bootstrap 1.0.0-rc.1`; version command exit 0 |
| Independent controls | Unknown command exit 2, frontend status 0, candidate unchanged |
| Retention | Both rejection retention steps skipped as intended: this was not a CLI-test timeout; artifact count 0 |

The job reached its Stage 2 sanity failure at 2026-12-06 20:17:40 UTC. The frontend driver log was reported empty, but that is not evidence of a failing frontend probe. The captured status was 0. No compiler artifact survived the job, no compiler-test gate passed, and no Stage 3 continuation was authorized.

The earlier exact source `3d830617f3b12c4a1a5bdb0c38fce6054ee97f5a` reached Stage 2 compiler testing in [run 47656618817](https://github.com/ormastes/simple/actions/runs/47656618817). Its full CLI timeout and later same-run campaign timeout are separate failures, not evidence of this version regression.

## Source attribution

Commit `a6d7d7489b9a` (`feat(bootstrap): retire src/app/cli/bootstrap_main.spl (todo 932)`) removed the bootstrap-only entry and redirected Stage 2/3 construction to `src/app/cli/main.spl`. The same change updated the sanity negative control to the actual CLI's missing-file route (`bootstrap-retired-entry-probe`, exit 2 and the file-not-found diagnostic). However, the exact version comparison and diagnostic in `scripts/bootstrap/bootstrap-from-scratch.sh` remained `simple-bootstrap ${version_expected}` at the failed source (lines 3221 and 3320).

The canonical CLI's `src/app/cli/_CliMain/args_and_os_commands.spl:76–82` returns version `1.0.0-rc.1` and prints `Simple v{v}`; the existing `scripts/bootstrap/sanity-oracles/full-cli-version.stdout` specifies the same format. The shared canonical version parser in `scripts/check/lib/bootstrap-stage3/sanity.shs` derives the release version from `release/version.sdn`, `VERSION` and `src/app/cli/bootstrap_identity.spl`. The semantic version agrees; the gated entry's output format does not.

The empty driver log is an independent observation: `candidate_frontend_pinned_smoke` redirects driver output, while individual positive probe logs, their collector receipts and statuses are separately bound. The isolated control below reproduces the same mismatch with either a nonempty or empty driver log. It does not establish production frontend correctness beyond the observed CI statuses.

## Reproducible focused control

The diagnostic extracted the actual `bootstrap_stage_sanity()` and output preflight verbatim from the pinned source, using the existing `scripts/check/check-bootstrap-stage2-sanity-gate.shs` harness. Only synthetic candidate output/driver fixtures changed; no repository gate was edited or bypassed. All fixtures had the new rc 2 negative control and successful synthetic frontend sub-checks.

| Fixture | Version output | Gate exit | Version match | Frontend status | Driver log |
|---|---|---:|---:|---:|---|
| Legacy marker, new argv control | `simple-bootstrap 1.0.0-rc.1` | 0 | 0 | 0 | Nonempty |
| Full CLI marker | `Simple v1.0.0-rc.1` | 1 | 1 | 0 | Nonempty |
| Full CLI marker | `Simple v1.0.0-rc.1` | 1 | 1 | 0 | Empty |

The controller passed its expected rejection assertions on WSL Linux; it is a fixture-level reproduction, not an admitted compiler run. The pinned `bootstrap-from-scratch.sh` SHA-256 was `7902b0b4b51eb41987665486115686b9afaa311a5f78831b3a83119d8292eba6`, and the existing extracted-function test owner SHA-256 was `3cdf4e0976027609f525dcc48115d0dfe201f4fd09da581f54e36d804dfaa8c2`.

Retained private diagnostic evidence directory: `C:/dev/wt-perf/remaining-host-bootstrap-20261202/stage2-version-contract-df2241f8`.

| File | SHA-256 |
|---|---|
| `ci-version-sanity.log` | `8c7192c4bf950b3038d1ad818bfe8efac4723e3d9bcbaf797a4d1aa94a176e7f` |
| `baseline-control-verified.log` | `2ff5b65bdeab55afa4bc4625b00c9290de680761881c99acb3e3612b4b4c29bf` |
| `reproduce.shs` | `55621e0f228ced66b1a2c1c59575e534613f7c6c63b281ff3a54cc41f6df18e4` |

## Proposed narrowly scoped repair (not implemented here)

Keep the exact release-version authority and all argv, candidate-hash, frontend-probe, receipt and publication checks. Bind the expected version **format** to the actual frozen entry/build-argument authority: current `src/app/cli/main.spl` requires `Simple v<canonical-version>`; only a historical candidate bound to the old bootstrap entry/source can require `simple-bootstrap <canonical-version>`. Do not accept either string indiscriminately, change the full CLI output to imitate the retired entry, or treat an empty driver log as a positive frontend result.

The producer `bootstrap-from-scratch.sh` is a protected owner and requires explicit edit authorization. Audit the same current-entry checks in `scripts/check/lib/bootstrap-stage3/sanity-control-functions.shs` and `scripts/bootstrap/resume-stage3-from-admitted.sh`, and the receipt/re-execution verifier in `scripts/check/lib/bootstrap-stage3/sanity.shs`. Historical version-only recovery/composition (`resume-stage2-version-admission.shs`, `sanity-version-composition.py`) must stay source/entry-bound; do not silently reinterpret retained legacy receipts. Reconcile fixtures in `scripts/check/check-bootstrap-stage2-sanity-gate.shs`, `scripts/bootstrap/check-stage2-sanity-diagnostic.shs`, `scripts/bootstrap/tests/sanity-base-controls-test.py` and `scripts/bootstrap/tests/resume-stage3-sanity-helpers-test.shs` with their actual gated entry rather than changing unrelated historical controls.

Acceptance: exact current full CLI marker plus current negative control and positive probes passes; legacy marker on the same current route, stale/wrong version, wrong argv result, failed probe, changed binary, missing authority, and receipt/entry contradiction fail. Historical correct entry-bound evidence remains verifiable. Run real existing extracted-function and receipt replay controls, protected hash/permission checks, independent review, then one explicitly authorized integrated smoke. No intermediate rebuild or relaxation of the sanity gate.
