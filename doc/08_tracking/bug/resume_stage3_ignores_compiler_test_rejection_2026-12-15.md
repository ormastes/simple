# `resume-stage3-from-admitted.sh` ignores a rejected compiler-test matrix

- **Severity:** P2 (a gate the build itself announces is not enforced)
- **Found:** 2026-12-15, lane `work/free-me-copyback-20261215`
- **Component:** `scripts/bootstrap/resume-stage3-from-admitted.sh:436-450`
- **Status:** closed (2026-12-15, `work/followup-small-fixes-20261215`)

## Cause

The resume checks the Stage 2 compiler-test matrix only through
`verify-stage2-compiler-tests.shs --if-deferred`, i.e. only when
`stage2-compiler-tests/<platform>/deferred.env` exists. An output whose matrix ran and was
**rejected** has `rejection.env` and no `deferred.env`, so the resume proceeds. Only the
managed resume (`verify-stage2-compiler-tests.shs:247`) checks `rejection.env`, although
`bootstrap-from-scratch.sh` prints "do NOT resume Stage 3 from this output until the failure
above is understood" for exactly this state.

## Evidence

`build/bootstrap/pinned-src/pinned-1b42f6d403fd/build/s2/stage2-compiler-tests/aarch64-unknown-linux-gnu/`
held only `rejection.env` (status=125: tree-RSS pre-flight refusal, zero suites run). Fable
waived the matrix for that lane explicitly; the defect is that the waiver was not required.

## Fix direction

Refuse a resume when `rejection.env` exists unless an explicit, recorded waiver names the
candidate sha.

## Resolution (2026-12-15)

Fail closed, no waiver: `resume-stage3-from-admitted.sh`, `resume_stage4_prepare`
and `verify-stage2-compiler-tests.shs --if-deferred` refuse an output holding
`rejection.env` (file or symlink) with a REJECTED message.
`managed-stage2-tests-resume-test.shs` is red on the release scripts
(`FAIL: rejected matrix passed the Stage 3/4 resume gate`) and green with the fix.
