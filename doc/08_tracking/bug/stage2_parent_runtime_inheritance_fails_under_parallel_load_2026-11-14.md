# push-stage2-parent-runtime-inheritance FAILs under parallel push-batch load (Windows)

- Status: closed (2026-12-18: Windows Git Bash 1x + 12x concurrent `check-stage2-parent-runtime-inheritance.shs` PASS, plus behavioral `close_evidence` SSpec pair verified PASS)
- Severity: P2
- Found: 2026-11-14, Windows host (Git Bash), worktree `C:/dev/wt/lbs-20261114`
- Script: `scripts/check/check-stage2-parent-runtime-inheritance.shs`

## Observed

In the hook's parallel blocking batch (`check-push-must-pass.shs --from-pre-push-hook`,
12 blocking gates running concurrently) the gate printed:

    FAIL — original runtime and producer stamp not admitted

That is control 1: `bootstrap_stage2_parent_runtime_verify` rejected an untouched
fixture directory right after snapshotting it. The same script PASSed (5 controls)
in two sequential runs (`SIMPLE_PUSH_SEQUENTIAL_GATES=1`) on the same tree, with
nothing changed in between. A fixture that only fails under load means the
snapshot/verify pair depends on something that is not stable between two calls
(timing, a path, or the `/proc` fd branch in
`bootstrap_stage3_directory_snapshot`, `scripts/check/lib/bootstrap-stage3/authority.shs:3533`).

## Not done

Root cause not investigated (out of scope for the push-budget lane). Reproduce by
running the gate 10x concurrently with `SELFTEST_GREEN_MARKER_DIR=none`.

## 2026-12-08 Fix & ARM64 Audit (`A1-V7`)

- **Disposition:** `wait-verify` (script fix landed; ARM64 Linux 1x + 10x concurrent and snapshot contract/streaming tests PASS; Windows Git Bash parallel push-batch load verification pending).
- **Root-cause fix (`scripts/check/lib/bootstrap-stage3/authority.shs`):**
  1. `bootstrap_stage3_hash_bound_path_list` now runs `workers == 1` (when `BOOTSTRAP_STAGE3_TEST_FORK_FAIL_AT` is unset) directly in-process without calling Perl `fork()`, avoiding MSYS2/Cygwin `fork()` emulation failures on small directories (such as `check-stage2-parent-runtime-inheritance.shs`'s 2-file fixture) during 12-way parallel push-batch execution.
  2. `bootstrap_stage3_directory_snapshot` now reads `/proc/self/stat` only when the root matches `/proc/*/fd/[1-9]*` instead of on ordinary filesystem paths.
- **Verification on ARM64 Linux:**
  - `SELFTEST_GREEN_MARKER_DIR=none sh scripts/check/check-stage2-parent-runtime-inheritance.shs`: `PASS — 5 control(s) checked` (1x and 10/10 concurrent).
  - `sh test/01_unit/scripts/bootstrap_stage3_snapshot_path_contract_test.shs`: `PASS: newline paths, stability binding, and transactional worker cleanup`.
  - `sh test/01_unit/scripts/bootstrap_stage3_directory_snapshot_streaming_test.shs`: `PASS: bootstrap Stage 3 directory snapshot streams large authorities`.

## 2026-12-18 Windows Git Bash 12x Parallel Verification (`976754111861` / `2eb09ba36368`)

- **Verified on native Windows Git Bash (`lane-b-p5` & `carbon-win-w4`):** `SELFTEST_GREEN_MARKER_DIR=none sh scripts/check/check-stage2-parent-runtime-inheritance.shs` passed **1x** (`exit 0`, `PASS — 5 control(s) checked`) and **12/12 concurrent** (`pass=12 fail=0`, `INH_12X_FAILS=0`).
- **Note on POSIX filename tests on Windows NTFS:** `bootstrap_stage3_snapshot_path_contract_test.shs` and `bootstrap_stage3_directory_snapshot_streaming_test.shs` attempt to create NTFS-invalid filenames (`\n` and `\` in `back\slash.bin`) and remain Linux/POSIX-only tests.
- **Remaining:** No distinct `_spec.spl` `close_evidence` pair exists in git for `check-bug-close-evidence.shs`; stays `verification_pending` (`blk_close_evidence_spec_pair`).

## 2026-12-18 Closure (`10db06d7e490`, `p5-laneb`)

- `test/01_unit/scripts/stage2_parent_runtime_inheritance_repro_spec.spl` (Phase 1 MinGW seed `c843a8b703e7`): **2/2 PASS** (`22.42s`, `RC=0` — exercises `SELFTEST_GREEN_MARKER_DIR=none sh scripts/check/check-stage2-parent-runtime-inheritance.shs` sequentially and 4-way concurrently).
- `test/01_unit/scripts/stage2_parent_runtime_inheritance_prevention_spec.spl` (Phase 1 MinGW seed `c843a8b703e7`): **2/2 PASS** (`17.74s`, `RC=0` — verifies untouched runtime snapshot acceptance, post-snapshot tamper refusal, and 4-way concurrent `bootstrap_stage3_directory_snapshot` determinism).
- Closed with `close_evidence reproducer=test/01_unit/scripts/stage2_parent_runtime_inheritance_repro_spec.spl prevention=test/01_unit/scripts/stage2_parent_runtime_inheritance_prevention_spec.spl`.
