# SimpleOS CI: Stage 2 tool rows refused under `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` (2026-12-22)

- **Status:** VERIFICATION PENDING. **Severity:** P1.
- **Tree:** `release/1.0.0` @ `f5de7b0a3bb`; the scripts involved are unchanged since `c7b278a23e0`.

## Symptom

Job `simpleos-build` of `platform-wide-rc.yml` (run 50893076788) fails in "Build and deploy admitted
pure-Simple host CLI" with `error: Stage 2 compiler tests failed (status=1)`, about two minutes after
the Stage 2 tests start. `simpleos-build.yml` fails the same way.

## Cause

1. The step exports `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM: "1"` (`platform-wide-rc.yml`, and three jobs in
   `simpleos-build.yml`) and runs `scripts/bootstrap/prepare-simpleos-ci-host.shs`.
2. On the 16 GB runner the Stage 2 matrix plans one worker ("SMALL-HOST MODE: 1 worker").
3. One worker is only allowed on the small-host single-unit route, and
   `bootstrap_phase_c_small_host_single_unit_active` (`phase-c-backend-commands.shs:221`) turns that
   route off when the variable is 1. `lib/tree-rss-policy.shs` has the same condition.
4. Both tool builds are refused before compiling anything:

```
phase C compiler_cli_build: one build thread cannot run the file -> obj per-file pool (needs >= 2 workers)
result=FAIL|status=rss-policy-refused
```

The variable cannot take effect in those rows anyway: they start from `env -i`, and
`bootstrap_phase_c_tool_row_environment_keys` does not forward it.

## Confirmed and inferred

- **Confirmed:** the messages above, from the artifacts of run 50791697570 (`simpleos-build.yml`, same
  commit), and a local replay of the predicate with that run's cap: `1` refused, `0` and unset active.
- **Inferred:** that run 50893076788 failed for this reason. Same commit, script, variable, step and
  status, but `platform-wide-rc.yml` uploads no bootstrap logs on failure.
- **Unknown:** whether the matrix fits in 16 GB, and within the 180-minute job, on the single-unit route.

## Options

`test/01_unit/scripts/bootstrap_phase_c_small_host_single_unit_test.shs:150` lists this variable among
the settings that must not select the single-unit route, so the predicate should stay as it is. That
test is itself red and never reaches that case, see
`phase_c_small_host_test_expects_removed_phased_fallback_2026-12-22`. Narrow where the variable applies
instead:

1. In `bootstrap-phase-verification.shs`, unset it for the Stage 2 matrix. Narrowest: Stage 2
   production, the sanity probes and Stage 3 keep the current setting.
2. In `prepare-simpleos-ci-host.shs`, set it only for the Stage 3/4 resume calls. This also changes the
   sanity probes that run inside the first call.

Either needs one CI run to prove it, because the matrix would then start real one-worker builds instead
of being refused. `platform-wide-rc.yml` should also upload the bootstrap logs on failure, as
`simpleos-build.yml` does.

Related one-worker records: `phase2_windows_one_thread_plan_cannot_run_file_obj_2026-12-16` and
`phase2_one_thread_mir_admission_frontend_share_2026-12-15`.

## 2026-12-22 Fix Applied (Kept `open` Pending 16 GB CI Verification)

- `scripts/bootstrap/bootstrap-phase-verification.shs`: `unset SIMPLE_BOOTSTRAP_WHOLE_PROGRAM` inside `if [ "$phase" = stage2 ]` (Stage 2 production, sanity probes, Stage 3, and Stage 4 retain caller env; protected `scripts/bootstrap/bootstrap-from-scratch.sh` is left untouched).
- `scripts/bootstrap/admit-built-stage2-compiler-tests.shs`: `unset SIMPLE_BOOTSTRAP_WHOLE_PROGRAM` inside `admit_plan_build()` right before `bootstrap_tree_rss_whole_build_export`.
- `scripts/bootstrap/phase-c-backend-commands.shs` and `scripts/bootstrap/lib/tree-rss-policy.shs` predicates left untouched so `bootstrap_phase_c_small_host_single_unit_test.shs` continues to enforce rejection when callers set `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`.
- `.github/workflows/platform-wide-rc.yml`: added `id: pure_simple_bootstrap` to `"Build and deploy admitted pure-Simple host CLI"` and added `"Upload pure-Simple bootstrap failure logs"` (`uses: actions/upload-artifact@v6`, mirroring `.github/workflows/simpleos-build.yml`).
- Added unit test `test/01_unit/scripts/bootstrap_stage2_matrix_whole_program_test.shs`.
- Status remains `open` until a real 16 GB CI run proves the Stage 2 matrix passes on the small-host single-unit route.

## 2026-12-23 Verification Audit (Moved to `VERIFICATION PENDING`)

- Audited on `release/1.0.0` @ `7853f62ac3e`: the fix from `bba787ad3f7` is intact with no remaining `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` refusal path in Stage 2 verification, while direct caller refusal guards in `scripts/bootstrap/phase-c-backend-commands.shs` and `scripts/bootstrap/lib/tree-rss-policy.shs` remain unchanged.
- Prior CI runs `51093250447`, `51143730523`, and `51182956742` all passed the policy check and launched both tool builds (later failing for unrelated memory/typecheck/default-arg issues; the default-arg repair landed in `39fa8fd26e7`).
- Local shell verification passed: `bootstrap_stage2_matrix_whole_program_test.shs`, `bootstrap_phase_c_small_host_single_unit_test.shs`, `posix-verification-file-worker-policy-test.shs`, `stage2-slim-cgroup-test.shs`, `stage2-slim-owner-callers-test.shs`, `sh -n` on all 6 bootstrap scripts, and `check-shs-host-constructs.shs` (2763 checked, 0 regressed).
- Status updated to `verification_pending` until a full 16 GB `simpleos-build` CI run completes PASS on a commit containing `39fa8fd26e7` (run `51334656986` pending, `51332140024` queued at audit time).
