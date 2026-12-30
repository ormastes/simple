# Goal Windows Lane B Local Verification Evidence (2026-12-21)

- **Date:** 2026-12-21
- **Environment:** `windows_x86_64` (DESKTOP-VMF96U6)
- **Worktree:** `C:\dev\wt-goal-win-lane-b` (`work/goal-win-lane-b-20261221`)
- **Source SHA executed:** `92577134e0c` (rebased onto `origin/release/1.0.0` `564364b0f376f21a9ef49783076782b1ef36bc0c` for landing)
- **Seed binary:** `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`
- **Seed SHA-256:** `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`
- **Execution mode:** `interpreter` (`SIMPLE_LIB=C:/dev/wt-goal-win-lane-b/src`) / host shell (`C:\dev\tool\Git\bin\bash.exe`)

## Verified Results

| TODO | Check / Spec | Result | Executed | Notes |
|---|---|---|---|---|
| `#344` | `test/01_unit/compiler/parser/collection_algorithm_attribute_spec.spl` | PASS | 33/33 | Transitioned `open` -> `blocked` on cross-platform `todo:341` (`item07_containers_spec.spl` 7 `NOT_IMPLEMENTED` bodies) |
| `#344` | `test/01_unit/compiler/mir_opt/collection_plan_selection_spec.spl` | PASS | 31/31 | Unit contract green |
| `#783` | `test/01_unit/app/release/windows_package_artifacts_spec.spl` | PASS | 7/7 | Remains `open` awaiting Windows CI dry-run (`crit_783_win_ci_release_promotion`) |
| `#783` | `test/01_unit/app/release/windows_local_artifacts_spec.spl` | PASS | 6/6 | Unit contract green |
| `#783` | `test/02_integration/app/release/windows_local_artifacts_it_spec.spl` | PASS | 6/6 | Local integration green |
| `#1350` | `test/01_unit/scripts/materialize_symlinks_windows_real_checkout_test.shs` | PASS | 1/1 | Remains `open` awaiting GH Actions `windows-build.yml` run `50768634605` `private-windows-gitlink` artifact inspection |
| `#1350` | `test/01_unit/scripts/private_windows_gitlink_repro_spec.spl` | PASS | 1/1 | Reproducer green |
| `#1350` | `test/01_unit/scripts/private_windows_gitlink_prevention_spec.spl` | PASS | 2/2 | Prevention green |
| `#998` | `test/01_unit/app/cli/native_build_hir_warmup_outcome_spec.spl` | PASS | 34/34 | Remains `open` pending `W2-2` + CI evidence for `superseded` closure |
| `#1136` | `scripts/check/check-bootstrap-stage2-sanity-environment.shs` | PASS | 15/15 | 4 production-boundary + 11 rejected reserve cases; remains `open` pending `W2-2` + CI evidence for `superseded` closure |
| `#1506` | `test/01_unit/compiler/backend/windows_stage4_compiler_backfill_reproducer_spec.spl` | PASS | 3/3 | Remains `verification_pending` awaiting manifest-only COFF producer + Stage-4 self-link |
| `#1506` | `test/01_unit/compiler/backend/windows_stage4_compiler_backfill_prevention_spec.spl` | PASS | 1/1 | Ran with `C:\dev\tool\llvm-mingw-20260908-ucrt-x86_64\bin` on `PATH` |
| `#1506` | `scripts/check/phase4-windows-backfill-probe.shs` | PASS | `probe_exit: 0` | Raw `libsimple_compiler_backfill.a` (`17,975,932` B, SHA-256 `c38ce8b847b673a36a4a56287efc6f144e6792ea992f3cecedf3737956f9deea`): `archive_members=353`, `classic_coff=352`, `bigobj=0`, `short_import=1`, `other=0`, `defined_provider_lines=8789`, `79` exact manifest `rt_cranelift_*`/`spl_cranelift_*` symbols, `8` `.tls$$*` sections, `0` `.CRT$X*` forbidden constructor/destructor sections |

## Policy Decisions Recorded

- **TODO `#344`:** Moved from `open` to `blocked` on `todo:341` (`blk_344_upstream_todo341`) per user approval while keeping campaign scope strictly Windows-only.
- **TODOs `#783`, `#1350`, `#998`, `#1136`:** Remain `open` with fresh `2026-12-21` Windows local receipts until their respective CI / `W2-2` gates complete.
- **TODO `#1506`:** Remains `verification_pending` with fresh `2026-12-21` Windows local receipts and raw backfill probe evidence until the manifest-only COFF producer lands and Wave 2 Group F completes a Windows Stage-4 self-link.
