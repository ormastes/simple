# Wave 5F-10a: Shell bug-close gate parity with tracking_policy_v2.spl

- **Bug:** `bug_close_gates_accept_rows_the_tracking_policy_refuses_2026-12-24`
- **Base commit:** `73b97df77aea4ad7b4cb7fc7fd1cafdd660c1623`
- **Host:** `linux_x86_64`
- **Seed SHA-256:** `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`

## Summary of Changes

1. **Changed-row taxonomy enforcement (`scripts/check/check-bug-close-evidence.shs`):**
   - Collects all modified/added shard IDs in the checked git range (`git diff --name-only --diff-filter=d`) plus changed monolith rows, and validates every `bug_classification.component_id` and `bug_affected_components.component_id` against the 18-family canonical taxonomy regardless of bug status (`open`, `verification_pending`, `fixed`, `closed`).
2. **Full `tracking_policy_v2.spl` close-policy parity in pure POSIX `sh` + `awk`:**
   - Active `bug_blockers` rows block non-fix-exempt closure (`verification_pending`).
   - Scoped applicability (`applicability != common && != unknown && != not_applicable`) requires at least one valid non-empty, non-`unknown`, non-`*` selector in `bug_scope_selectors`, with canonical selector dimensions and value normalization matching `tracking_taxonomy.spl`.
   - Every `bug_acceptance` criterion (and every required selector group under `all_required_routes` or `multi_platform` + `one_eligible`) requires at least one valid `result=pass` receipt matching its selector group on platform (`host_os`/`target_os`/`host_arch`/`target_arch` vs `environment_id`) and route (`execution`/`backend`/`stage` vs `execution_mode`/`backend`/`stage`), matching `_tpol_receipt_matches_group` and `tracking_policy_evaluate_acceptance_with_blockers`.
3. **Pre-existing non-taxonomy shard normalization (27 shards, 0 remaining across `doc/08_tracking/bug/db/*.sdn`):**
   - Normalized all 27 non-canonical `bug_classification.component_id` values (`mir` -> `compiler.mir`, `compiler_hir` -> `compiler.hir`, `compiler_frontend` -> `compiler.frontend`, `frontend` -> `compiler.frontend`, `backend` -> `compiler.backend`, `type_infer` -> `compiler.types`, `app.lsp` -> `developer_tools.lsp`, `ui` -> `app_lib.ui`, `lib.spec` -> `testing.sspec`, `lib.nogc_async_mut.quic` -> `core_lib.quic`, `compiler_seed`/`compiler_rust`/`seed.runtime`/`seed.parser` -> `compiler.seed`, `bootstrap.stage2.seed`/`bootstrap.stage2.compiler_tests` -> `toolchain.bootstrap_seed`, `bootstrap.ci` -> `infrastructure.ci`) and resealed each shard with a single `.csm`.
4. **Discriminating specs & selftest:**
   - Extended `scripts/check/check-bug-close-evidence.shs --selftest` from 38 to 49 fixtures (49/49 PASS).
   - Added `test/01_unit/check/bug_close_gates_policy_parity_repro_spec.spl` (4/4 PASS on seed interpreter).
   - Added `test/01_unit/check/bug_close_gates_policy_parity_prevention_spec.spl` (2/2 PASS on seed interpreter).

## Verification Commands & Results

- `sh scripts/check/check-bug-close-evidence.shs --selftest`: `selftest ok (49 fixtures)`
- `sh scripts/check/check-shs-host-constructs.shs`: `PASS — 2789 script(s) checked, 563 baselined file(s), 0 regressed`
- `test/01_unit/check/bug_close_gates_policy_parity_repro_spec.spl`: `executed=4 passed=4 failed=0`
- `test/01_unit/check/bug_close_gates_policy_parity_prevention_spec.spl`: `executed=2 passed=2 failed=0`
- Historical scan `origin/release/1.0.0~30..origin/release/1.0.0`: 5/5 real closed transitions PASS (0 false positives); caught the 2 pre-existing non-taxonomy open/vp shards (`mir`, `bootstrap.stage2.seed`) normalized in this commit.
