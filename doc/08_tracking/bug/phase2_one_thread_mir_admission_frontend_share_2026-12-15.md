# One-build-thread Phase 2 refuses every MIR shard row (2026-12-15)

Status: fix-implemented-verification-pending. Row: `doc/08_tracking/bug/db/phase2_one_thread_mir_admission_frontend_share_2026-12-15.sdn`.

## Symptom
`scripts/bootstrap/phase2.shs --mingw` with `BOOTSTRAP_VERIFY_BUILD_THREADS=1` -- the remedy
`tree-rss-policy.shs` prints in its refusal -- failed `compiler_cli_build` and `test_runner_build`:

```
[shard] threads=0 (requested 1, ..., tree budget=3000000 kB (declared 3000000 kB, ...), worker budget=27262976 kB, parent peak=1117200 kB)
[mir-shard] memory budget cannot fit a MIR worker alongside the coordinator
```
Enforced tree cap was 32505856 KiB.

## Root cause
1. `phase-c-backend-commands.shs`: threads=1 -> `SIMPLE_FILE_WORKERS=0` (two-pass route).
2. `product-frontend-policy.shs` (Windows, not per-file): share pinned at 3000000 KiB, exported as `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB`.
3. The row owner sets `SIMPLE_MIR_SHARDING=1`; the compiler's MIR pool admits against the same declared tree budget
   (`shard_tree_budget_kb_for` keeps the smaller of declared and cap) -> 3000000 - 1117200 < one MIR worker -> 0 -> refusal.

## Fix (two parts)
1. Compiler: `shard_threads_guarded_floor_v1` admits the one requested worker under an enforcing guard when coordinator + estimate fit the cap (the 60/40 reserve alone gave 0 inside a 31 GiB cap).
2. Shell:
`bootstrap_phase_c_run_tool_build` scopes the tree budget to the enforced cap (or a stricter inherited budget) for
the row on the non-fanout two-pass MIR route only. `--threads 1` still bounds frontend pools to one worker. Compiler
admission is unchanged and still refuses when one worker does not fit.

## Reopened 2026-12-16
PR #17594 was not effective: `run_matrix_task` (bootstrap-phase-verification.shs) re-applies the frontend policy inside the row, and the product policy only keeps an inherited budget smaller than the 3000000 KiB share, so the lifted cap was reset. Fix: a row-scoped `BOOTSTRAP_PHASE_C_TWO_PASS_MIR_TREE_BUDGET_KIB` that `bootstrap_phase_c_apply_frontend_policy` substitutes under the same route predicate. The test now replays the in-row call (red on 9ada414eaddb).

## Evidence
`sh scripts/bootstrap/tests/phase-c-two-pass-mir-tree-budget-test.shs` -- red before (3000000 KiB, 0 workers), green after.

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `phase-c-two-pass-mir-tree-budget-test.shs` PASS and `tree-rss-policy.shs --selftest` (134/134 PASS). Remains `verification_pending` awaiting live Windows Phase 2 `--mingw` 1-thread run.
