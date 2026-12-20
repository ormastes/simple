# SCV spec fixtures allocate temp dirs in cwd() and leak on failure

Date: 2026-12-19
Status: CLOSED (P3)

## Summary

SCV git-blob, settlement-queue, paged-settlement, receipt-index, git-candidate,
and filebuffer specs/fixtures allocated `scv-*` temporary directories directly
in `cwd()` and only cleaned them up at the end of a passing `it` block.

## Fix

- Updated `test/fixtures/scv/db_git_blob_fixture.spl`,
  `test/fixtures/scv/db_settlement_queue_fixture.spl`,
  `test/fixtures/scv/db_paged_settlement_fixture.spl`,
  `test/fixtures/scv/db_causality_fixture.spl`,
  `test/02_integration/app/scv_db_receipt_index_git_it_spec.spl`,
  `test/02_integration/app/scv_db_git_candidate_it_spec.spl`,
  `test/02_integration/app/scv_db_settlement_queue_it_spec.spl`, and
  `test/02_integration/app/scv_filebuffer_status_spec.spl` to allocate under
  gitignored `build/test-artifacts/scv-tmp` and clean up tracked temp roots via
  `after_each` (including `scv_db_git_blob_it_spec.spl`,
  `scv_db_paged_settlement_it_spec.spl`, and
  `scv_db_paged_settlement_boundary_it_spec.spl`).

## Verification (`SEED_TIP --mode=interpreter`)

- `test/02_integration/app/scv_db_git_candidate_it_spec.spl`: 7/7 PASS
- `test/02_integration/app/scv_filebuffer_status_spec.spl`: 4/4 PASS
- `test/02_integration/app/scv_db_receipt_index_git_it_spec.spl`: 8/10 executed (2 pre-existing git failures), 0 leftover temp dirs in `build/test-artifacts/scv-tmp` or `cwd()`
- `test/02_integration/app/scv_db_git_blob_it_spec.spl`: 3/7 passed (4 failed on git 2.43.0 `--no-lazy-fetch`), 0 leftover temp dirs
- `test/02_integration/app/scv_db_paged_settlement_it_spec.spl`: 1/6 passed (5 failed on git 2.43.0 `--no-lazy-fetch`), 0 leftover temp dirs
- Repo root check: `NONE_LEAKED_IN_CWD`
