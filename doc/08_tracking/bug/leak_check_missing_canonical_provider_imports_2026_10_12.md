# leak_check_missing_canonical_provider_imports_2026_10_12

- Bug ID: `leak_check_missing_canonical_provider_imports_2026_10_12`
- Status: fix-implemented-verification-pending
- Priority: P1
- Canonical record: [doc/08_tracking/bug/bug_db.sdn](bug_db.sdn), line 3206 at `704ea4d97cae11ca116d2f09feb12f94ba526bd6`.
- Recorded source: [src/compiler/90.tools/leak_check/main.spl](../../../src/compiler/90.tools/leak_check/main.spl), historical line 19.
- Cited test: [test/01_unit/compiler/hir/leak_check_source_hir_spec.spl](../../../test/01_unit/compiler/hir/leak_check_source_hir_spec.spl).

This note indexes the existing record and retains its recorded lifecycle.

## 2026-12-19 Verification Check (`rel100-p1vp-V4`, `linux_aarch64`, `84a3d6579e0`)

- **Verdict:** `verification_pending` (held).
- **`SEED_TIP` (`59dced1d2b11`) `--mode=interpreter`:**
  - `test/01_unit/compiler/hir/leak_check_import_hygiene_spec.spl`: `3 total, 3 passed, 0 failed` (`157.8s`).
  - `test/01_unit/compiler/hir/leak_check_source_hir_closure_bound_spec.spl`: `2 total, 2 passed, 0 failed` (`11.7s`).
  - `test/01_unit/compiler/hir/leak_check_source_hir_spec.spl`: `TIMEOUT` at `300s` (`UNVERIFIED: child-timeout budget_ms=300000`).
- **Blocker:** `leak_check_source_hir_spec.spl` (six-consumer HIR regression) times out under the interpreter and requires compiled/native execution.

## 2026-12-22 Verification Check (`wave-s1`, `linux_aarch64`, `6bb73de6ffc`)

- **Verdict:** `verification_pending` (held).
- **Rebuilt bootstrap seed (`12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2`) interpreter:**
  - `test/01_unit/compiler/hir/leak_check_import_hygiene_spec.spl`: `3 total, 3 passed, 0 failed` (`Duration: 85551ms`, wall `86996ms`, `rc=0`).
  - `test/01_unit/compiler/hir/leak_check_source_hir_closure_bound_spec.spl`: `2 total, 2 passed, 0 failed` (`Duration: 3387ms`, wall `4167ms`, `rc=0`).
  - `test/01_unit/compiler/hir/leak_check_source_hir_spec.spl`: `TIMEOUT` at `60s` (`rc=124`, wall `60020ms`).
- **Policy dry-run:** `tracking close bug leak_check_missing_canonical_provider_imports_2026_10_12 --db doc/08_tracking/bug/db/leak_check_missing_canonical_provider_imports_2026_10_12.sdn --dry-run` returns `verdict: refused_wrong_route` (`missing_criteria: crit_hygiene, crit_closure_bound, crit_source_hir, blocker:blk_leak_check_hir_timeout`).
- **Blocker:** `blk_leak_check_hir_timeout` remains active — full six-consumer HIR regression still times out under the seed interpreter and requires compiled/native execution.
