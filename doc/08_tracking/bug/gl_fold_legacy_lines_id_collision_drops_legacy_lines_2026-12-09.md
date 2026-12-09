# gl_fold_legacy_lines id collision silently drops legacy lines (2026-12-09)

Status: FIXED in `31884565845` (PR #15545, follow-up to #15537).

## Defect
`src/lib/nogc_sync_mut/enterprise_gl/gl.spl:164-171` (as merged by #15537):
`have = gl_entry_lines_of(store, tenant_id, entry_id).len()` counted EVERY
journal row under the entry id, including operational rows (`order_id` is
shared by goods_sale/restaurant postings), and `if seen >= have:` skipped the
first `have` legacy lines without comparing their content. The docstring
(`:110-111`) claimed such a collision fails verification; it did not.

## Scenario
Tenant has operational order `order-1` (2 balanced journal rows) and a legacy
manual entry `order-1` in `gl_lines` (2 balanced lines). `gl_setup`: nothing
copied, count 2 == 2, balance ok, `gl_004_fold_gl_lines` recorded, `gl_lines`
dropped — the manual entry is lost. Same shape when a resumed fold's journal
prefix differs from the legacy prefix: the tail is appended and the mismatched
first line is lost.

## Fix
Each journal row skipped as an already-copied prefix must equal the matching
legacy line (account, side, amount; tenant via `gl_entry_lines_of`). Any
mismatch rolls back and returns false: no copy, no marker, no drop. Docstring
corrected.

## Specs (`test/01_unit/lib/nogc_sync_mut/enterprise_gl_journal_owner_spec.spl`)
- Reproduction — `# @req REQ-WP16-011` "refuses a legacy fold whose entry id
  collides with an operational order and keeps gl_lines".
- Generalization — `# @req REQ-WP16-011` "refuses a resumed legacy fold whose
  journal prefix differs from the legacy lines".

Verdicts (seed `src/compiler_rust/target/bootstrap/simple run`):
- before fix: `outcome=ERROR executed=12 passed=10 failed=2` (both scenarios
  `assert_false failed: got true`)
- after fix: `outcome=OK executed=12 passed=12 failed=0` (REQ-WP16-009/010 green)
