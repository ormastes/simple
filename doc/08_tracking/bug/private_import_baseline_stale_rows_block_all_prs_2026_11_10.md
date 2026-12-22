# Stale private-import baseline rows blocked release PRs

Status: CLOSED (P2, fixed, 2026-12-22)

The shell regression and both executable reproducer and prevention `_spec.spl`
specs passed. Formal CU-015 closure is complete.

Paid-down baseline rows caused the push gate to reject release PRs #8201,
#8226, and #8260. PR #8298 landed the fix in
b521715bbce7c680aeead635af5625fe1a1929b2. Range mode reports stale rows
without blocking a push. New rows still fail, and strict mode still rejects
stale rows. The prune command removes stale rows while retaining live ones.

On WSL Linux, the landed script ran from release snapshot
be0ec10409a17cf5f29d15aea3b1b573ed22c8af with fixtures in Linux tmpfs.

    sh scripts/check/check-private-import-baseline.shs --selftest

The command returned 0. It checked declaration promotion and deletion in
real Git ranges, verified that a new baseline row fails, verified strict
stale failure and exact pruning, and passed the sparse checkout, malformed
input, and timeout controls.

Provider-reported token counts are unavailable for this verification.
The comparable BugDB token category is other. The release snapshot has no
structured token receipts for that category, so the average and ratio are
unavailable.

## 2026-12-08 ARM64 Linux verification (A2-V8)

- `sh scripts/check/check-private-import-baseline.shs --selftest`: PASS (`PASS - selftest fixtures ok`, exit 0).
- Status set to `wait-verify`: shell gate script lacks 2 distinct executable `_spec.spl` files for `close_evidence`.

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `sh scripts/check/check-private-import-baseline.shs --selftest`: `PASS — 4 private-import selftest suite(s) checked, 0 failures` (`rc=0`).
- **Reason kept `verification_pending`:** Shell gate script lacks 2 distinct executable `_spec.spl` files for `close_evidence`.

## 2026-12-21 Verification Check (`Wave F2`, `linux_aarch64_gb10`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`.
- `sh scripts/check/check-private-import-baseline.shs --selftest`: `PASS — 4 private-import selftest suite(s) checked, 0 failures` (`rc=0`).
- `sh scripts/check/check-private-import-baseline.shs --range 5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1~1..5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`: `PASS — 2 changed file(s) checked, 0 of 9431 baseline entries affected, 0 added vs 3f33955ae8de62498605ed8e9b7fcef41e186672` (`rc=0`).
- `sh scripts/check/check-private-import-baseline.shs --base 5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`: `PASS — 9431 baseline entries checked, 0 stale, 0 added vs 5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1` (`rc=0`).
- Audited `scripts/check/check-bug-close-evidence.shs`: no shell-test exemption exists; CU-015 requires two distinct existing `_spec.spl` files.
- Evidence report: [doc/08_tracking/evidence/wave_f2_core_seed_vp_2026-12-21.md](../evidence/wave_f2_core_seed_vp_2026-12-21.md).

## 2026-12-22 Closure (`goal-easy-pib-lane2`, `windows_x86_64`)

- **Verdict:** `closed` (`fixed`) on `release/1.0.0` @ `034a1fc5c2fc5dfdd76c214fff2420c26c526a16`.
- Added reproducer spec `test/01_unit/scripts/private_import_baseline_stale_rows_repro_spec.spl` (2/2 PASS, `rc=0`): verifies stale-only promoted/deleted rows print `INFO - 1 stale baseline row(s)` and exit `0` in `--range` mode, while an added baseline row fails (`rc=1`, `FAIL`, `baseline gained 1 line(s)`).
- Added prevention spec `test/01_unit/scripts/private_import_baseline_stale_rows_prevention_spec.spl` (2/2 PASS, `rc=0`): verifies `--strict-stale` fails (`rc=1`, `1 stale`), `--prune` drops stale rows cleanly while retaining live rows (`1 stale pruned`), and a second `--prune` is a clean no-op (`0 stale, nothing pruned`).
- `sh scripts/check/check-private-import-baseline.shs --selftest`: `PASS — 4 private-import selftest suite(s) checked, 0 failures` (`rc=0`, dangling-symlink fixture skipped with note on Windows host).
- Removed `blk_cu015_two_spl_specs_shell_gate` and recorded fresh receipts `rcpt_win_pib_selftest_20261222` and `rcpt_win_pib_specs_20261222`.
- Evidence report: [doc/08_tracking/evidence/goal_easy_pib_2026-12-22.md](../evidence/goal_easy_pib_2026-12-22.md).
