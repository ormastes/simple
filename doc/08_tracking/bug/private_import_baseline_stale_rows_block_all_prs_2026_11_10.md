# Stale private-import baseline rows blocked release PRs

- **status:** wait-verify

The shell regression passed. Formal closure still requires separate executable
reproducer and prevention specs.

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
