# Private Import Baseline Stale Rows Closure Evidence (2026-12-22)

- **Bug ID:** `private_import_baseline_stale_rows_block_all_prs_2026_11_10`
- **Lane / Session:** `goal-easy-pib-lane2` (`windows_x86_64`)
- **Base Commit:** `034a1fc5c2fc5dfdd76c214fff2420c26c526a16` (`origin/release/1.0.0`)
- **Branch:** `work/goal-easy-pib-close-20261222`
- **Status Transition:** `verification_pending` -> `closed` (`disposition=fixed`, `bug_closure=fixed, closed, 2026-12-22`)
- **Blocker Removed:** `blk_cu015_two_spl_specs_shell_gate`

## Artifact Digests

| Artifact | SHA-256 |
|---|---|
| `scripts/check/check-private-import-baseline.shs` | `94ea77fcb5ef402117978d56e8834f934d8bf24eaa22cccd60c365f1c8fe1737` |
| `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe` | `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` |

## New CU-015 Specs

1. **Reproducer:** `test/01_unit/scripts/private_import_baseline_stale_rows_repro_spec.spl`
   - Verifies `--range` mode on disposable Git repositories reports `INFO - 1 stale baseline row(s)` and `1 stale (non-blocking)` with exit `0` for both promoted (`pub fn`) and deleted private functions.
   - Verifies `--range` mode still exits `1` with `FAIL`, `baseline gained 1 line(s)`, and `lib/m.spl|leak` when a new baseline row is added.
2. **Prevention:** `test/01_unit/scripts/private_import_baseline_stale_rows_prevention_spec.spl`
   - Verifies `--range --strict-stale` exits `1` with `FAIL`, `1 stale`, and `lib/m.spl|live` on a stale baseline row.
   - Verifies `--prune` exits `0`, prints `1 stale pruned`, drops `lib/m.spl|ghost` while retaining `lib/m.spl|live`, and exits `0` with `0 stale, nothing pruned` on a repeated run.

## Verification Output

### 1. Shell selftest (`rcpt_win_pib_selftest_20261222`)

Command (Git Bash `C:\dev\tool\Git\bin\sh.exe`, `PATH` includes `C:\dev\tool\Git\bin;C:\dev\tool\Git\usr\bin`):

```text
sh scripts/check/check-private-import-baseline.shs --selftest
```

Result (`exit 0`, duration `32s`):

```text
selftest NOTE: dangling-symlink fixture unavailable on this host
PASS - six sparse/index/read/newline controls
PASS - shell raw-index/attribute/symlink/no-mutation controls
PASS - real write-failure/empty-map/newline-index controls
PASS - range fixtures: untouched/empty/bad-endpoint/removal/leak/promotion/deletion/regular/identical-merge(published-ancestor+main/unpublished-side/empty-non-merge/unpublished/local-ref-only/swapped-parents)/sparse/index/executable/symlink/gitlink/missing-blob
PASS - hang guard: tree + range scans finished under timeout
PASS — 4 private-import selftest suite(s) checked, 0 failures
```

### 2. Executable `_spec.spl` runs (`rcpt_win_pib_specs_20261222`)

Command:

```text
C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe test test/01_unit/scripts/private_import_baseline_stale_rows_repro_spec.spl test/01_unit/scripts/private_import_baseline_stale_rows_prevention_spec.spl
```

Result (`exit 0`, interpreter mode on Rust bootstrap seed — no MC/DC evidence collected, real pass/fail executed):

```text
PASS test/01_unit/scripts/private_import_baseline_stale_rows_repro_spec.spl
SPEC FILE VERDICT: test/01_unit/scripts/private_import_baseline_stale_rows_repro_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0
PASS test/01_unit/scripts/private_import_baseline_stale_rows_prevention_spec.spl
SPEC FILE VERDICT: test/01_unit/scripts/private_import_baseline_stale_rows_prevention_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0
Results: 2 total, 2 passed, 0 failed
Requested 2 spec file(s); executed 2.
```

## Prior Preserved Receipts

- `rcpt_f2_b2_selftest_20261221` (`linux_aarch64_gb10`, `pass`, `4`, `source_sha=5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`)
- `rcpt_f2_b2_base_live_20261221` (`linux_aarch64_gb10`, `pass`, `9431`, `source_sha=5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`)

## Closure Decision

With two distinct, existing, passing `_spec.spl` specs (`repro` + `prevention`), fresh Windows `windows_x86_64` selftest and spec receipts, and preserved `linux_aarch64_gb10` receipts, `private_import_baseline_stale_rows_block_all_prs_2026_11_10` satisfies CU-015 and Tracking v2 one-lane common closure policy and is closed as `fixed`.
