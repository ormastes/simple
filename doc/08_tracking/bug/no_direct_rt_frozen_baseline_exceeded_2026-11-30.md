# no-direct-rt: standalone src/ count exceeds the frozen baseline (owner decision)

Status: OPEN (reopened 2026-12-23 by vpclean-l2: count 6537 over baseline 6290 at bb43da844e1). Earlier: FIXED — reconciled with `bug_db.sdn` (`fixed`) on 2026-12-11; header previously read: OPEN (P3). Filed 2026-11-30 (lane p3-x4). Split out of
`rt_gate_never_existed_on_origin_hook_requires_it_2026-08-18.md`, whose
structural finding (gate not on origin, not run) is resolved.

## Finding

`scripts/check/no_direct_rt_baseline.txt` freezes 6290 forbidden direct `rt_*`
call sites in `src/`. The standalone frozen comparison is RED:

| date | host | command | forbidden_product |
|---|---|---|---|
| 2026-11-27 | Windows | `NO_DIRECT_RT_SELFTEST_CHILD=1 sh scripts/check/check-no-direct-rt.shs --roots src --rev HEAD` | 6967 |
| 2026-11-29 | Linux | same | 6311 |
| 2026-11-30 | Windows | `sh scripts/check/check-no-direct-rt.shs --roots src --rev HEAD --baseline-rev HEAD~1` (this lane left `src/` unchanged, so the count holds for base `60ad9721034`) | 6328 |

The 2026-11-30 Windows count (6328) is close to the 2026-11-29 Linux one, so the
older 6967 was tree drift, not a host difference: `allowed_provider` rose from
6545 to 7285 between those runs, which reclassified sites as allowlisted
providers. The tree is 38 sites over the frozen baseline.

The push row and the extended-CI step both run as a **delta vs the base**
(`--baseline-rev`), so a PR adding no new sites passes. Only the frozen number
drifts.

## Wanted (owner decision)

Choose one:

- pay down the over-baseline sites (top offenders previously named:
  `rt_criticality_validation.spl`, `generated/hir_codec.spl`, `llvm_backend.spl`);
- or regenerate the baseline with `--generate-baseline` after reviewing the diff.

The script forbids a verification lane from rewriting the baseline, so a lane
must not do it.

## Update 2026-12-08 (ARM64 Linux verification)

- Re-verified `NO_DIRECT_RT_SELFTEST_CHILD=1 sh scripts/check/check-no-direct-rt.shs --roots src --rev HEAD`: exit `1`, `forbidden_product=6380` vs frozen baseline `6290` (`scanned_files=21147`, `direct_total=13736`, `allowed_provider=7356`, `extern_declarations=6780`). Status remains `open`.

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `NO_DIRECT_RT_SELFTEST_CHILD=1 sh scripts/check/check-no-direct-rt.shs --roots src --rev HEAD`: `FAIL` (`rc=1`, `forbidden_product=6362` exceeds frozen `6290` baseline; `scanned_files=21600`, `direct_total=13826`, `allowed_provider=7464`, `extern_decls=6826`).
- **Reason kept `verification_pending`:** Forbidden direct `rt_*` count exceeds the frozen `6290` baseline (`6362 > 6290`), and 2 distinct `_spec.spl` close-evidence files are absent.
