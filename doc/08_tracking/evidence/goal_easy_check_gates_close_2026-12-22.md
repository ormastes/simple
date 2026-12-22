# Goal Easy Lane 9 — `check_gates_remaining_red_2026-09-02` Closure Evidence (2026-12-22)

- **Branch:** `work/goal-easy-check-gates-close-20261222`
- **Measured base commit:** `66bb007949a00fe3fe0f319fdeaf0973cbd8485a` (`origin/release/1.0.0`)
- **Host:** Windows x86_64 (`C:\dev\wt-goal-easy-sffi-gates`, MSYS2 `C:\msys64\usr\bin\sh.exe`)
- **Seed binary (targeted specs only; no heavy build run):** `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe` (sha256 `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, dated `2026-12-10`)
- **Bug:** `check_gates_remaining_red_2026-09-02`
- **Verdict:** **CLOSED (`fixed`)** — all 6 required static check gates and the bodyless-block-header parity reproducer spec PASS on `66bb007949a00fe3fe0f319fdeaf0973cbd8485a`; the newly added prevention contract spec (`test/01_unit/check/check_gates_remaining_red_prevention_spec.spl`) PASS (4/4) on the PR working tree atop `66bb007949a00fe3fe0f319fdeaf0973cbd8485a` (not on `66bb007949a00fe3fe0f319fdeaf0973cbd8485a` itself).

## 1. Static Check Gates (6 / 6 PASS)

| # | Gate | Exit | Verdict |
|---|---|---|---|
| 1 | `sh scripts/check/check-rules-sdl.shs --group quick` | 0 | `PASS — 10 gates checked, 0 shrank, 0 skipped (ref HEAD, group quick)` |
| 2 | `sh scripts/check/check-core-lib-purity.shs` | 0 | `PASS — 1842 file(s) scanned, 0 new, 0 stale` (`selftest: 8 fixture(s) OK`) |
| 3 | `sh scripts/check/check-interpreter-extern-registry-gap.shs` | 0 | `check-interpreter-extern-registry-gap: PASS — 282 symbol(s) checked, 0 new, 0 stale` (`10` selftests OK) |
| 4 | `sh scripts/check/check-type-walk-constructor-parity.shs` | 0 | `PASS — 14 constructor(s) checked, 0 unprojected and unallowlisted` |
| 5 | `sh scripts/check/check-seed-extern-registry.shs` | 0 | `PASS — 2850 extern(s) checked (282 compiler + 2568 lib), 0 new, 0 stale (baselined: 38 compiler + 418 lib)` (`selftest: 7 fixture(s) OK`) |
| 6 | `sh scripts/check/check-sffi-v2-authority.shs` (`timeout 600`) | 0 | `sffi-v2-authority: PASS — all 40 guard(s) passed` (`selftest 5 fixtures, ok`, elapsed 5m39s) |

## 2. Reproducer & Prevention Specs

| Role | Path | Exit | Verdict |
|---|---|---|---|
| Reproducer (`66bb007949a00fe3fe0f319fdeaf0973cbd8485a`) | `test/01_unit/compiler/parser/parser_bodyless_block_header_parity_spec.spl` | 0 | `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` |
| Prevention (PR working tree atop `66bb007949a00fe3fe0f319fdeaf0973cbd8485a`) | `test/01_unit/check/check_gates_remaining_red_prevention_spec.spl` | 0 | `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` |

## 3. Acceptance Criteria Coverage

1. `bodyless_parser_unit_spec` (`route_ref=unit_gates` -> `stage=unit`, `one_eligible`): PASS — `rcpt_goal_easy_l9_bodyless_unit_20261222` (`windows_x86_64`, 4/4 on `66bb007949a00fe3fe0f319fdeaf0973cbd8485a`) plus prior `p15_w5b_linux_aarch64_bodyless_unit` (4/4) and `rcpt_goal_easy_externs_bodyless_unit_20261222` (4/4).
2. `static_check_gates_linux` (`route_ref=unit_gates` -> `stage=unit`, `all_required_routes`): PASS — `rcpt_goal_easy_l9_static_gates_20261222` (all 6/6 static gates on `66bb007949a00fe3fe0f319fdeaf0973cbd8485a`, `windows_x86_64` MSYS2 `sh`, including `check-sffi-v2-authority.shs` 40/40 and `check-seed-extern-registry.shs` 2850/2850) plus prior `linux_aarch64` receipts `p15_w5b_linux_aarch64_static_gates_ok` (5/5) and `p15_extern_fix_linux_aarch64_seed_extern_pass` (2801/2801).
3. `bodyless_live_cli_parity` (`route_ref=tip-stage4-full-cli` -> `stage=stage4`, `all_required_routes`): PASS — existing `rcpt_p4b_bodyless_p4_20261218` (`linux_aarch64`, `native`, `llvm`, `stage4`, 8/8, 0 divergent, `f7bbffe2a51c937170c9ffa8ba303a12a28a675d`).

Note: The Dec 22 6/6 static-gate receipt is `windows_x86_64` (`allowed_common_global` under `applicability=common`) while prior `linux_aarch64` receipts predate Dec 22 fixes (`68da09f13d4`, `4f4deb40c54`), so Linux re-verification remains an independent release-qualification gate per §9.

Note: `test/01_unit/check/check_gates_remaining_red_prevention_spec.spl` is referenced via `close_evidence` and this evidence report rather than as a `bug_acceptance_receipts` row against `static_check_gates_linux`, because it was newly added in this PR and ran on the PR working tree atop `66bb007949a00fe3fe0f319fdeaf0973cbd8485a` (not on `66bb007949a00fe3fe0f319fdeaf0973cbd8485a` itself).

## 4. Note on Local Seed Caveat

No heavy compiler build or `cargo build --release` was run in this lane (`W2-2` owns the sole heavy compile slot). The static checks evaluate repository sources directly via MSYS2 `sh` and do not depend on the `2026-12-10` seed binary. Both `_spec.spl` unit specs executed cleanly with 4/4 PASS and no stale-seed failures.
