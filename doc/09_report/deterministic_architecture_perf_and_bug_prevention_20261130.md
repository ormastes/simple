# Deterministic Architecture — Normal-Build Performance Isolation & Bug-DB Prevention Report

**Date:** 2026-11-30  
**Branch:** `release/1.0.0`  
**Host:** `aarch64` Linux (`spark-f0ce`)  
**Runner:** `/home/yoon/dev/simple/bin/simple` (`Simple Language v1.0.0-rc.1`)

## 1. Normal-Build Performance Isolation (Measured)

All 10 Bug-DB deterministic AI defect prevention rules (`DET001`–`DET010`) and C2–C4 checks are strictly routed to `Medium` / `High` tiers in `src/compiler/90.tools/lint/_LintMain/rule_cost_tier.spl` and `src/compiler/00.common/verification_cost.spl`:

- **`NormalBuild` (`simple lint --fast` / `simple lint --quick` / `CompileOptions.default()`):**
  - `analysis_profile_text = "fast"`, `runtime_invariants_mode = "fast"`.
  - Live ledger (`deterministic_ai_rules_spec.spl`): `lint_rule_invocation_count_v1("det_arch_boundary_bleed") == 0`, `lint_rule_cost_skip_count_v1("det_arch_boundary_bleed") > 0`, `lint_rule_invocation_count_v1("det_duplicate_symbol_or_private_import") == 0`.
  - Live CLI (`simple lint --fast`): executed **39 of 109** Low rules, skipped **70 Medium/High rules** (`0` exempted, `0` unsupported).
  - Measured 8-file corpus wall-clock across 3 runs:
    - `simple lint --fast`: `[16137.5, 18181.0, 16856.4]` ms (**median 16,856.4 ms**, exit 0)
    - `simple lint --quick`: `[17319.9, 15841.3, 17452.8]` ms (**median 17,319.9 ms**, exit 0)
- **Analytic / Diagnostic Config (`simple lint --analytic`, `simple build --analytic`, `simple build --diagnostic`):**
  - Measured 8-file corpus wall-clock across 3 runs:
    - `simple lint --analytic`: `[24564.8, 20796.6, 20318.9]` ms (**median 20,796.6 ms**, exit 0)
  - Live CLI (`simple lint --analytic src/compiler/00.common/verification_cost.spl`): `lint completeness: pass`, `Lint passed: all files clean`.
  - Deep analysis (~23.4% extra wall time on the 8-file corpus) is strictly isolated to `--analytic` / `--diagnostic` / default `simple lint` / `simple verify` and never runs on normal/fast builds.
- **Frontend & Domain Isolation (`FE-03`, `ARCH-BE-001`):**
  - `grep -rn "plugins\.backend_" src/compiler/10.frontend/`: **0** concrete provider imports in frontend.
  - `BlockRegistry.default()` projected to `SessionBlockCatalog` reports `has_active_domains() == false` (0 domain allocations, 0 provider loads).

## 2. Bug-DB P0/P1/P2 & Repeated P3 Prevention Applied

Full audit in `doc/01_research/local/deterministic_architecture_bug_db_prevention.md`:
- **3,146 unique bugs audited** across `doc/08_tracking/bug/bug_db.sdn` + `doc/08_tracking/bug/db/*.sdn`.
- **783 / 1,953 P0–P2 (+Important) bugs (40.1%, including 39 / 42 P0 = 92.9%)** across 11 root-cause classes and **397 / 1,193 P3 bugs (33.3%)** across 14 repeated families mapped to concrete deterministic enforcement:
  - `DET001`–`DET010` (`src/compiler/35.semantics/lint/deterministic_ai_rules.spl`) under `Medium`/`High` tiers
  - `run-trusted-base-gate.shs` + `required-gates.yml` closing BASE-manifest vs HEAD-checker CI trust gap (`TRUST-01`)
  - `strict_coverage.spl` (`ARCH-01..04`, `ARCH-BE-001/002`, `ARCH-OS-001`, `ARCH-HAL-001`)
  - `target_preflight.spl` (`E-DOM-021`, `E-EXT-001`, `E-ABI-001`, `BE-01..03`)
  - `spec/tla/{BuildRunner,BuildRunnerProd,ProviderLoader,FileLockProtocol}.tla` + `plugins/backend_tla`
  - `runtime_invariants.spl` (`INV-01..08`: full scans diagnostic-only, atomic `O(k)` delta, mandatory auth always active)

## 3. Verification Summary

- PR #12993: Consolidated architecture doc (`doc/04_architecture/infra/deterministic_architecture_for_ai_development.md`) + Appendix A `BuildRunner.{tla,cfg}` SHA-256 exact match.
- PR #13000: Bug DB research + M1 specs (`session_catalog_spec` 3/3, `strict_coverage_spec` 4/4, `scoped_verification_spec` 4/4, `evidence_receipt_spec` 12/12, `trusted_base_checker_test.shs` PASS).
- PR #13004: M2 + M3 + `DET001`–`DET010` (`target_preflight_spec` 3/3, `verification_cost_spec` 2/2, `deterministic_ai_rules_spec` 2/2, `lint_preexec_cost_admission_spec` 8/8).
- PR 4 (M4–M8): `verify_dsl_and_ir_spec` 3/3, `tla_backend_spec` 3/3, `verify_dsl_bridge_spec` 2/2, `runtime_invariants_spec` 3/3, `stile_domain_spec` 2/2, `deterministic_architecture_spec` 3/3, `verify_cli_option_validation_contract_check.spl` PASS.

## 4. Live TLA+ / TLC Verification (2026-11-30)

- **Installed toolchain:** `/home/yoon/.local/share/tla/tla2tools.jar` (`tlaplus/tlaplus` `v1.7.4`, TLC `2.19`, SHA-256 `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88` matching `tla_manifest_v174_pinned()`) + `/home/yoon/.local/bin/tlc`, running on `/usr/bin/java` (`OpenJDK 1.8.0_502`).
- **Flag probe:** `-dumpTrace json` rejected by TLC `2.19` with exit `1` (`Error: unrecognized option: -dumpTrace`), matching `tla_manifest_v174_pinned()`.
- **Bounded finite-state model checks (`SANY` + `TLC -tool -workers 1`):**

| Model | SANY / TLC Exit | Generated States | Distinct States | Depth | Result |
|---|---:|---:|---:|---:|---|
| `BuildRunner.tla` / `.cfg` | `0` / `0` | 82 | 36 | 7 | All invariants + `Completion` pass (fp collision `9.0E-17`) |
| `BuildRunnerProd.tla` / `.cfg` | `0` / `0` | 7,513 | 1,648 | 14 | All 5 invariants (`MonotonicBatchPass`, `NoEvictActiveSessionEntries`, ...) + `Completion` pass (`5.2E-13`) |
| `ProviderLoader.tla` / `.cfg` (`MaxHandles = 2`) | `0` / `0` | 222 | 42 | 8 | `NoUnloadInUse`, `ActiveNotUnloaded`, `ActiveAbiValid` pass (`4.1E-16`) |
| `FileLockProtocol.tla` / `.cfg` | `0` / `0` | 1,266 | 369 | 11 | `MutualExclusion`, `NoStaleRelease`, `ReclaimGuardSafety` pass (`1.8E-14`) |
| `bad_ready` negative control (`/tmp/tlc-neg-test`) | `0` / `12` | 18 | 18 | 3 | Expected `Invariant NoInvalidPublication is violated` counterexample |
