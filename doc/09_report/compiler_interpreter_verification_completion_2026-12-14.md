# Simple Compiler and Interpreter — Verification Completion Report (Plan 8)

**Branch:** `release/1.0.0` (`work/plan8-w7-tracker-reconcile-final-receipts-20261214`)  
**Date:** 2026-12-14  
**Scope:** Compiler frontend, HIR, bidirectional types & effects, strict no-GC short-borrow/ownership & call-scoped runtime pinning, MIR & optimizers, interpreter/JIT/cache freshness, P3 LLVM AOT ABI/parity, Lean 4 formal proofs, TLA+ bounded protocol models, and FV2/SPipe traceability.

---

## 1. Executive Summary & Honest Truthfulness Boundaries

Waves `P8-W0` through `P8-W6` landed on `origin/release/1.0.0` via 7 reviewed, gate-checked PRs (`#17185`..`#17248`), with Wave `P8-W7` completing defect/tracker reconciliation, inventory binding, and final verification reporting.

Every producer phase and tool capability is labeled verbatim by actual observed evidence:
- **`P1-seed-interpreter` (`C:\dev\simple\build\plan6-seed-target\release\simple.exe`):** `SHA-256: 4A8C8C2A52FC91711F2C009DA9FB967BEFD1FCE99F2D17189F84AABCD9B89571` — executed unit, integration, system SSpec suites, and interpreter differential baselines.
- **`P3-llvm-aot` (`C:\dev\simple\build\rc-qualified\rc75\simple-stage3-1.0.0-rc.75-windows-x86_64-msvc.exe`):** `SHA-256: 7E957CF7999B891DE91709F8F5B3837059BF17A4894A63A462D470315E20386A` — executed real native compilations (`native-build --backend=llvm`) across strict preflight, frontend/type parity, `--opt-level=none/standard/aggressive`, and C ABI cross-checks against `clang 23.1.2` (`x86_64-pc-windows-msvc`).
- **`P4-artifact-pending` (`rc.71`):** Blocked honestly (`Core commands unavailable: generated CLI surface is stale`); no `P1`/`P3` pass is promoted or mislabeled as `P4`.
- **`Lean 4.30.0` / `Lake 5.0.0` (`x86_64-w64-windows-gnu`, `d024af099ca4bf2c86f649261ebf59565dc8c622`):** Executed live across all 17 registered verification packages (`scripts/check/check-lean-proofs.shs` + `#print axioms` audit + 4 sabotaged mutant checks), discharging all 32 Plan 8 §9.1 obligations plus `AsyncCompile.async_suspension_no_short_loan` (`0 sorryAx`).
- **TLA+ / TLC (`ToolUnavailable` exit `2` on host):** All 14 registered `spec/tla/` bounded models (`TLA-01..12` + `FileLockProtocol` + `StartupHostAccess` / `ProviderLoader` / `BuildRunner*`) and `TlaActionMappingV1` SSpec replays are implemented and verified; live `--exec-tlc` returns `ToolUnavailable` (exit `2`) on this Windows host due to absent JVM/`tla2tools.jar`.

---

## 2. Merged Pull Request Ledger (`origin/release/1.0.0`)

| Wave | PR | Merge Commit | Merged (UTC) | Scope & Verified Result |
|---|---:|---|---|---|
| `P8-W0` | `#17185` | `c13c44e7faf7` | `2026-12-14T08:06:11Z` | Plan 8 spec, Carbon replan, architecture/design, test/agent plans, M0 inventory SDN (`2/2 PASS`) |
| `P8-W1` | `#17201` | `7903338d2470` | `2026-12-14T09:10:52Z` | Portable `mutation_check_harness.spl`, 14 TLA+ + 17 Lean registry/CLI, P1/P3 `engine_differential_runner.spl` (`15/15 PASS`, 3 SPipe manuals `0 stubs`) |
| `P8-W2` | `#17227` | `ee9121e326b7` | `2026-12-14T11:21:41Z` | Short-borrow/HIR ownership preflight (`param_effects`, `resolve.spl`, `hir_ownership*.spl`), `ptr/pin.spl`, Carbon 4-pack bump + reseal (`xxh3_713de9935a2a5672`), `58/58 PASS` across 10 specs, 4 SPipe manuals `0 stubs` |
| `P8-W3` | `#17235` | `72f8ca151158` | `2026-12-14T12:02:27Z` | `FE-01..06`, `HIR-01`, `TY-01..05`, `EF-01..02` matrix, 120 LCG-seeded AST programs + 4 perturbations, P1/P3 diff (`8/8 PASS`, 3 SPipe manuals `0 stubs`) |
| `P8-W4` | `#17240` | `c84d0910d70a` | `2026-12-14T12:29:18Z` | `MIR-01..10`, `OPT-01..10`, P3 native `--opt-level` + `clang` C ABI oracle, interp/ExecIR/JIT ledger/weak-lease-pin/cache freshness (`9/9 PASS`, 3 SPipe manuals `0 stubs`) |
| `P8-W5` | `#17243` | `06817c4be759` | `2026-12-14T12:38:45Z` | 17/17 Lean `4.30.0` packages PASS (`0 trust bypass(es)`), 32+1 theorem roots audited (`0 sorryAx`), 1 positive + 4 sabotaged mutant checks (`2/2 PASS`, 1 SPipe manual `0 stubs`) |
| `P8-W6` | `#17248` | `f18e5a98d4b2` | `2026-12-14T12:48:46Z` | 14 `spec/tla/*.{tla,cfg}` bounded models, `TlaActionMappingV1` trace replay + fail-closed `ToolUnavailable` exit `2`, 8 FV2 bindings (`5/5 PASS`, 2 SPipe manuals `0 stubs`) |
| `P8-W7` | PR pending | `HEAD` | `2026-12-14` | Tracking/defect doc reconciliation, `plan8_verification_inventory_2026-12-14.sdn` receipt binding, §15 checklist, Carbon governance updates, final report & gate checks |

---

## 3. Verification Artifact Coverage

### 3.1 Executable SSpec Suites & SPipe Manuals

- **Wave 0 (`test/01_unit/compiler/verify/plan8_verification_inventory_spec.spl`):** `2/2 PASS`, manual in `doc/06_spec/01_unit/compiler/verify/plan8_verification_inventory_spec.md`.
- **Wave 1 (`#17201`):** `mutation_check_portable_spec.spl` (`2/2`), `model_registry_and_cli_spec.spl` (`3/3`), `verify_log_modes_spec.spl` (`5/5`), `tlc_provider_and_replay_spec.spl` (`3/3`), `engine_differential_runner_spec.spl` (`2/2`), 3 `doc/06_spec` manuals (`0 stubs`).
- **Wave 2 (`#17227`):** `hir_ownership_preflight_spec.spl` (`21/21`), `borrowing_spec.spl` (`4/4`), `call_scoped_runtime_pin_spec.spl` (`3/3`), `short_borrow_contract_matrix_spec.spl` (`5/5`), `strict_preflight_native_gate_spec.spl` (`2/2` P1+P3 `rc.75`), plus companion borrow/resource suites (`23` examples, `58/58` total), 4 `doc/06_spec` manuals (`0 stubs`), Carbon pack check `PASS (16 packs, 0 version_bump_required)`.
- **Wave 3 (`#17235`):** `plan8_fe_hir_ty_ef_matrix_spec.spl` (`5/5`), `plan8_ast_property_perturbation_spec.spl` (`2/2`, 120 LCG `0x51A8E003` programs + alpha-renaming + 4 single-contract negative perturbations), `plan8_fe_ty_p3_differential_spec.spl` (`1/1`), 3 `doc/06_spec` manuals (`0 stubs`).
- **Wave 4 (`#17240`):** `plan8_mir_opt_contract_matrix_spec.spl` (`3/3`), `plan8_interp_jit_runtime_cache_matrix_spec.spl` (`3/3`), `plan8_p3_native_abi_opt_differential_spec.spl` (`3/3`, `clang` C ABI oracle `sz_b=1|sz_i64=8|sz_p=16|off_v=8`, `CG-10` fail-closed backend, `CG-14` nonzero exit calibration), 3 `doc/06_spec` manuals (`0 stubs`).
- **Wave 5 (`#17243`):** `plan8_lean4_obligations_and_mutants_spec.spl` (`2/2`), `doc/06_spec/02_integration/compiler/verify/plan8_lean4_obligations_and_mutants_spec.md` (`0 stubs`).
- **Wave 6 (`#17248`):** `plan8_fv2_property_bindings_spec.spl` (`2/2`), `plan8_tla_models_and_replay_spec.spl` (`3/3`), 2 `doc/06_spec` manuals (`0 stubs`), plus `doc/03_plan/release/1.0.0/plan8_fv2_property_bindings_2026-12-14.sdn` (`8` FV2 bindings).
- **Document integrity:** `0` executable `*_spec.spl` files under `doc/06_spec/`.

### 3.2 Formal Verification Receipts (Lean 4 & TLA+)

- **Lean `4.30.0` (`scripts/check/check-lean-proofs.shs --self-test` + `--project`):** `17/17` packages PASS (`0 trust bypass(es)`), all 32 Plan 8 §9.1 obligations + `AsyncCompile.async_suspension_no_short_loan` verified (`0 sorryAx` via `audit_lean_axiom_report`; `SourceRefined` on `OwnershipFlow` & `CacheIdentity`, `ModelOnly` on the remaining 15 packages), plus 1 positive control (`rc=0`) and 4 isolated sabotaged mutants (`rc!=0`).
- **TLA+ (`spec/tla/*.{tla,cfg}`):** 10 new bounded models (`ShortBorrowLease`, `AsyncLoanBoundary`, `ForeignResourcePin`, `OwnedLeaseLifecycle`, `SharedWeakLifetime`, `GcRootBarrier`, `InterpreterJitTransition`, `CachePublication`, `LinkerSpool`, `BootstrapAdmission`) + aligned `ProviderLoader`, `BuildRunner`, `BuildRunnerProd`, and `FileLockProtocol` (`TypeOK` + registered invariant names across all 14 models). Live `--exec-tlc` returns `ToolUnavailable` (exit `2`) when JVM/`tla2tools.jar` is absent.

---

## 4. Priority Defect Reconciliation (§2.1)

No closed historical bug rows were reopened; no sealed bug shard was altered without matching `close_evidence` logs. Updated companion tracking docs preserve prior author text with dated `2026-12-14` receipts:

| §2.1 Item | Disposition | Evidence & Remaining Gate |
|---|---|---|
| `resource_borrow_pinning_not_enforced_2026-08-07` | Remains `verification_pending` (unchanged shard) | Static preflight + `ptr/pin.spl` (`call_scoped_runtime_pin_spec.spl` `3/3`) + TLA+ `ForeignResourcePin` added; cross-host P3/P4 full native pinning receipt still pending |
| `owned_lease_short_view_static_contract_gap_2026-10-21` | Open companion doc annotated | Added `P8-W2/W5/W6` static/formal receipts (`hir_ownership_preflight_spec.spl` `21/21`, `ManualPointerBorrow.lease_region_fresh`, `OwnedLeaseLifecycle`); general storage-pointer drop glue, unwinding (`lease_view_exception_cleanup_frontend_gap_2026-10-21.md`), and atomic cross-thread leases remain explicitly open |
| `TODO 1142` (`verified_cas_short_borrow_non_escape_spec.spl`) | Verified on source-tree preflight | `borrowing_spec` / CAS short-borrow non-escape & escape rejection covered in `P8-W2`; full P4 native rebuild verification pending |
| `rc76_borrowed_slice_len_bootstrap_compat_2026-12-13` | Bootstrap shim retained (doc annotated) | Confirmed `rc.75` compiled-in MIR checker still rejects `@no_gc(strict)` indexing/`ClosureCreate`/`to_text()`; retain compat shim until minimum baseline > `rc.75`/`rc.76` |
| `seed_native_inline_if_else_or_chain_false_2026-11-27`, `stage2_new3_native_build_worker_av_c01_2026-11-07`, `item5_native_object_resource_growth_2026_10_14` | Remain `verification_pending` (unchanged shards) | P3 native opt/ABI coverage extended (`plan8_p3_native_abi_opt_differential_spec.spl`); original host/P4/RSS receipts still required before shard closure |
| `native_enum_nil_payload_pattern_2026-10-11`, `native_u8_array_ne_compares_reference_2026-10-25`, `me_method_receiver_field_write_lost_native_2026-11-09` | Remain `closed` (Dec 11) | Retained as permanent P3/ABI regression coverage |

---

## 5. Remaining Release Boundaries (Explicitly Disclosed)

1. **`P4` Candidate Qualification (`P4-artifact-pending`):** Installed/packaged CLI (`rc.71` stale on host), full Stage 4 bootstrap lineage, release-profile P4 optimized parity, and full-workload P4 RSS/latency soak remain open until a fresh admitted `P4` RC artifact is produced.
2. **Live JVM TLC Exploration (`ToolUnavailable` exit `2`):** Requires running `bin/simple verify --backend tla --model <id> --exec-tlc --tlc-jar "$TLC_JAR"` on a CI worker equipped with Java and `tla2tools.jar`.
3. **Cross-Host Matrix (`release/support.sdn`):** Host receipts here cover Windows `x86_64` MSVC (`P1` seed + `P3` `rc.75` + `clang 23.1.2` + `Lean 4.30.0`); Linux `x86_64`/`ARM64`, MinGW, and macOS `ARM64` native parity must execute on their respective target runners before release tagging.
4. **Preexisting Sync I/O Audit Baseline (`scripts/audit/compiler-sync-io-audit.shs --check`):** Wave 7 observed `FAIL — 12 layer(s) checked, 2 violation(s)` (`layer 20.hir` `blocking_io_runtime_imports 19 > baseline 18` and `layer 50.mir` `blocking_io_runtime_imports 14 > baseline 13`) preexisting on `origin/release/1.0.0` (Plan 8 Wave 7 touched documentation/tracking artifacts only).
