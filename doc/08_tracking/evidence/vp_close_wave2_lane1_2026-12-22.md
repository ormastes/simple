# Wave 2 Lane 1 Verification & Triage Evidence (`2026-12-22`)

- **Lane:** `lane-vp-w2-1` (`work/vp-close-wave2-lane1-20261222`)
- **Base:** `origin/release/1.0.0` @ `4a3fe3ad82e5db18776cca803bc795c924473209`
- **Environment:** `linux_aarch64` (`spark-f0ce`)
- **Runner:** `bin/local/simple` (`rust_seed`, `stage=seed`, `execution_mode=interpreter`, SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`)
- **Containment:** `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 180`

## Code / Test Changes in This Lane

- `test/01_unit/compiler/bootstrap/trait_default_shared_binding_contract_spec.spl`: fixed stale substring assertion (`return symbol_type` -> `return Some(symbol_type)` matching `trait_impl_lowering.spl:123`) and split two `expect(...)` calls concatenated on line 24 (`0/1 FAIL -> 1/1 PASS`).

## Spec & Check Results

| Check | Result | Executed |
|---|---|---|
| `test/01_unit/compiler/bootstrap/trait_default_shared_binding_contract_spec.spl` (fixed) | PASS | 1/1 |
| `test/01_unit/compiler/50.mir/native_trait_default_slot_dispatch_spec.spl` | PASS | 3/3 |
| `test/01_unit/compiler/bootstrap_regressions/outline_block_trait_default_slots_spec.spl` | PASS | 2/2 |
| `test/01_unit/compiler/traits/cross_module_trait_default_dispatch3_spec.spl` | PASS | 3/3 |
| `test/01_unit/runtime/bootstrap_process_bridge_unavailable_repro_spec.spl` | PASS | 2/2 |
| `test/01_unit/runtime/bootstrap_process_bridge_build_rs_prevention_spec.spl` | PASS | 3/3 |
| `clang -std=c11 -Isrc/runtime bootstrap_process_bridge_unavailable_selfcheck.c runtime_bootstrap_process_bridge_unavailable.c` | PASS | 5 bridges resolve & fail closed |
| `test/01_unit/compiler/driver/direct_fast_path_admitted_threads_spec.spl` | PASS | 9/9 |
| `test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl` | FAIL | 0/1 (`BUILD-FAILED: build exit 127` on site-J fixture under seed interpreter) |
| `test/01_unit/compiler_core/interpreter/jit_object_scope_token_spec.spl` | PASS | 2/2 |
| `sh scripts/check/check-vacuous-specs.shs --selftest` | PASS | 24/24 fixtures |

## Bug Verdicts (all `6` honestly retained `verification_pending`)

1. `release_linux_seed_link_undefined_process_bridge_symbols_2026_11_08` — paired specs `2/2` + `3/3` PASS and C selfcheck PASS (5 bridges); negative control without provider TU confirmed missing all 5 symbols. Still awaits `linux-x86_64` `release.yml` CI seed link and stage1 run.
2. `seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15` — `direct_fast_path_admitted_threads_spec.spl` `9/9` PASS; `struct_param_mut_sibling_entry_copy_spec.spl` `0/1` FAIL (`BUILD-FAILED: build exit 127`). Still awaits fixing `E-DRV-STREAM-MCDC` and bounding coordinator+worker peak RSS under `6 GB`.
3. `starfive_check_deployed_simple_segv_2026-08-15` — `platform_specific` (`linux` `x86_64` + StarFive RISC-V board lane + deployed full CLI `simple`); unavailable on this `aarch64` seed host.
4. `non_discriminating_spec_family_2026-08-08` — `check-vacuous-specs.shs --selftest` `24/24` PASS; umbrella V3 corpus remediation and required Opus re-review remain open.
5. `outline_block_native_prerequisites_2026_10_16` — fixed stale `trait_default_shared_binding_contract_spec.spl` (`0/1 -> 1/1 PASS`); all 4 specs now green (`1/1`, `3/3`, `2/2`, `3/3`). Still awaits rebuilt P3/P4 native binary verification before closure.
6. `seed_live_scope_object_retention_2026-12-11` — `jit_object_scope_token_spec.spl` `2/2` PASS; still awaits a second distinct object-token `_spec.spl` (CU-015) and inline `while`-loop-body `BoxItem` retention triage inside `main()`.
