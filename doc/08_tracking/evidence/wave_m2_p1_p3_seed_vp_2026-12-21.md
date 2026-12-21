# Wave M Lane M2 — P1/P2/P3 Zero-Cargo Seed Verification Pending Audit (2026-12-21)

- **Session ID:** `wave-m2-p1-p3-seed-vp`
- **Branch:** `work/rel100-carbon-wave-m2-p1-p3-seed-vp-20261221`
- **Base SHA (`M_BASE`):** `de1317e686e168f694df64385c4bd6a212204d8d`
- **Host / Environment:** `linux_aarch64` (NVIDIA GB10 host)
- **Frozen Seed (`<tip-seed>`):** `sha256: a4f0c1cc5eab853aa2946113be84f7b10d85845ef65130a20a3c4b526346436e`
- **Cargo runs / Rust source edits:** `0` (strictly zero-cargo verification lane)

## Dispositions Summary

| # | Bug ID | Priority | Disposition | Policy Dry-Run | Summary |
|---|--------|----------|-------------|----------------|---------|
| 1 | `seed_parser_anonymous_fn_same_line_closer_leaks_indent_2026-11-07` | P1 | **HOLD (`verification_pending`)** | `verification_pending` (`rc=1`; missing `crit_m2_b1_deployed_and_gdb_qualification:deployed_qual`) | `parser_anonymous_fn_block_call_arg_spec.spl` 6/6 PASS (`--mode=interpreter`, `rc=0`). Cargo test not replayed. Held pending constructor generation, GDB native-role rediscovery/protocol, deployed runtime qualification, and distinct Rust-seed `_spec.spl` evidence (`unknown_reason=unavailable_host`). |
| 2 | `jit_struct_assignment_aliases_not_copies_2026-08-10` | P2 | **CLOSED (`fixed`)** | `allowed_route_complete` (`rc=0`) | All 11/11 value-semantics probes `p1`-`p11` (incl. `p2` deep copy and `p8` `m[1][0]=9`) agree identically between `interpreter` and strict `jit` with zero `engine-demotion`; all 5 `lowering_stmt.rs` residual cases (`LOCAL_REASSIGN`, `NESTED_REASSIGN`, `ARRAY_STORE`, `GLOBAL_ASSIGN`, `CLASS_CTRL`) agree identically under `interpreter` and `jit` with zero demotion; `interp_value_semantics_b35_spec.spl` 14/14 PASS (`rc=0`). Added two lane-unique CU-015 specs using `std.spec.engine_probe.run_under_engine`. Separate seed AOT lane tracked in `doc/08_tracking/bug/aot_llvm_void_type_struct_probe_2026-08-10.md`. |
| 3 | `doctest_surfaces_registered_but_not_executed_2026-09-19` | P2 | **HOLD (`verification_pending`)** | `refused_contradictory_failure` (`rc=1`; `rcpt_m2_b3_spl_comment_fail_20261221` on `crit_m2_b3_spl_comment_live_exec`) | Unit/integration specs pass (`sdoctest_discovery_spec.spl` 27/27, `spl_doctest_discovery_spec.spl` 17/17, `doctest_source_owner_spec.spl` 4/4, `test_runner_sdoctest_md_lane_only_spec.spl` 3/3) and `README.md` sdoctest passes 1/1 (`57ms`). Held honestly because live `SIMPLE_SDOCTEST_SPL=1` on `src/compiler/15.blocks/blocks/mod.spl` still fails with `outcome=ERROR executed=0 passed=0 failed=1 reason=zero-examples` (`rc=1`), and `config/sdoctest.sdn` remains `path_runs: exclude` (`unknown_reason=root_cause_unknown`). |
| 4 | `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01` | P3 | **HOLD (`verification_pending`)** | `refused_contradictory_failure` (`rc=1`; `rcpt_m2_b4_nvme_fw_fail_20261221` on `crit_m2_b4_nvme_fw_task_pool`) | Budget scaling unit specs pass (`nvme_gen_budget_prevention_spec.spl` 6/6, `seed_timeout_directive_spec.spl` 1/1). Held honestly because `examples/09_embedded/simpleos_nvme_fw/fw/task_pool_fail_closed_check.spl` still fails fast (`rc=70`) with `Runtime error: Function 'NvmeQueues.sq_effective_depth' not found`, and full `nvme_gen_*` specs remain `not_run` on a compiled self-hosted binary (`unknown_reason=missing_artifact`). |

## Detailed Live Verification Logs

### 1. `seed_parser_anonymous_fn_same_line_closer_leaks_indent_2026-11-07` (HOLD `verification_pending`)
- `SIMPLE_LIB=src <tip-seed> test test/01_unit/compiler/parser/parser_anonymous_fn_block_call_arg_spec.spl --mode=interpreter` -> `outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`).
- Zero `cargo` runs performed; existing `rust_cargo_test` receipts retained unchanged (with legacy `sha256:...` digests properly double-quoted).
- No `bug_effort` table existed at `M_BASE`; did not fabricate `est_init_active`.
- Existing blocker `deployed_runtime_and_gdb_role_qualification` retained; added `crit_m2_b1_deployed_and_gdb_qualification` (`not_run`, `executed_count=0`, empty `artifact_digest`).
- Policy dry-run: `verdict: verification_pending` (`rc=1`), `missing_criteria: crit_m2_b1_deployed_and_gdb_qualification:deployed_qual`.

### 2. `jit_struct_assignment_aliases_not_copies_2026-08-10` (CLOSED `fixed`)
- Direct cross-engine probe sweep on `<tip-seed>` (`p1`-`p11` under `SIMPLE_EXECUTION_MODE=interpreter` and `SIMPLE_EXECUTION_MODE=jit`):
  - `p1_plain_assignment.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|S1 f.a=1.0 f2.a=7.0`)
  - `p2_nested_struct_field.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|S2 o.inner.a=99.0 PROBE|S2b o.inner.a=99.0 o2.inner.a=33.0`)
  - `p3_argument_passing.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|S3 g.a=1.0`)
  - `p4_return_value.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|S4 r.a=1.0 r2.a=88.0`)
  - `p5_list_element.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|S5 lst0.a=1.0 e.a=77.0 PROBE|S5b lst0.a=66.0`)
  - `p6_dict_value.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|S6 dk.a=1.0 de.a=44.0`)
  - `p7_array_assignment.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|A1 a1_0=1 a2_0=100 PROBE|A2 m01=0 row1=5`)
  - `p8_nested_index_assign.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|A2b m10=9`)
  - `p9_text_value.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|T1 t1=abc t2=abcX`)
  - `p10_fresh_constructor_call_result.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|S10_VALUES=ok`)
  - `p11_call_result_transfer.spl`: `IC=0 JC=0 AGREE=YES DEMOTE=0` (`PROBE|S11_VALUES=ok`)
- Direct `lowering_stmt.rs` residual probe (interpreter and strict JIT both `rc=0`, identical lines):
  - `LOCAL_REASSIGN a.x=10 b.x=99`
  - `NESTED_REASSIGN a.inner.v=1 b.inner.v=777`
  - `ARRAY_STORE arr0.x=60 c.x=888 arr0.inner.v=6 c.inner.v=999`
  - `GLOBAL_ASSIGN d.x=70 g.x=333 d.inner.v=7 g.inner.v=444`
  - `CLASS_CTRL k1.x=55 k2.x=55`
- Positive JIT canary (`rt_get_host_target_code` invoked via `run` with `SIMPLE_EXECUTION_MODE=jit SIMPLE_RUNTIME_MODE=jit`): emitted `[engine-demotion] reason=hybrid-interp-splice detail=rt_get_host_target_code` (absent under `interpreter`), confirming `run_under_engine(..., "jit")` executes Cranelift JIT.
- New CU-015 specs (tested with `TMPDIR=/tmp/`, zero `W-STR-BRACE-001`/`002` warnings, `TMP_COUNT before=101 after=101`):
  - `test/03_system/language/value_semantics/jit_struct_cross_engine_probes_spec.spl`: `outcome=OK declared>=11 executed=11 passed=11 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`).
  - `test/03_system/language/value_semantics/jit_struct_reassign_and_array_store_spec.spl`: `outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`).
- Companion existing spec:
  - `test/03_system/interpreter/interp_value_semantics_b35_spec.spl`: `outcome=OK declared>=14 executed=14 passed=14 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`).
- Separate AOT note: `native-build` on `p1_plain_assignment.spl` hit `timeout 60` (`rc=124`). `scripts/check/check-aot-smoke.shs` requires a self-hosted binary (`require-self-hosted.shs`) and tracks the separate defect `doc/08_tracking/bug/aot_llvm_void_type_struct_probe_2026-08-10.md`. `cross_engine_value_semantics_harness_known_red_2026-08-10` is already closed (`fixed`).
- No `bug_effort` table existed at `M_BASE`; did not fabricate `est_init_active`.
- Policy dry-run: `verdict: allowed_route_complete` (`rc=0`).

### 3. `doctest_surfaces_registered_but_not_executed_2026-09-19` (HOLD `verification_pending`)
- `test/01_unit/app/test_runner_new/sdoctest_discovery_spec.spl` -> `27/27 PASS` (`rc=0`).
- `test/01_unit/app/test_runner_new/spl_doctest_discovery_spec.spl` -> `17/17 PASS` (`rc=0`).
- `test/01_unit/app/test_runner_new/doctest_source_owner_spec.spl` -> `4/4 PASS` (`rc=0`).
- `test/02_integration/app/test_runner_sdoctest_md_lane_only_spec.spl` -> `3/3 PASS` (`rc=0`).
- `README.md` sdoctest -> `PASS README.md (1 passed, 0 skipped, 57ms)` (`rc=0`).
- **Active live failure:** `SIMPLE_LIB=src SIMPLE_SDOCTEST_SPL=1 <tip-seed> test src/compiler/15.blocks/blocks/mod.spl --mode=interpreter` -> `SPEC FILE VERDICT: src/compiler/15.blocks/blocks/mod.spl outcome=ERROR declared>=1 executed=0 passed=0 failed=1 dropped=1 unrun=1 reason=zero-examples` (`rc=1`).
- `config/sdoctest.sdn` still sets `path_runs: exclude`.
- Existing `bug_effort` row `est_init_active` preserved verbatim.
- Policy dry-run: `verdict: refused_contradictory_failure` (`rc=1`), `missing_criteria: crit_m2_b3_spl_comment_live_exec`.

### 4. `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01` (HOLD `verification_pending`)
- `test/01_unit/app/nvme_firmware/nvme_gen_budget_prevention_spec.spl` -> `6/6 PASS` (`rc=0`).
- `test/01_unit/app/bug/seed_timeout_directive_spec.spl` -> `1/1 PASS` (`rc=0`).
- **Active live failure:** `SIMPLE_LIB=src <tip-seed> run examples/09_embedded/simpleos_nvme_fw/fw/task_pool_fail_closed_check.spl` -> `Runtime error: Function 'NvmeQueues.sq_effective_depth' not found` (`rc=70`).
- `crit_m2_b4_nvme_gen_e2e_native` (`selfhosted_native`) recorded as `not_run` (`executed_count=0`, empty `artifact_digest`, `unknown_reason=missing_artifact`).
- No `bug_effort` table existed at `M_BASE`; did not fabricate `est_init_active`.
- Policy dry-run: `verdict: refused_contradictory_failure` (`rc=1`), `missing_criteria: crit_m2_b4_nvme_fw_task_pool`.
