# Fresh P4b (`0cab0412...`) P1 `verification_pending` Audit & Closure Evidence — Batch V41 (2026-12-29)

- **Host:** Linux `x86_64` (`linux_x86_64`)
- **Base `release/1.0.0` SHA:** `d26d040bfcd4c6260a7ca45e6e88e67f6a5319a4`
- **Compiler (`P4b`):** `/home/yoon/dev/wt-rel100-bootstrap/build/phased-selfhost-p4-final/p4-from-p3b/bin/simple` (`sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`, `54,234,432` bytes, `slim-core-acceptance` 8/8 PASS)
- **Fresh Rebuilt Rust Seed (for compiler unit specs requiring native/seed runtime bindings):** `/tmp/seed_verify_target/bootstrap/simple` (`sha256=b98193d7bddbb3a1f789f33fb84ad66a84993aef6e1d8039a38a49ba3d811916`)
- **Note:** `seed_struct_argument_copied_when_optional_field_read_2026-12-24` was already `closed` on `d26d040bfc` and skipped.

## Closed P1 Bugs (4)

### 1. `llvm_constants_lost_ret_zero_2026_08_01` (P1, `common`, `reviewed`)
- **Live `linux_x86_64` Stage 4b `P4b` native revalidation:**
  - LLVM: `SIMPLE_LIB=src $P4B native-build --backend=llvm --threads=1 --entry test/fixtures/compiler/stage3_rows/constants_survive.spl --output /tmp/lane_d_verify/constants_survive_llvm` -> `build_rc=0`, `run_rc=0`, stdout: `CONSTANTS answer=42 loop=45 neg=-7 text=kept`.
  - Cranelift: `SIMPLE_LIB=src $P4B compile --format=native --backend=cranelift test/fixtures/compiler/stage3_rows/constants_survive.spl -o /tmp/lane_d_verify/constants_survive_clif` -> `build_rc=0`, `run_rc=0`, stdout: `CONSTANTS answer=42 loop=45 neg=-7 text=kept`.
  - Full Stage 4a (`simple-debug` + 9 debug dynlibs), Stage 4b (`simple`, 1645 objects + 9 release dynlibs), and 9/9 Stage 5 essential tools self-compiled cleanly on `linux_x86_64` with `slim-core-acceptance` 8/8 PASS.
- **Unit specs (36/36 PASS on fresh seed; note P4b interpreter lacks `rt_value_is_nil` extern binding):**
  - `test/01_unit/compiler/mir_opt/ssa_alloca_store_retention_spec.spl` (5/5)
  - `test/01_unit/compiler/mir_opt/ssa_alloca_value_return_slotting_spec.spl` (6/6)
  - `test/01_unit/compiler/mir_opt/ssa_alloca_terminator_use_coverage_spec.spl` (7/7)
  - `test/01_unit/compiler/mir_opt/ssa_alloca_borrow_spec.spl` (3/3)
  - `test/01_unit/compiler/mir_opt/ssa_alloca_lookup_indices_spec.spl` (7/7)
  - `test/01_unit/compiler/mir_opt/ssa_alloca_ret_operand_unwrap_free_spec.spl` (3/3)
  - `test/01_unit/compiler/mir_opt/ssa_alloca_inline_asm_spec.spl` (3/3)
  - `test/01_unit/compiler/mir_opt/ssa_alloca_transform_wide_block_memory_spec.spl` (2/2)

### 2. `frozen_phase2_parity_instances_round2_2026-11-16` (P1, `common`, `reviewed`)
- **All 3 instances verified natively on `linux_x86_64` Stage 4b `P4b` LLVM (complementing prior `linux_aarch64` native verification; `src/app/caret` is split-repo migrated and Windows/MSVC release qualification stays independent per Tracking v2 §9):**
  1. **Instance 1 (`app.mcp.ctx_postings` ptr->double AOT lowering):**
     - Full Stage-5 `essentials/simple_mcp_server` compiled and linked cleanly (`p4-simple_mcp_server.log`, 877/877 objects, 0 `unsupported LLVM value conversion` errors).
     - Live `P4b` LLVM native probe (`fp2_ctx_postings.spl`, 3 modules): `FP2_1_BUILD_RC=0`, `FP2_1_RUN_RC=0`, stdout: `FP2_CTX_POSTINGS docs=3 alpha_len=2 s0=0:2 s1=2:1 df_beta=2`.
  2. **Instance 2 (`windows_stdin_command_owner_v1.spl` / `StdinCommandState`):**
     - Live `P4b` LLVM native probe (`fp2_stdin_cmd.spl`, 81 modules): `FP2_2_BUILD_RC=0`, `FP2_2_RUN_RC=0`, stdout: `FP2_STDIN_CMD ok=true args=1`.
  3. **Instance 3 (`http_server/server.spl` + `HttpRequestParserV1` + `HttpVectorRequestParserV1`):**
     - Live `P4b` LLVM native probe (`fp2_http_parser.spl`, 109 modules): `FP2_3_BUILD_RC=0`, `FP2_3_RUN_RC=0`, stdout: `FP2_HTTP_PARSER has_parser=true`.
- **Unit specs (37/37 PASS):**
  - `test/01_unit/app/mcp/ctx_postings_spec.spl`: 9/9 PASS on `P4b --mode=interpreter`
  - `test/01_unit/lib/io/windows_stdin_command_v1_spec.spl`: 9/9 PASS on `P4b --mode=interpreter`
  - `test/01_unit/lib/nogc_sync_mut/http_server/vector_parser_utf8_spec.spl`: 5/5 PASS on `P4b --mode=interpreter`
  - `test/01_unit/compiler/backend/llvm_bitcast_pointer_bool_spec.spl`: 14/14 PASS on fresh seed

### 3. `stage2_bootstrap_parameter_metadata_gap_2026-11-16` (P1, `common`, `reviewed`)
- **Full Stage 4b/5 native builds confirm 0 `MIR lowering error: named call lacks bootstrap parameter metadata` errors:**
  - `p4-simple_mcp_server.log`: 877/877 objects built and published (`essentials/simple_mcp_server`), 0 metadata errors (all 248 previously failing MCP sites cleared).
  - `p4-simple_test_runner.log`: 1615/1615 objects built and published (`essentials/simple_test_runner`), 0 metadata errors.
  - `p4-cli-release.log`: 1645/1645 objects built and published (`bin/simple`), 0 metadata errors.
- **Live `P4b` LLVM native probe (`named_call_probe.spl`, direct + reordered named args to no-default fn):**
  - `NC_BUILD_RC=0`, `NC_RUN_RC=0`, stdout: `NC1=hi:7 NC2=reordered:42`.
- **Unit specs (6/6 PASS):**
  - `test/01_unit/compiler/mir/call_argument_slots_v1_spec.spl`: 4/4 PASS on `P4b --mode=interpreter`
  - `test/01_unit/compiler/mir/named_call_bootstrap_metadata_spec.spl`: 2/2 PASS on fresh seed

### 4. `BUG-BOOTSTRAP-FROZEN-PLUGIN-SCOPE-20261011` (P1, `configuration_specific`, `reviewed`, `primary: stage=stage2`)
- **All 4 shell contract & integration tests PASS (`rc=0`):**
  - `sh test/01_unit/scripts/bootstrap_frozen_plugin_scope_contract_test.shs` (`rc=0`: 7 CUDA vectors, 5 K1, 2 direct plugin, 2 stage2-tail, 1 stage4-tail, 2 stage3 entry-closure capped, 7 omission negatives, 3 precedence inversions rejected)
  - `sh test/01_unit/scripts/bootstrap_composition_source_scope_test.shs` (`rc=0`: 3 CUDA modes preserve published bytes and checkout source precedence)
  - `sh test/01_unit/scripts/scv_bootstrap_composition_scope_contract_test.shs` (`rc=0`: 4 CUDA policy modes, 7 canonical source vectors)
  - `sh test/02_integration/bootstrap_stage3_source_snapshot_scope_test.shs` (`rc=0`, `bootstrap_stage3_source_snapshot_scope=true`)
- **Real 3-CUDA-mode Git/SCV snapshot fixture PASS (3/3):**
  - `test/01_unit/app/compiler_entrypoint/bootstrap_plugin_scope_spec.spl`: 3/3 PASS (`static`, `dynamic`, `disabled` CUDA modes proving `src/plugins/backend_registry/full_static_backend_registry.spl` and `src/plugins/backend_vhdl/driver/driver_aot_vhdl_output.spl` inclusion and precedence; note `P4b --mode=interpreter` at `d26d040bfc` hit an unrelated HIR error in `src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl` `case UInt`, while passing 3/3 on fresh seed).
- **Live `linux_x86_64` Stage 3b -> Stage 4a/4b SCV-frozen plugin & compiler builds:**
  - `p4-cli-release.log`: resolved `plugins.backend_registry.full_static_backend_registry` inside canonical SCV snapshot `scv-revision-v2-179d3e596e...` and built `bin/simple` (1645 objects, 0 errors).
  - `p4-release-backend_vhdl.log` / `p4-debug-backend_vhdl.log`: compiled `src/plugins/backend_vhdl/**` (1084 files) inside canonical SCV snapshot and published `libbackend_vhdl-x86_64-unknown-linux-gnu-v1.so`.
  - `p4-release-backend_cuda.log` / `p4-debug-backend_cuda.log`: compiled `src/plugins/backend_cuda/**` (388 files) and published `libbackend_cuda-x86_64-unknown-linux-gnu-v1.so`, with all 9/9 debug+release backend plugins built and `slim-core-acceptance` 8/8 PASS.

## Honestly Held `verification_pending` (3)

### 5. `native_mut_parameter_replacement_lost_2026-12-24` (P1 — STILL FAILS + `blk_decision_44_mut_param_replace`)
- Replayed `test/fixtures/repro/rel100_c21f/native_mut_parameter_replaced.spl` natively on `P4b` LLVM (`native-build --backend=llvm --entry-closure --threads=1`):
  - `MUT_BUILD_RC=0`, `MUT_RUN_RC=0`, stdout: `struct 9 / class 1 / list 9 / dict 9 / text 1 / number 1 / in place 9`.
  - `class`, `text`, and `number` still lose replacement (expected `9` on every line); Decision 44 remains open (`blk_decision_44_mut_param_replace`). Kept `verification_pending`.

### 6. `full_cli_phase3_root_process_exceeds_50g_during_hir_readoption_2026-11-22` (P1 — 7005-module Full-CLI matrix not run)
- `test/01_unit/compiler/driver/mir_shard_link_skip_hir_spec.spl`: 4/4 PASS.
- `P4b` `p4-cli-release.log` built `core-host-slim` (2355 files, 1763 modules, 1645 objects), NOT the 7005-module Full-CLI `compiler_cli_build` Phase 3/4 matrix with `SIMPLE_PHASE_RSS=1` under `MemoryMax=50G` required by `bug_fix_claims`. Kept `verification_pending`.

### 7. `stage3_closure_loop_rss_growth_after_provider_feed_2026_10_20` (P1 — direct-route `SIMPLE_MIR_SECTION_PROFILE_FILE` profile uncaptured)
- All 5 closure-loop unit specs PASS (17/17):
  - `test/01_unit/compiler/50.mir/provider_layout_demand_spec.spl` (4/4)
  - `test/01_unit/compiler/50.mir/trait_scratch_scope_retirement_spec.spl` (1/1)
  - `test/01_unit/compiler/50.mir/provider_method_scope_retirement_spec.spl` (1/1)
  - `test/01_unit/compiler/driver/bootstrap_fixed_closure_scoped_lowering_spec.spl` (6/6)
  - `test/01_unit/compiler/mir/stage3_closure_lowering_fixes_spec.spl` (5/5)
- `P4b` built via `file -> obj` worker mode without capturing a direct-route (`SIMPLE_NATIVE_BUILD_THREADS=1`) `SIMPLE_MIR_SECTION_PROFILE_FILE` profile comparing `s5_scope_end` RSS/heap_live slope between module 100 and module 1000. Kept `verification_pending`.
