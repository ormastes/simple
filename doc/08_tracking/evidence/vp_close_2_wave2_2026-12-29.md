# VP-Close-2: Wave2 Bootstrap / CLI / MCP / LLVM Verification Evidence (2026-12-29)

- Worktree / branch: `work/rel100-vp-close-2-20261229` (base `09befcd46254035ddb7ac113d2cc8c6435c5899f`)
- Environment: `linux_aarch64` (`Mem` ~22 GiB available during probes; swap ~12.8/16 GiB used; no heavy/full `compiler_cli_build` or MCP server builds executed)
- Prebuilt Stage-2 Wave2 binary: `/home/yoon/.cache/carbon-lp1-bin/stage2-wave2/simple`
  - `version`: `Simple v1.0.1`
  - `source_sha`: `2b4502708c73afa6de338847b4506b33246527ee` (ancestor of `HEAD`)
  - `sha256`: `6067e68c0068c917dc4c9b1bf20b69a7a813db32ffe7d15f5a7be13a5db7d7f2` (verified via `sha256sum`)
  - Built by Rust seed (`stage2-native-build.log`: `2008 compiled, 0 cached, 0 failed`, `E-SEED-NATIVE-BUILD-MODE-DYNLOAD-UNSUPPORTED`)
  - `stage2-compiler-tests.log`: 3 lines of `PASS — 1 publication admission verified` (not a full `compiler_cli_build` matrix log)
- Seed interpreter/test runner: `SIMPLE_LIB=src /home/yoon/.cache/carbon-lp1-bin/simple-seed test <spec> --mode=interpreter`
- Temp probe directories cleaned via Python `shutil.rmtree` immediately after runs.
- Note on native probe flags: `SIMPLE_BUILD_MEMORY_RESERVE_BYTES=4294967296` and `--threads 1` were used because the default 24 GiB reserve refused probes at 20,141 MiB free headroom. Scratch `.spl` probes were placed under gitignored `build/vp_close2_*` inside the checkout to satisfy SCV entry-scope admission.

## Summary of All 6 Target Bugs

| Bug ID | Status | Key Verified Results | Reason Held `verification_pending` |
|---|---|---|---|
| `BUG-BOOTSTRAP-FROZEN-PLUGIN-SCOPE-20261011` | `verification_pending` | `bootstrap_frozen_plugin_scope_contract_test.shs` PASS (`rc=0`); `bootstrap_composition_source_scope_test.shs` PASS (`rc=0`) | Full `bootstrap-from-scratch.sh` Stage-2/3/4 native qualification still required (`stage2-wave2` is a seed-built Stage 2) |
| `cli_closure_required_field_init_omitted_2026-12-12` | `verification_pending` | `652050debc6` ancestor of `2b4502708c73`; `app_interface_authority_query_spec.spl` 5/5 PASS on seed | Blocker `blk_c21fb_matrix` unsatisfied: `stage2-compiler-tests.log` only records 3 publication-admission passes, not a full Stage-2 `compiler_cli_build` matrix log; `stage2-wave2 run` import probes (`editor_ctrl_lsp`, `file_formats`, `md_dispatch`) timed out at 90s |
| `mcp_score_tagged_text_local_provenance_2026_10_12` | `verification_pending` | `4a79516b41f` ancestor of `2b4502708c73`; `tagged_text_concat_reassignment_spec.spl` 10/10 PASS on seed; `.spl.repro` native LLVM & Cranelift PASS (`MCP_SCORE_CAST_NATIVE_PASS`, `build_rc=0`, `run_rc=0`) | Blocker `blk_r2c3_server_build` unsatisfied: full `src/app/mcp/main.spl` native build (6h / 75 GB disk) + live `simple_ctx_index`/`simple_ctx_search` probe not run under resource caps |
| `frozen_phase2_parity_instances_round2_2026-11-16` | `verification_pending` | Instance 1 (`ctx_postings`) newly verified natively on Stage-2 Wave2 LLVM (`build_rc=0`, 3 modules / 9.5s / 458 MiB RSS, `run_rc=0`, `FP2_CTX_POSTINGS_NATIVE_PASS`); `llvm_bitcast_pointer_bool_spec.spl` 14/14, `ctx_postings_spec.spl` 9/9, `windows_stdin_command_v1_spec.spl` 9/9, `vector_parser_utf8_spec.spl` 5/5 PASS on seed | Instance 2 (`windows_stdin_command_owner_v1` + `windows_command_owner_v2`) native probe timed out at 180s; Instance 3 native probe was not reached after cancellation; Stage-2/4 MSVC rebuild proof of `mcp` and `caret` closures still pending |
| `llvm_constants_lost_ret_zero_2026_08_01` | `verification_pending` | `constants_survive.spl` PASS natively on Stage-2 Wave2 both LLVM (`native-build --backend llvm --threads 1`) and Cranelift (`compile --format=native --backend=cranelift`): `build_rc=0`, `run_rc=0`, `CONSTANTS answer=42 loop=45 neg=-7 text=kept`; all 8 `ssa_alloca_*_spec.spl` specs 36/36 PASS on seed | Row requires admitted `x86_64` Stage-3/Stage-4 native revalidation; `stage2-wave2` is `linux_aarch64` Stage 2 (same hold criterion as `w20c-native-mir-vp` on W16) |
| `stage2_bootstrap_parameter_metadata_gap_2026-11-16` | `verification_pending` | `src/compiler/50.mir/mir_data.spl:3142-3147` registers params unconditionally; `named_call_bootstrap_metadata_spec.spl` 2/2 and `call_argument_slots_v1_spec.spl` 4/4 PASS on seed; native LLVM named-call probe (no defaults + reordered args) PASS (`NC1=hi:7 NC2=reordered:42`, `build_rc=0`, `run_rc=0`) | `SIMPLE_BOOTSTRAP=1` probe against gitignored `build/` file rejected by SCV (`frozen cold entry rejected: artifact-unavailable`); full `test_runner_build` / `mcp` closure rebuild confirming all 248 sites clear not run under resource caps |

Closed in this batch: **0** (all 6 honestly held `verification_pending` with fresh Wave2 + seed evidence recorded).

## Exact Test Results

### Contract Shell Tests (`HEAD` = `09befcd46254`)
- `sh test/01_unit/scripts/bootstrap_frozen_plugin_scope_contract_test.shs` → `rc=0` (`PASS: seven CUDA vectors (five K1, two direct plugin, two stage2-tail, one stage4-tail, two stage3 entry-closure capped), tail definitions, seven omission negatives, and three CUDA precedence inversions rejected`)
- `sh test/01_unit/scripts/bootstrap_composition_source_scope_test.shs` → `rc=0` (`PASS: three CUDA modes preserve published bytes and checkout source precedence; K1 exact spelling and duplicate contracts hold`)

### Seed Interpreter Unit Specs (`simple-seed --mode=interpreter`)
- `test/01_unit/compiler/mir/tagged_text_concat_reassignment_spec.spl`: `10/10 PASS`
- `test/01_unit/compiler/mir/named_call_bootstrap_metadata_spec.spl`: `2/2 PASS`
- `test/01_unit/compiler/mir/call_argument_slots_v1_spec.spl`: `4/4 PASS`
- `test/01_unit/compiler/backend/llvm_bitcast_pointer_bool_spec.spl`: `14/14 PASS`
- `test/01_unit/app/mcp/ctx_postings_spec.spl`: `9/9 PASS`
- `test/01_unit/lib/io/windows_stdin_command_v1_spec.spl`: `9/9 PASS`
- `test/01_unit/lib/nogc_sync_mut/http_server/vector_parser_utf8_spec.spl`: `5/5 PASS`
- `test/01_unit/lib/common/app_interface/app_interface_authority_query_spec.spl`: `5/5 PASS`
- `test/01_unit/compiler/mir_opt/ssa_alloca_borrow_spec.spl`: `3/3 PASS`
- `test/01_unit/compiler/mir_opt/ssa_alloca_inline_asm_spec.spl`: `3/3 PASS`
- `test/01_unit/compiler/mir_opt/ssa_alloca_lookup_indices_spec.spl`: `7/7 PASS`
- `test/01_unit/compiler/mir_opt/ssa_alloca_ret_operand_unwrap_free_spec.spl`: `3/3 PASS`
- `test/01_unit/compiler/mir_opt/ssa_alloca_store_retention_spec.spl`: `5/5 PASS`
- `test/01_unit/compiler/mir_opt/ssa_alloca_terminator_use_coverage_spec.spl`: `7/7 PASS`
- `test/01_unit/compiler/mir_opt/ssa_alloca_transform_wide_block_memory_spec.spl`: `2/2 PASS`
- `test/01_unit/compiler/mir_opt/ssa_alloca_value_return_slotting_spec.spl`: `6/6 PASS`

### Stage-2 Wave2 Native Probes (`6067e68c...`, `linux_aarch64`)
- `test/fixtures/compiler/stage3_rows/constants_survive.spl` via `native-build --backend llvm --threads 1`: `build_rc=0`, `run_rc=0`, `stdout='CONSTANTS answer=42 loop=45 neg=-7 text=kept'` (rss 347 MiB, link 5.2s)
- `test/fixtures/compiler/stage3_rows/constants_survive.spl` via `compile --format=native --backend=cranelift`: `build_rc=0`, `run_rc=0`, `stdout='CONSTANTS answer=42 loop=45 neg=-7 text=kept'` (rss 290 MiB, link 0.9s)
- `doc/08_tracking/bug/mcp_score_tagged_text_local_provenance_2026_10_12.spl.repro` (copied to `build/vp_close2_probes/mcp_score_repro.spl`) via `compile --format=native --backend=llvm`: `build_rc=0`, `run_rc=0`, `stdout='MCP_SCORE_CAST_NATIVE_PASS'` (rss 401 MiB, link 7.4s)
- Same repro via `compile --format=native --backend=cranelift`: `build_rc=0`, `run_rc=0`, `stdout='MCP_SCORE_CAST_NATIVE_PASS'` (rss 294 MiB, link 1.1s)
- `nc_main.spl` (named calls to no-default `pair_fmt(a: text, b: i64)`, direct + reordered) via `compile --format=native --backend=llvm`: `build_rc=0`, `run_rc=0`, `stdout='NC1=hi:7 NC2=reordered:42'` (rss 291 MiB, link 1.8s)
- `nc_boot.spl` (same shape with `SIMPLE_BOOTSTRAP=1`): `rc=1`, `frozen cold entry rejected: artifact-unavailable` (gitignored scratch file not in frozen SCV snapshot)
- `fp2_ctx_postings.spl` (imports `app.mcp.ctx_postings` and verifies `ctx_scores_by_postings == ctx_scores_by_scan`) via `compile --format=native --backend=llvm`: `build_rc=0`, `run_rc=0`, `stdout='FP2_CTX_POSTINGS_NATIVE_PASS'` (3 modules, rss 458 MiB, total 9.5s)
- `fp2_command_state.spl` (imports both `windows_stdin_command_owner_v1` and `windows_command_owner_v2`): `TIMEOUT after 180s`
- `fp2_http_parser_trait.spl` (imports `http_server.server` and `http_server.vector_parser`): canceled before completion after `fp2_command_state` timeout
- `stage2-wave2/simple run` import probes (`editor_ctrl_lsp`, `file_formats`, `md_dispatch`): `TIMEOUT after 90s` each (SCV decode + interpreter closure load)

## Source-Line Spot Checks
- `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:2313-2318`: `ptrtoint` + `bitcast` lowering for `ptr<->float`
- `src/lib/nogc_sync_mut/io/windows_stdin_command_owner_v1.spl:27-28`: renamed `CommandState` → `StdinCommandState`
- `src/lib/nogc_sync_mut/http_server/vector_parser.spl:795`: explicit `impl HttpRequestParserV1 for HttpVectorRequestParserV1`
- `src/compiler/50.mir/mir_data.spl:3142-3147`: `bootstrap_fn_param_defaults_register` registers params unconditionally

## Ancestry Checks (vs `2b4502708c73afa6de338847b4506b33246527ee`)
- `652050debc6`: ancestor (`cli_closure_required_field_init_omitted_2026-12-12`)
- `4a79516b41f`: ancestor (`mcp_score_tagged_text_local_provenance_2026_10_12`)
- `e7ea0f8f36a`: ancestor (`frozen_phase2_parity_instances_round2_2026-11-16` C12-E base)
- `2b4502708c73afa6de338847b4506b33246527ee`: ancestor of `HEAD` (`09befcd46254035ddb7ac113d2cc8c6435c5899f`)
- (`3d6a3b7a0f6`, `ae59f16b1dd`, `fbf2060792b`, `96b6574e8b5`, `47562a7feaf` returned non-ancestor in this shallow/rewritten graph; `bbc6f909bb5` commit object absent.)
