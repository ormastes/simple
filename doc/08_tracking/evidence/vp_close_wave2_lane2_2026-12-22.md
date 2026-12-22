# Wave 2 Lane 2 Verification & Triage Evidence (`2026-12-22`)

- **Lane:** `lane-vp-w2-2` (`work/vp-close-wave2-lane2-20261222`)
- **Base:** `origin/release/1.0.0` @ `15db1e1a77a`
- **Environment:** `linux_aarch64` (`spark-f0ce`)
- **Runner:** `bin/local/simple` (`rust_seed`, `stage=seed`, `execution_mode=interpreter`, SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`)
- **Containment:** `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 180`

## Spec & Check Results

| Check | Result | Executed |
|---|---|---|
| `test/01_unit/compiler/interpreter/f32_matrix_precision_spec.spl` | PASS | 15/15 |
| `test/01_unit/compiler/interpreter/f32_precision_spec.spl` | PASS | 8/8 |
| `test/01_unit/compiler/95.interp/interpreter/int_pow_semantics_parity_spec.spl` (`SIMPLE_RUST_SEED_WARNING=0`) | PASS | 4/4 |
| `test/01_unit/bugs/llvm_integer_pow_wrap_spec.spl` | PASS | 1/1 |
| `test/01_unit/compiler/backend/seed_by_value_param_relink_residual_spec.spl` | FAIL | 4/11 (`bin/local/simple` predates rebuilt `6ffd5224` seed fixes; JIT twin already fails on PR `#18265`/`#18318`) |
| `test/01_unit/compiler/backend/stored_array_value_semantics_spec.spl` | FAIL | 0/2 (`bin/local/simple`; exit-taken path aliasing remains TODO `1545`) |
| `test/01_unit/app/mcp_unit/mcp_pipeline_tools_spec.spl` & `doc/06_spec/01_unit/app/mcp_unit/mcp_pipeline_tools_spec.md` | ABSENT | Confirmed deleted |

## Bug Verdicts (all `5` honestly retained `verification_pending`)

1. `stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17` — `stored_array_value_semantics_spec.spl` `0/2` FAIL on local seed `8fa24ec3`; exit-taken path aliasing still requires exit-edge-only copy or runtime COW design (TODO `1545`).
2. `BUG-INT-POW-NARROW-WIDTH-NO-WRAP-20261209` — `int_pow_semantics_parity_spec.spl` `4/4` PASS (`SIMPLE_RUST_SEED_WARNING=0`), `llvm_integer_pow_wrap_spec.spl` `1/1` PASS; still awaits qualified `--features llvm` native producer (`blk_i1_llvm_native_backend`).
3. `BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210` — `f32_matrix_precision_spec.spl` `15/15` PASS, `f32_precision_spec.spl` `8/8` PASS; still awaits `cargo test -p simple-compiler --features llvm` and end-to-end LLVM native-build (`blk_w3b_llvm_mixed_f32_native`).
4. `mcp_pipeline_tools_spec_no_code_under_test_2026-12-22` — confirmed vacuous spec & generated manual are absent; still awaits CU-015 non-spec retirement governance rule (`blk_post_merge_close_evidence`).
5. `seed_by_value_param_relink_residual_jit_divergence_2026-12-16` — `seed_by_value_param_relink_residual_spec.spl` `4/11` FAIL on local seed `8fa24ec3` (rebuilt `6ffd5224` seed was `11/11`, JIT twin fails on PR `#18265`/`#18318` + MIR `collect_take_sites`); existing blocker `blk_o1_b9_mir_jit_divergence` remains active.
