# Stage-4 (`dd6ad615d4f`) Bug Verification & Closure Evidence — Batch 2 (2026-12-21)

- **Immutable Stage-4 lineage:** `dd6ad615d4f2a5d4490a451d4b5231d5be95be79` (`/home/yoon/dev/rel100-p3-verify`, `dirty=0`)
- **Binaries exercised:**
  - `p4/simple`: `sha256:303df736aef71977924542e08e48a4c0e01e6ca0c33c5e9f45295528f3d66ab7` (`70M`, `PHASE=4`, `Simple v1.0.0-rc.1`)
  - `p4/essentials/simple_cli`: `sha256:34ed7da71c66bdcb4934b72203f8228423df1cb2bed6093c04440ca8d9e713b9` (`70M`, `Simple v1.0.0-rc.1`)
  - Rust bootstrap seed (`route=interp` unit specs): `sha256:d99f98ab558214aa45ff744ea7b945db997c91c5e7de6ebf788c93d21c133bab` (`src/compiler_rust/target/bootstrap/simple`)
- **Authoring base commit:** `5d5312b6deaf382ce591a88f3558d2a60bf806e7` (`origin/release/1.0.0`)

## Summary Table

| Lane | Bug ID | Severity | Decision | Key Evidence |
|---|---|---|---|---|
| A | `interpret_compiler_diagnostics_pollute_program_stdout_2026_11_30` | P1 | **closed** | `p4/essentials/simple_cli -c 'print 6 * 7'` -> `rc=0`, strictly `1` line `42` on stdout, `27` diagnostic lines on stderr; `interpret_output_policy_spec.spl` `1/1 PASS`, `interpret_stdout_isolation_prevention_spec.spl` `2/2 PASS`. |
| B | `phase2_compact_rti_imported_optional_result_2026-10-27` | P1 | **closed** | `p4/simple native-build` of `test/fixtures/lockless_map_i64/native_contract.spl` -> `15/15` linked, `18/18` SMF-packaged, `LOCKLESS_MAP_NATIVE_CONTRACT_PASS` (`rc=0`); `nested_optional_generic_struct_match_mir_spec.spl` `2/2 PASS`, `nested_optional_text_nil_pattern_spec.spl` `7/7 PASS`. |
| C | `text_from_codepoints_empty_text_phase2_native_2026_11_03` | P1 | **closed** | `p4/simple native-build` probes -> `CP_PROBE empty_len=0 hello=Hello hello_len=5 multi_len=4 c_a=A` + `cp_roundtrip_check` `len=4 bytes_len=10 rt_len=4 rt0=65 rt1=233 rt2=54620 rt3=128512 RT_OK` (`rc=0`); fixed stale byte-vs-char assertion in `text_codepoints_roundtrip_spec.spl` (`5/5 PASS`); `utf8_codepoint_len_guard_spec.spl` `3/3 PASS`. |
| D | `pure_simple_parser_mut_pattern_paren_lambda_divergence_2026-12-09` | P1 | **closed** | Option 1 + capture decision resolved (2026-12-11). `p4/simple native-build` probe of `Some(mut x)` + `\(a, b):` / `\():` / `\(v):` -> `MPPL_PROBE res=23` / `MPPL_OK` (`rc=0`); `mut_pattern_and_paren_lambda_spec.spl` `12/12 PASS`, `match_lambda_capture_scope_spec.spl` `12/12 PASS`. |
| E | `cranelift_narrow_negation_zero_width_2026-11-06` | P1 | **verification_pending** | `p4/simple native-build --backend=cranelift` on `negate_narrow.spl` exited `122` (`SIGABRT -134`, `NAMED TRAP spl_cranelift_new_aot_module_config_v2` from `src/runtime/runtime_cranelift_bridge_stub.c`). Producer capability gap, not a defect in `negate_narrow.spl`. |
| F | `deployed_selfhost_env_set_miscompile_segv_2026-07-14` | P1 | **verification_pending** | `check-env-runtime-abi.shs --binary p4/essentials/simple_cli` -> `env_runtime_abi_native=pass`, `env_runtime_abi_source=pass` (`rc=0`); `--native-build p4/simple` -> `env_runtime_abi_native_build=pass`, `env_runtime_abi_source=pass` (`rc=0`). Kept `verification_pending` awaiting issue `#497` tagged packaged release asset. |

## Detailed Receipts

### Lane A — `interpret_compiler_diagnostics_pollute_program_stdout_2026_11_30`
- `SIMPLE_LIB=src timeout 60 p4/essentials/simple_cli -c 'print 6 * 7'` -> `LANE_A_C_RC=0`, `STDOUT_LINES=1 STDOUT_VAL=42`, `STDERR_LINES=27`.
- `SIMPLE_LIB=src env -u SIMPLE_BINARY seed test --no-db test/01_unit/compiler/interpret_output_policy_spec.spl` -> `1 total, 1 passed, 0 failed` (`rc=0`).
- `SIMPLE_LIB=src env -u SIMPLE_BINARY seed test --no-db test/02_integration/compiler/interpret_stdout_isolation_prevention_spec.spl` -> `2 total, 2 passed, 0 failed` (`rc=0`; note: `test_runner_single.spl` binds `SIMPLE_BINARY` to the invoking Rust seed for the child, so `it 2` executed the seed child while Stage-4 `p4/essentials/simple_cli -c 'print 6 * 7'` isolation was verified directly above).

### Lane B — `phase2_compact_rti_imported_optional_result_2026-10-27`
- `p4/simple native-build --runtime-bundle core-c-bootstrap --threads 2 --low-memory --source src/lib --entry test/fixtures/lockless_map_i64/native_contract.spl` -> `LANE_B_BUILD_RC=0`, `link objects 15/15`, `smf_package 18/18`, stdout `LOCKLESS_MAP_NATIVE_CONTRACT_PASS`, `LANE_B_RUN_RC=0`.
- `nested_optional_generic_struct_match_mir_spec.spl` -> `2 total, 2 passed, 0 failed` (`rc=0`).
- `nested_optional_text_nil_pattern_spec.spl` -> `7 total, 7 passed, 0 failed` (`rc=0`).
- Note: `lockless_map_i64_spec.spl` timed out in the combined 180s batch run and is not relied upon for closure.

### Lane C — `text_from_codepoints_empty_text_phase2_native_2026_11_03`
- `p4/simple native-build` on `text_codepoints_probe.spl` -> `CP_PROBE empty_len=0 hello=Hello hello_len=5 multi_len=4 c_a=A`.
- `p4/simple native-build` on `cp_roundtrip_check.spl` -> `CP_RT_BUILD_RC=0`, `len=4 bytes_len=10 rt_len=4 rt0=65 rt1=233 rt2=54620 rt3=128512`, `RT_OK`, `CP_RT_RUN_RC=0`.
- Fixed `test/01_unit/lib/common/encoding/text_codepoints_roundtrip_spec.spl:17` from `assert_equal(t.len(), 1 + 2 + 3 + 4)` to `assert_equal(t.len(), 4)` + `assert_equal(t.bytes().len(), 1 + 2 + 3 + 4)` -> `5 total, 5 passed, 0 failed` (`rc=0`).
- `utf8_codepoint_len_guard_spec.spl` -> `3 total, 3 passed, 0 failed` (`rc=0`).

### Lane D — `pure_simple_parser_mut_pattern_paren_lambda_divergence_2026-12-09`
- `p4/simple native-build` on `mut_pat_paren_lambda_probe.spl` (`Some(mut x)`, `\(a, b): a + b`, `\(): 7`, `\(v): v + 1`) -> `LANE_D_BUILD_RC=0`, `link 1/1`, `smf_package 1/1`, `MPPL_PROBE res=23`, `MPPL_OK`, `LANE_D_RUN_RC=0`.
- `mut_pattern_and_paren_lambda_spec.spl` -> `12 total, 12 passed, 0 failed` (`rc=0`).
- `match_lambda_capture_scope_spec.spl` -> `12 total, 12 passed, 0 failed` (`rc=0`).
- Note: unrelated `parser_fn_lambda_owner_spec.spl` scored `3/4` on seed (`binds and exports the lambda continuation from its concrete owner`) and is not relied upon for closure.

### Lane E — `cranelift_narrow_negation_zero_width_2026-11-06`
- `p4/simple native-build --backend=cranelift` on `test/fixtures/compiler/cranelift_narrow_negation/negate_narrow.spl` -> `LANE_E_BUILD_RC=122`, `worker exit status -134`, `NAMED TRAP spl_cranelift_new_aot_module_config_v2` (`core-c-bootstrap` stub).

### Lane F — `deployed_selfhost_env_set_miscompile_segv_2026-07-14`
- `sh scripts/check/check-env-runtime-abi.shs --binary p4/essentials/simple_cli` -> `LANE_F_BIN_RC=0`, `env_runtime_abi_native=pass`, `env_runtime_abi_source=pass`.
- `SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap sh scripts/check/check-env-runtime-abi.shs --native-build p4/simple` -> `LANE_F_NB_RC=0`, `env_runtime_abi_native_build=pass`, `env_runtime_abi_source=pass`.
