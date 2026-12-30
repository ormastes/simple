# Wave 3 Lane 4 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `2e51f676a896222d0b30eee971f2d0c2bcf73fe1` (post-`#19631`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (`--format=native --backend=cranelift`)
- **Local Rust seed (`bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `native-result-ok-record-inference-20261018` | P2 | **closed** | Zero `@workaround` markers in `src/app/bootstrap_builder/native_group_provisional_runtime.spl`; `rc.78` ARM64 native Cranelift ELF probe of `test/fixtures/repro/verify_sweep2/b05_b2.spl` PASS (`PASS resulttuple`, `PASS resultrecord`, rc `0`, `0.36s`); new reproducer `test/01_unit/compiler/50.mir/result_ok_record_with_array_spec.spl` 2/2 PASS; new prevention `test/01_unit/compiler/50.mir/result_ok_record_err_prevention_spec.spl` 2/2 PASS. |
| `native_array_concat_dispatch_bootstrap_2026_10_16` | P2 | held (`verification_pending`) | `rc.78` Cranelift native ELF probe of `[u8]`/`[text]` `.concat` PASS (`bytes=4 text=2 hi:there`, rc `0`); **HOWEVER** `array_concat_spec.spl` failed `0/1` and `array_concat_append_lowering_spec.spl` failed `11/14` (`[none]` on struct-field, local, and call-return `.concat`). |
| `interp_uint_mixed_int_arith_diverges_from_jit_2026-11-06` | P2 | held (`verification_pending`) | `rc.78` Cranelift native ELF probe matches wrapping semantics (`u8_add_expr=4 u8_sub_expr=16 u32_add_expr=205032704`, rc `0`, `0.68s`); `jit_narrow_unsigned_wrap` 4/4, `u8_times_wider_int_widens` 2/2, `u32_wrap_arith` 15/15, `same_width_unsigned_binop` 8/8 PASS; `narrow_unsigned_consumer_widening_spec.spl` `11/12` (1 residual fail). |
| `rt_process_run_with_limits_no_c_owner_2026-10-25` | P2 | held (`verification_pending`) | Confirmed C owners exist (`src/runtime/runtime_process.c:3151`, `src/runtime/runtime_native.c:23999`); `native_runtime_tuple_result_abi_spec.spl` 7/7 PASS; `runtime_tuple_result_facade_census_spec.spl` timed out at 90s. |
| `stage2_sanity_reverse_reference_publish_refused_2026_10_22` | P2 | held (`verification_pending`) | `reverse_reference_batch_writeback_spec.spl` 2/2 PASS; Stage-2 `SIMPLE_BOOTSTRAP=1` sanity probe pending. |

## Exact Commands Run

- Interpreter specs: `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple test <spec> --mode=interpreter`
- `rc.78` native Cranelift probes: `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 60 $RC78 compile <src> --format=native --backend=cranelift -o <out> && <out>`
  - `test/fixtures/repro/verify_sweep2/b05_b2.spl`: `PASS resulttuple`, `PASS resultrecord`, `B05B2_RUN_RC=0` (`0.36s`)
  - array concat probe: `bytes=4 text=2 hi:there`, `CONCAT_RUN_RC=0`
  - uint arith probe: `u8_add_typed=4 u8_sub_typed=16 u32_add_typed=205032704`, `u8_add_expr=4 u8_sub_expr=16 u32_add_expr=205032704`, `UINT_RUN_RC=0` (`0.68s`)
