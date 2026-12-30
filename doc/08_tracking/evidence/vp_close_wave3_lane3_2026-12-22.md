# Wave 3 Lane 3 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `a349ec4f1696d66ad5bec3e9ce5caa0d8a6d24ff` (post-`#19629`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (`--format=native --backend=cranelift`; `--backend=llvm` unavailable in this `rc.78` build)
- **Local Rust seed (`bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `optional_text_unwrap_truncates_at_nul_2026-10-25` | P2 | **closed** | Zero `@workaround` markers remain in `src/app/compiler_entrypoint/inventory_scratch.spl`; `rc.78` ARM64 native Cranelift ELF probe (embedded NUL `Some("ab" + "\x00" + "cd")` across `!`, `match`, `if val`, `unwrap()`, `??`) PASS (`a=5 b=5 c=5 d=5 e=5`, rc `0`, `1.44s`); `optional_text_unwrap_nul_spec.spl` 3/3 PASS; new companion prevention spec `test/01_unit/compiler/50.mir/optional_text_unwrap_nul_forms_prevention_spec.spl` 2/2 PASS. |
| `phase2_resource_scope_shell_shadow_2026_10_28` | P2 | **closed** | Zero `@workaround` markers remain in `resource_scope.spl` or `src/app/test_runner/`; `rc.78` ARM64 native Cranelift ELF probe of `test/fixtures/compiler/phase2_native_repro/shell_shadow.spl` PASS (`a=/bin/bash#3`, `PASS shell shadow`, rc `0`); `local_shadows_function_name_spec.spl` 5/5 PASS; `resource_scope_shell_shadow_runtime_spec.spl` 6/6 PASS. |
| `query-native-array-tail-range-20261016` | P2 | **closed** | Zero `@workaround` markers remain in `src/app/cli/_QueryVisibility/query_commands.spl`; `rc.78` ARM64 native Cranelift ELF probe of `test/fixtures/repro/verify_sweep2/b05_a3.spl` PASS (`PASS eqord/dictpayload/tailrange/unitalias`, rc `0`, `0.92s`); `array_range_unwrap_enum_lowering_spec.spl` 2/2 PASS; new companion prevention spec `test/01_unit/compiler/50.mir/array_tail_range_join_prevention_spec.spl` 2/2 PASS. |
| `native_optional_fn_payload_binding_arity_mir_2026_10_20` | P2 | held (`verification_pending`) | `rc.78` Cranelift native ELF of `test/fixtures/repro/verify_sweep2/b05_b3.spl` PASS (`PASS resulttuple/optfn/concat`, rc `0`) and `phase3_misc_container_callable_lowering_spec.spl` 10/10 PASS; **7 `stage2 workaround` comments remain** in `src/compiler/80.driver/driver_build/parallel.spl`. |
| `native_text_scalar_validation_failure_2026_10_18` | P2 | held (`verification_pending`) | `rc.78` Cranelift native ELF of `test/fixtures/repro/compiler/char_wire_scalar_cast/main.spl` PASS (`CHAR_WIRE_ASCII_VALID=true`, `CHAR_WIRE_SCALAR_CAST_PASS`, rc `0`) and `text_scalar_validation_tagged_abi_spec.spl` 4/4 PASS; **active `@workaround` remains** at `test/fixtures/repro/compiler/char_wire_scalar_cast/main.spl:8`. |
| `stage2_mir_shard_flat_pool_text_len_minus1_2026_10_22` | P2 | held (`verification_pending`) | `abi_interface_nil_guard_spec.spl` 2/2 PASS; **`test/01_unit/compiler/frontend/flat_pool_invalid_text_guard_spec.spl` failed 0/1** on interpreter. |
| `optional_try_nominal_owner_missing_2026_10_21` | P2 | held (`verification_pending`) | `optional_try_nominal_owner_spec.spl` 2/2 PASS; `test/fixtures/native_optional_try_owner/main.spl` is absent and LLVM+Cranelift producer run remains pending. |

## Exact Commands Run

- Interpreter specs: `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple test <spec> --mode=interpreter`
- `rc.78` native Cranelift probes: `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout <60|90> $RC78 compile <src> --format=native --backend=cranelift -o <out> && <out>`
  - inline NUL unwrap probe: `a=5 b=5 c=5 d=5 e=5`, `OPT_NUL_RUN_RC=0` (`1.44s`)
  - `test/fixtures/compiler/phase2_native_repro/shell_shadow.spl`: `a=/bin/bash#3`, `PASS shell shadow`, `RUN_RC=0`
  - `test/fixtures/repro/verify_sweep2/b05_a3.spl`: `PASS eqord`, `PASS dictpayload`, `PASS tailrange`, `PASS unitalias`, `B05A3_RUN_RC=0` (`0.92s`)
  - `test/fixtures/repro/verify_sweep2/b05_b3.spl`: `PASS resulttuple`, `PASS optfn`, `PASS concat`, `RUN_RC=0`
  - `test/fixtures/repro/compiler/char_wire_scalar_cast/main.spl`: `CHAR_WIRE_ASCII_VALID=true`, `CHAR_WIRE_SCALAR_CAST_PASS`, `RUN_RC=0`
