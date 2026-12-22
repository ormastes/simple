# Wave 3 Lane 5 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `eaecc8c8b5120ca4a7b3864ea5da3be685860b7e` (post-`#19634`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (`compile <src> --format=native --backend=cranelift -o <out>`)
- **Local Rust seed (`bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Cranelift Backend Verification on `rc.78`

- `compile <src> --format=native --backend=bogus_xyz` fails with `BACKEND_PLUGIN_NOT_FOUND: built-in backend provider not found: bogus_xyz` (exit `1`), confirming `--backend=cranelift` selects the real Cranelift provider.
- Disassembly of `rc.78` `bin/simple-runtime` confirms `spl_cranelift_new_aot_module_config_v2` links the real Rust Cranelift AOT bridge (`simple_compiler::codegen::cranelift_sffi::strict_abi_text` and `target_lexicon`), not `src/runtime/runtime_cranelift_bridge_stub.c`. (`native-build --backend cranelift` still rejects with `BUILD-MODE-E-CAPABILITY`; `compile --format=native --backend=cranelift` is the live Cranelift native ELF route.)

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `cranelift_narrow_negation_zero_width_2026-11-06` | P1 | **closed** | `rc.78` Cranelift ARM64 ELF of `test/fixtures/compiler/cranelift_narrow_negation/negate_narrow.spl`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `-1`, `1`, `-1`, `-2147483648`, `7`, `-128`, `-32768`, `-300`. Disassembly of `negate_i8`/`negate_i16`/`negate_i32` shows `mov x4, #0; sub x4, x4, x0; sxt{b,h,w} x0, w4; ret`. Zero `@workaround` markers. `reproducer=test/02_integration/compiler/backend/cranelift_narrow_negation_spec.spl`, `prevention=test/01_unit/compiler/70.backend/cranelift_narrow_negation_prevention_spec.spl`. Follow-up finding: separate fixture `test/fixtures/compiler/cranelift_narrow_binop/wrap_signed.spl` (`cranelift_signed_narrow_binop_no_wrap_2026-11-06`) exits `1` (`add8(127, 1) = 128`, not `-128`) on `rc.78` Cranelift. |
| `backend_cranelift_signed_div_rem_int_min_neg_one_unguarded_2026-12-12` | P2 | **closed** | `rc.78` Cranelift ARM64 ELF of signed `INT_MIN / -1` and `INT_MIN % -1` across `i8`/`i16`/`i32`/`i64`: `COMPILE_RC=0`, `RUN_RC=0` (`i8=128,0`, `i16=32768,0`, `i32=2147483648,0`, `i64=-9223372036854775808,0`). Disassembly confirms `mov x9, #-1; cmp x7, x9; b.eq` guard before `sdiv x11, x6, x7` in `div64` and `div8`. `cranelift_codegen_state_div_guard_spec.spl` 5/5 PASS, `cranelift_signed_div_guard_prevention_spec.spl` 1/1 PASS, `int_div_guard_inline_spec.spl` 11/11 PASS. |
| `native_tuple_spill_clobber_across_call_2026-07-19` | P2 | held (`verification_pending`) | `rc.78` Cranelift ARM64 ELF of `test/fixtures/compiler/native_tuple_spill_across_call.spl` PASS (`TUPLE_SPILL_PASS 17,37,true|91,99,false`, rc `0`); zero `@workaround` in `src/lib/nogc_sync_mut/sffi/spl_fonts.spl`. Held on `blk_simpleos_x86_64_qemu` (OVMF desktop QEMU boot receipt). |
| `mcp_native_score_conversion_2026_10_12` | P1 | held (`verification_pending`) | `rc.78` Cranelift ARM64 ELF of `test/fixtures/repro/verify_sweep2/b01_nul_f64.spl` PASS (`PASS nul len`, `PASS to_int`, rc `0`); `float_to_int_saturation_mir_spec.spl` 4/4 PASS. Workaround still present at `src/app/mcp/main_lazy_ctx_tools.spl:896`; full MCP link qualification pending. |
| `mcp_native_source_form_gaps_2026_10_11` | P1 | held (`verification_pending`) | `rc.78` Cranelift ARM64 ELF of `test/fixtures/compiler/struct_literal_order/main.spl` PASS (`ok`, rc `0`). Workaround still present at `src/app/mcp/main_static_tools.spl:255`. |
| `enum_bare_name_collision_registry_2026-08-01` | P1 | held (`verification_pending`) | `rc.78` Cranelift ARM64 ELF of `test/fixtures/compiler/imported_enum_owner_identity/main.spl` PASS (`imported-enum-owner: pass`, rc `0`). Held on `blk_coordinated_abi_lane` (owner decision and coordinated ABI lane). |
| `mir_text_bytes_unresolved_inferred_trim_receiver_2026-10-23` | P2 | held (`verification_pending`) | `rc.78` Cranelift ARM64 ELF compact `trim().bytes()` probe PASS (`len=3 b0=97 b1=98 b2=99`, rc `0`); `text_bytes_inferred_trim_receiver_spec.spl` 3/3 PASS. Fixture `b00_e.spl` rejected `Res.Ok(nil)` at line 25 (nil-outside-unsafe rule); `@workaround` still present at `src/lib/common/sdn/parser.spl:33` pending `test_runner_build`. |
| `mir_dict_read_bare_struct_provenance_2026-11-07` | P1 | held (`verification_pending`) | `test/fixtures/compiler/dict_read_struct_owner_provenance/main.spl` failed source closure without fixture import root (`unresolved import 'fixtures.compiler.dict_read_struct_owner_provenance.other'`). Held on `blk_stage3_compiler_cli`. |

## Exact Commands Run

- `rc.78` Cranelift probes: `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 $RC78 compile <src> --format=native --backend=cranelift -o <out> && <out>`
  - `negate_narrow.spl`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `-1\n1\n-1\n-2147483648\n7\n-128\n-32768\n-300`
  - `wrap_signed.spl`: `COMPILE_RC=0`, `RUN_RC=1` (diagnostic `add8(127, 1)` printed `add8=128`, `ADD8_RC=0`)
  - `cl_sdiv_guard.spl` (`div8`/`rem8`/`div16`/`rem16`/`div32`/`rem32`/`div64`/`rem64` at `INT_MIN` and `-1`): `COMPILE_RC=0`, `RUN_RC=0`, stdout `i8=128,0\ni16=32768,0\ni32=2147483648,0\ni64=-9223372036854775808,0`
  - `native_tuple_spill_across_call.spl`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `TUPLE_SPILL_PASS 17,37,true|91,99,false`
  - `b01_nul_f64.spl`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `PASS nul len\nPASS to_int`
  - `struct_literal_order/main.spl`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `ok`
  - `imported_enum_owner_identity/main.spl`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `imported-enum-owner: pass`
  - `trim_bytes_probe.spl`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `len=3 b0=97 b1=98 b2=99`
- Interpreter specs (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple test <spec> --mode=interpreter`):
  - `test/01_unit/compiler/70.backend/cranelift_narrow_negation_prevention_spec.spl`: 2/2 PASS
  - `test/01_unit/compiler/mir/cranelift_codegen_state_div_guard_spec.spl`: 5/5 PASS
  - `test/01_unit/compiler/mir/cranelift_signed_div_guard_prevention_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/mir/int_div_guard_inline_spec.spl`: 11/11 PASS
  - `test/01_unit/compiler/mir/text_bytes_inferred_trim_receiver_spec.spl`: 3/3 PASS
  - `test/01_unit/compiler/mir/float_to_int_saturation_mir_spec.spl`: 4/4 PASS
