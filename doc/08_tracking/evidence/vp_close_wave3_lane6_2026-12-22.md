# Wave 3 Lane 6 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `530b9475165439a443064b6f1d52ee5c885ac8bd` (post-`#19637`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation; `crc32_kat.spl` also retried at `MemoryMax=8G`)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (`compile <src> --format=native --backend=cranelift -o <out>`)
- **Local Rust seed (`bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `native_text_bracket_index_no_string_lowering_2026-07-17` | P3 | **closed** | Completes dual-backend acceptance (prior LLVM Stage-3 PASS recorded 2026-12-18 `plan15-lane-b` — held solely because Cranelift was unavailable in `simple-p3`). On `rc.78` Cranelift ARM64 ELF: Repro 1 (`"café"[0]`, `"café"[3]`) + Repro 2 (`"hello"[1] == "e"`) + tagged concat (`("wo" + "rld")[2]`) PASS (`L2:c\|END`, `L3:é\|END`, `MATCH\|END`, `raw=e/1;tagged=r/1;eq=true`, `REPROS_RC=0`). Specs: `text_bracket_slice_codepoint_lowering_spec.spl` 11/11 PASS, `text_bracket_slice_char_index_spec.spl` 16/16 PASS. |
| `phase2_crc32_i64_width_spill_2026_10_27` | P1 | held (`verification_pending`) | `rc.78` Cranelift compile of `test/fixtures/repro/rel100_c21f_b/crc32_kat.spl` (3 uncached modules) hit `COMPILE_RC=137` under both `4G` and `8G` cgroups during Cranelift codegen. |
| `stage3_numeric_interpolation_slot_corruption_2026-08-13` | P1 | held (`verification_pending`) | `rc.78` Cranelift ELF of `test/fixtures/compiler/native_numeric_interpolation_abi_probe.spl` PASS (`COMPILE_RC=0`, `RUN_RC=0`); `numeric_interpolation_abi_spec.spl` 6/6 PASS. Still held on `blk_blockid_and_stage3` (Stage-3 LLVM `rt_heap_registry_count` codegen confirmation). |
| `class_field_array_dict_bracket_reads_native_unsafe_2026-11-06` | P2 | held (`verification_pending`) | `rc.78` Cranelift ELF of `test/fixtures/compiler/class_field_array_dict/main.spl` PASS (`CLASS_FIELD_ARRAY_DICT_PASS\|checks=21`, `RUN_RC=0`); `class_field_array_dict_index_read_spec.spl` 7/7 PASS. Still held on `blk_s4_ratchet_358_gt_237` (`check-class-field-dict-bracket-read.shs` ratchet `358 > baseline 237`). |
| `stage3_lookup_or_invalid_returns_unrelated_symbol_id_2026-08-18` | P1 | held (`verification_pending`) | `rc.78` Cranelift ELF of `test/fixtures/compiler/nested_enum_field_owner/main.spl` PASS (`NESTED_ENUM_FIELD_OWNER_PASS`, `RUN_RC=0`). Still held on `blk_w3_l2_stage3_bootstrap_selfhost`. |
| `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28` | P1 | held (`verification_pending`) | `rc.78` Cranelift compile of `test/fixtures/seed_byte_len_scope/main.spl` failed MIR lowering (`COMPILE_RC=1`, `byte_len receiver is not text`). Still held on `blk_stage2_bootstrap`. |
| `iterator_collect_generic_restoration_2026-07-17` | P3 | held (`verification_pending`) | Held on `blk_native_llvm_collect_verify_20261219` (nested trait bounds, associated equality bounds, const generics / TODO 1225). |

## Exact Commands Run

- `rc.78` Cranelift probes (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 $RC78 compile <src> --format=native --backend=cranelift -o <out> && <out>`):
  - `text_bracket_repros.spl`: `COMPILE_RC=0`, `REPROS_RC=0`, stdout `L2:c|END\nL3:é|END\nMATCH|END\nraw=e/1;tagged=r/1;eq=true`
  - `cafe_idx.spl`: `COMPILE_RC=0`, `CAFE_RC=0`, stdout `L2:b L3:é`
  - `text_idx_probe.spl`: `COMPILE_RC=0`, `TIDX_RC=0`, stdout `c0=h c4=o`
  - `test/fixtures/repro/rel100_c21f_b/crc32_kat.spl`: `COMPILE_RC=137` (`4G` and `8G`)
  - `test/fixtures/compiler/native_numeric_interpolation_abi_probe.spl`: `COMPILE_RC=0`, `RUN_RC=0`
  - `test/fixtures/compiler/class_field_array_dict/main.spl`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `CLASS_FIELD_ARRAY_DICT_PASS|checks=21`
  - `test/fixtures/compiler/nested_enum_field_owner/main.spl`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `NESTED_ENUM_FIELD_OWNER_PASS`
  - `test/fixtures/seed_byte_len_scope/main.spl`: `COMPILE_RC=1` (`MIR lowering error: byte_len receiver is not text`)
- Seed interpreter specs (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple test <spec> --mode=interpreter`):
  - `test/01_unit/compiler/mir/text_bracket_slice_codepoint_lowering_spec.spl`: 11/11 PASS
  - `test/01_unit/bugs/text_bracket_slice_char_index_spec.spl`: 16/16 PASS
  - `test/01_unit/compiler/backend/numeric_interpolation_abi_spec.spl`: 6/6 PASS
  - `test/01_unit/compiler/50.mir/class_field_array_dict_index_read_spec.spl`: 7/7 PASS
  - `test/01_unit/compiler/driver/build_mode_resolver_spec.spl`: 6/6 PASS
