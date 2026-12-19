# Frozen Stage 2 `if val x = dict.get(k)` binds Option box instead of text payload (`_tls_end` AV at `result_err_layout_identity+0x2c`)

- **ID:** `stage2_if_val_text_option_transport_tls_end_2026-11-04`
- **Date:** 2026-11-04
- **Status:** `verification_pending` (`ROOT-FIXED+STAGE2-GATED`) — current tip MIR lowering handles `Dict<i64, text>.get(k)` and `text?` `if val` interpolation via `rt_strcat_tagged` without `rt_value_as_int_wide` or `rt_raw_i64_to_string`; the `# @workaround bug=stage2_if_val_text_option_transport_tls_end_2026-11-04` guard in `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:1590` remains Stage-2-gated until the frozen Stage 2 compiler seed is superseded.

## Symptom

When compiled by the frozen Stage 2 binary, `if val stable_owner = self.array_element_struct_syms.get(base_local.id)` inside `MirLowering.remember_array_index_projection_provenance` could bind the `Option` box rather than the unwrapped `text` payload. Passing `stable_owner` into `result_err_layout_identity` then interpolated garbage text and triggered an access violation (`s4e e0011 _tls_end AV`, frame `result_err_layout_identity+0x2c`).

## Workaround

Commit `dc662dde275` replaced the `if val` binding at `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:1590-1592` with an eager null-coalescing unwrap into a bare `text`:

```simple
# @workaround bug=stage2_if_val_text_option_transport_tls_end_2026-11-04 reason=frozen stage2 can bind the Option box (not the text payload) for `if val x = dict.get(k)`; result_err_layout_identity then interpolates a garbage text (s4e e0011 _tls_end AV, frame result_err_layout_identity+0x2c). Unwrap with ?? into a bare text first.
val stable_owner: text = self.array_element_struct_syms.get(base_local.id) ?? ""
if stable_owner != "":
```

## Verification & Retirement

- Pinned by `test/01_unit/compiler/50.mir/wa_src_lane5_workaround_audit_spec.spl` (verifies `Dict<i64, text>.get(k)` and `text?` `if val` interpolation lower cleanly without `rt_value_as_int_wide` / `rt_raw_i64_to_string` while retaining the Stage 2 guard in `expr_dispatch.spl:1590`).
- Retirement condition: supersede the frozen Stage 2 seed with a build containing the current `50.mir` `if val` / `Option<text>` transport fix and verify Stage 3 MIR lowering passes without the `?? ""` guard.

## Verification Update (2026-12-07, Batch A1-V4, Linux ARM64)

- `cargo test -p simple-compiler --lib stage2_text_optional_unwrap_keeps_string_type_for_byte_at`: `1 passed; 0 failed`
- Dec-5 seed interpreter & JIT on `test/04_smoke/native_text_optional_unwrap_byte_at.spl`: `PASS text_optional_unwrap_byte_at` (`RC=0`)
- Stage-3 LLVM `native-build` on `test/04_smoke/native_text_optional_unwrap_byte_at.spl`: `BUILD_RC=0`, `PASS text_optional_unwrap_byte_at` (`RUN_RC=0`), plus combined probe `p_combined.spl` (`BUILD_RC=0`, `PASS combined_a1_v4`, `RUN_RC=0`)
- Dec-5 seed spec `wa_src_lane5_workaround_audit_spec.spl`: `8/8 PASS`
- Remaining (`wait-verify`): Stage-2/3 bootstrap rebuild superseding frozen Stage-2 seed and verifying MIR lowering without the `?? ""` guard in `expr_dispatch.spl:1590`.

## Verification Update (2026-12-19, `p1vp-v3`, `linux_aarch64`)

- **Verdict:** `verification_pending` (`source_sha=84a3d6579e0`).
- `STAGE2_TIP` (`7c977372...`): `native-build --backend llvm test/04_smoke/native_text_optional_unwrap_byte_at.spl` `BUILD_RC=0`, `PASS text_optional_unwrap_byte_at` (`RUN_RC=0`).
- `SEED_TIP` (`59dced1d...`): `wa_src_lane5_workaround_audit_spec.spl`: `4/8 PASS, 4 FAIL` (`stage2_if_val_text_option_transport_tls_end_2026-11-04` failed with `semantic: error[E1003] explicit type arguments on '_sffi_enum_payload'`).
- **Remaining:** Fix `_sffi_enum_payload` E1003 collision in `wa_src_lane5_workaround_audit_spec.spl` and retire the `@workaround` guard in `expr_dispatch.spl:1585`.
