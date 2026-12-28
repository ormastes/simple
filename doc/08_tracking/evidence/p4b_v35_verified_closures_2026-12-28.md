# P4b Verified Closures — Batch V35 (2026-12-28, Linux x86_64)

- **Host:** Linux `x86_64`
- **Source SHA:** `6dc2edd5da282f8337450629f00682030da34866`
- **Refreshed Stage 4b (`simple` release, `--compile-mode=file`, default MIR checkpoint interval):** `sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`

## Verified Bugs Closed in Batch V35 (3)

| Bug ID | Severity | P4b Stage 4 / Unit Verification Evidence |
|---|---|---|
| `stage3_selfhost_vtable_field_offset_relro_segv_2026-08-06` | P1 | Full P3b->P4a->P4b self-host completed cleanly with 0 RELRO SEGVs; cross-module `LayoutPayload`/`LayoutMaker` vs `DecoyLayout` native probe built and executed on refreshed P4b (`build=0, out=84`); `ctor_omitted_field_read_native_spec.spl` 3/3 PASS |
| `native_exists_filter_lambda_counts_absent_2026-12-24` | P2 | `exists_value_filter_unwrap_lowering_spec.spl` 10/10 PASS; `exists_on_plain_scalar_prevention_spec.spl` 4/4 PASS; P4b LLVM + Cranelift `test/fixtures/repro/bugclose_o1/exists_filter_lambda_counts_absent.spl` build=0 run=0 (`1 true false`) |
| `native_exists_value_float_bool_unwrap_2026-12-24` | P2 | `exists_value_filter_unwrap_lowering_spec.spl` 10/10 PASS; `w10f_exists_bool_places_spec.spl` 5/5 PASS; P4b LLVM + Cranelift `test/fixtures/repro/bugclose_o1/exists_value_float_bool_unwrap.spl` build=0 run=0 (`nil 1.5`, 4 lines) |
