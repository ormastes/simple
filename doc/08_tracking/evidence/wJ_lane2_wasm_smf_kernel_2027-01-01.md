# Wave J Lane 2 — WASM f64 Oracle Closure + SMF Stale Row & Kernel Launch Dim Fixes (2027-01-01)

- **Host:** `linux_x86_64`
- **Admitted Pure-Simple Stage-2 LLVM Binary (for WASM native verification & compiler `check`):**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple`
  - `source_sha`: `6082bb045e6572be1eb6aca7aac008ec0be2198d`
  - `sha256`: `8174f449ba826051e0bb3e93dda59d7d8cf8f772115fd817c0d2053f2c7c4bda`

## 1. CLOSED — `wasm_interp_float_oracle_mismatch_2026-12-31` (P2, `allowed_common_global`)

- **Root Cause:** In `src/lib/nogc_sync_mut/js/wasm/wasm_numeric.spl` and `wasm_numeric_ops.spl`, f64 arithmetic relied on untyped/coerced helper paths and omitted 32-bit wrapping (`wasm_wrap32`) on `i32 -> f32/f64` conversions, diverging from IEEE-754 oracle bits on edge cases (`1.5 / 4294967295.0`, `inf + inf`, `(-2^63) + (-2^63)`, canonical NaN, and wrapped i32 conversions).
- **Fix:** Added `wasm_f64_add_bits`, `wasm_f64_sub_bits`, `wasm_f64_mul_bits`, `wasm_f64_div_bits` with explicit `: f64` annotations in `wasm_numeric.spl`, wired them in `wasm_numeric_ops.spl`, and applied `wasm_wrap32` on i32->f32/f64 conversions. Bumped `simple_nogc_sync_mut` minor version in `config/build/carbon_lib_packs.sdn`.
- **Verification:**
  - Reproducer: `test/01_unit/lib/nogc_sync_mut/js/wasm/wasm_f64_oracle_repro_spec.spl` -> **5/5 PASS, 0 failed**.
  - Prevention: `test/01_unit/lib/nogc_sync_mut/js/wasm/wasm_f64_oracle_prevention_spec.spl` -> **4/4 PASS, 0 failed**.
  - Stage-2 `check` (`wasm_numeric.spl` + `wasm_numeric_ops.spl`) -> **WASM_S2_RC=0** (`✓ Semantic check passed with complete syntax and semantic coverage (2 file(s))`, 1.8s).
  - Stage-2 LLVM native probe (`$S2 native-build --backend llvm` on modified library sources): **`WASM_S2_PROBE_DONE fails=0`** (exact IEEE-754 bits verified for `1.5/4294967295.0`, `inf+inf`, `(-2^63)+(-2^63)`, NaN, and wrapped i32 conversions).

## 2. VERIFICATION_PENDING — `smf_stale_row_stops_simple_run_2026-12-31` (P2)

- **Root Cause:** `smf_cached_admit_path` in `src/compiler/80.driver/driver_api_interpret.spl` checked `smf_manifest_entry_iface_verdict` before `smf_manifest_entry_matches_source`, causing any source edit that changed an interface to abort `simple run` with `SMF-E-IFACE-MISMATCH` instead of treating the stale row as a cache miss and falling back to full interpret.
- **Fix:** Check `smf_manifest_entry_matches_source` BEFORE `smf_manifest_entry_iface_verdict` so edited source triggers a cache miss (`None` -> full interpret), while a corrupted or missing `iface_digest` over unchanged source is still refused fail-closed (`SMF-E-IFACE-MISMATCH` / `SMF-E-IFACE-MISSING`). Updated `test/01_unit/compiler/80.driver/rb_load_cached_admission_spec.spl` accordingly.
- **Verification:**
  - Reproducer: `test/01_unit/compiler/80.driver/smf_stale_row_iface_edit_repro_spec.spl` -> **PASS**.
  - Prevention: `test/01_unit/compiler/80.driver/smf_stale_row_iface_edit_prevention_spec.spl` -> **PASS**.
  - Existing suite: `test/01_unit/compiler/80.driver/rb_load_cached_admission_spec.spl` -> **9/9 PASS**.
  - Stage-2 HIR lowering of `compiler.driver.driver_api_interpret`: `succeeded=1, failed=0`.
  - Held `verification_pending` awaiting Stage-2 compiler rebuild containing this driver fix.

## 3. VERIFICATION_PENDING — `kernel_launch_dim_needs_annotation_2026-12-31` (P3)

- **Root Cause:** `computed_value_type` in `src/compiler/20.hir/hir_lowering/_Expressions/kernel_launch.spl` did not resolve `ConvertCall`, `Cast`, `MethodCall`, `Call`, `Block`, `If`, `IfChain`, `MatchCase`, or `Unary` expressions, rejecting valid integer launch dimensions such as `block: f.to_i64() / 2` and `val g = if c: 2 else: 3; grid: g` unless explicitly annotated.
- **Fix:** Extended `computed_value_type` to infer types for those expression kinds using private module helpers (`_kl_primitive_method_type`, `_kl_join_types`) and `if val fn_ty = info.type_:` (zero public `compiler_hir` ABI change).
- **Verification:**
  - Reproducer: `test/01_unit/compiler/20.hir/kernel_launch_dim_inferred_repro_spec.spl` -> **3/3 PASS, 0 failed**.
  - Prevention: `test/01_unit/compiler/20.hir/kernel_launch_dim_inferred_prevention_spec.spl` -> **2/2 PASS, 0 failed**.
  - Existing suite: `test/01_unit/compiler/20.hir/kernel_launch_lowering_spec.spl` -> **8/8 PASS, 0 failed**.
  - Stage-2 `check src/compiler/20.hir/hir_lowering/_Expressions/kernel_launch.spl` -> **KL_S2_RC=0**, `369/369` modules (`9:24.92`, `5,105,592 kB` Max RSS, `✓ Semantic check passed with complete syntax and semantic coverage (1 file(s))`).
  - Held `verification_pending` awaiting Stage-2 compiler rebuild containing this HIR fix.
