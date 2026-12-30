# Lane W3-GENERIC-OPT-TUPLE-P1 Evidence Receipt (2026-12-27)

- **Branch:** `work/rel100-w3-gen-opt-tuple-p1-20261227` (base `origin/release/1.0.0`, commit `d7fe03d0de`)
- **Scope:** Audit, fix (where actionable without violating M6/architecture guards), and verify 3 cohesive Wave-3 pure-Simple compiler P1 bugs without directly editing canonical bug shards (`doc/08_tracking/bug/db/*.sdn` / `doc/08_tracking/bug/bug_db.sdn` — single-writer rule):
  1. `native_generic_optional_argument_untyped_2026-12-24`
  2. `native_generic_tuple_other_results_2026-12-24`
  3. `native_undeclared_return_tuple_shifted_2026-12-24`
- **Verification harness:**
  - Seed interpreter unit specs: `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple test --mode=interpreter --no-db`
  - Native AOT LLVM compilation + execution of fixtures through `test.helpers.native_program_run.native_program_output` and `test.helpers.native_modules_run.native_modules_output`

---

## Summary Table

| Bug ID | Root Cause / Audit Finding | Code Fixed in This PR | Remaining Blocker | Recommended Disposition |
|---|---|---|---|---|
| `native_generic_optional_argument_untyped_2026-12-24` | `open_generic_argument.spl` already prints `3 qr 2.5 7 9` natively via prior commits `794b672049` (scalar option propagation) and `2e59a0be79` (`left_value` decode for `str`); container reads `id(d["k"]) ?? 0` (`5`), `id(v_dk) ?? 0` (`5`), `id(xs[0]) ?? 0` (`7`), and `head(xs) ?? 0` (`7`) also already pass natively without word-form mismatch. Live extended audit found one remaining `text?` gap: `val r = id(o); r ?? "none"` and unannotated `id(ot) ?? "none"` still returned `""` because `remember_erased_scalar_call_result` only propagated `scalar_option_handle_type_v1` and omitted `Optional(Str)`. **FIXED NOW.** | Yes — extended `remember_erased_scalar_call_result` (`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`) to preserve `Optional(Str)` + `mark_runtime_value_local` (without setting `option_value_locals`, keeping both Option handles and raw `TAG_HEAP` container text compatible with `rt_unwrap_or_self` + `rt_interp_cstr`). Added regression coverage in `optional_coalesce_and_cast_native_spec.spl`. | None in compiler source; awaits compiled Stage-2 bootstrap proof on next Stage-2 build. | **MOVE TO VP** (`verification_pending` on Stage-2 bootstrap rebuild) |
| `native_generic_tuple_other_results_2026-12-24` | Resume condition in shard: `"open_unproven.spl prints the text of the interpreter"`. Live baseline probe showed `empty o` and `pair p` already passed, while 4 cases still failed: `generic class 102950840230001`, `erased member 40 102950840230001`, `zip mixed 102950840230001`, and `closure qr 4609434218613702656.0`. **ALL 4 FIXED NOW** while preserving `result_try_tuple_nominal_owner`'s fail-closed contract on unproven generic `Result` records (`phase3_misc_container_callable_lowering_spec.spl` 10/10 PASS). | Yes — (1) generic class constructor binding in `class_constructor_type_v1` (`result_tuple_payload.spl`) + concrete generic `Class` projection in `remember_native_tuple_member_hir_type` (`tuple_projection_types.spl`) + `result_try_tuple_payload_type` guard on Optional/Result tuple substitution; (2) decode `erased_scalar_result_types` elements in `lower_tuple_lit` (`method_calls_literals.spl`) and keep proven `Opaque("str")` safe; (3) partial tuple-binder substitution for `Array(Tuple(...))` (`zip` mixed) in `infer_erased_call_result_instance` (`switch_operators_calls.spl`); (4) `tuple_literal_hir_type_v1` fallback + `source_locals` in `erased_callback_hir_bindings_for_call_v1` and `recover_result_tuple_payload` for admitted tuple callback params in `lower_lambda_value_for_type`. `open_unproven.spl` now prints exact interpreter output natively. | None in compiler source; awaits compiled Stage-2 bootstrap proof on next Stage-2 build. | **MOVE TO VP** (`verification_pending` on Stage-2 bootstrap rebuild) |
| `native_undeclared_return_tuple_shifted_2026-12-24` | Same-file untyped tail tuple return (`tail_value_return_type_v1` in `module_callable_types.spl`) is already repaired and verified (6/6 HIR + 6/6 native). Live two-module probe confirms cross-module imported untyped tail tuple return still reads text members as raw addresses (`direct 97626723242001 5 6`, `list 97626723270033 1 2`). | None (held per architectural cache/surface invariant documented in `doc/08_tracking/bug/native_undeclared_return_tuple_shifted_2026-12-24.md`) | Propagating body-inferred tuple return types into `ModuleSurfaceCallable` requires coordinated body retention, hash projection, and sidecar resealing across all 8 cache/fingerprint layers (`module_surface_skeleton_v1.spl:352-383`, `driver_aot_native_output.spl`, `module_surface_semantic_projection.spl`, `native_prelower_object_key.spl:173-179`, `native_build_main.spl` / `unit_offload_cas_v1.spl:360`, `library_unit_iface_v1.spl`, `incremental.spl:1803` / `build_invalidation.spl:339`, `package_index_route.spl:184` / `parse_result_provider_seam_v1.spl:254` / `pack_plan.spl:285`), plus Stage-2 native verification of `dns_native_main.spl` with `730b925063f:src/lib/nogc_async_mut/dns/types.spl`. | **STAYS BLOCKED** (on cross-module `ModuleSurface` + 8-layer cache/fingerprint/sidecar work & Stage-2 DNS repro) |

---

## Detailed Findings & Fixes

### 1. `native_generic_optional_argument_untyped_2026-12-24`

- **Live native probes before fix:**
  - `test/fixtures/compiler/optional_elements/open_generic_argument.spl`: `3 qr 2.5 7 9` (already matched interpreter).
  - Extended probe (`val r = id(o); r ?? "none"` for `o: text?`):
    - `arr 7 0 7 ab 3.5` (including `id(xs[0]) ?? 0` = `7`, `head(xs) ?? 0` = `7`)
    - `dict 5 0 5 hi hi 4.5` (including `id(d["k"]) ?? 0` = `5`, `val v_dk = d["k"]; id(v_dk) ?? 0` = `5`)
    - `field 9 xy 1.5 true`
    - `local 3  2.5` (**FAILURE**: `via_local_t("q" + "r")` returned empty string `""` instead of `"qr"`!)
- **Root cause of remaining `text?` gap:**
  - `remember_erased_scalar_call_result` (`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:11831`) propagated `scalar_option_handle_type_v1` (`i64?`, `f64?`, `bool?`, `char?`) onto `id(o)`'s result local, but omitted `Optional(Str)` (`text?`).
  - When `id(o)` was bound to a local (`val r = id(o); r ?? "none"`) or used in an unannotated coalesce (`print "{id(ot) ?? "none"}"`), `NullCoalesce` saw no `Optional(Str)` on `left_local`, defaulted `result_type` to `MirType.i64()`, and decoded the outer Option handle `left_local` as an integer instead of passing unwrapped `left_value` to `decode_runtime_value(..., Str)`.
- **Fix implemented in this PR:**
  - `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`: In `remember_erased_scalar_call_result`, recognize `HirTypeKind.Optional(HirTypeKind.Str)` arguments (`text_options`) and record `mark_runtime_value_local(result.id)` + `remember_local_hir_type(result.id, scalar_type, 2, 0)` without setting `option_value_locals[result.id]`. Both Option boxes (`o: text?`, `h.ot`, `val ot: text?`) and raw `TAG_HEAP` container elements (`ts[0]`, `dt["k"]`, `val v_dtk = dt["k"]`) flow uniformly through `rt_is_some` -> `rt_unwrap_or_self` -> `rt_interp_cstr`.
- **Live native verification after fix:**
  - `open_generic_argument.spl`: `3 qr 2.5 7 9`
  - Extended matrix (`optional_coalesce_and_cast_native_spec.spl`):
    - `local 3 qr none 2.5`
    - `ifval qr none`
    - `containers 7 ab 5 hi xy`
    - `unann qr qr [] none 3 0 false` (verifies unannotated `id(ot) ?? "none"`, chained `id(id(ot)) ?? "none"`, empty `""`, `None`, `Some(3)` vs `RT_NIL == 3`, `Some(0)`, `Some(false)`)
- **Passing existing `_spec.spl` paths (`>= 2` distinct):**
  - `test/01_unit/compiler/mir/optional_coalesce_and_cast_native_spec.spl` — **8/8 PASS**
  - `test/01_unit/compiler/mir/optional_elements_native_repro_spec.spl` — **3/3 PASS**
  - `test/01_unit/compiler/mir/optional_elements_native_prevention_spec.spl` — **7/7 PASS**
- **Recommended disposition:** **MOVE TO VP** (`verification_pending` on Stage-2 bootstrap rebuild).

---

### 2. `native_generic_tuple_other_results_2026-12-24`

- **Live native probe before fix (`test/fixtures/compiler/generic_tuple_result/open_unproven.spl`):**
  ```text
  generic class 102950840230001
  erased member 40 102950840230001
  zip mixed 102950840230001
  empty o
  closure qr 4609434218613702656.0
  pair p
  ```
  (Expected interpreter output: `generic class qr`, `erased member 5 qr`, `zip mixed qr`, `empty o`, `closure qr 2.5`, `pair p`.)
- **Fixes implemented in this PR (all 4 remaining open cases):**
  1. **Generic class instance in tuple literal (`generic class qr`, `w[0].0.a == 6`, `w2[0].0.a == "qr"`):**
     - `src/compiler/50.mir/_MirLoweringExpr/result_tuple_payload.spl`: Extended `class_constructor_type_v1` with `class_ctor_arg_hir_type_v1` so generic class constructors (`C(a: 6)`) bind all type parameters from constructor arguments into `HirTypeKind.Named(symbol, bound_args)` when every parameter is proven.
     - `src/compiler/50.mir/_MirLoweringExpr/tuple_projection_types.spl`: Allowed concrete generic `SymbolKind.Class` members (no uninstantiated type parameters) in `remember_native_tuple_member_hir_type` so projecting `w[0].0` preserves `C<i64>` / `C<text>` for field reads (`w[0].0.a`).
     - `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`: Guarded `Optional(Tuple(_))` / `Result(Tuple(_), _)` substitution in `infer_erased_call_result_instance` by `result_try_tuple_payload_type(payload) != None` so unproven generic record payloads keep their fail-closed contract (`phase3_misc_container_callable_lowering_spec.spl` 10/10 PASS).
  2. **Erased generic scalar member in tuple literal (`erased member 5 qr`, `erased_multi 5 2.5 true qr`):**
     - `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`: In `lower_tuple_lit`, decode `erased_scalar_result_types` elements via `decode_runtime_value` (unless filling a bare `TypeParam` slot), remember their concrete scalar HIR type, keep proven `Opaque("str")` elements from poisoning `hir_elements_inferred_unsafe`, and remember the resulting `HirTypeKind.Tuple` on `tuple_local` via `keep_inferred_decoded_tuple`.
  3. **Mixed tuple + scalar `zip` (`zip mixed qr`, `zip_left qr 1 9`, `zip_right 9 qr 1`):**
     - `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`: In `infer_erased_call_result_instance`, for `Array(Tuple(...))` return shapes (`fn zip<A, B>(xs: [A], ys: [B]) -> [(A, B)]`), partially substitute only tuple-bound binders (`A -> (text, i64)`) while keeping scalar/non-tuple binders as `TypeParam` (`B`), so tuple members recover their types while scalar tuple slots remain erased/tagged and decode cleanly (`9`, not `72`).
  4. **Float/tuple member read in untyped generic closure (`closure qr 2.5`, `closure_3 qr! 5.0 false`):**
     - `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`: Extended `erased_callback_hir_bindings_for_call_v1` to accept `source_locals` (passed `arg_source_locals` from `lower_call`) and fall back to `tuple_literal_hir_type_v1` so `ap((s, 1.5), \p: ...)` binds `T -> (text, f64)`. In `lower_lambda_value_for_type`, when an erased callback parameter promotes to a `HirTypeKind.Tuple(_)` admitted by `lw.result_try_tuple_payload_type`, recover its native tuple pointer via `lw.recover_result_tuple_payload` (without marking it a runtime-value local) so `p.1` loads as `F64` (`1.5`).
- **Live native verification after fix:**
  - `test/fixtures/compiler/generic_tuple_result/open_unproven.spl` prints exact interpreter output:
    ```text
    generic class qr
    erased member 5 qr
    zip mixed qr
    empty o
    closure qr 2.5
    pair p
    ```
  - Extended matrix (`generic_tuple_other_results_native_prevention_spec.spl`) prints:
    `gen_class_field 6 qr`, `gen_class_str qr 7`, `erased_multi 5 2.5 true qr`, `zip_left qr 1 9`, `zip_right 9 qr 1`, `closure_f64 qr 2.5`, `closure_3 qr! 5.0 false`.
- **Passing existing `_spec.spl` paths (`>= 2` distinct):**
  - `test/01_unit/compiler/mir/generic_tuple_other_results_native_repro_spec.spl` — **1/1 PASS**
  - `test/01_unit/compiler/mir/generic_tuple_other_results_native_prevention_spec.spl` — **6/6 PASS** (now asserts `open_unproven.spl` + extended matrix)
  - `test/01_unit/compiler/mir/generic_tuple_result_native_repro_spec.spl` — **1/1 PASS**
  - `test/01_unit/compiler/mir/generic_tuple_result_native_prevention_spec.spl` — **2/2 PASS**
  - `test/01_unit/compiler/50.mir/phase3_misc_container_callable_lowering_spec.spl` — **10/10 PASS**
- **Recommended disposition:** **MOVE TO VP** (`verification_pending` on Stage-2 bootstrap rebuild).

---

### 3. `native_undeclared_return_tuple_shifted_2026-12-24`

- **Live native two-module probe (`pkg.lib` exporting `fn mk_q(name: text, qtype: i64, qclass: i64): (name, qtype, qclass)` called from `pkg.app`):**
  ```text
  direct 97626723242001 5 6
  list 97626723270033 1 2
  ```
- **Audit result:**
  - Same-file untyped tail tuple return (`tail_value_return_type_v1` in `src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl`) is already repaired and verified (all 6 HIR cases + all 6 native cases pass).
  - Cross-module imported untyped tail tuple return remains open: `module_surface_callable_from_function` (`src/compiler/20.hir/hir_lowering/module_surface_declarations.spl:468`) records only `function_.has_return_type` / `function_.return_type`, so importers see no return type and treat the returned tuple pointer as `Any` (shifting/misreading text/f64/bool/u64 members and crashing on ARM64 when boxed into a list).
  - Confirmed genuinely blocked per `doc/08_tracking/bug/native_undeclared_return_tuple_shifted_2026-12-24.md`: publishing a body-derived inferred return type in `ModuleSurfaceCallable` makes every importer depend on the callee's body and requires coordinated keep-body rules, semantic hash updates, cache-key updates, and stored sidecar regeneration across all 8 layers:
    1. `src/compiler/80.driver/cache/module_surface_skeleton_v1.spl:352-383` (skeleton blanking + stored sidecars)
    2. `src/compiler/80.driver/driver_aot_native_output.spl:1680` (`driver_native_source_interface_text` file-worker fingerprint)
    3. `src/compiler/20.hir/hir_lowering/module_surface_semantic_projection.spl:647` (`_surface_function` semantic hash)
    4. `src/compiler/80.driver/cache/native_prelower_object_key.spl:173-179` (`SIMPLE_NATIVE_PRELOWER_CACHE=1` interface digest)
    5. `src/app/cli/native_build_main.spl` / `src/app/buildrunner/unit_offload_cas_v1.spl:360` (`--offload-remote` unit key)
    6. `src/compiler/80.driver/driver_build/library_unit_iface_v1.spl` (`pub(package) fn` kept-body digest)
    7. `src/compiler/80.driver/driver_build/incremental.spl:1803` & `src/compiler/80.driver/scv/build_invalidation.spl:339` (signature-only digests)
    8. `src/compiler/80.driver/cache/package_index_route.spl:184`, `src/compiler/80.driver/parse_result_provider_seam_v1.spl:254`, `src/compiler/80.driver/libver/pack_plan.spl:285`
  - Closing condition also requires native Stage-2 execution of `test/03_system/net_service/dns_native_main.spl` against `730b925063f:src/lib/nogc_async_mut/dns/types.spl` (currently 5 untyped tuple-returning functions: `dns_create_header`, `dns_create_question`, `dns_create_rr`, `dns_create_message`, `dns_decode_flags`).
- **Passing existing `_spec.spl` paths (`>= 2` distinct):**
  - `test/01_unit/compiler/20.hir/undeclared_tuple_return_type_spec.spl` — **6/6 PASS**
  - `test/01_unit/compiler/mir/undeclared_tuple_return_native_spec.spl` — **6/6 PASS**
- **Recommended disposition:** **STAYS BLOCKED** (on cross-module `ModuleSurface` + 8-layer cache/fingerprint/sidecar coordination and Stage-2 DNS repro).

---

## Total Verification Summary

All **10 spec files** across the 3 bugs executed cleanly with **50/50 passed, 0 failed, 0 skipped**:
1. `test/01_unit/compiler/mir/optional_coalesce_and_cast_native_spec.spl`: 8/8 PASS
2. `test/01_unit/compiler/mir/optional_elements_native_repro_spec.spl`: 3/3 PASS
3. `test/01_unit/compiler/mir/optional_elements_native_prevention_spec.spl`: 7/7 PASS
4. `test/01_unit/compiler/mir/generic_tuple_other_results_native_repro_spec.spl`: 1/1 PASS
5. `test/01_unit/compiler/mir/generic_tuple_other_results_native_prevention_spec.spl`: 6/6 PASS
6. `test/01_unit/compiler/mir/generic_tuple_result_native_repro_spec.spl`: 1/1 PASS
7. `test/01_unit/compiler/mir/generic_tuple_result_native_prevention_spec.spl`: 2/2 PASS
8. `test/01_unit/compiler/50.mir/phase3_misc_container_callable_lowering_spec.spl`: 10/10 PASS
9. `test/01_unit/compiler/20.hir/undeclared_tuple_return_type_spec.spl`: 6/6 PASS
10. `test/01_unit/compiler/mir/undeclared_tuple_return_native_spec.spl`: 6/6 PASS

*(Note: an additional spot-check of `test/01_unit/compiler/mir/optional_arm_join_native_spec.spl` passed 20/21; its 1 failure in `integer_beside_float.spl` `b2` `d.get("a").unwrap()` returning `0.0` vs `3.0` is unrelated to this PR — `integer_beside_float.spl` has no generic calls, tuple literals, or lambdas.)*
