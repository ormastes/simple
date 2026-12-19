# Wave C W2 — Stage-2 Native P1 Verification & Closure Evidence (2026-12-19)

- **Lane:** Wave C / Worker W2 (`work/wavec-w2-stage2-native-p1-20261219`)
- **Host Environment:** `linux_aarch64_thor`
- **Source SHA:** `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`
- **Pinned `SEED_TIP`:** `/home/yoon/dev/simple/build/bootstrap/pinned-src/pinned-c1f6d40415a5/src/compiler_rust/target/bootstrap/simple` (`sha256=59dced1d2b11f6fdb920ec5a9757dd0d3bbc44fc4c063c05c7fcf19a331a7c3b`)
- **Pinned `STAGE2_TIP`:** `/home/yoon/dev/simple/build/bootstrap/pinned-src/pinned-c1f6d40415a5/.simple/storage/build/bootstrap/phase2-runtime-capsules/7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323/simple` (`sha256=7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`)

Note: `STAGE2_TIP test --mode=interpreter` returned `EXIT=2` (`CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`), so SSpec unit suites were executed on `SEED_TIP test --mode=interpreter --timeout 300 --no-session-daemon` with `SIMPLE_LIB=/home/yoon/dev/simple-wt-wavec-w2/src`, and native compilation/execution was verified on `STAGE2_TIP native-build --backend llvm`.

---

## 1. `stage2_symbol_display_name_option_transport_2026-11-03` — CLOSED (`fixed`)

- **Git ancestry:** `b4a07b71d00` is an ancestor of `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`; 0 post-tip commits touched `src/compiler/20.hir/hir_symbol_table_methods.spl`.
- **`SEED_TIP` interpreter specs (`EXIT=0`):**
  - `test/01_unit/compiler/hir/symbol_display_name_scalar_shape_spec.spl`: 2/2 PASS
  - `test/01_unit/compiler/hir/symbol_display_name_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/50.mir/stage2_option_transport_hot_sites_guard_spec.spl`: 4/4 PASS
  - `test/01_unit/compiler/50.mir/unresolved_owner_method_raw_id_guard_spec.spl`: 3/3 PASS
  - `test/01_unit/compiler/hir/declared_static_method_resolution_spec.spl`: 4/4 PASS
- **`STAGE2_TIP native-build --backend llvm`:**
  - `option_transport_native_probe` (`val s = "x"; print(s)` + Option transport probe): `BUILD_EXIT=0`, `RUN_EXIT=0`, stdout `x` / `PASS option_transport_native_probe`
  - `test/fixtures/compiler/native_unresolved_owner_method/class_method.spl`: `BUILD_EXIT=0`, `RUN_EXIT=0`, stdout `PASS ne7408_inline`
  - `test/fixtures/compiler/native_unresolved_owner_method/struct_method.spl`: `BUILD_EXIT=0`, `RUN_EXIT=0`, stdout `PASS vb_mm1`
- **Close evidence:** `reproducer=test/01_unit/compiler/hir/symbol_display_name_scalar_shape_spec.spl`, `prevention=test/01_unit/compiler/50.mir/stage2_option_transport_hot_sites_guard_spec.spl`

## 2. `pure_simple_string_fixed_unicode_escape_literal_2026_11_14` — HELD (`verification_pending`)

- **Git ancestry:** `c1a5b77c74d` and `c736d8b05f5` are ancestors of `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`; 0 post-tip commits touched `src/compiler/10.frontend/core/lexer_struct.spl`.
- **`SEED_TIP` interpreter specs (`EXIT=0`):**
  - `test/01_unit/compiler/frontend/lexer_double_quoted_unicode_escape_spec.spl`: 7/7 PASS
  - `test/01_unit/compiler/frontend/lexer_double_quoted_unicode_escape_prevention_spec.spl`: 3/3 PASS
  - `test/01_unit/lib/common/string_core_charcode_spec.spl`: 115/115 PASS
  - `test/01_unit/lib/common/string_core_char_from_code_crosslang_spec.spl`: 6/6 PASS
- **Seed interpreter (`bin/local/simple`, `sha256=8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`) facts-key golden spec at `aae80c500ee4f8516af9374be3741a13a4e1c1c3` (`EXIT=0`):**
  - `test/01_unit/compiler/cache/aop_facts_framing_v2_spec.spl`: 5/5 PASS (verifying `directory_facts_key_v1(value) == "sha256:d606ea14d13b8949daccd477e2caa960a2d09879144afe9b586c37dfb6a8eb9e"`)
- **`STAGE2_TIP native-build --backend llvm`:**
  - `test/fixtures/compiler/double_quoted_unicode_escape_native_probe.spl`: `BUILD_EXIT=0`, `RUN_EXIT=0`
- **Hold reason (`verification_pending`):** Historical acceptance also requires Stage-2/self-hosted native execution of the unchanged facts-key golden (`directory_facts_key_v1(value) == "sha256:d606ea14d13b8949daccd477e2caa960a2d09879144afe9b586c37dfb6a8eb9e"`). Because the pinned `STAGE2_TIP` capsule (`7c97737256b9...`) was no longer present on disk during landing audit, native execution of the facts-key golden remains pending.

## 3. `named_default_tail_argument_misbind_2026_11_14` — CLOSED (`fixed`)

- **Git ancestry:** `d54560a6e15` and `707f93e4a02` are ancestors of `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`. One unrelated post-tip commit (`9cc907f4cd1`, callback HIR types / `ThreadHandle.join`) touched `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`.
- **`SEED_TIP` interpreter specs (`EXIT=0`):**
  - `test/01_unit/compiler/50.mir/named_default_earlier_param_scope_spec.spl`: 8/8 PASS
  - `test/01_unit/compiler/mir/named_default_builtin_none_spec.spl`: 14/14 PASS
  - `test/01_unit/compiler/mir/named_default_empty_array_spec.spl`: 2/2 PASS
- **`STAGE2_TIP native-build --backend llvm`:**
  - `test/fixtures/compiler/named_default_slot_binding_repro.spl`: `BUILD_EXIT=0`, `RUN_EXIT=0`
- **Close evidence:** `reproducer=test/01_unit/compiler/50.mir/named_default_earlier_param_scope_spec.spl`, `prevention=test/01_unit/compiler/mir/named_default_builtin_none_spec.spl`

## 4. `core_codegen_explicit_type_args_on_concrete_sffi_helper_2026-12-12` — CLOSED (`fixed`)

- **Git ancestry:** `7e678c6d3dc` (`#16259`) is an ancestor of `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`; 0 post-tip commits touched `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`. Verified all `_sffi_mir_inst_kind_discriminant(...)` call sites in `core_codegen.spl` carry no `<...>` type arguments and no `_sffi_enum_discriminant` collisions exist.
- **`SEED_TIP` interpreter specs (`EXIT=0`):**
  - `test/01_unit/compiler/70.backend/core_codegen_concrete_discriminant_helper_name_spec.spl`: 5/5 PASS
  - `test/01_unit/compiler/70.backend/sffi_helper_type_args_only_on_generic_prevention_spec.spl`: 3/3 PASS
- **`STAGE2_TIP native-build --backend llvm`:**
  - `STAGE2_TIP` (`sha256=7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`) was built via Stage 2 LLVM native-build from `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c` (including `core_codegen.spl` with `#16259`).
  - Concrete non-generic discriminant helper native probe (`_sffi_mir_inst_kind_discriminant`): `BUILD_EXIT=0`, `RUN_EXIT=0`, stdout `PASS sffi_disc_probe d0=0 d1=1`
- **Close evidence:** `reproducer=test/01_unit/compiler/70.backend/core_codegen_concrete_discriminant_helper_name_spec.spl`, `prevention=test/01_unit/compiler/70.backend/sffi_helper_type_args_only_on_generic_prevention_spec.spl`

## 5. `stage2_unit_action_key_integer_pattern_2026-12-08` — CLOSED (`fixed`)

- **Git ancestry:** `59d1d030693` (PR `#15533` release integration) is an ancestor of `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`; 0 post-tip commits touched `src/compiler/80.driver/driver_build/unit_action_key_v1.spl`.
- **`SEED_TIP` interpreter specs (`EXIT=0`):**
  - `test/01_unit/compiler/driver/unit_action_key_v1_spec.spl`: 16/16 PASS
  - `test/01_unit/compiler/driver/unit_action_key_integer_parser_prevention_spec.spl`: 2/2 PASS
  - `test/01_unit/app/buildrunner/buildrunner_offload_dispatch_spec.spl`: 3/3 PASS
- **`STAGE2_TIP native-build --backend llvm`:**
  - `unit_action_key_probe` (`--entry-closure --source src`, compiling `compiler.driver.driver_build.unit_action_key_v1` directly): `BUILD_EXIT=0`, `RUN_EXIT=0`, stdout `PASS unit_action_key_probe`
- **Close evidence:** `reproducer=test/01_unit/compiler/driver/unit_action_key_v1_spec.spl`, `prevention=test/01_unit/compiler/driver/unit_action_key_integer_parser_prevention_spec.spl`

## 6. `native_sdn_empty_payload_owner_2026_10_11` — CLOSED (`fixed`)

- **Git ancestry:** `8b637333082` and `d918d7b9afe` are ancestors of `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`; 0 post-tip commits touched `src/compiler/50.mir/_MirLoweringExpr/enum_constructor_payload.spl` or `src/lib/common/sdn/value.spl`.
- **`SEED_TIP` interpreter specs (`EXIT=0`):**
  - `test/01_unit/compiler/mir/contextual_enum_payload_spec.spl`: 25/25 PASS
  - `test/01_unit/compiler/mir/batch_e2_workaround_retirement_spec.spl`: 5/5 PASS
- **`STAGE2_TIP native-build --backend llvm`:**
  - `test/fixtures/compiler/contextual_enum_payload/main.spl`: `BUILD_EXIT=0`, `RUN_EXIT=0`
  - `test/fixtures/compiler/sdn_empty_container_workaround/main.spl` (`--entry-closure --source src/lib`): `BUILD_EXIT=0`, `RUN_EXIT=0`, stdout `sdn_empty_container_workaround: PASS`
  - Direct `SdnValue` empty dict/array probe (`--entry-closure --source src/lib`): `BUILD_EXIT=0`, `RUN_EXIT=0`, stdout `PASS sdn_empty_direct_probe`
- **Close evidence:** `reproducer=test/01_unit/compiler/mir/contextual_enum_payload_spec.spl`, `prevention=test/01_unit/compiler/mir/batch_e2_workaround_retirement_spec.spl`

## 7. `result_err_missing_native_projection_2026_10_12` — CLOSED (`fixed`)

- **Git ancestry:** 0 post-tip commits touched `Result.err()` native lowering owners in `src/compiler/50.mir/`.
- **`SEED_TIP` interpreter specs (`EXIT=0`):**
  - `test/01_unit/compiler/50.mir/result_err_native_projection_prevention_spec.spl`: 3/3 PASS
  - `test/01_unit/compiler/50.mir/mir_inferred_receiver_method_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/result_err_record_owner_spec.spl`: 15/15 PASS
  - `test/01_unit/compiler/mir/enum_payload_type_propagation_spec.spl`: 6/6 PASS
- **`STAGE2_TIP native-build --backend llvm` (`test/fixtures/compiler/result_err/`):**
  - `positive.spl`: `BUILD_EXIT=0`, `RUN_EXIT=0`, stdout `RESULT_ERR_METHOD_PASS assertions=16`
  - `eval-once.spl`: `BUILD_EXIT=0`, `RUN_EXIT=0`, stdout `RESULT_ERR_EVAL_ONCE_PASS assertions=2`
  - `panic-none.spl`: `BUILD_EXIT=0`, `RUN_EXIT=1`, `PANIC: called '.unwrap()' on a nil Option`
  - `wrong-arity.spl`: `BUILD_EXIT=1` (`MIR lowering error: unresolved method call: err`)
  - `wrong-receiver.spl`: `BUILD_EXIT=1` (`MIR lowering error: unresolved method call: err`)
- **Close evidence:** `reproducer=test/01_unit/compiler/50.mir/result_err_native_projection_prevention_spec.spl`, `prevention=test/01_unit/compiler/50.mir/mir_inferred_receiver_method_spec.spl`
