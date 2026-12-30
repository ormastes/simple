# Wave 5F-32: Pure-Simple MIR `array.find()` over Records + Journal Read Closure

- **Date:** 2026-12-30
- **Environment:** `linux-x86_64`
- **Branch:** `work/fix-array-find-and-journal-close-wave5f32-20261230`
- **Branch base (`origin/release/1.0.0`):** `d593fea8fcbf77b210748490fd99aa479658b86f`
- **Stage-2 binary (`S2`):** `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/simple` (sha256 `a302cade03a41b4d38de11bb560657b0dcc32c20218b193dad566afdb5c65528`)
- **Fresh `--features llvm` seed:** `fresh-llvm-seed-bin/simple` (sha256 `40f1ce71eda14b9363f3c0fd716225daa52a8c28b1e134d42f27c5f5ea872854`)

## 1. `array_find_over_record_elements_refused_native_2026-12-30` (`verification_pending`)

- **Root Cause:** `try_lower_array_builtin_extra` in `src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl` rejected `array.find()` whenever `not self.builtin_elem_mir_is_primitive(elem_type)`, refusing `[Struct]`, `[Class]`, and `[Enum]` receivers. Additionally, `lower_array_find_inline` did not attach `struct_value_syms` or bypass `decode_runtime_value` / `rt_value_as_int_wide` for pointer-word record/enum elements, and went through `ensure_option_handle` rather than direct `emit_option_handle_with_disc(..., 0)` inside the proven-present `find_hit` block.
- **Fix (body-only, `version_bump_required: 0`):**
  - Updated `try_lower_array_builtin_extra` so `method == "find"` admits primitive types, `char`, and named `Struct` / `Class` / `Enum` (and type aliases to records/enums) while keeping `[T?]` optional elements fail-closed (preserving `array_find_over_optional_elements_refused_2026-12-24`) and leaving `array.reduce()` unchanged.
  - Updated `lower_array_find_inline` to call `note_array_hof_receiver_hir_v1`, resolve record owner provenance (`array_hof_element_record_owner` with `elem_hir` fallback), preserve raw pointer/handle words without `rt_value_as_int_wide` shifting, attach `struct_value_syms` and `local_hir_types` before inlining the predicate, and emit `Option::Some` directly via `emit_option_handle_with_disc(elem_raw, option_type, 0)`.
- **Verification:**
  - `test/01_unit/compiler/50.mir/array_find_record_elements_spec.spl`: 4/4 PASS (MIR lowering assertions with zero `rt_value_as_int_wide` calls, fail-closed checks on `[i64?].find` and non-lambda predicates, plus real linked LLVM IR + C runtime `M_PERTURB` native execution of `test/fixtures/native/array_find_record_elements/main.spl` covering `[Node]`, `[CNode]`, `[Tag]`, `[i64]` including sentinel value `3`, `[text]`, `[f64]`, `[bool]`, and `[u8]`).
  - Interpreter parity: `simple run --mode=interpreter test/fixtures/native/array_find_record_elements/main.spl` matches `test/fixtures/native/array_find_record_elements/expected.txt` bit-for-bit.
  - `test/01_unit/compiler/50.mir/lambda_optional_field_spec.spl`: 11/11 PASS.
  - `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: PASS (`version_bump_required: 0`).
- **Stage Honesty:** Kept `verification_pending` (NOT `closed`) because `50.mir` changes require a refreshed Stage-2 binary to verify native self-hosted execution directly.

## 2. `operation_journal_read_tests_undefined_payload_2026-12-30` (`closed`)

- **Fix Reference:** PR `#22323` (merge `96ca3f0ee701811d461fb7fbeb3535ab7d19a359`, fix commit `baeffdb291cc851383182fd99469d3d612023317`) removed the erroneous `if payload.byte_len() > 8388608` guard from `operation_read_held_v3` in `src/lib/nogc_sync_mut/task_runner/distributed_operation_journal_v2.spl`.
- **Verification:**
  - `test/01_unit/lib/nogc_sync_mut/task_runner/operation_journal_read_undefined_payload_repro_spec.spl`: 2/2 PASS on seed (`40f1ce71...`).
  - `test/01_unit/lib/nogc_sync_mut/task_runner/operation_journal_read_undefined_payload_prevention_spec.spl`: 2/2 PASS on seed (`40f1ce71...`).
  - Self-hosted Stage-2 (`S2`, `a302cade...`) `native-build --backend llvm` compiled `lib.nogc_sync_mut.task_runner.distributed_operation_journal_v2` cleanly through HIR, MIR (`dt_ms=8765`), and LLVM codegen (`21s`), emitting native object symbols `operation_read_held_v3`, `distributed_operation_journal_read_v3`, and `distributed_operation_journal_read_required_v3` with zero `unresolved name: payload` errors.
  - Fresh `--features llvm` seed (`40f1ce71...`) `native-build --backend llvm` compiled 194/194 modules and linked `probe_seed`; executing `probe_seed` exited 0 with `miss=true req_miss=OPERATION_JOURNAL_RECORD_MISSING:records/absent pub=true:false hit=true req_hit=true too_small=true bad_path=OPERATION_JOURNAL_RECORD_PATH closed=true removed=true`.
