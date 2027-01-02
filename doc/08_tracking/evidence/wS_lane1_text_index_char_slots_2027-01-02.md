# Wave S Lane 1 Evidence — `native_text_index_char_lost_in_text_slot_2027-01-02`

- **Date:** 2027-01-02
- **Lane / Branch:** `work/rel100-wS-lane1` (base `570b1bfbdc` on `origin/release/1.0.0`)
- **Host:** `linux_x86_64`
- **Seed binary used for MIR compiler unit specs:** `sha256=265b2a6bda7a30e70189f4800369222729193e8449a6d5b218e38fcd49614a7c` (from `stage2_wO_out` current `release/1.0.0` seed; each native spec compiles THIS tree's pure-Simple compiler -> LLVM IR -> `clang` + THIS tree's C runtime)
- **Status transition:** `open -> verification_pending` (compiler MIR fix; final closure awaits rebuilt Stage-2 LLVM binary `S2_WQ`)

## Root Cause & Fix Summary

Both `SIMPLE_TEXT_INDEX_CHAR=1` (where `s[i]` lowers as `MirTypeKind.Char`) and the default `SIMPLE_TEXT_INDEX_CHAR=0` (where `s[i]` lowers as `text`) had asymmetric missing coercions across declared `text` and `char` slots:

1. **Declared `text` slots under `SIMPLE_TEXT_INDEX_CHAR=1` (`Char -> text` via `char_as_text_v1`):**
   - `expr_equality_and_boxing_v1.spl`: `char_as_text_v1` now also marks `mark_runtime_value_local` and `remember_local_hir_type(..., HirTypeKind.Str)` so downstream boxing/type queries recognize the tagged text handle cleanly.
   - `switch_option_handles_v1.spl`: `ensure_option_handle` coerces non-optional `Char -> text` for `Optional(Str)`.
   - `switch_try_construct_v1.spl`: struct/class field init & default init, `lower_enum_lit`, `lower_enum_construct_named`, and `lower_result_construct_named` coerce `Char -> text` for `Str` slots.
   - `enum_constructor_payload.spl`: `lower_declared_enum_payload_expression` coerces `Char -> text` for custom enum `Str` payloads.
   - `assignments_v1.spl`: var assignment, field store, dict index value store, and array index store coerce `Char -> text` for `Str` slots.
   - `typed_slots_v1.spl`: `module_slot_value_v1` and `lower_expr_for_slot_unchecked_v1` coerce `Char -> text` for declared `Str` slots.
   - `function_lowering.spl` & `expr_index_return_match_v1.spl`: implicit tail return and explicit `return` coerce `Char -> text` for `-> text`, and `fn_tail_into_u64_option_ctor` threads `expected_enum_construct_hir_type` for `-> text?` and `-> char?` `Some(...)` tails.
   - `expr_dispatch.spl`, `method_calls_collection_literals_v1.spl`, `method_calls_array_ops_v1.spl`, `method_calls_literals.spl`: `[text]` literals/push/insert, `Dict<text, V>` keys (lookup/literal/`set`) and `Dict<K, text>` values coerce `Char -> text`.
   - `native_trait_calls.spl`: `lower_native_trait_argument_v1` coerces `Char -> text` for trait-object `text` parameters.

2. **Declared `char` slots + `s[i].to_digit()` under default `SIMPLE_TEXT_INDEX_CHAR=0` (`text -> Char` via `coerce_local_to_char_v1`):**
   - `switch_option_handles_v1.spl`: `ensure_option_handle` coerces `text -> Char` for `Optional(Char)` (fixing `char?` parameters, returns, fields, and `Some(s[i])`).
   - `switch_try_construct_v1.spl`: struct/class `char` field init & defaults, `Result<char, E>` / `Result<T, char>` `Ok`/`Err`, and `Option.Some` coerce `text -> Char`.
   - `assignments_v1.spl`: `var c: char` reassignment and `r.ch = s[i]` field store coerce `text -> Char`.
   - `expr_index_return_match_v1.spl`: explicit `return s[i]` from `-> char` coerces `text -> Char`.
   - `expr_dispatch.spl`, `method_calls_collection_literals_v1.spl`, `method_calls_array_ops_v1.spl`, `method_calls_literals.spl`: `Dict<char, V>` literals, `Dict<K, char>.set`, and `[char].insert` coerce `text -> Char`.
   - `method_calls_resolution_v1.spl` & `builtin_method_extras.spl`: `[char].contains(s[i])`, `[char].has(s[i])`, and `[char].index_of(s[i])` coerce `text -> Char`.
   - `expr_equality_and_boxing_v1.spl` & `method_calls_resolution_v1.spl`: added `lower_text_to_digit_v1` for `s[i].to_digit()` on a `text` receiver (checks `rt_string_char_count == 1` and `__simple_rt_string_char_code_at(0)` in `48..=57`, returning `Option<i64>` `Some(cp - 48)` or `None`).
   - `native_trait_calls.spl`: `lower_native_trait_argument_v1` coerces `text -> Char` for trait-object `char` parameters.

3. **Carbon Pack Bump:** `compiler_mir` `2.333.1 -> 2.334.0` in `config/build/carbon_lib_packs.sdn`.

## Verification Results

| Spec | Mode | Result |
|---|---|---|
| `test/01_unit/compiler/mir/native_text_index_char_slot_repro_spec.spl` | `SIMPLE_TEXT_INDEX_CHAR=1` (10 text places) & `=0` (6 char places + `to_digit`) | **2/2 PASS** |
| `test/01_unit/compiler/mir/native_text_index_char_slot_prevention_spec.spl` | 28-construct cross-slot matrix (incl. UTF-8 `é`, traits, `Some`/`Ok`/`Err`, custom enums, `Dict`, arrays, `to_digit` edge cases) in BOTH `=0` & `=1` | **2/2 PASS** |
| `test/01_unit/compiler/mir/text_index_in_text_slot_native_spec.spl` | Default (`0`) and `SIMPLE_TEXT_INDEX_CHAR=1` | **1/1 PASS** (both modes) |
| `test/01_unit/compiler/held_verify/text_index_char_env_switch_spec.spl` | Opt-in switch, unset rollback, trait/indirect/UTF-8 native run | **5/5 PASS** |
