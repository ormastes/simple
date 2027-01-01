# Wave D Lane 1 Evidence — Enum Match & Optional Presence Fixes (`release/1.0.0`)

- **Lane / Branch:** `rel100-wD-lane1` (`work/rel100-wD-lane1-enum-match-bugs`)
- **Base commit:** `e227537447` (`origin/release/1.0.0`)
- **Host / Seed:** `linux_x86_64`, Rust seed `sha256=c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9` executing pure-Simple `src/compiler/` HIR/MIR/LLVM lowering (`native_program_output`) and self-hosted HIR interpreter (`InterpreterBackendImpl`)
- **Status transition:** `open -> verification_pending` for all 3 bugs (awaiting rebuilt Stage-2 LLVM verification before final closure)

## Fixed Bugs & Root Causes

### 1. `native_untyped_err_payload_takes_module_mark_2026-12-31` (P2)
- **Root cause:** `val r = [mk(n)].first() ?? None` (and inline `[mk(n)].first() ?? None` / `mk(n) ?? None`) with `mk(n) -> Result<i64, text>?` dropped its static `Optional(Result<i64, text>)` type in both HIR binding inference (`binding_kind_type`) and MIR null-coalesce optional fallback (`null_coalesce_optional_fallback_type`). Downstream `match r: case Err(e):` saw `result_payload_type == None` and fell back to the module-wide `enum_payload_struct_names["Result::Err"]` mark left by `Err(P(...))`, printing `err <address>` instead of `err bad`.
- **Fix:**
  - `src/compiler/20.hir/hir_lowering/statements.spl`:
    - In `binding_kind_type` (`HirExprKind.NullCoalesce`): when `fallback` is a builtin `None`/`nil` (`_hir_nil_literal_for_optional_join_v1`), preserve `Optional(Result/enum)` for both `sized_payload` already optional (`[mk(n)].first() ?? None`) and `Optional(sized_payload)` (`mk(n) ?? None`, `[rs(n)].first() ?? None`).
    - In `binding_kind_type`: preserve `binding_optional_read_element` when `binding_optional_enum_v1` holds (e.g., `val r = [mk(n)].first()`).
    - In `binding_narrow_cast_array_type`: preserve settled `HirTypeKind.Result(_, _)` element types for `[rs(n)]` literals.
  - `src/compiler/50.mir/_MirLoweringExpr/expr_optional_coalesce_v1.spl`:
    - In `null_coalesce_optional_fallback_type`: support `HirTypeKind.Result(_, _)` with `None`/`nil` or compatible `Optional(Result)` defaults.
    - In `lower_null_coalesce_expr_v1`: set `coalesce_keep_optional_handle = true` for `Optional(Result)` merges so canonical Option handles and static `Optional(Result)` metadata survive both bound and inline `?? None` / `?? nil`.

### 2. `own_some_none_enum_in_optional_of_unknown_type_2026-12-31` (P2)
- **Root cause:** Matching an untyped `Pick?` against qualified user-enum arms `Pick.Some(v)` and `Pick.None` failed in two places:
  - Native (`src/compiler/50.mir/_MirLoweringExpr/switch_enum_match_flat_v1.spl`): `open_untyped_match_subject_v1` (and `subject_owner_type`) checked only `variant == "Some" or variant == "None"` without inspecting the arm's enum qualifier, keeping the outer `Option` box closed so present values fell through to `case _`.
  - Self-hosted HIR interpreter (`src/compiler/70.backend/backend/interpreter_optional.spl`, `interpreter_control.spl`): `enum_pattern_head_matches` and `enum_pattern_binds` ignored the pattern's enum qualifier when testing `Value.Option` and `Value.Nil`, matching `Pick.None` against `nil`/`Option::None` and binding `Pick.Some(v)` to the whole inner enum.
- **Fix:**
  - `src/compiler/50.mir/_MirLoweringExpr/switch_enum_match_flat_v1.spl`: only treat `Some`/`None` arms as Option arms when `arm_owner == ""` or `self.enum_bare_of(arm_owner) == "Option"`; qualified user-enum `Some`/`None` arms open the `Option` box.
  - `src/compiler/70.backend/backend/interpreter_optional.spl` and `src/compiler/70.backend/backend/interpreter_control.spl`: added `enum_pattern_head_matches_typed(pat_type, variant, value, ctx)` and updated `enum_pattern_binds` so qualified user `Enum.Some` / `Enum.None` / `Enum.Ok` / `Enum.Err` arms unwrap `Value.Option`, reject `Value.Nil` / `Option::None` / mismatched `Value.Result`, and match only the qualified user enum.

### 3. `interp_presence_of_optional_err_reads_absent_2026-12-31` (P2)
- **Root cause:** In the self-hosted HIR interpreter (`src/compiler/70.backend/backend/interpreter_optional.spl`), `interp_exists_absent` recursed through `Value.Option(Some(x))` into `Value.Result(None, Some(err))` and returned `true` (absent), and `eval_exists` also treated unboxed `Value.Result(None, Some(err))` held in a statically `Optional` slot (`r: Result<i64, text>?`) as absent, diverging from native `rt_is_present`.
- **Fix:**
  - `src/compiler/70.backend/backend/interpreter_optional.spl`:
    - `interp_exists_absent`: treat `Value.Option(Some(Value.Result(_, _)))` as present (matching `src/runtime/runtime_native.c` `rt_is_present`), while keeping bare `Value.Result(None, _)` absent.
    - Added `interp_hir_type_is_optional_v1` and `interp_exists_present_optional_result_v1`, wired into `eval_exists`, `eval_let_init`, `eval_null_coalesce`, and `eval_exists_for_interp` so an unboxed `Value.Result` in a statically `Optional` / `Option<...>` place answers present while plain `Result<T, E>` holding `Err` and `nil`/`None` stay absent.
  - `config/build/carbon_lib_packs.sdn`: bumped `compiler_codegen` `2.139.1 -> 2.140.0` (minor ABI bump for the added `InterpreterBackendImpl` helper methods).

## Verification Results

### New Reproducer & Prevention Specs (6/6 PASS, 14/14 examples)
- `test/01_unit/compiler/mir/native_untyped_err_payload_repro_spec.spl`: **2/2 PASS** (native + self-hosted HIR interpreter)
- `test/01_unit/compiler/mir/native_untyped_err_payload_prevention_spec.spl`: **2/2 PASS** (native + self-hosted HIR interpreter, 8 forms + record Err)
- `test/01_unit/compiler/mir/own_some_none_enum_optional_untyped_repro_spec.spl`: **2/2 PASS** (native + self-hosted HIR interpreter)
- `test/01_unit/compiler/mir/own_some_none_enum_optional_untyped_prevention_spec.spl`: **3/3 PASS** (native + self-hosted HIR interpreter, `Pick?`/`Own?`/bare/typed/unqualified `Option` control)
- `test/01_unit/compiler/backend/interp_presence_optional_err_repro_spec.spl`: **3/3 PASS** (self-hosted HIR interpreter on `presence.spl` + declared `Result<i64, text>?` params + native parity)
- `test/01_unit/compiler/backend/interp_presence_optional_err_prevention_spec.spl`: **2/2 PASS** (self-hosted HIR interpreter + native parity across `Result?`, `Option<Result>`, plain `Result`, `Ok("")`, typed locals, `if val`, and `val v = r.?`)

### Targeted Enum-Match & Optional Regression Specs (7/7 clean PASS + parity check)
- `test/01_unit/compiler/backend/hir_interp_named_enum_positional_match_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/backend/interp_absent_option_eq_nil_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/backend/interp_none_element_plain_place_prevention_spec.spl`: **4/4 PASS**
- `test/01_unit/compiler/mir/result_coalesce_native_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/option_match_boxed_lane_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/plain_arm_on_optional_native_spec.spl`: **7/7 PASS**
- `test/01_unit/compiler/mir/option_none_literal_presence_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/dot_question_collection_parity_prevention_spec.spl`: Stage 2 interpreter `interp_exists_absent` assertion **PASS** (1 pre-existing MIR source-text check unrelated to this lane).
