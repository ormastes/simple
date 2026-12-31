# Wave D Lane 2 Evidence: Module `char` Global, Generic `text?` Interpolation, Imported Undeclared `any`/`[any]` Tuple Return

- **Lane / Branch:** `rel100-wD-lane2` (`work/rel100-wD-lane2-char-interp-tuple`)
- **Base commit:** `e227537447` (`origin/release/1.0.0`)
- **Host / Seed:** `linux_x86_64`, Rust seed `sha256=c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9` lowering this tree's pure-Simple `src/compiler/` to LLVM IR and executing native ELF binaries via `native_program_output` / `native_modules_output`
- **Status transition:** `open -> verification_pending` for all 3 bugs (awaiting rebuilt Stage-2 LLVM verification before final closure)

## Bugs Addressed

### 1. `native_module_char_variable_does_not_build_2026-12-31` (P3)
- **Root Cause:** With `SIMPLE_CHAR_LITERAL_LEXER` off (default), `'c'` parses as `HirExprKind.StringLit("c", None)`. For module-level `var x: char = 'c'`, `folded_binding_v1` folded `'c'` to `MirConstValue.Str("c")`, while `lower_static` gave the global storage type `MirTypeKind.Char` (`i32`), emitting an invalid LLVM global `@g_..._x = hidden global i32 getelementptr ...` rejected by clang. Exported `pub val`/`pub var` char bindings also hit `runtime_module_initializer_supported`'s `StringLit` branch and received `bootstrap_text_type()` instead of `Char`, and module global writes/comparisons lacked `char` coercion and global `char` type recognition.
- **Fix:**
  - `src/compiler/50.mir/_MirLowering/function_lowering.spl`: in `folded_binding_v1`, fold `HirTypeKind.Char` bindings with `CharLit` or single-scalar `StringLit` (via `mir_single_scalar_code_point`) directly to `MirConstValue.Int(cp)` (returning `None` for non-single-scalar strings so `MirConstValue.Str` never reaches an `i32` static).
  - `src/compiler/50.mir/_MirLowering/module_lowering.spl`: add `HirTypeKind.Char` to `static_scalar_type_from_hir`, bypass runtime string boxing in `runtime_module_initializer_supported` for single-scalar `char` literals (keeping `text` globals untouched), and preserve `MirTypeKind.Char` in `lower_static`'s unfolded `StringLit` fallback.
  - `src/compiler/50.mir/_MirLoweringStmts/typed_slots_v1.spl`: route `HirTypeKind.Char` in `lower_outside_body_v1` through `lower_expr_for_char_slot_v1` and in `module_slot_value_v1` through `coerce_local_to_char_v1` so runtime-initialized and mutated `var x: char` globals convert cleanly to `i32`.
  - `src/compiler/50.mir/_MirLoweringExpr/expr_equality_and_boxing_v1.spl`: recognize `HirTypeKind.Char` module globals in `expr_is_char_typed_v1` so `x == 'z'` and `x != 'c'` compare as `char`.
- **Reproducer & Prevention:**
  - `test/01_unit/compiler/mir/native_module_char_var_repro_spec.spl`: **2/2 PASS** (unused `var x: char = 'c'` builds and prints `a`; used `var x: char = 'c'` reads, mutates, compares, interpolates `init=c` / `after=z eq=true ne=true`).
  - `test/01_unit/compiler/mir/native_module_char_var_prevention_spec.spl`: **1/1 PASS** (private/pub `var`/`val` `char`, Unicode `'α'`, runtime-init `char`, untyped `'k'`, and 1-char/multi-char `text` globals).

### 2. `native_generic_interpolation_shows_text_optional_box_2026-12-31` (P3)
- **Root Cause:** When passing `i64?` to a bare generic `T` parameter (`fn p<T>(x: T) -> text: "{x}"`), `calls_direct_invoke_v1.spl` flattens scalar optionals via `scalar_option_word_v1` to tagged payload or `RT_NIL`, so `rt_value_to_string` renders `3` / `nil`. Non-scalar optionals (`text?`, `[i64]?`) remain canonical `Option` enum handles (`enum_id == 1`), and `coerce_concat_operand_formatted_v1` routed `Any | TypeParam` unconditionally to `rt_value_to_string`, which formats `Option` handles as `Option::Some(t)` / `Option::None` even for bare `{x}`.
- **Fix:**
  - `src/compiler/50.mir/_MirLoweringExpr/expr_equality_and_boxing_v1.spl`: in `coerce_concat_operand_formatted_v1` for `HirTypeKind.Any | HirTypeKind.TypeParam(_, _)`, when `not debug` (bare `{x}`), emit a small MIR loop checking `rt_enum_id(cur) == 1`: if `rt_is_none(cur)` render `"nil"`, else unwrap via `rt_unwrap_or_self(cur)` and loop (handling nested optionals as well as `text?`, `[T]?`, `Dict?`) before rendering via `rt_value_to_string`. When `debug` is true (`{x:?}`), preserve direct `rt_value_to_string` so `Option::Some(..)` / `Option::None` remain intact. Non-Option enums (`Result`, `enum_id == 0`) are untouched.
  - `src/compiler/50.mir/_MirLoweringExpr/expr_string_interp_v1.spl`: pass `not bare` from `render_option_by_presence` (`payload_kind == 3`) to `coerce_concat_operand_formatted_v1` so debug `{x:?}` on `T?` / `Any?` keeps `debug = true`.
- **Reproducer & Prevention:**
  - `test/01_unit/compiler/mir/native_generic_interp_text_opt_repro_spec.spl`: **1/1 PASS** (`gen:t|nil|3|nil`, `plain:t|nil`).
  - `test/01_unit/compiler/mir/native_generic_interp_text_opt_prevention_spec.spl`: **1/1 PASS** (bare `text?`, empty `Some("")`, `None`, `[i64]?`, nested `text??`, debug `{x:?}` generic & plain, `Result`, plain scalars/lists, `id<T>` roundtrip).

### 3. `native_imported_undeclared_tuple_return_any_2026-12-31` (P1)
- **Root Cause:** For `fn wrap(v: any): ("w", v)` and `fn list(v: [any]): ("l", v)` without a declared return type, `tuple_known_hir_type_v1` (`module_callable_types.spl`) rejected `HirTypeKind.Any` and `_surface_tuple_known_type_v1` (`module_surface_declarations.spl`) rejected `"any" | "Any" | "__any"` (including inside `[any]`). Consequently, imported callers received `-> any` instead of `-> (text, any)` / `-> (text, [any])`, causing `a.0` / `b.0` to read raw pointer addresses as integers. Additionally, `remember_native_tuple_member_hir_type` (`tuple_projection_types.spl`) did not record `HirTypeKind.Any` + runtime-value provenance on `.1` projections of `(text, any)` tuples.
- **Fix (narrow & surgical to undeclared tuple return inference and tuple member projection):**
  - `src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl`: added `tuple_member_hir_type_v1` accepting explicit `HirTypeKind.Any` (while still rejecting `Unit | Infer | Error | Never | Nil | TypeParam`) and used it in `tuple_element_hir_type_v1`, `tuple_ident_hir_type_v1`, and `inferred_imported_surface_tuple_return_v1`. Preserved `tuple_known_hir_type_v1` (still rejecting `Any`) in `tail_optional_branch_return_type_v1`.
  - `src/compiler/20.hir/hir_lowering/module_surface_declarations.spl`: allowed written `"any" | "Any" | "__any"` inside `_surface_tuple_known_type_v1` (keeping `"unit" | "void" | "nil" | "never"` rejected).
  - `src/compiler/50.mir/_MirLoweringExpr/tuple_projection_types.spl`: preserved `HirTypeKind.Any` + `mark_runtime_value_local` in `remember_native_tuple_member_hir_type` so `.1` reads, destructuring, and `[any]` list storage avoid raw-int printing and double-boxing.
  - `test/01_unit/compiler/20.hir/undeclared_tuple_return_type_spec.spl`: updated `u_any(v: any, n: i64): (v, n)` expectation from `"any~"` to `"(any,i64)"` (keeping `u_nil`, `u_call`, `u_empty_list`, `u_rebound`, `u_rebound_operand`, `u_destructured` as `"any~"`).
- **Reproducer & Prevention:**
  - `test/01_unit/compiler/mir/native_imported_undeclared_tuple_return_any_repro_spec.spl`: **1/1 PASS** (runs exact fixture `test/fixtures/native/undeclared_tuple_return/{m1,main}.spl` -> `wrap w\nlist l\n`).
  - `test/01_unit/compiler/mir/native_imported_undeclared_tuple_return_any_prevention_spec.spl`: **1/1 PASS** (`.0`/`.1` reads, destructuring, nested tuples, aliased & re-export facade imports, `[any]` list storage, dynamic `("null", nil)` preserved).

## Verification Results

### New Reproducer & Prevention Specs (6/6 PASS, 7/7 examples)
- `test/01_unit/compiler/mir/native_module_char_var_repro_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/mir/native_module_char_var_prevention_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/native_generic_interp_text_opt_repro_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/native_generic_interp_text_opt_prevention_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/native_imported_undeclared_tuple_return_any_repro_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/native_imported_undeclared_tuple_return_any_prevention_spec.spl`: **1/1 PASS**

### HIR & MIR Regression Matrix (Zero Regressions Introduced)
- `test/01_unit/compiler/20.hir/undeclared_tuple_return_type_spec.spl`: **7/7 PASS**
- `test/01_unit/compiler/hir/undeclared_return_call_tail_spec.spl`: **19/19 PASS**
- `test/01_unit/compiler/hir/bare_tuple_return_arity_infer_spec.spl`: **4/4 PASS**
- `test/01_unit/compiler/hir/bare_tuple_return_contract_spec.spl`: **6/6 PASS**
- `test/01_unit/compiler/hir/char_int_context_spec.spl`: **19/19 PASS**
- `test/01_unit/compiler/mir/native_undeclared_word_beside_nil_prevention_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/mir/native_scalar_option_generic_param_repro_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/generic_call_in_interpolation_native_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/mir/optional_container_text_native_prevention_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/optional_coalesce_and_cast_native_spec.spl`: **8/8 PASS**
- `test/01_unit/compiler/mir/native_generic_optional_field_repro_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/native_generic_optional_field_prevention_spec.spl`: **1/1 PASS**
- Pre-existing unrelated baseline failures observed on `origin/release/1.0.0` (verified unrelated to this lane's diffs):
  - `undeclared_tuple_return_cross_module_prevention_spec.spl` (4/5; `dyn_msg` from pre-existing `ed314b9d20` `rt_tuple_new` boxing on `Any` params; all HIR surface propagation & refusal checks pass)
  - `undeclared_tuple_return_native_spec.spl` (5/6; `tagged.spl` `kind_of(b)` from pre-existing `ed314b9d20`; `kinds`, `flow`, `methods`, `refused`, and `imported` all pass)
  - `native_scalar_option_generic_param_prevention_spec.spl` (1/2; main generic option roundtrip test passes; `option_word_places.spl` fails from pre-existing `090adf0789` Decision 32 absent dict key panic)
  - `result_in_interpolation_native_spec.spl` (1/2; `opt: Result::Ok(Option::Some(3))` and loop cleanup pass; `Pt(x: 1, y: 2)` vs old `<Pt>` from pre-existing Decision 2026-12-26)
