# Integers that still reach a float slot unconverted: an integer variable (interpreter everywhere, native in fields and elements), a positional constructor argument (interpreter), an enum payload array

**Status:** FIXED (P1)
**Found:** 2026-12-24, reviews 106 and 112

After hir_float_slot_literal_v1 covers every literal entry of a declared f32 / f64 slot, three forms stay. 1. An integer VARIABLE (val i = 3) into a float slot, allowed by the owner decision of 2026-11-13: the interpreter keeps the integer in every entry (binding, constructor, field store, argument, return, f32 field, array element: 0 of 7 right; i == 3.0 style comparisons are false and i / 2 is 1); native code is right for binding, argument and return and stores the raw integer bits for the constructor field, the field store, the f32 field and the array element (3 of 7). Silent on both. 2. A positional constructor argument P(3, 1) for x: f64: interpreter keeps the integer (10 for 15), native is right; float_slot_constructor_args_v1 converts named arguments only. 3. An enum payload array Sh.Poly(pts: [3, 4]) for pts: [f64]: native refuses (mir: enum payload array element type mismatch), the interpreter keeps the integers (10 for 15).

- 2026-12-24: probes ~/.cache/c21f/values4-keep/f32int/v.spl (variable), e_pos.spl, e_enum.spl; not changed with the literal rule, the variable is a separate question for the coordinator.

## 2026-12-24 repaired part, and what stays open

Repaired (spec `int_literal_float_slot_entries_spec`, fixture `vars.spl`, 28 forms, both lanes): integer
variable, field, call result, `-x`, `x + y` into every declared f32 / f64 slot; positional constructor
argument; dictionary element store `d["a"] = 3` (native gave 0).

Open:
- interpreter: `B(k: 1).m(3)` with `fn m(x: f64)` gives 10, native 15 (receiver is a constructor expression);
- interpreter: `var fs = [1.5, 2.5]; fs[0] = 3` keeps the integer (array not annotated);
- interpreter: class with an f32 field stops with "invalid operands for +" (review 120, not isolated);
- both lanes: an integer literal above 2^53 at an f32 tie is rounded twice;
- enum payload array: refused natively, integer on the interpreter.

## 2026-12-26 resolution of remaining 5 open forms (Lane C38, `c7a0f17285`)

All 5 remaining forms are resolved and verified on both the pure-Simple HIR interpreter and native LLVM execution:
- **(a) Constructor-expression receiver:** monomorphic constructor receivers (`B(k: 1).m(3)`, `B(k: 1).m([3, 4])`) resolve via `field_owner_for_hir_expr`; added HIR-only `generic_impl_method_params_v1` in `module_declarations_bootstrap.spl` + `call_arity.spl` so generic constructor receivers (`GB<i64>(k: 1).ma([3, 4])`) also convert float slots.
- **(b) Unannotated float array / dict stores:** `float_slot_assigned_v1` (`statements.spl`) and `validate_added_element_literals` (`expression_core.spl`) consult homogeneous `written_value_type` for unannotated float arrays and dicts (`fs[0] = 3`, `fs[1] = i`, `f32s[0] = 3`, `fs.push(3)`, `fd["a"] = 3`), while leaving heterogeneous unannotated arrays (`[1.5, "abc"]`) uncoerced.
- **(c) Class with `f32` field:** verified across `+`, `+=`, `me` methods, and added `f32` rounding in `eval_desugared_plus_merge` (`interpreter_control.spl`) so `c.x = c.x + 1` preserves single precision.
- **(d) Integer literal above `2^53` at an `f32` tie:** added exact single-rounded `hir_i64_to_f32_exact_f64_v1` (`src/compiler/20.hir/hir_operators.spl`) and wired it into `hir_float_element_literal_v1` (`types.spl`), `mir_lowering_stmts.spl`, `interpreter_calls.spl`, and `interpreter_optional.spl` so `2^60 + 2^36 + 1` rounds once to `2^60 + 2^37` on both lanes.
- **(e) Enum payload array and scalar:** wired `hir_float_slot_literal_v1` into `declared_enum_constructor_expr` and added `float_slot_enum_args_v1` (`declared_enum_constructor.spl` + `expression_core.spl`) for struct-variant, tuple-variant, reordered-named, and scalar float payloads.

Evidence:
- Reproducer: `test/01_unit/compiler/hir/int_into_float_slot_open_forms_repro_spec.spl` (2/2 PASS: HIR interpreter + native LLVM)
- Prevention: `test/01_unit/compiler/hir/int_into_float_slot_open_forms_prevention_spec.spl` (4/4 PASS: unit + HIR interpreter + native LLVM)
- Regressions: `test/01_unit/compiler/mir/int_literal_float_slot_entries_spec.spl` (6/6 PASS), `test/01_unit/compiler/backend/interpreter_any_into_float_place_spec.spl` (PASS), `test/01_unit/compiler/backend/interpreter_typed_list_store_spec.spl` (18/18 PASS)
