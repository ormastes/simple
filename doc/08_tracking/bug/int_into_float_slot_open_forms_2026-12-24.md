# Integers that still reach a float slot unconverted: an integer variable (interpreter everywhere, native in fields and elements), a positional constructor argument (interpreter), an enum payload array

**Status:** OPEN (P1)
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
