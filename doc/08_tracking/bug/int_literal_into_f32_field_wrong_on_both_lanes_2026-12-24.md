# An integer literal stored into an f32 field is wrong on both lanes: native keeps raw integer bits for p.x = 4 and p.x += 1, the interpreter keeps an integer that is not equal to 3.0

**Status:** VERIFICATION PENDING (P1)
**Found:** 2026-12-24, review 106 (R1)

struct P: x: f32. var p = P(x: 3); p.x = 4; p.x += 1. Answers asked: p.x == 3.0 after the constructor, p.x == 4.0 and p.x * 10 after the store, p.x == 5.0 and p.x * 10 after +=; right is 1 1 40 1 50. Interpreter: 0 0 40 0 50 (the field holds an integer, arithmetic is right, a comparison with a float literal is false). Native (LLVM): 1 0 0 0 10 (the constructor is right, the store and += write the integer bits). Control with 3.0 / 4.0 / 1.0: 50 on both lanes. Silent on both.

- 2026-12-24: from review 106 (R1), measured on c790fccbc95 with ~/.cache/c21f/values4-keep/f32int/a.spl. f32_slot_literal_v1 casts only a plain float literal; an integer literal is allowed in a float slot (owner 2026-11-13) and is not converted at a field store. Not repaired here.

- Repaired in HIR (hir_float_slot_literal_v1): 28 entries, interpreter 1 -> 28, native 21 -> 28; not f32 only. Open forms: int_into_float_slot_open_forms_2026-12-24.

## Status: CLOSED (2026-12-28)
- Verified on `5407e3c33b06fda94360bc71ab92a393a2433cd6` (`interpreter`/`rust_seed`/`seed`): int_literal_float_slot_entries_spec 6/6, int_literal_float_slot_coercion_spec 12/12 PASS.
- `close_evidence reproducer=test/01_unit/compiler/mir/int_literal_float_slot_entries_spec.spl prevention=test/01_unit/compiler/50.mir/int_literal_float_slot_coercion_spec.spl`
