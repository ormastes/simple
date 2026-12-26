# An absent option compared with `== nil`: false in the self-hosted interpreter, true in the seed

**Status:** VERIFICATION_PENDING (P2; fixed in interpreter_expr.spl and interpreter_binop.spl, pending Phase 4 / admitted Stage 2 and native verification)

```simple
fn main():
    val o: i64? = None
    print "{o == nil}"            # A
    var xs: [i64?] = [nil]
    val p = xs.last()
    print "{p == nil}"            # B, the same with a stored None
    val e: [i64] = []
    print "{e.last() == nil}"     # C
```

| Lane | A | B | C |
|---|---|---|---|
| Self-hosted interpreter (source run by the seed) | false | false | false |
| Seed, default `run` | true | true | true |
| Seed, `SIMPLE_EXECUTION_MODE=interpret` | true | true | true |
| Native, expected by the fixture of PR 20467 (read, not run) | not covered | true (`pop`) | true |

`!= nil` is the opposite in the interpreter (measured for A and B). `val o: i64? = nil` then `o == nil` is true
there, so a nil and a `None` in the same declared place answer differently.

## Which specs lean on which answer

True:
- `test/fixtures/compiler/array_accessor_absent/full.spl` with `full.txt` ("stored nil 9 true", "empty 9 true"),
  run by `array_accessor_absent_native_spec.spl`: PR 20467, now on release/1.0.0.
- `test/01_unit/bugs/seed_empty_accessor_binding_spec.spl` with `test/fixtures/compiler/seed_group2/empty_accessor/tested.spl`
  ("i64 none 9 true"), for the seed.
- `test/01_unit/compiler/mir/option_none_literal_presence_spec.spl`: its header states that native `opt == nil`
  is a presence test over every form of None. Its cases compare with `None`.

False (each pins only that the checker does not take a nil comparison for a presence test, and gives
"`None == nil` is false in compiled code" as the reason):
- `test/01_unit/compiler/semantics/narrowing_spec.spl`, two examples on `x != nil` and `x == nil`.
- `test/01_unit/compiler/type_infer/dict_optional_key_spec.spl`, "does not take a nil comparison for a guard".
- `test/01_unit/compiler/type_infer/option_arg_into_plain_param_receipt_spec.spl`, "after `if v == nil: return`".
- `.claude/rules/language.md` states the same rule.

Neither: `test/01_unit/lib/spec/nil_matcher_option_none_spec.spl` has an example named "Option::None == nil is
boolean true", but its body tests `.is_none()`. `interpreter_accessor_place_spec.spl` pins `== nil` only for a
present value. No interpreter spec found pins the absent case.

Related: `seed_jit_char_accessor_equals_nil_false_on_empty_array_2026-12-24` takes true as right for the seed.

## Evidence

2026-12-24: seed bin/local/simple, 58,280,120 bytes, 2026-12-16; interpreter source at 57f319b9f61 with and
without the change of work/stored-nil-stops-20261224 (A: with it only).
