# `match` joins, `~` and `**` on a bare `T` in a generic body

**Status:** CLOSED (2026-12-24): right with an admitted Stage 2, LLVM and Cranelift; see the row.
**Date:** 2026-12-23

Three operators on a value of a bare type parameter were wrong in native code and right on the interpreters.

| source | native before | right |
|---|---|---|
| `match c: case 0: a; case _: b` returning `T`, called as `pick(0, 5, 7) * 10 + pick(1, 5, 7)` | 456 | 57 |
| the same with `f64` arms | 0 | 2.5 |
| the same with text arms | crash | "bcd" |
| `fn inv<T>(a: T) -> T: ~a`, `inv(5)` | -41 | -6 |
| `fn pw<T>(a: T, b: T) -> T: a ** b`, `pw(2, 10)` | 0 | 1024 |

## Cause and fix (`src/compiler/50.mir`)

- **`match`.** The join slot of the arms had no record that it holds a `T` word, so the return boxed the tagged word a second time. The three match dispatchers call `remember_join_of_type_param_words_v1`, which the `if` join already used.
- **`~`.** The complement ran on the tagged word. Now it is an integer operator on a `T`, as `& | ^ << >>` are: decode, complement, box.
- **`**`.** Integer power ran on the tagged words. Integer and float power differ and one erased body cannot tell which it runs for; no run-time helper exists for it. It is refused (decision 14): `E-HIR-GENERIC-POW` in HIR lowering, so the HIR interpreter refuses too; `E-MIR-GENERIC-POW` stays behind it for a `T` word that HIR lowering does not see. A text scan of `src/compiler`, `src/lib`, `src/app` and `src/os` finds no `**` inside a generic function.

## Results

`test/fixtures/repro/rel100_value_gaps/generic_match_join.spl` (9 answers: `if`, bound `match` and tail `match` with i64, f64 and text): before `57 250 3 600 0 456 0` then a crash; after all 9 equal the interpreter (`57 250 3 75 250 57 250 3 3`). Complement, 6 answers: `-6 15 0 -1152921504606846977 10 77` on both lanes.

## Not fixed

- The Rust seed still runs `pw(2, 10)` and gives 1024; it follows with its next change.
- HIR interpreter: `~` on a `T` bound to `u8` or `u64` gives -201 and -1; native gives 55 and 15 (review 26, D4). The interpreter has no type for the result of a generic call; narrow results there belong to the interpreter-store lane.
- `~` on a `T` bound to `f64` or text complements the bits of the box, as the other bit operators do.

## Verification

- `test/01_unit/compiler/mir/generic_body_operators_spec.spl`: "joins the T arms of a match", "complements a T as an integer", "refuses ** on a T in native code": red without the fix, green with it.
- Pending: the reproducer on a self-hosted compiler built from this source.
