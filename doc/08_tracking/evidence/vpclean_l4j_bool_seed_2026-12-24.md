# Bool parameter on a Rust seed, 2026-12-24

Lane vpclean-l4, linux_aarch64. Row `bool_typed_parameter_accepts_non_bool_and_jit_corrupts_it_2026-08-04`. Open: the seed fault below is not repaired on release.

Seed `seed-rel-4741e5d`, sha256 `3165b851551b9dd259f617314fd6e2aaaac9d4d7cf94415d54deef340207207d`. Tree `ae37f33d51d13d4bea7f005690e8ae1d89bfc4ce`.

## Spec

`SIMPLE_LIB=src SIMPLE_BINARY=$S $S test test/01_unit/compiler/95.interp/interpreter/bool_param_literal_admission_spec.spl --mode=interpreter`:
6 examples, 1 passed, 5 failed (log sha256 `340b3fc66e856004`).

## Direct runs

`SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=<mode> SIMPLE_JIT_STRICT=1 $S run <file>`, with `take_bool(b: bool)` of the spec.

| Argument | Interpreter | JIT |
|---|---|---|
| `42`, `0`, `"x"`, `nil` | refused, exit 1 | refused, exit 1 |
| `true`, `(1==2)` | right value | right value |
| `o.?`, `o = Some(42)` | `got=true` | `got=true` |
| `opt_nil().?`, and `o.?` with `o = opt_nil()` | `got=false` | **refused, E1003** |

The last line is the same without `SIMPLE_JIT_STRICT` and on seed `457c6e4a4ba5`. Seed `7822808ad2d7` (5 December)
prints `got=false` in both modes. The row `seed_presence_test_of_false_or_zero_in_bool_slot_2026-12-24` of lane rel100-c21f-lane-a names this
refusal and reports its repair in progress; release `c47042a8a51` does not have the repair.

## Why the literal scenarios fail

The probe `diagnostic_probe_payload` counts a refusal only when a marker line is printed
(`simple_execution_mode_v1` or `E-EXECUTION-JIT-REQUIRED`). `src/app/io` prints it; the Rust seed does not. With the
environment of the probe the seed exits 1 and prints no marker, in both modes.
