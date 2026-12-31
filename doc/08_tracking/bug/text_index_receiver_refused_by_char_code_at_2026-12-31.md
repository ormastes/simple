# rc.91: `s[0].char_code_at(0)` is refused, "receiver is not text"

- **Id:** text_index_receiver_refused_by_char_code_at_2026-12-31
- **Severity:** P2: correct programs that rc.86, rc.87 and rc.89 build are refused
- **Status:** closed (fixed 2026-12-31, commit `de26d44bde2c`; lowered `char_code_at`, `byte_len`, `char_count` on `Char` receivers via `local_is_char_v1` in `method_calls_resolution_v1.spl`, verified natively via `text_index_char_code_at_repro_spec.spl` 2/2 and `text_index_char_code_at_prevention_spec.spl` 2/2)

```simple
fn first_code(s: text) -> i64: s[0].char_code_at(0)

fn main():
    print "{first_code("A")}"
```

`simple compile main.spl --format=native -o out`, linux-x86_64 in CI, 2026-12-31 (run 52849791224 of
`ormastes/simple-engineering`): rc.89 builds it and it prints 65. rc.91 stops with

```
error: MIR lowering error: char_code_at receiver is not text
```

The same on windows-x86_64 with rc.91 for `s[i].char_code_at(0)` in simple-engineering, where rc.86 builds it.
`c.char_code_at(0)` for `c` in `s.chars()`, and on a `text` parameter, is accepted by rc.91.

The message is from `src/compiler/50.mir/_MirLoweringExpr/method_calls_resolution_v1.spl`, line 1397 at release/1.0.0 of
2026-12-31. It asks four sources for the type of the receiver; none knows that a text indexed by a number is a text. The
`ord` of the same branch, and line 1518, may refuse the same way; they were not tried.

Until then: `s.char_code_at(i)`.

## Root Cause and Fix (2026-12-31, Wave 5F-55a)

Commit `d350abe6ef` flipped `SIMPLE_TEXT_INDEX_CHAR` default ON (ADR-005), lowering `s[i]` on `text` to an unboxed
`MirTypeKind.Char` (`i32` Unicode scalar) via `rt_string_index_char` instead of `MirTypeKind.Opaque("str")`.
`method_calls_resolution_v1.spl` already handled `char` receivers for `ord()` and `to_digit()`, but `char_code_at()`,
`byte_at()`, `byte_len()`, and `char_count()` only checked text provenance and rejected `char` receivers with
`receiver is not text` (and routing an unboxed `char` to text pointer runtime helpers would dereference the scalar).

Fix:
- `src/compiler/50.mir/_MirLoweringExpr/method_calls_option_result_v1.spl`: added zero-allocation `char` lowering
  helpers `lower_char_code_at_v1`, `lower_char_byte_len_v1`, and `lower_char_byte_at_v1`; hardened
  `unresolved_receiver_is_text_v1` to never classify an unboxed `char` as a text pointer while consulting
  `method_call_receiver_declared_type_v1` for declared container/slice text reads (`[text]`, `Dict<K, text>`, `s[a..b]`).
- `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`: guarded the early `byte_len` and `len`/`length`/
  `is_empty` text builtin arms against `local_is_char_v1` locals (e.g., legacy `val c: text = s[0]; c.byte_len()`),
  routing them to `lower_char_byte_len_v1` / constant char length instead of `rt_string_len` / `rt_string_char_count`.
- `src/compiler/50.mir/_MirLoweringExpr/method_calls_resolution_v1.spl`: routed `char` receivers for `char_code_at`,
  `byte_at`, `byte_len`, and `char_count` to the `char` helpers and unified the text-receiver guards via
  `unresolved_receiver_is_text_v1` (while still rejecting genuinely non-text receivers such as `nums[0]` for `[i64]`).
- `src/compiler/50.mir/_MirLoweringExpr/expr_index_return_match_v1.spl`: checked `local_hir_type_is_str` alongside
  `local_is_str` for text indexing (matching `text_index_ranges.spl`).
- `src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`: admitted `HirTypeKind.Char` alongside
  `HirTypeKind.Str` in `builtin_text_byte_expr_receiver_admitted` so chained `.to_i64()` preserves numeric provenance.
- `test/01_unit/compiler/50.mir/text_index_char_code_at_receiver_spec.spl`: verifies positive cases via `MirToLlvm` +
  `clang` native AOT execution on linux-x86_64, `SIMPLE_TEXT_INDEX_CHAR=0` rollback, and negative `[i64]` rejections.
- Status remains `closed` as landed in `#22619` (`de26d44bde2c`, preserved in `doc/08_tracking/bug/db/text_index_receiver_refused_by_char_code_at_2026-12-31.sdn`). This PR adds the remaining unique pieces (`byte_at`, `0x1FFFFF` mask, `method_calls_literals.spl` `local_is_char_v1` guards, `unresolved_receiver_is_text_v1` hardening, `builtin_method_extras.spl`, and `compiler_mir 2.257.0`).
