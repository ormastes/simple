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
