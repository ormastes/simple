# rc.91: `s[0].char_code_at(0)` is refused, "receiver is not text"

- **Id:** text_index_receiver_refused_by_char_code_at_2026-12-31
- **Severity:** P2: correct programs that rc.86, rc.87 and rc.89 build are refused
- **Status:** verification_pending (reopened 2026-12-31; repaired in the compiler source, not yet run with a rebuilt self-hosted compiler)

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

## Reopened (2026-12-31)

`s[i]` is a `char` (ADR-005). #22619 and #22617 lowered the methods that are computed from a char (`char_code_at`,
`byte_at`, `byte_len`, `char_count`, `ord`, `len`, `is_empty`) and the check of a `char?`. The other methods of `text`
and the places that expect a `text` were still to do.

## Repair

An indexed character passed where a `text` is expected is converted, as `c.to_text()` does it: an argument, a result, a
field, an element, a key, a branch beside a text, the receiver of a method of `text`. Each place gives the warning
`W-CHAR-TO-TEXT` (`doc/07_guide/compiler/robustness/mir_verify.md`), stage 1 of ADR-005 point 3; it becomes an error
after phase 3. `s[i] == "7"`, `"a" + s[i]` and a char beside a literal such as `'z'` stay accepted without a warning.

- The program's own function `f(c: char, ..)`, `impl char` method or trait method for a char comes before every builtin
  method of that name.
- A method of a generic class takes `T` from its receiver: `e.set(s[i])` on a `Bx<text>` converts, on a `Bx<i64>` it is
  refused.
- A `char?` has these methods and `to_digit()`, as #22713 does it: a missing char stops the program.
- A char in a place for a number is refused (`E-CHAR-INT-CONTEXT`); write `.ord()`, `as i64` or `.to_digit()`.
- `o ?? "none"` for an `o: char?` is a text, and so is a `char?` in a place for a `text?`. `o` is evaluated once.

## Still open

- `t.byte_len()`, `t.len()` and `t.trim()` on an unchecked `t: text?` are accepted and stop when `t` is absent;
  `char_count`, `ord` and `char_code_at` refuse the same receiver when compiling. One rule for all of them is to do.
- Places for a number that still take a char: `n += s[i]`, `Some(s[i])` for an `i64?`, `if b: 1 else: s[i]`, `[1, s[i]]`,
  `[[s[i]]]`, the key of a `Dict<i64, ..>`, `id<i64>(s[i])`, `Bx<i64>(v: s[i])`, `n ?? s[i]`, `xs[s[i]]`,
  `xs.contains(s[i])`, `d.get(s[i])`, `0..s[i]`, a call of a function value, `s.substring(s[i])`, `-s[i]`. The type
  inference sees most of them; the refusal belongs there.
- The converted text is not freed, as with an explicit `.to_text()`: 3 million conversions take 53 MB.
- `"z"` and `'z'` are the same literal until the lexer has char literals (`SIMPLE_CHAR_LITERAL_LEXER`), so a char beside a
  one-character `"z"` gets no warning either.

Spec: `test/01_unit/compiler/50.mir/char_in_text_place_spec.spl`, native against the C runtime. Programs were compared
with the interpreter. A rebuilt self-hosted compiler has not run them yet.
