# Bug: bare trailing `-1` line folds into the previous line (silent wrong value)

- **Date:** 2026-07-27
- **Status:** CLOSED (2026-12-25): no longer folds in silence; all three lanes refuse the line, see "Closed" below.
- **Severity:** high (silent miscompute, no diagnostic)
- **Found by:** SimpleOS harden lane P7 (config_core extraction)

## Symptom
```
fn rank(x: bool) -> i64:
    if x: return 9
    -1
```
The bare `-1` is parsed as a continuation of the previous line (binary minus),
so the function returns **8** when `x` is true, and returns nil on the
fallthrough path (then core-dumps in `print`). No warning is emitted.

Block-form `if` and explicit `return -1` are unaffected.

## Impact
Any expression-position final line starting with `-` after an inline-`if`
statement silently changes the previous line's value. Worked around in
`src/lib/common/config_core/layers.spl` with explicit `return -1`.

## Next step
Lexer/parser newline handling: a leading `-` at statement position after a
complete statement must start a new expression statement, or at minimum warn.
Add regression fixture with the exact repro above. Fix in both compilers
(seed + `src/compiler/` parser).

## Re-hit 2026-12-03 (still open)
Hit again while adding `_io_rt_arity` in
`src/compiler/70.backend/backend/interpreter_run_abi.spl`. The seed
(`bin/local/simple`, sha256 `a02ac5abb6f2b5db…`) rejected the self-hosted
interpreter with `nil is forbidden by the non-optional return contract of
'_io_rt_arity'`. It reproduces after a `val` line too, not only after an
inline `if`. Under `run`, both forms dump core:

```
fn f(n: i64) -> i64:
    if n == 1: return 2
    -1

fn g(n: i64) -> i64:
    val x = n
    -1
```

Block-form `if`, `return -1` and `0 - 1` all print `-1`. Worked around with
`return -1`.

## Closed 2026-12-25

Since the owner decision of 2026-11-29 (row
`parser_same_indent_leading_operator_continuation_2026-08-17`) a line at the
same indent that begins with an attached sign (`-1`, `-x`, `+x`, `*p`, `&x`)
after a line that can end an expression is a parse error, not a continuation:
`ambiguous leading -: use an explicit return for a new statement or put a
space after the operator to continue`. `- 1` with a space continues by design;
block-form `if`, `return -1`, `0 - 1` and `(0 - 1)` are unchanged.

Evidence, release `9770235a561`, program
`val b = z == 1` / `if b: return 1` / `-1`:

| lane | result |
|---|---|
| self-hosted parser, spec `test/01_unit/compiler/frontend/ambiguous_unary_line_spec.spl` | pins the refusal for `-1`, `-x`, `+x`, `*p`, `&x`, `-(1 << 60)` |
| self-hosted `run` (rc.78 Stage 2) | exit 1, `parse error ... 4:5 ... ambiguous leading -` |
| self-hosted `native-build` (rc.78 Stage 2) | build refused with the same message |
| Rust seed `run` | exit 1, `Syntax error at 4:5: ambiguous leading operator` |

Also refused, measured the same day: the sign after a `val` line with no
`if`, `-z` (a name, not a literal), `-1 + 0`.

A test harness that calls `parse_full_frontend` and lowers without asking
`parser_has_errors()` still gets a tree from the refused parse; lowering it
gives a wrong value and literal `{x}` strings. That was a harness fault
(irprobe, repaired 2026-12-25), not a compiler lane: the driver checks the
parse result.

