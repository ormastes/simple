# Bug: bare trailing `-1` line folds into the previous line (silent wrong value)

- **Date:** 2026-07-27
- **Status:** open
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
