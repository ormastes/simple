# The self-hosted interpreter refuses the cast of a char literal to an integer

**Status:** CLOSED (P2). Fixed in `src/compiler/70.backend/backend/interpreter_optional.spl` and `interpreter_expr.spl`; right in `run` of the Stage 2 of `52511d7e419` (2026-12-25).
**Date:** 2026-12-23

```
val c = 'a' as u8
```

rc.78 `run`: `cannot cast text to an integer`. rc.78 `native-build` and both seed lanes (471f3e4839dc): 97. The tree of
`e9610804227` gives the same error.

`eval_cast_value` in `src/compiler/70.backend/backend/interpreter_optional.spl` has no case for a char, which the
interpreter holds as a text of length one. The value alone does not tell a char from a text, so the repair needs the
type of the operand; `"a" as u8` must stay an error.
