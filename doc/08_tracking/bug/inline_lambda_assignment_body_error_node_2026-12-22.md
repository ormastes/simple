# An inline lambda whose body is an assignment becomes an error node without a location

**Status:** CLOSED 2026-12-23 (P3, diagnostic only). Fixed in 1321d98a5b3: the self-hosted parser refuses the form with line and column. Evidence: doc/08_tracking/evidence/bugclose_o2_2026-12-23.md
**Date:** 2026-12-22

```simple
var total: i64 = 0
fn main() -> i64:
    val bump = \n: total = total + n
    bump(2)
    print "INLINE total={total}"
    0
```

| Lane | Result |
|---|---|
| Rust seed `run` | refused: `Unexpected token: expected expression, found Assign at line 3, column 26` |
| rc.78 `run`, `native-build` (LLVM) | refused: `HIR lowering error in <file>: unsupported expression kind` (no line) |

Every lane refuses the program, so no wrong code is built. The self-hosted parser accepts the assignment as an
expression. HIR lowering has no arm for it and falls through to `case _` in `expression_core.spl:2674`; MIR then
reports `E-MIR-EXPR-Error`.

This is not the capture rule. The write to a module variable above is legal in a block lambda, and an inline
lambda that assigns a captured local gives the same two messages with `SIMPLE_CAPTURE_WRITE_CHECK=off`.

**Fix:** report "an assignment is not an expression" with line and column in the self-hosted parser, as the seed
does, or accept the form in every lane. The second is a language decision.
