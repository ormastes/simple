# Native: `var s = h.s!` on a plain struct or list is the value in h itself, a change of s changes h without a message

**Status:** open (P1)

`h.s!` gives the struct or list that `h` holds. The interpreter copies it into `s`; native code does not, so a write to
`s` is seen through `h`. `h.s.unwrap()` in the same place copies in both lanes.

## Program

```
struct Small:
    n: i64
class Holder:
    s: Small?
    xs: [i64]?
pub fn answer(k: i64) -> i64:
    val h = Holder(s: Some(Small(n: k + 2)), xs: Some([k, 5]))
    var s = h.s!
    s.n = s.n + 100
    var ys = h.xs!
    ys[0] = 77
    s.n * 10000 + h.s!.n * 100 + h.xs![0]
```

answer(0..3), right: `1020200 1030301 1040402 1050503`.

| Lane | release 4b64694c258 |
|---|---|
| interpreter | right |
| native (LLVM) | `1030277 1040377 1050477 1060577` |
| both, with `.unwrap()` in place of `!` | right |

Struct and list are both wrong here: `h.s!.n` reads 102 instead of 2, and `h.xs![0]` reads 77 instead of 0.

## Cause (read)

`mir_expr_kind_may_alias_place` in `src/compiler/50.mir/mir_lowering_stmts.spl` decides whether a new local needs its own
copy. It names `unwrap`, `unwrap_err` and `unwrap_or`, not `!` (`HirExprKind.Unwrap`).

## Repair

Commit b79237226d2 on work/rel100-laned-trait-unwrap-arg-c21f adds that case. **Not run yet** when this page was written.
Its cases are in `test/01_unit/compiler/mir/trait_value_unwrap_and_panic_native_spec.spl`.

## Evidence

irprobe.sh (the Rust seed runs `src/compiler`, clang links), n = 4, twice on release. The second run had
SIMPLE_MIR_FIELD_TRACE=1 and its log has no `[field-idx-fallback0]` line; whether this setup would print one was not
tested. Not run: a self-hosted compiler, the Cranelift backend.
