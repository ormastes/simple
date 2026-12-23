# Native: `d[0] + 1` on a `list` is refused without the core-c-bootstrap bundle

**Status:** OPEN (P2)
**Date:** 2026-12-23

```
fn next(d: list) -> i64:
    d[0] + 1
```

MIR lowering ends with "tagged Any addition requires the admitted core-c-bootstrap runtime owner" unless
`SIMPLE_NATIVE_RUNTIME_BUNDLE` names that bundle (`core-c-bootstrap`, `core_c_bootstrap` or `core-c`). The check is in
`expr_dispatch.spl`, in the arm for `Add` with an `Any` operand that has the runtime-value mark. It is a loud error, never a wrong value.

Measured on release and on `work/rel100-list-any-consumers-c21f`, through the lowering of `array_element_native_reads_spec` without the
variable. That spec sets it. `-`, `*` and the comparisons of a bare `T` call the same kind of helper (`rt_any_sub`, `rt_any_mul`) and
have no such check.

Wanted: one rule. Either every bundle that is linked has the `rt_any_*` helpers and the check goes, or each of these operators is
refused in the same way.
