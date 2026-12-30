# A free function called as a method on a scalar does not resolve

**Status:** fixed (2026-12-26 rel100-lane-c27, `2e7975c9c8`, `test/01_unit/compiler/50.mir/scalar_option_ufcs_free_fn_spec.spl`)
**Severity:** P2
**Found:** 2026-12-25

`y.twice()` with `y: i64` and `fn twice(n: i64) -> i64` is an "unresolved method call" in the native build and in the HIR interpreter; `simple check` accepts it. With a free `abs(o: i64?)` in scope `x.abs()` on an `i64?` is unresolved natively too.

```simple
fn twice(n: i64) -> i64: n * 2
fn main():
    val y = 3
    print "{y.twice()}"
```

```text
native: unresolved method call: twice
interpreter: unresolved method call: twice (receiver kind i64)
expected: 6
```

Measured 2026-12-25 on cc59b10c83a; in the review of 36dbf25f7f3 (review197-tip.md) the same on 0a26fa6a5e4. Until this resolves, no native program can reach the branch that hands such a function the option itself.
