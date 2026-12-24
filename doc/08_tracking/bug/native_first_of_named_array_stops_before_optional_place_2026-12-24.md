# Native: `val v = xs.first()` stops on an empty array although `v` goes to an optional place

**Status:** OPEN (P1), not repaired. Measured on release d1d2a9ff9c0.

```simple
struct S:
    a: i64?
    b: i64

fn in_order(xs: [i64]) -> i64:
    val v = xs.first()
    val s = S(v, 1)
    s.b

fn main() -> i64:
    print "{in_order([])}"
    0
```

Wanted 1 (the interpreter: `a` is absent). Native: `panic: first on empty array`.

Two walkers decide whether such a binding keeps its option. The later one (`hir_optional_use_symbols_v1`) answers right here: a
trace showed `v` marked. The older one (`_maybe_emit_empty_accessor_guard`,
`src/compiler/20.hir/hir_lowering/_Expressions/block_and_asm_lowering.spl`) puts `if xs.len() == 0: panic(..)` in front of the
binding whenever `v` is not *tested*; a place of type `T?` is unknown to it. It acts on `first`, `last` and `pop` of a named
array, so `mk().first()` and `xs.get(0)` are right. `last` and `pop` are concluded from the source, not run.

The case `placed` in `test/fixtures/compiler/array_accessor_absent/uses.spl` uses `mk(n).first()` only and does not see this.
