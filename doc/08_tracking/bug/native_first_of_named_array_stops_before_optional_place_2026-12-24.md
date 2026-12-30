# Native: `val v = xs.first()` stops on an empty array although `v` goes to an optional place

**Status:** `verification_pending` (P1). Repaired in source by commit `4038790792b` (`_maybe_emit_empty_accessor_guard` removed from `block_and_asm_lowering.spl`, replaced by `note_accessor_binding`); verified locally under `simple-seedbatch-final2 --no-session-daemon` with `test/01_unit/compiler/hir/empty_accessor_optional_place_prevention_spec.spl` (2/2 PASS) and `test/01_unit/compiler/backend/interpreter_empty_accessor_spec.spl` (4/4 PASS). Awaiting replay on an admitted Stage 2/3/4 self-hosted compiler. Originally measured on release `d1d2a9ff9c0`.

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
