# Native: `find` over a list of structs or classes is refused

**Status:** open (P2, a right program is refused)
**Date:** 2026-12-30

```simple
struct Pt:
    x: i64
struct Node:
    position: Pt?
fn f(ns: [Node]) -> bool: ns.find(\n: n.position.is_none()).is_some()
```

The self-hosted MIR lowering answers "unsupported in stage2: array.find() over
a non-primitive element type (only integer, float, bool and text elements are
lowered); write the loop". It is a loud compile error, not a crash or a wrong
answer. `any`, `all`, `filter` and `map` over the same list are lowered.

Place: the `builtin_elem_mir_is_primitive` check in
`src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`.
Related: `array_find_over_optional_elements_refused_2026-12-24`.

Measured on release/1.0.0 at 42120d530e6 by lowering the program to LLVM IR.
