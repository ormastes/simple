# Native Stage 2 code: `==` on a generic integer is false

**Status:** CLOSED (P1) — verified on admitted Stage-2 (`7c03b4d0...`, LLVM + Cranelift) for both `generic_integer_equality.spl` and `sorted_map_get.spl`.
**Date:** 2026-12-23 (closed 2026-12-28)

```simple
struct Box<K, V>:
    key: K
    value: V

fn same<K, V>(b: Box<K, V>, key: K) -> bool:
    b.key == key
```

With `Box(key: 5, value: "five")`, `same(b, 5)` is `false` in a program compiled by Stage 2 with Cranelift. The seed and
Stage 2 `run` give `true`. With a text key the native result is right. LLVM was not tested.

No error is given, so a generic lookup misses silently. Program: `test/fixtures/repro/bugclose_c2/generic_integer_equality.spl`.

Likely cause, not confirmed: one operand is a tagged integer and the other is raw.

A second symptom, possibly a separate fault: `sorted_map_get.spl` in the same directory prints a pointer instead of `five`
for a text value read back from `PersistentSortedMap` in a native program.
