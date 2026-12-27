# Seed: the copy of a struct bound to a changed variable is never freed

**Status:** FIXED (P2)
**Date:** 2026-12-26 (closed 2026-12-27, Wave 2C-9)

```simple
fn plain(h: H) -> i64:
    var q = h.p
    q.x = 7
    q.x
```

The copy is right: `h.p` must not change. Previously nothing freed it at the end of `plain`, leaving 100,010 blocks per 100,000 calls (and similarly for `return q.x` and `case Tree.Leaf(mut r): r.x = 7`).

**Resolution (source `3bf75a77d5fb0933f5a51a44a3a37ab1062858b5`, seed SHA-256 `586f409f94ab6dc63875951e0f36a477ad76280581c541c0ddcce0bf13fab590`):**
- `returned_struct_free.rs`: exempted mutated value-struct field copies in `param_copy_exit_plan` and extended `bind_changed_place` to include enum/unwrap payload bindings (`rt_enum_payload`, `rt_unwrap_or_*`, `unwrap`).
- `lowering_core.rs`: switched `emit_param_copy_free_branch` from `BinOp::NotEq` (structural `rt_native_neq`) to pointer identity `BinOp::Is` so unmutated parameter entry copies are freed.
- Verified on rebuilt release seed native 100k-call `LD_PRELOAD` allocator probes: `struct H` `live=15` (`allocs=300020`, `frees=300005`), `class H` `live=17` (`allocs=100020`, `frees=100003`), `case Tree.Leaf(mut r)` `live=13` (`allocs=100014`, `frees=100001`); `returned_struct_free` 18/18 PASS; Simple reproducer & prevention specs 2/2 PASS each on both interpreter and Cranelift JIT.
