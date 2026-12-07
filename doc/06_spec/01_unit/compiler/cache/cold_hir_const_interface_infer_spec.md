# Cold HIR constant and interface inference

Source: `test/01_unit/compiler/cache/cold_hir_const_interface_infer_spec.spl`.

## Regression: ordered unresolved-constant propagation

The fixture builds three parser-owned module surfaces in consumer-first order.
Only two constants refer to unresolved imported values; the provider contains
one seed value and 32 explicitly typed constants. The test checks that the
production candidate index contains exactly the two unresolved positions, in
original surface and declaration order. It then lowers the dependent chain,
checks the emitted `i64` type, and compares the encoded ABI with an explicitly
annotated declaration.

The optimization constructs this index once per registry freeze. It preserves
the original per-surface commit boundary and 16-pass convergence limit. It
skips already resolved entries without adding a registry-global cache.

The index shape is an operation-count proxy; it is not an end-to-end CPU or
memory measurement. Native SPipe execution and matched bootstrap measurements
are required before claiming the candidate improves performance.
