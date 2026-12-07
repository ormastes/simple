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

## Fixed-point boundaries

The edge-case specs inspect the production registry immediately after freeze.
A declared constant and a locally inferred literal supply no pending rows. A
consumer-first chain spans 17 imported edges. Sixteen constants must acquire
the provider's declared type. The furthest consumer must retain its dependency
and remain unresolved at the 16-pass limit. An unseeded two-module cycle
must retain both dependency names and leave both types unresolved.

The index requires one full classification scan and storage proportional to
the initially eligible rows and affected surfaces. Each executed pass still
visits every indexed row, including rows resolved on a previous pass. A
dense or single-pass fixture can incur index overhead with little benefit.
Whole-freeze comparisons must include classification, worklist traversal, and
peak memory across the actual number of passes.
