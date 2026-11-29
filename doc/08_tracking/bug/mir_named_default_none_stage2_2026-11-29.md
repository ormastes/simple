# Stage 2 named-call lowering rejects an omitted cross-module None default

**Status** Open

The admitted aarch64 Stage 2 compiler from source baseline `7e773bd04faf` rejected a
native LLVM entry-closure build and emitted the diagnostic below.

```text
MIR lowering error: named default requires admitted declaration scope: lib.gc_async_mut.gpu.tile.gemm.output_region
```

The imported function declares a trailing `output_region: ProcessingTileOutputRegion? = None`.
Its caller supplies a required argument by name and omits `output_region`. The ordinary
closed `None` expression should supply the optional default without a resident declaration
lookup. Stage 2 checks omitted defaults through
`src/compiler/50.mir/_MirLowering/named_call_arguments_v1.spl` and
`mir_hir_expr_is_admitted_literal_default_v1`. That predicate explicitly admits a
`NilLit`. The Tile source keeps whole-result `gemm` and explicitly supplies a typed
rectangle to `gemm_region` while the omitted `None` default remains unqualified.

A standalone compiler regression should define a typed optional default in one module,
omit it via a named call in another, and verify both the absent default and an explicitly
passed value. Verify both scalar and record-valued options on the admitted native route.
