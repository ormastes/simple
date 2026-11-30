# Stage 2 named-call lowering rejects an omitted cross-module None default

**Status** Partially fixed in source 2026-11-30: the bootstrap-defaults lane only; the surface-row lane is still open (see "Not covered") (`work/p3-selfhost-compiler-bugs-20261130`).
Verified on the Rust seed interpreter only (diagnostic tier): the MIR slot plan
and the relocated default. Not yet verified on a rebuilt Stage 2 / Phase 3
native compiler, and seed-interpreter evidence cannot prove native codegen.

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

## Root cause and fix (2026-11-30)

The premise above is wrong in one detail: `= None` is not a `NilLit`. HIR
lowers a bare `None` default to `NamedVar(<symbol>, "None")`, where the symbol
is a `Function` named `None` with no defining module, in the **provider's**
symbol table (measured: `gemm.output_region = NamedVar(6, None)`,
`scaled.scale = NamedVar(9, None)`; only a written `= nil` is `NilLit`). The
bootstrap named-call planner admitted omitted defaults through
`mir_hir_expr_is_admitted_literal_default_v1`, which has no arm for it, so both
live sites refused: `named_call_arguments_v1.spl` (`named_call_slots_v1`) and
`mir_lowering_stmts.spl` (`_resolve_callable_named_call_plan_v1`).

Materialization was never the problem: `bind_resident_default_global_v1` ->
`relocate_provider_default` already relocates the built-in `None`.

Fix: `mir_named_default_is_admitted_v1`
(`_MirLowering/resident_default_global_owner.spl`) admits a literal, or a
`NamedVar`/`Var` proven to be the built-in `None` in the table the default is
relocated from (the provider's resident symbols for a cross-module callee, this
module's for a local one). Still refused: a module-owned or non-Function symbol
named `None`, `None` when the provider symbols are not resident, and every
other non-literal default.

Spec: `test/01_unit/compiler/mir/named_default_builtin_none_spec.spl`
(Rust seed interpreter, diagnostic): 5 of 12 failed before the fix, 12 of 12
pass after; the 7 that passed before are the negative and explicit-value
cases. Two of the five lower real source through HIR, the cross-module prescan
and MIR, and reproduced the reported text before the fix (`named default
requires admitted declaration scope: ndn.real.tile.gemm.output_region`). After
it the call carries every operand: `rt_enum_new/3; ndn.real.tile.gemm/3` for
the record-valued default and `.../scaled/2` for the scalar one.

Not covered, still open: the PM3 surface-row lane (`surface_fn_param_rows_v1`) carries
default flags but no default expressions, so an omitted default there is still
refused whatever it is, with the same message. Which of the two lanes the
reported build hit was not established. Fixing it needs the surface row to
carry which defaults are the built-in `None`; the row format has no such
column, so it was not done with this change. The record-valued case in the request above is covered
at MIR-shape level only, not by a native run.
