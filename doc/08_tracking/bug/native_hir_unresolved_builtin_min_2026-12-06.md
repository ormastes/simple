# Native builds fail with `unresolved name: min` (bare Math builtins not lowered by HIR)

- **Date:** 2026-12-06
- **Status:** fix-implemented-verification-pending
- **Blocks:** native builds of `src/app/llm_caret/main.spl` and `src/app/orchestrator/main.spl`
  on release/1.0.0, and with them `scripts/check/run-orchestrator-native-qualification.shs`
  (release/1.0.0 bootstrap TODO rows 487/489) on any pure-Simple binary.

## Symptom

`simple native-build src/app/llm_caret/main.spl` (or the orchestrator entry) fails at HIR:

```
error: HIR lowering error in .../src/lib/nogc_sync_mut/io/linux_process_replace_v1.spl: unresolved name: min
error: HIR lowering error in .../src/lib/nogc_async_mut/container/providers/linux/agent_workspace_bootstrap_git_v1.spl: unresolved name: min
```

## Root cause

`min`/`max` are registered as Math builtins in the type checker
(`src/compiler/30.types/type_system/builtin_registry.spl:125`,
`checker.spl:148`) and are honored by the Rust seed and the interpreter
(`95.interp/execir.spl:118`), but HIR native lowering does not resolve a bare
`min(...)` call. Every pure-Simple compiler tested fails identically: the
p4src2-era Stage-4 builder, the release-tip Stage-4 debug compiler
(3218affcdc0), and a main-based interim seed. The sites are latent since
2026-11-16 (08999990b8a) because the peer entrypoints had never been natively
built with a pure-Simple compiler; spec coverage runs interpreted.

Sites (release/1.0.0 tip):
- `src/lib/nogc_sync_mut/io/linux_process_replace_v1.spl:272,273`
- `src/lib/nogc_async_mut/container/providers/linux/agent_workspace_bootstrap_git_v1.spl:76`

## Fix (this change)

Behavior-preserving rewrite of the three call sites as if-expressions
(`if a < b: a else: b`), the form native lowering supports.

## Tests

- Red: both peer native builds fail with `unresolved name: min` (lane logs,
  p4rel 2026-12-06).
- Green: both peers native-build with the release-tip Stage-4 debug compiler
  after the rewrite; `container_execution_v2_spec` 8/8, `container_exec_v3_spec`
  8/8, `agent_cli_spec` 1/1 (Rust seed) confirm behavior is unchanged.

## Related fix in the same change: for-in over untyped `any` collections

The same peer builds then failed at MIR native lowering with
`for-in over non-array iterables is not supported by native codegen yet (#143)`
at `src/lib/common/json/serializer.spl:213`: `val items = value.1` binds an
untyped `any` tuple field (MIR types the collection I64). A probe pair shows
the untyped binding fails while `val items: [any] = value.1` compiles and runs
correctly. All four array-iteration sites in `serializer.spl` now bind typed
(`[any]`) collections; serialization behavior is unchanged
(`json_coverage_spec` 187/187, `json_serializer_linear_alloc_spec` 7/7;
the single `json_logic_spec` failure is a pre-existing parser unescape case,
identical without this change).

## Follow-up (not in this change)

Teach HIR lowering the checker-registered Math builtins (min/max), or add a
lint that rejects bare builtin calls the native path cannot lower, so new code
cannot reintroduce the gap. Recorded in the p4rel lane notes.
