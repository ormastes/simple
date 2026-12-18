# Exact schema binding admitted implicit Any erasure

**Status:** verification pending; source repair and authored regressions.
**Source base:** `68a6f89671421a65a1b99faba1b76cba592850eb`.

The ordinary HIR type owner deliberately lowers an unresolved single uppercase
name such as Q to `HirTypeKind.Any` without an error. Its declaration lookup
precedes this fallback, so an actually declared nominal Q still binds normally.
Some argless container annotations also contain Any. The schema binder checked
only owner diagnostics before invoking a representational serializer that
correctly supports Any. As a result, a parsed schema field `value: Q`, including
`value: [Q]`, could acquire a valid structural identity despite missing concrete
type binding. A source consumer's ban on explicitly written Any did not cover
this implicit erasure.

The source path proves the defect: `hir_lowering/types.spl`'s
`lower_named_kind` takes its single-uppercase fallback after symbol lookup;
`data_bind_type_identity_v1` previously called `data_type_identity_v1`, whose
Any case emitted the `any` constructor. This is source evidence; no admitted
runtime reproduction was available.

Concrete managed schemas now explicitly deny Any at every semantic child after
canonical lowering. The admission policy is threaded through the existing
bounded projector, including aliases/defaults already expanded by their owner,
nominal arguments, containers, function parameters/results and Throws payloads.
There is no separate name resolver, descriptor-string filter or unbounded
preliminary traversal. The transport serializer and ordinary language Any
semantics are preserved. Explicit Any remains unsupported for this concrete
schema slice even where ordinary unsafe type-erasure policy permits it.

Five new authored scenarios cover actual parsed Q/nested Q and bare-container
erasure, explicit unsafe-permitted Any, parsed alias targets/defaults with
concrete overrides, declared nominal Q controls, and all accepted semantic
child families with function/effect controls. Source consumer integration adds
its own parsed source negatives in the independently owned W1b lane.

All new Simple tests, parser/HIR runtime execution, compiler/MCP smoke checks,
coverage and full W1 admission remain UNEXECUTED pending an exact admitted
producer. No Rust seed fallback, build, cache mutation or qualification PASS was
used for this repair.

## 2026-12-13 rc.71 native re-run analysis (not a schema-fix regression)

Binary `build/rc-qualified/rc71/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe`,
sha256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`, source `8d226d6a95bd`.
The fix (`8db49cc90ff4`, merge `e4a2595a08ea`) IS an ancestor of `8d226d6a95bd`.

- `test test/01_unit/compiler/hir/data_schema_unbound_name_erasure_prevention_spec.spl`
  (worktree at origin/release/1.0.0 `3f21b468311a`): exit 1, `outcome=ERROR executed=1 passed=0 failed=1`,
  638809 ms; the child recorded no assertion; a separate test-db lane error was also reported
  (`invalid operands for <=` in `test_db_lane_main.spl`).
- Running the spec child directly (`SIMPLE_EXECUTION_MODE=interpret ... run <spec>`): exit 1,
  `Interpret error ... invalid operands for -` inside the first `it`, before any expectation.
- A plain probe that only calls `parse_and_build_module_checked_reference_v1` fails the same way.
  `SIMPLE_INTERP_TRACE=1` localizes it to `ast_reset()` -> `ast_generation() - 1`
  (`src/compiler/10.frontend/core/_Ast/module_state.spl:517`).
- The same probe fails identically in a worktree at rc.71's OWN source `8d226d6a95bd`, so this is
  not source/binary skew.
- A probe that only imports `compiler.core.ast_expr.{ast_generation, ast_generation_bump}` fails with
  `invalid operands for +` (`ast_gen_slot[0] + 1`). A single-module copy of the same
  `[i64]` slot pattern passes on rc.71. So in the rc.71 pure-Simple interpreter, the elements of a
  module-level `[i64]` global in the imported frontend module are not `Value.Int`.

Conclusion: the schema-binding fix is complete. rc.71's interpreter route cannot run any spec that
parses source in-process. That is a separate rc.71 interpreter defect, still open, and its fix comes
in a follow-up. Status stays fix-implemented-verification-pending. These runs are NOT before-fix
evidence: no assertion executed, and no test-DB `TestRunId` was written.

### 2026-12-13 scope correction
The note above is too narrow on two points. It is not only imported `[i64]` globals: on rc.71 every
index store leaves a non-integer slot, including locals and top-level arrays. The `probe_gen` `+` failure happened
during module initialisation, not in `main`. Tracked as interpreter_index_store_leaves_unknown_value_rc71_2026-12-13.

## 2026-12-18 Phase 1 MinGW Seed Receipts (lane-b-p5)

On `cb5ad2288056` MinGW Phase 1 seed `simple.exe` (sha256 `c843a8b703e797c4af63b286a184b8029b98dd27db87f0fa11c0f51286cdcd9a`, interpreter mode):
- `test/01_unit/compiler/hir/data_semantic_type_identity_v1_spec.spl`: `21/21 PASS` (`61.1s`, `RC=0`)
- `test/01_unit/compiler/hir/data_schema_unbound_name_erasure_prevention_spec.spl`: `3/3 PASS` (`84.72s`, `RC=0`)
- `test/01_unit/compiler/hir/data_schema_concrete_binding_prevention_spec.spl`: `3/3 PASS` (`26.21s`, `RC=0`)

Status remains `verification_pending` awaiting Stage 4 compiler/lib/MCP/LSP checks, native smokes, and W1 consumer qualification.
