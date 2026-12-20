# Callable and re-export compilation attribution (historical rank 9)

The historical Phase 2 ladder run `46301005723-r2` reported a shared MIR-to-object interval of 14.319 seconds for the callable-types, re-export-materialization, HIR-phase-profile and SFFI-identity group. This is a worker span, not four independently attributed file measurements. The retained receipt directory was unavailable at this audit, so no per-member object sizes or additional timestamps are asserted. Source inventory pinned to `df65733be32954c8931d84e81d48f07de7051c74` (working-copy byte sizes):

| Source | Bytes |
|---|---:|
| `src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl` | 93,750 |
| `src/compiler/20.hir/hir_lowering/_Items/module_reexport_materialization.spl` | 136,759 |
| `src/compiler/20.hir/hir_lowering/hir_phase_profile.spl` | 14,212 |
| `src/compiler/20.hir/sffi_identity.spl` | 1,689 |

## Candidate selection and safety

The explicit callable dependency sweep resolves each import target, then examines flattened named rows and wildcard routes. It already caches the frozen selection by declaring owner and dependency. A seemingly redundant wildcard canonicalization following a named selection still traverses re-export resolution, which may produce diagnostics or populate other memos; skipping it before proving those effects equivalent is not safe. The nominal-declaration miss scan is likewise guarded by owner-miss memoization and must retain declared-wins behavior. Return-type prescan walks top-level bindings in order; replacing it with newest-first early exit would skip earlier `lower_type` or inference calls that may diagnose or bind symbols. These are candidates for measurement, not justified code deletions. No production edits or performance gains are claimed by this audit.

## Bounded replay

1. Preserve the admitted compiler's source, executable digest, target, backend and cache identity. Use the existing singleton file-worker route with `SIMPLE_COMPILER_PHASE_PROFILE=1`, `SIMPLE_FILE_WORKER_BATCH=1` and worker count 1. Run only these four independently attributed source units with their real prerequisite closure held constant. Accept only positive same-source singleton receipts using the merged `scripts/perf/rank_native_file_receipts.spl` reader; old/shared receipts remain unknown.
2. Separate frontend and lowering candidate work from MIR-to-object elapsed time. Enable the existing `SIMPLE_HIR_PHASE_PROFILE=1` in a separate diagnostic run. It reports RIS_CALLABLE_DEPS, RIS_DECLARED_DEP, RIS_EXPLICIT_DEP, RIS_SIGTYPE and explicit-scan item counts, qualified-type queries/misses, and exclusive nested intervals. Preserve disabled profiling configuration as primary timing baseline.
3. For an isolated dependency sweep, vary owner import counts, named/wildcard mixes, alias collisions, and callable signatures at 1x, 4x, 16x. Compare cold and same-generation memoized repeat counts, exact diagnostics, selected owner/item/type IDs and actual executable output. Test explicit-over-glob precedence, unresolved/ambiguous routes and cyclic/private reexports. Probe repeated shadowed top-level binding prescan independently before changing its traversal; compare diagnostics and symbols, not only returned type.
4. Preserve the existing acceptance gates: `test/01_unit/compiler/hir/callable_dependency_frozen_alias_retry_spec.spl`, `explicit_import_beats_glob_reexport_spec.spl`, `hir_reexport_negative_memo_and_surface_index_spec.spl`, `reexport_cycle_memo_spec.spl`, `reexport_physical_cache_spec.spl`, `reexport_walk_route_alignment_memo_spec.spl`, and `test/01_unit/compiler/bootstrap/callable_dependency_route_precedence_contract_spec.spl`. Add a modern candidate-specific SSpec only when precise behavior and changed owner are established. No unbounded profiling, compiler rebuild or cross-target attempt is required to record this plan.

Only accept a candidate when exact source-matched focused parity and actual observed work reduction or performance qualify. Neither code size nor the shared worker span justifies omitting lookup checks or symbol/diagnostic work.
