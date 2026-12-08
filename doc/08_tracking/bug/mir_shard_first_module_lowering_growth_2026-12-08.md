# Full-CLI MIR shard worker: one module's lowering grows GBs inside its transient scope (2026-12-08)

Status: PARTLY FIXED. The largest and third-largest live-heap owners measured
inside one module's lowering are fixed, and the returned-struct-free walkers
share one body index per function (2026-12-09). Open: the between-module
growth and the ~8.4 GB floor the worker carries into MIR lowering. No full-CLI
MIR worker finishes its share at 16 GiB yet (see "Where it stands").

## Symptom

Replay of full-CLI MIR shard 0/8 (`native-build --entry src/app/cli/main.spl
--entry-closure --mode dynload`, one worker, 16 GiB cgroup). The worker reaches
MIR lowering at about 8.4 GiB (frontend + whole-world HIR) and then a single
heavy module grows several GiB in under a minute and the cgroup kills it:

- stage2 from `ba9075d1aa3` (`f9dfd281b5179f7d`): the first module it lowers,
  `compiler.mir._MirLoweringExpr.switch_operators_calls`, goes 8.6 -> 16.4 GiB
  in ~36 s.
- stage2 from `b88a67d7919` (`00608109b6756a26`, the base of this change):
  `compiler.mir._MirLoweringExpr.expr_dispatch` goes 9.8 -> 16.26 GiB peak in
  52 s (it survives, by 0.1 GiB, because it ran early).

The provider/whole-world prologue is not the cost: section profile p0 -> p7 is
9.53 -> 9.91 GiB. The growth is per-function body lowering inside
`lower_module_transient_scoped`: everything allocated while one module is
lowered is retained until the module's scope ends, so per-function garbage
accumulates across the whole module.

## Attribution

LD_PRELOAD heap profiler (16-byte header, 1-in-4 random sampling of blocks
under 64 KiB, every block >= 64 KiB recorded, armed at
`lower_to_mir:module:start`), 72 s of profiled lowering of
`switch_operators_calls`, live-heap growth 4,784 MiB:

| owner | MiB |
|---|---|
| `MirLowering.ownership_assignment_is_short` (bound every `builder.locals` element to a `MirLocal` on every binding) | 1,202 |
| `compute_struct_return_releases_v1` walkers (`hir_children_of` arrays per node, per candidate let, over the whole body) | 999 |
| `hir_type_mentions_type_param` + `any_` (`get_symbol_raw` Option box per `Named` type, per owner field, per method call) | 772 |
| `lookup_qualified_type_raw` (runtime transient untrack index growth under `rt_string_free`) | 238 |
| `find_local` | 161 |
| `native_trait_owner_for_type` (`get_symbol_raw` Option box) | 97 |
| unattributed | 1,013 |

## Fix (this change)

- `MirBuilder.local_short_borrow(id)`: one dense-index read through
  `_local_position`; `ownership_assignment_is_short` delegates to it (same
  pattern as `copy_local_short_provenance`).
- `SymbolTable.symbol_is_type_param_scalar_raw(raw)`: scalar kind read;
  `hir_type_mentions_type_param` uses it instead of `get_symbol_raw`.
- Spec: `test/01_unit/compiler/mir/mir_lowering_scan_reads_in_place_spec.spl`
  (dense, sparse, unknown and negative locals; type params under `Named`, `Dict`,
  `Optional`, nested args; concrete and unknown symbols). Red: 5 of 8 failed; green: 8 of 8.

## Measurements

Binaries are stage2 builds of this branch: before `b88a67d7919` (`00608109b6756a26`),
after `f5e38986023` (`7391c26c3c85748d`). 16 GiB cgroup, no swap, the same replayed
shard-0 request from the same source tree.

**Controlled A/B.** The MIR queue is seeded with claims for every module except the
targets, so the worker lowers only them, starting from the same ~8.5 GiB state.
Run order was before, after, after, before.

| run | target | result | lowering | peak (VmHWM) |
|---|---|---|---|---|
| before (B1) | `switch_operators_calls` (+ `expr_dispatch`) | killed in `switch_operators_calls` after ~42 s, still growing ~0.2 GiB/s | — | 16.79 GiB (cap) |
| after (A1) | `switch_operators_calls` + `expr_dispatch` | both lowered, codegen done, worker exit 0 | 137 s + 51 s | 16.34 GiB |
| after (A3) | `expr_dispatch` only | exit 0 | 175 s (load ~50) | 15.11 GiB |
| before (B3) | `expr_dispatch` only | exit 0 | 146 s (load ~27) | 15.65 GiB |

- `switch_operators_calls` now completes, but only just: its peak is 16.34 GiB
  against a 16.38 GiB cap.
- On `expr_dispatch` the peak is 0.54 GiB lower (+6.6 GiB over the start
  instead of +7.1 GiB).
- Wall times are not comparable: host load was 25 to 55.

**Unseeded shard 0** (largest source first, share capped at 237 modules). The
before and after runs lower different module sequences after the 4th module, so
they are not a like-for-like comparison:
- before: 236 modules, then killed in `driver_orchestration` (lowering ran 2,381 s);
- after: 236 modules, then killed in `expr_dispatch`, which it reached at 12.5 GiB (lowering ran 1,184 s).

Neither run finishes its share.

**Identity.**
- `test_runner_new` built from a fixed tree (`e0e482f3e37`) with fresh caches:
  277 `.o` and 265 `.smfpart`, byte-identical by content-hash multiset. Both runs
  exit 1 at the final link (`failed link inputs retained`), as on the base.
- The `expr_dispatch` object and SMF part from the B3 and A3 runs are
  byte-identical.
- No reference exists for `switch_operators_calls`: the before binary cannot
  lower it at 16 GiB.

## Where it stands (what still blocks 6 GB)

1. **Floor at lowering start: ~8.4 GiB.** Frontend + whole-world HIR resident in
   the worker before the first module. Alone it exceeds 6 GB.
2. **Between-module growth.** In-scope deltas are tens of MiB per module, but
   the worker grows ~17 MiB/module between modules (8.4 -> 12.5 GiB over 236
   modules after this change): staged-codegen retention, see
   `mir_shard_staged_batch_rss_growth_2026-12-07.md`.
3. **Heavy-module in-scope peak.** `expr_dispatch` still peaks several GiB above
   its start. The returned-struct-free walkers (~1 GiB on
   `switch_operators_calls`) are fixed: see "2026-12-09: one body index per
   function". Remaining profiled owners: `lookup_qualified_type_raw` (runtime),
   `find_local`, `native_trait_owner_for_type`.
4. **Share boundary.** A worker's share is capped at 237 of 1,896 modules
   (`mir_shard_cap`); both before and after lowered 236 and were killed in the
   237th, then would still need codegen/finish.

## 2026-12-09: one body index per function (returned-struct-free walkers)

`compute_struct_return_releases_v1` answered each whole-body question about a
candidate `Let` with a fresh `hir_children_of` BFS over the function body. Now
`RsfBodyIndexV1` (`returned_struct_free_v1.spl`) lists the body once in preorder
with subtree ends and per-node scalar facts, built lazily on the first question;
every question reads the index. Per-node rules are unchanged; module-prologue
passes keep the walks.

Specs (`test/01_unit/compiler/50.mir/`):
- `returned_struct_free_let_verdicts_spec.spl`: 13 examples, per-let verdicts on
  both lanes (AOT and object release) for shadowing, nested blocks, loops, match
  arms, early returns, closures, moves into calls and fields, returns through
  `if`/`match` arms, reassignment, literals, binds, wrapped results and arrays.
  Values taken from the base; green on base and fix.
- `returned_struct_free_body_index_spec.spl`: 8 examples; the index holds exactly
  the walk's nodes with nested ranges, and every indexed question equals its walk
  for every symbol of five fixture functions. Red on base (no index), green on
  fix. Mutation check: dropping the `for`-loop escape rule from the indexed scan
  fails 2 of its examples (the verdict spec stays green on that mutation, so the
  equivalence spec is the guard).
- 15 existing release/free specs pass on the fix.

**A/B.** stage2 builds from `33836fa622b` (base, `3ffd342f736e8563`) and the fix
(`3c840123db34dfe0`), same Rust seed built from the base tree, same replayed
shard-0 request on the fixed tree `099747a0c47`, MIR queue pre-claimed except the
target, 16 GiB cgroup, run order B A A B per target. Both stage2 trees carried
the same local, uncommitted workaround in `driver_compiler_type.spl` (the seed
types `text.to_i64()` as `i64`, so `release/1.0.0` does not build with it).

| run | target | start | peak (VmHWM) | over start | lowering |
|---|---|---|---|---|---|
| B1 | `switch_operators_calls` | 5.37 GiB | 13.77 GiB | +8.40 GiB | 99 s |
| A1 | `switch_operators_calls` | 5.34 GiB | 12.37 GiB | +7.03 GiB | 120 s |
| A2 | `switch_operators_calls` | 5.36 GiB | 12.39 GiB | +7.03 GiB | 116 s |
| B2 | `switch_operators_calls` | 5.36 GiB | 13.76 GiB | +8.40 GiB | 139 s |
| B1 | `expr_dispatch` | 5.35 GiB | 12.59 GiB | +7.25 GiB | 137 s |
| A1 | `expr_dispatch` | 5.32 GiB | 12.06 GiB | +6.74 GiB | 125 s |
| A2 | `expr_dispatch` | 5.33 GiB | 12.07 GiB | +6.74 GiB | 100 s |
| B2 | `expr_dispatch` | 5.33 GiB | 12.57 GiB | +7.25 GiB | 99 s |

`switch_operators_calls`: -1.37 GiB of in-scope growth (-16%); `expr_dispatch`:
-0.51 GiB (-7%). Repeat runs of one binary agree within 0.02 GiB.

The start state is lower than in the 2026-12-08 runs (8.4 GiB); the cause was
not investigated, so compare growth over start. Wall times depend on host load.

**Identity.** The object and SMF part of each target are byte-identical across
all four runs (content hash). `test_runner_new` built from the fixed tree
`099747a0c47` with fresh cache scopes: 272 `.o` and 260 `.smfpart`, byte-identical
by content-hash multiset between base and fix (both exit 1 at the final link,
`failed link inputs retained`, as before). A first base run of that build failed
in HIR on `test_result_wrapper.spl` ("function `spipe_scenario_inline_helpers`
requires argument(s) W-STR-BRACE-001 ... but 0 were provided": warning text in an
arity message, 1 serial worker) and did not reproduce on a rerun of the same
binary; the identity above is against the rerun. That flake is HIR-side and
unrelated to this change.
