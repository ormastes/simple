# Full-CLI MIR shard worker: one module's lowering grows GBs inside its transient scope (2026-12-08)

Status: PARTLY FIXED. The largest and third-largest live-heap owners measured
inside one module's lowering are fixed (this change). Open: the
returned-struct-free walkers, the between-module growth, and the ~8.4 GB floor
the worker carries into MIR lowering. `switch_operators_calls` now lowers
(peak 16.34 GiB, at the edge of the cap); no full-CLI MIR worker finishes its
share at 16 GiB yet (see "Where it stands").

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
   its start. Next owner: the returned-struct-free walkers (~1 GiB on
   `switch_operators_calls`); fix is one DFS-preorder index per function instead
   of a BFS `hir_children_of` walk per candidate let.
4. **Share boundary.** A worker's share is capped at 237 of 1,896 modules
   (`mir_shard_cap`); both before and after lowered 236 and were killed in the
   237th, then would still need codegen/finish.
