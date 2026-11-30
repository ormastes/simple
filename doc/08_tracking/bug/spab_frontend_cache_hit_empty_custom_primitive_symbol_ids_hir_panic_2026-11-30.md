# `.spab` frontend-cache hit leaves `custom_primitive_symbol_ids` empty; HIR lowering of a `unit` module panics `bounds_check intrinsic index=0 len=0`

- Date: 2026-11-30
- Status: source defect, already fixed on `release/1.0.0` (`a476fd86b58`, 2026-11-28); NOT in frozen `be698e8279c` (P3a/P4 source) and NOT on `main`.
- Severity: every process that gets a packed frontend-cache hit on a module declaring `unit` / `newunit` / `newtype` and then HIR-lowers it dies.
- Not a P3a miscompile. Not an HIR-cache decode defect (the lane note's reading was wrong).
- Workaround for the frozen tree only: `SIMPLE_FRONTEND_CACHE=0`. Release needs none.

## Symptom

```
[build] phase=hir ... done=116 ... current=compiler.tools.fix.rules.impl_.lint_unexported_primitive_pub
PANIC: bounds_check intrinsic index=0 len=0
[mir-shard] ... ICE[hir_lower] module compiler.tools.fix.rules.impl_.lint_unexported_primitive_pub
```

- P4 run 9 (log archived as `/home/yoon/dev/p4-lane-20261130/p4-cli-release.run8.log`):
  the panic occurs TWICE at the same module — line 51039 with `succeeded=116 cached=0`
  (no HIR cache hit at all) and line 102014 with `cached=116`. HIR-cache hits are
  therefore not the trigger; hits 1..116 decoded fine and module 117 was lowered fresh both times.
- The discriminator is the frontend cache: run 5 (`[frontend-cache] hits=0 misses=4225`)
  lowered the same module successfully (line 51039, `done=117`); run 9 had
  `[frontend-cache] hits=2857` then `hits=4070`.
- Orchestrator P3a lane (`/home/yoon/dev/orch-p3a-evidence-20261130/build3-attempt-fileworkers-hirpanic.log`):
  same text, attributed to `lib.common.types`.
- Both modules declare `unit` types (`pub unit RepoFileCount: i64`; `unit ByteSize: i64` ...).
  19 files in `src/{compiler,lib,app,os}` do, among them the two above and
  `lib/gc_async_mut/types.spl`, `lib/nogc_async_mut/types.spl`, `lib/common/net/host_name.spl`.
- P3b run 6 was unaffected because all 1648 modules were HIR-cache hits, so no module was HIR-lowered.

## Root cause (frozen source, `/home/yoon/dev/simple-p4-src-20261130`)

1. `src/compiler/10.frontend/core/types.spl:2091-2094` — `flat_type_pools_dump` marks
   `custom_primitive_symbol_ids` as a CLEAR pool (`flat_pool_type_trace_clear_next_v1()`):
   it is process-local and is never written into the packed `.spab` blob.
2. `src/compiler/10.frontend/_FlatAstBridge/module_assembly.spl:1742-1750` — on a packed hit,
   `reset_all_pools()` empties every pool, then
   `flat_packed_tokens_v1(view, flat_pools_clear_chunks_v1())` substitutes the reader's LIVE
   value for each CLEAR pool. `flat_type_pools_clear_chunks_v1` (`types.spl:2382-2383`) returns
   the just-reset, empty `custom_primitive_symbol_ids`.
3. `flat_type_pools_restore` (`types.spl:2259-2261`) therefore installs
   `custom_primitive_names = [N names]`, `custom_primitive_underlying_type_tags = [N]`,
   `custom_primitive_symbol_ids = []` — parallel arrays of different length, no fix-up.
4. HIR lowering of the unit's synthesized struct
   (`src/compiler/20.hir/hir_lowering/_Items/declaration_lowering.spl:721-722`, also
   `hir_lowering/types.spl:1778-1779`) calls `custom_primitive_bind_symbol`
   (`types.spl:974-977`): `custom_primitive_symbol_ids[idx] = symbol_id` with `idx=0`, `len=0`.

A fresh parse is fine (`custom_primitive_register` pushes `-1` into all three arrays), and the
text `.fpc` line blob is fine (it carries the `-1` placeholders).

## Fix

Already upstream: `a476fd86b58 fix(frontend): rebuild cleared custom_primitive_symbol_ids on .spab restore`
(restore rebuilds the `-1` column when it is empty and refuses on any other length mismatch;
`custom_primitive_bind_symbol` pads before writing; spec `spab_custom_primitive_restore_spec.spl`).
Needs: forward-port to `main`; include in the next frozen source. Other CLEAR pools
(`ast_gen_slot`, `ast_gen_last_report_slot`, `expr_env_mirror_high_slot`, decl/stmt families)
should be audited for the same "live value has a different length than its siblings" shape.

## Lane workaround (frozen P3a binary, no rebuild)

- `SIMPLE_FRONTEND_SPAB=0` (`frontend_spab_cache_v1.spl:50-57`): the frontend cache stores/hits
  the text `.fpc` line format, which round-trips the placeholder column. The HIR cache can stay ON;
  `SIMPLE_FRONTEND_SPAB` is not folded into the HIR key (`driver_hir_cache.spl:363-376`).
  Cost: existing `.spab` entries are ignored, so one full reparse to repopulate `.fpc`.
  NOT yet exercised on the P3a binary (a scratch repro was blocked by SCV admission,
  `snapshot-chunk-publish-failed`), so verify on the first relaunch.
- `SIMPLE_FRONTEND_CACHE=0` (no frontend hits at all) is the evidence-backed fallback: fresh parse
  is what run 5 did (`hits=0`, all 4225 modules lowered). The HIR identity then falls back to the
  published `SIMPLE_FRONTEND_CACHE_SCOPE` (`driver_cache_scope_policy_v1.spl:25-30`), so HIR keys
  are unchanged as long as `SIMPLE_HIR_CFG_SELECT` is unset. Cost: full reparse in every process.
  Exercised on the P4 route in run 12 (2026-11-30 12:03, `P4_FRONTEND_CACHE=0`, HIR cache on):
  all 4225 modules passed HIR with no panic, `[hir-cache] hits=3013 misses=1212 stores=1212
  refused=0`, front half 39.6 min. This is the workaround the P4 lane runs with.
- `P4_HIR_CACHE=0` does NOT address the cause. CONFIRMED: run 11 (HIR cache off, frontend cache
  kept, `[frontend-cache] hits=4070`) died at 12:02 with the same panic at the same module with
  `succeeded=116 cached=0` (log archived as `/home/yoon/dev/p4-lane-20261130/p4-cli-release.run10.log`, line 51036).
- Deleting only those modules' `.spab` entries is not durable: the miss re-stores them and the
  next process (relaunch / worker handover) hits again unless its HIR entry is also a hit.

## Evidence not obtained

- No direct reproduction on a minimal file (SCV admission refused the scratch checkout).
- The orchestrator-lane panic is attributed by text + module shape only (HIR file workers reuse the
  warm `.spab` written earlier in the same run, `driver_hir_worker_surface_v1.spl:92-107`, so it
  fires there even on a cold cache).
- `SIMPLE_FRONTEND_SPAB` has three consumers (`frontend.spl:145,219`, `driver_hir_worker_surface_v1.spl:104`);
  all fall back to `.fpc`. No run has exercised that on P3a.
