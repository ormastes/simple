# MIR shard HIR retention: bodies halved, symbol tables remain (2026-12-07)

Status: PARTLY FIXED. Interface-only HIR residency is now the default in every
MIR shard worker. The per-module HIR slope roughly halves. It is still linear
in module count, so the 6 GB build-tree target is NOT reached; see
"What remains".

## Symptom

R10 run 6 (`compiler_cli_build` row, full CLI, 4,275 modules) ran HIR serially
in MIR shard 0. That child grew ~4 MB per HIR module and reached 20.8 GB at
1,828 modules. Every MIR shard child re-runs the frontend and holds the HIR of
every closure module. Bodies were included because
`SIMPLE_MIR_SHARD_INTERFACE_HIR` was opt-in and the row never set it.

## Measurement

Method:
- `SIMPLE_PHASE_RSS=1`, read from the `rss_kib` of `phase3:hir:file:start`.
- One process per `phase1:load_sources:seeded` line. Shard children run one at a
  time.
- Least-squares slope over the later half of each process's modules.

Route: the row env, `SIMPLE_MIR_SHARDING=1 SIMPLE_MIR_SHARD_COUNT=8
SIMPLE_FILE_WORKERS=1`, 12 GB cgroup, cold caches, cwd pinned at
`90be48998a8`. Seed `c688899df5f4d1b1`.

Binaries:
- base stage2 `319a8bba5961da1f` (release `90be48998a8`);
- fix stage2 `7c7efe774490ecec` (same tree plus this change).

### `src/app/test_runner_new/main.spl` (260 modules, 8 shard children)

| | arm off (base default) | arm on |
|---|---|---|
| shard 0 (cold lowering) | 2104 KiB/module | 1003 KiB/module |
| shards 1-7 (cache hits) | 2080-2086 | 1217-1226 |
| HIR end, shard 1 | 1233 MiB | 1055 MiB |
| per-child peak (MIR phase dominates) | 2470-5898 MiB | 2293-5830 MiB |
| wall time | 19:13 | 18:48 |
| 229 module objects, linked app, 4 libs | reference | byte-identical |

### Full CLI, `src/app/cli/_CliMain/main_and_help.spl` (4,275 modules), shard 0, stopped after ~1,100 HIR modules

| | arm off | arm on |
|---|---|---|
| HIR modules 500..end, slope | ~4 MB/module (R10 run 6, other binary; same-binary run not completed) | 2023 KiB/module |
| arm decision | n/a | `hir-residency armed` (no nogc-strict / aspect refusal on this closure) |

The full-CLI arm-on slope (2023 KiB/module) FAILs the 1600 KiB/module
`--phase-log` budget. The gate passes only on the 260-module closure.

Floor of the same child before HIR (arm on, base binary):
- `bulk:done` 1723 MiB;
- `owner_copy:done` 2747 MiB;
- `fingerprint:start` 3943 MiB;
- `parse:returned` 6531 MiB, after 21 min of parse.

So the child is above 6 GB before its first HIR module.

## Where the remaining slope goes (arm on)

Probe build, not committed. It logged per interface-only cache load:
- `rt_heap_registry_count` and `rt_heap_aux_live_bytes` deltas across the
  decode scope;
- RSS;
- symbol, scope and function counts of the projection.

On the 260-module closure:
- **Per load:** 2,177 retained heap objects, 131 KB of container buffers, and
  982 KiB of RSS on average. The average projection has 155 symbols,
  113 scopes and 20 functions.
- **What drives it:** retained objects track the symbol count (r=0.98, ~13.5
  objects per symbol). The interface projection empties ordinary function
  bodies, but it keeps the whole `SymbolTable`. Each symbol carries its name
  text, `HirType`, `Span` and optional boxes.
  - The 2026-11-14 encoded-field attribution in
    `doc/05_design/compiler/perf/hir_import_replica_residency_v1.md` breaks the
    table down: 33 % imported-symbol rows (per-importer replicas), 8 % symbol
    indexes, 7 % locals.
  - So the bulk is import replicas, not body locals.
- **Cold lowering costs the same:** ~1.0-1.2 MiB per module. In
  `lower_streaming_surface_source`, ~27 MiB of scratch per module is freed at
  scope end and ~1.2 MiB survives.

## Fix (this change)

`mir_shard_interface_hir_flag_v1`: in a MIR shard worker, an unset
`SIMPLE_MIR_SHARD_INTERFACE_HIR` now means on, and `=0` opts out.
- Non-shard processes decide only when the flag is set explicitly.
- The per-file `SIMPLE_FILE_WORKER_INTERFACE_HIR` arm is opt-in, but
  TLDR-import units already default on (`unit_tldr_imports_enabled_v1(true)`).
- Set-but-empty counts as unset, so it arms:
  `scripts/bootstrap/resume-stage3-from-admitted.sh` forwards
  `SIMPLE_MIR_SHARD_INTERFACE_HIR="${SIMPLE_MIR_SHARD_INTERFACE_HIR:-}"`, and its
  shard children arm unless the caller sets `=0`.
- Follow-up (Fable review): the arm also refuses `hir-cache-off` and
  `shard-queue-missing`, and the cold path drops bodies only after its cache
  store succeeded (else it keeps the full module and notes kind `full`).
- The weave-violation message now says `=0` instead of "unset".

Why it is safe to default:
- **Byte-identical output.** The arm-off and arm-on runs above produced the
  same 229 objects (same cache keys, same bytes), the same linked binary and
  the same 4 shared libraries. This closes the object-identity question that
  `doc/05_design/compiler/perf/mir_shard_hir_residency_v1.md` left open.
- **Arms on the full CLI closure.** No `nogc-strict-module` or
  `aspect-advice` refusal. This covers the HIR load only: the run stopped
  at ~1,100 of 4,275 HIR modules, so no claim-time body reload, post-HIR weave
  guard or object on the full CLI was exercised.

Gate: `test/05_perf/compiler/hir/hir_rss_slope_budget.shs --phase-log <log>`
(budget 1600 KiB/module, 8 selftest fixtures added).
- base: `FAIL — 8 process(es) checked, steepest HIR RSS slope 2104 KiB/module`
- arm on: `PASS — 8 process(es) checked, steepest HIR RSS slope 1226 KiB/module`
- fix binary `7c7efe774490ecec`, no env: `PASS — 8 process(es) checked, steepest HIR RSS slope 1229 KiB/module`. All 229 objects have identical contents; their cache keys differ only by compiler identity. The linked app and 4 libs are byte-identical to base. Wall time 17:55 vs 19:13.

## What remains above 6 GB

1. **Interface HIR is still linear.**
   - Measured slope: ~1.1 MiB per module on stdlib-sized modules and ~2.0 MiB
     on the full CLI, driven by symbol tables.
   - Next step: steps 2-4 of `hir_import_replica_residency_v1.md`. Stop
     holding per-importer replicas of imported symbol rows in interface-only
     modules; the declaring module's interface already holds those rows.
   - Prove it the same way, with byte-identical objects across all 8 shards.
   - A truly flat slope needs lazy interface loads, where MIR provider reads
     fetch a module's interface from the HIR cache on demand instead of
     holding every module.
2. **Claimed bodies stay resident.**
   - The claim-time reload (`hir_cache_reload_body_v1`) promotes the full
     module and is never freed: ~1/8 of the closure per shard.
   - Next step: release it after that module's MIR is produced.
3. **Frontend floor is ~6.5 GB before HIR** on the full CLI.
   - owner copy: +1.0 GB;
   - `owner_copy:done -> fingerprint:start`: +1.2 GB, unattributed;
   - parse: +2.6 GB.
   - This alone exceeds 6 GB, independent of HIR.
4. **MIR phase peak.** On the 260-module closure, one shard child peaks at
   5.8 GB during MIR while its HIR end is 1.1 GB. That is not yet attributed.
5. **Repeated alias walk per MIR shard child** (unchanged): ~0.6 GB and 25 s
   each, because the shared alias index is published only when a HIR queue
   exists.
