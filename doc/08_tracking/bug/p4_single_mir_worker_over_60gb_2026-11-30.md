# P4 full CLI built by P3a: one MIR shard worker needs more than 60 GB, and neither fork workers nor interface-only HIR bound it

- **Date:** 2026-11-30
- **Status:** Partially Fixed (batch-11 `O(N^2)` `mir_json.spl` operand serialization spike fixed 2026-11-30 with `mir_json_linear_aggregate_spec.spl`; >41–51 GB single-worker HIR/`mir_setup` footprint, capsule fork-worker routing, and interface-HIR identity mismatch remain open)
- **Area:** compiler driver (`src/app/cli/native_build_main.spl`, `src/compiler/80.driver/driver_build/native_mir_shard.spl`, `native_mir_fork_v1.spl`)
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…` (dynlib), built from `be698e8279c`
- **Build:** Stage 4 release CLI, `--entry src/app/cli/main.spl --entry-closure --mode dynload`, 4225 HIR modules

## Observation

The Stage 4 route runs MIR shard workers one at a time (`[capsule-shard] mir shards=8
parallel=1`). No HIR warm-up pool runs first, so that worker parses and lowers
HIR for the whole closure in-process and keeps it. Its footprint, measured
twice:

| Point | 2026-11-29 run | 2026-11-30 run |
|---|---|---|
| HIR end (4225 modules) | about 42 GB | 41.7 GB RSS |
| One minute into `mir_setup` | about 52 GB | 51.0 GB RSS |
| First MIR batch | killed at 60.8 GB anon (60G cgroup cap) | not reached |
| Coordinator `measured worker peak commit` | — | 60,378,272 kB |

The static estimate the admission uses is 20,000,000 kB
(`SIMPLE_MIR_SHARD_WORKER_KB`), a third of the measured value. Both runs ended
before any module had a MIR verdict. The 2026-11-30 worker was killed by a
host-wide OOM (two unrelated 29 GB processes shared the host), not by its
cgroup.

P3b (1648 modules, same producer) peaked at 40.9 GB, so the footprint grows
with the closure, as expected when nothing is freed.

## The levers that should bound it do not apply

1. **`SIMPLE_MIR_FORK_WORKERS` cannot bound this footprint, and whether it
   engaged is not known.** Inferred from the source, not measured:
   - The coordinator half is skipped. The Stage 4 capsule branch calls
     `run_ledger_shards` directly (`native_build_main.spl:2186-2189`) and never
     reaches the fork-worker read in `run_mir_shards` (`:1963`), so it printed
     no `fork_workers=` line and kept `mir shards=8 parallel=1` instead of one
     root worker.
   - The worker half may still arm. A MIR shard worker arms forking from the
     environment on every route (`driver_aot_pipeline.spl:820-831`,
     `native_mir_fork_v1.spl:293-294, 339-340`), and `run_ledger_shards` does
     not scrub the variable.
   - The fork point is after `mir_setup`. The one run with
     `SIMPLE_MIR_FORK_WORKERS=2 SIMPLE_MIR_FORK_BATCH=24
     SIMPLE_MIR_FORK_CHILD_KB=3000000` died inside `mir_setup`, so no fork
     could have been observed either way.
   - Forking shares the root's heap; it does not shrink it. The 42–51 GB the
     worker holds before the fork point stays, so fork workers are not a lever
     for this footprint. They can only bound what MIR adds on top.
2. **`SIMPLE_MIR_SHARD_INTERFACE_HIR=1` aborts the build.** With
   `SIMPLE_HIR_SHARDING=1` and one HIR shard it selects the capsule HIR
   warm-up pool (`native_build_capsule_hir_warmup_selected_v1`). The pool's
   profile admission is refused with
   `closure request rejected: entry-closure-request-identity-mismatch`, and
   `SIMPLE_HIR_SHARDING=1` forbids the serial fallback, so the build exits 1
   after three minutes.
3. **The HIR shard pool cannot start for a dynlib producer** (RUNPATH pin
   refusal): `p3_dynlib_stage3_unpinnable_runpath_blocks_p3b_hir_shards_2026-11-29.md`.

## Second failure mode: a sudden spike in one staged batch (run 7)

Under an 80G cap, run 7 passed the first-batch point and its worker stayed at
49.4–49.6 GB through ten staged batches (320 modules, 25 minutes). At the start
of the native-cache step of batch 11 it went from 49.6 GB to 82.2 GB anon in
about 13 seconds and was killed by the cgroup (kernel log 10:44:34,
`CONSTRAINT_MEMCG`). The 2026-11-29 worker died at the same log position
(`phase=native_cache state=running done=0 ... current=pending`) in batch 1.

The spiking module is not isolated. Batch 11 (the last 32 claims of the run 7
ledger) includes, by source size:

| Module | Source |
|---|---|
| `lib.gc_async_mut.gpu.engine2d.engine` | 266 KB |
| `lib.gc_async_mut.gpu.engine2d.backend_vulkan_glass_material_spirv` | 140 KB |
| `lib.gc_async_mut.gpu.browser_engine.simple_web_html_layout_renderer` | 124 KB |
| `lib.gc_async_mut.gpu.browser_engine.simple_web_html_layout_renderer_paint_draw_ir` | 121 KB |
| `lib.gc_async_mut.gpu.browser_engine.simple_web_html_layout_renderer_declarations` | 92 KB |
| `lib.gc_async_mut.gpu.browser_engine.simple_web_layout_engine2d_fast` | 84 KB |

`backend_vulkan_glass_material_spirv` is the only one of the six engine2d
SPIR-V blob modules that run 7 had reached. That is the reason it is the first
suspect; it is not proof.

Run 12 steps over the six SPIR-V blob modules and `engine2d.engine` at MIR
(`SIMPLE_ICE_SKIP_MODULES=mir_lower:<module>`), to compile them one at a time
afterwards under a capped scope. Its first two batches peaked at 51.1 GB and
48.3 GB. The result of the isolated compiles is not yet available.

A death in one batch costs the whole share:
`mir_shard_ledger_seals_finished_claims_as_crash_on_worker_death_2026-11-30.md`.

## Impact

A P3a-built full CLI needs a host with about 80 GB free for one process, and
runs MIR on a single worker. A worker that dies before its first claim also
stops the pool: `owner=0/8@0 died before claiming any module ... not
dispatching` the other seven owners.

## Not yet known

- The peak over the whole MIR phase. Run 7 passed ten batches at a flat
  49.6 GB before the spike described above; no run has finished MIR.
- Which of the four identity fields (source root, entry, roots, producer
  digest) mismatches in item 2. The published request lists roots `src/app,
  src/lib, src/compiler, src/os, src/plugins, src/app/cli/main.spl`; the
  command line also passes `src/compositions/cuda_disabled`.

## Fix options

1. Make the capsule route either run the fork-worker coordinator path or
   refuse `SIMPLE_MIR_FORK_WORKERS` by name; today the coordinator and the
   worker disagree about it.
2. Fix the closure-request identity comparison for the HIR warm-up child so
   interface-only HIR can arm.
3. Make the recorded-peak refusal actionable. The next launch read the recorded
   60.4 GB peak, scaled it to a 75,472,840 kB worker estimate, and exited with
   `memory budget cannot fit an explicitly requested MIR worker alongside the
   coordinator` (`threads=0`) against the declared 29 GB tree budget; it does
   not say which budget to raise.

## Evidence

Lane `/home/yoon/dev/p4-lane-20261130`: `LANE_NOTES.txt`, `rss.log` (per-PID
RSS each minute), `batch_peaks.log` (peak per staged batch, run 12 on),
`batch11_modules.txt`, `p4-cli-release.run5.log` (the fork-worker run). The run 7
build log was lost to a lane scripting error; its figures rest on
`LANE_NOTES.txt`, `rss.log`, the kernel log and the run 7 MIR ledger. Kernel log 2026-11-29 08:19:06,
2026-11-30 05:28:44 and 10:44:34.

## Root cause of the second failure mode (2026-11-30, Linux lane)

A Linux P4 run (P3b `d8a98c53…`) died at the same log position:
`phase=native_cache state=running ... current=pending`, right after one
staged batch lowered five Vulkan SPIR-V blob modules
(`affine_coverage`, `blur_rect`, `css_group_restore`, `font`, `glass_material`).

`native_cache` computes each module's cache witness
(`driver_native_shadow_witness_v1` -> `native_capsule_mir_identity_v1`), which
serializes every function through `src/compiler/50.mir/mir_json.spl`. Its
operand-list loops (`Aggregate`, `Call`, `CallTerminator`, `CallIndirect`,
`Intrinsic`, `Switch`, `GetElementPtr`, `VhdlConcat`, signature params, tuple
and union types) rebuilt the whole prefix string per element (`s = "{s},"`;
`s = "{s}{item}"`). A SPIR-V blob is a single `[u8]` literal of ~20,000
elements, so one `Aggregate` allocates O(N^2) bytes (estimated ~10 GB for
`glass_material`), which is consistent with the +32 GB in 13 s spike.

Fix: every one of those loops now collects parts and joins once
(`serialize_operands_array`, `serialize_mir_types_array`). The JSON bytes are
unchanged. Regression: `test/01_unit/compiler/mir/mir_json_linear_aggregate_spec.spl`
(4096-operand aggregate equals a single join). Not yet re-measured on a full
P4 run.
