# Stage2 whole-program memory growth (38 GB -> 66.6 GB), 2026-11-01

- Status: verification_pending (2026-12-23; fix landed in PR #5791, see below)
- Severity: P1 (blocks Phase 3 stage3 build on the frozen stage2)
- Frozen compiler: `C:/dev/p3new/stage2.exe` (built from `ef0681fc0e1`), unchanged across runs
- Source range: `640144fa932` (run 12, peak 38.31 GB) .. `3273833de3d` (runs 15/16, killed at 64.34 / 66.58 GB)
- Logs: `C:/dev/p3new/r11/run12`, `run15`, `run16` (`build.log`, `build.log.err`, `result.txt`, `build.log.cap`)

## Summary

The +28 GB is **not** MIR growth caused by source changes. The MIR phase peaks
at the same RSS at both source revisions. What changed is that run 12 failed
72 MIR lowerings, so go-to-end skipped codegen and the run ended at the MIR
peak. The RTI and stage2 workarounds landed in the range fixed those failures.
Runs 15 and 16 then reached `native_compile`. That phase does sequential
in-process codegen while the full MIR set stays resident: the `dynload` mode
yields output format `Both`, so staged codegen and MIR eviction are disabled.
Memory climbed from about 35 GB to more than 64 GB there.

## Evidence

| Metric | run 12 (640144fa932) | run 15 (3273833de3d) | run 16 (same snapshot) |
|---|---|---|---|
| closure files / modules | 1516 | 1520 | 1520 |
| HIR shard measured worker peak commit | 12.6 GB | 11.4 GB | 14.8 GB |
| `[mir] 1500/N rss_mib` | **35410** (4221 s) | **35313** (3439 s) | not flushed (stderr lost on kill) |
| MIR failures | 72 (E-RTI-004/007, 13 modules) | 0 | n/a |
| reached `native_compile` | no (`0 object(s)`, link skipped) | yes, 106 cached, 1414 uncached, `concurrency=1` | killed at 6127 s, same profile |
| result | rc=1, peak 38.31 GB | killed 64.34 GB at 6623 s | killed 66.58 GB at 6127 s |

Run 15 MIR RSS curve: 23.6 GB @50, 27.3 GB @500, 31.5 GB @1000, 35.3 GB @1500.
That is a base of about 23 GB (HIR and mono) plus about 12 GB of MIR across all
1520 modules. MIR finished at 4474 s and `native_cache` at 4739 s. After the
`[NATIVE] codegen: 1414 uncached module(s), concurrency=1` line, no progress
lines appear for 1880 s while the tree grows from about 35 GB to 64 GB.

Run 12's MIR failures were in these modules: `file_fiber_tldr_bridge_v1` (35),
`io.buffer` (18), `async_ref` (8), `simple_ring` (2), and one each in
`core_codegen`, `interpreter_calls`, `module_callable_types`, `expr_dispatch`,
`serialization.__init__`, `async.poll`, `mutex`, `enum_wire`, `src.map`. The
in-range workarounds made them lower: `e1cb3bd38b0`, `99a45712909`,
`a34322e9e17`, `515f96e824e`, `290304c37e0`, `e5771c867d6` and `404747cc60a`.

Stage2 source that explains the resident set (`ef0681fc0e1`):

- `src/app/cli/native_build_output_plan.spl:8`: `build_mode == "dynload"` with no explicit native emit gives `driver_output_format_both()`.
- `src/app/cli/native_build_output_plan.spl:84` and `src/app/cli/native_build_main.spl:1218-1221`: for format `Both`, MIR sharding is disabled. The log shows `[mir-shard] disabled: output format re-reads MIR set` in runs 12 and 16.
- `src/compiler/80.driver/driver_aot_pipeline.spl:492-494`: staged codegen (flush and release MIR per batch) is refused for SMF, self-contained or `Both` formats.
- `src/app/cli/native_build_main.spl:1186-1189,1253-1255`: `SIMPLE_MIR_SHARD_COUNT` sets the shard count. More shards than concurrent workers queue, so each worker's MIR share shrinks.

## Ranked source suspects (closure roots, `640144fa932..3273833de3d`, 51 commits)

| Rank | Commit | +lines | New closure files | MIR memory impact |
|---|---|---|---|---|
| 1 | `e1cb3bd38b0` + `99a45712909` + `a34322e9e17` + `515f96e824e` + `290304c37e0` + `e5771c867d6` + `404747cc60a` (stage2 workarounds) | ~360 | 0 | **Indirect, decisive.** They turn 72 MIR failures into PASS, so codegen now runs and the full-set codegen footprint shows up for the first time. |
| 2 | `3b94b409c17` fix(generics): one erased body per generic fn (#5732) | 709 | 0 | No measurable effect. MIR RSS at 1500 modules is 35.31 GB vs 35.41 GB, and the per-generic erased body is small next to the ~23 GB base. |
| 3 | `1190624f895` MC/DC module coverage (`src/lib/nogc_sync_mut/mcdc/*`, 5 files) | 1377 | at most 4 (closure grew 1516 -> 1520) | Under 0.1 GB of MIR (about 1377 lines out of roughly 1M in the closure). |
| 4 | `a2001a4129e` macro RR invalidation (`incremental.spl` +338, 3 new cache files) | 844 | ~3 | Negligible (lines only, no generics fan-out). |
| 5 | `1ee539b4a42` generic RR facets (`hir_variant_object_key_v1.spl` new) | 578 | 1 | Negligible. |
| 6 | `8b7b0627b3f` macro RR contract | 295 | 1 | Negligible. |
| - | `178ecc247f1`, `5a90ae258b8` (HM kernels), `e582b77da58` (RTI contract), `597feb125fe` | <200 | 0 | Compile-time logic only. They cannot add tens of GB. |

The whole range adds about 4.6k SPL lines in the closure roots. Even at the
worst observed ratio (about 12 GB of MIR for the entire closure), that is well
under 1 GB. No source-level gate on generic template bodies is warranted for
this incident.

## Workaround (launch only; no source change, no stage2 rebuild)

`@workaround bug=stage2_whole_program_mir_memory_growth_2026-11-01`

Make the stage3 build use the MIR-shard lane, so codegen runs per shard in
workers that exit:

1. Add `--mode one-binary` to the native-build argv. `native_build_output_format_v1("one-binary", ...)` returns format `Native`, so MIR sharding is admitted and staged codegen is eligible. Stage4 already requires `one-binary`, and the stage3 compiler executable needs no SMF side output for Phase 3 (MCP, caret, dev hub).
2. Set `SIMPLE_MIR_SHARD_COUNT=8`. Run 15 had `shards=1`: one worker claimed all 1520 modules, so it held the whole MIR set through codegen, which is the same failure. With 8 shards each worker holds about 190 modules.
3. Keep concurrency at 1. Set `SIMPLE_MIR_SHARD_WORKER_KB=40000000` with the tree budget at 56 GB, so `parallel=1`.

Expected per-worker peak: about 23 GB base, plus about 1.5 GB of MIR, plus
about 1/8 of the codegen growth (about 4 GB). That is roughly 30 GB serial,
under 45 GB. If one worker still exceeds 45 GB, codegen growth is concentrated
in one module, not cumulative. Then bisect with `SIMPLE_MIR_SHARD_COUNT=16` and
the `[mir-shard]` ledger terminals.

Risk: `one-binary` links a single binary without the SMF/dynload side outputs.
If Phase 3 acceptance needs the dynload layout, use this run to unblock object
production. Then re-link dynload from the warm native object cache
(`--cache-dir` is unchanged, so objects are reused).

### Launch delta for `C:/dev/p3new/r11/run.ps1`

```powershell
$env:SIMPLE_MIR_SHARD_COUNT="8"            # was 1
$env:SIMPLE_MIR_SHARD_WORKER_KB="40000000" # was 24000000; forces parallel=1 under 56 GB tree budget
# Rest args: insert after 'native-build':  '--mode','one-binary',
```

## Root fix (later, needs a stage2 rebuild)

- Let `Both` output evict MIR after per-module codegen. Re-derive the SMF side from per-module archives instead of re-iterating `ctx.mir_modules` (`driver_aot_pipeline.spl:492`).
- Find the codegen leak: about 29 GB over at most 1414 sequential modules in one process (`[NATIVE] codegen ... concurrency=1`). Per-module LLVM context and MIR should be freed after each object.
- Make the `[mir]`/`[NATIVE]` progress lines flush to the parent log, so a kill does not lose them (run 16 has none).

## Fix: Both stages and shards (lane 3, 2026-11-02)

`OutputFormat.Both` (default dynload, `--emit-smf`) no longer refuses staged
codegen or MIR sharding. The SMF half needed only two byte strings per module
(backend object bytes, driver-manifest records); they are now recorded per
module as each staged batch or shard emits
(`src/compiler/80.driver/driver_build/smf_staged_parts_v1.spl`), persisted as
`<ledger record>.smfpart` by shard workers, and assembled in `Dict.keys()`
(sorted) order -- the order the whole-program loop iterated -- so the same MIR yields
the same SMF bytes (per-batch MIR passes apply as for native objects). SMF-only and self-contained formats still hold the full set.
Spec: `test/01_unit/compiler/driver/smf_staged_parts_spec.spl`.
Takes effect after the next stage2 rebuild; the `--mode one-binary` launch
workaround above remains valid until then.

## Status 2026-11-03: fix-implemented-verification-pending

Fix landed in 728ddb0170f (#5791); spec `test/01_unit/compiler/driver/smf_staged_parts_spec.spl` 6/6 pass on origin/release/1.0.0 (bin/simple.exe). RSS verification needs a stage2 rebuilt with #5791 (not yet deployed). Repro: build stage2 from release/1.0.0 head, run stage3 native_compile with default `--mode=dynload` and watch peak RSS; expect no 35->66 GB growth (staged codegen + MIR sharding active for Both). The parser_preprocessor memory-blowup bug is a duplicate of this one.

## WA-W2-5 Audit (2026-11-26)

- **Classification:** `ROOT-FIXED+STAGE2-GATED`
- **Disposition:** Kept `scripts/bootstrap/p3-entry-groups.shs:37` (`# @workaround bug=stage2_whole_program_mir_memory_growth_2026-11-01`). While the `OutputFormat.Both` staged codegen / MIR sharding fix (`728ddb0170f`, PR #5791, `src/compiler/80.driver/driver_aot_pipeline.spl` and `smf_staged_parts_v1.spl`) is present in `release/1.0.0` source, `p3-entry-groups.shs` still guards frozen Stage 2 (`ef0681fc0e1`) bootstrap builds and is covered by `scripts/check/check-bootstrap-unified-scripts-contract.shs` and `test/01_unit/scripts/p3_entry_groups_contract_spec.spl`.

## WA-P9 Audit & Test Fix (2026-11-26)

- **Source & script verification:** Confirmed PR `#5791` (`smf_staged_parts_spec.spl` 6/6 pass) and `p3_groups_partition_coverage_spec.spl` (4/4 pass) on `release/1.0.0`; `scripts/bootstrap/p3-entry-groups.shs` line 223 (`stage2_runtime_list_missing_process_tree_2026_11_01`) kept untouched.
- **Test fix:** `test/01_unit/app/build/p3_entry_groups_cache_and_entry_spec.spl` previously failed example 3 (`expected "" to contain $env:SIMPLE_P3_RUN="P3-GROUPS"`) because its two `p3-entry-groups.shs` invocations omitted `SIMPLE_ALLOW_LEGACY_P3_SCRIPT=1` added in `af66943d438`; updated both invocations to export `SIMPLE_ALLOW_LEGACY_P3_SCRIPT=1`.
- **Script disposition:** Kept `scripts/bootstrap/p3-entry-groups.shs:37` (`# @workaround bug=stage2_whole_program_mir_memory_growth_2026-11-01`); native Stage 2 RSS measurement with `#5791` remains pending before deprecating the `@workaround` guard on frozen-Stage-2 builds.


## 2026-12-30 Lane A2 Telemetry (`spark-f0ce`, `linux_aarch64`, Stage-2 `6092edd06d1c`)

- 2026-12-30 vp-a2 (linux_aarch64 spark-f0ce, Stage-2 source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97 sha256=d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81): HELD verification_pending. Default --mode dynload native-build (main_and_help.spl, MemoryMax=63500M MemorySwapMax=0, 1 active worker) EXCEEDED the 38.31 GB threshold even before finishing: sampler peak_tree_rss_kib=43873336 (41.84 GiB / 44.93 GB dec), cgroup memory.peak=45086232576 B (41.99 GiB / 45.09 GB dec), single worker peak 42639388 KiB (40.66 GiB) during ast_semantic_value LLVM IR translation; stopped cleanly at 3946s (242/4701 .o). Blocker blk_c21fb_run retained. Evidence: doc/08_tracking/bug/evidence/rel100_vp_a2_stage2_cli_rss_2026-12-30.md
