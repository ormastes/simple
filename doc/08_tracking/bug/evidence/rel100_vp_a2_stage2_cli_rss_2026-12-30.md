# Lane A2 — Stage-2 CLI-Build Matrix & RSS VP Telemetry (`spark-f0ce`, `linux_aarch64`, 2026-12-30)

- **Outcome:** **0/10 bugs closable — all 10 held honestly at `verification_pending`.**
- **Lane A3 Stage-3 cgroup gate:** **WARNING — single Stage-2 LLVM `native-build --mode dynload` worker peaks at `40.66 GiB` (`42,639,388 KiB`) and kernel cgroup v2 `memory.peak` reaches `45,086,232,576` bytes (`41.99 GiB` / `45.09 GB` decimal) on `compiler.frontend.generated.ast_semantic_value` (only 67 fns / 688,763 MIR insts).** Do NOT size a Stage-3 cgroup at `<= 40 GiB`, and do NOT run 2 concurrent workers under `63.5 GiB`!
- **Host:** `spark-f0ce` (`Linux 6.17.0-1032-nvidia aarch64`, 20 CPUs, 121 GiB RAM)
- **Base worktree commit:** `f192200e23c19d9b2d10f749006a86d4c80a80fa` (`origin/release/1.0.0`, detached `/home/yoon/dev/wt-vp-a2`)
- **Read-only Stage-2 LLVM binary:** `/home/yoon/.cache/vp-close-20261230/stage2/bin/simple` (`Simple v1.0.2`, `source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256=d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81`)
- **Read-only Stage-1 Rust seed:** `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple` (`sha256=60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`)
- **Retained logs:** `/home/yoon/.cache/vp-close-20261230/a2/logs/` (heavy `.o`/cache deleted after saving digest)
- **Note on source drift:** `rsf_body_flags_cache` (PR cited in `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17`) is present at `f192200e23c19d9b2d10f749006a86d4c80a80fa` but NOT in `6092edd06d1c694e8d178b9288e4bdf03f578e97`. `652050debc6`, `4b5a7648ae2`, `a75c49d8ec0`, `#21895`, `#21928`, `#21929`, `param_only_scalar_reads`, `next_token_kind`, and `smf_staged_parts_v1` ARE all present in `6092edd06d1c694e8d178b9288e4bdf03f578e97`.

## 1. Phase 1B — Parse-RSS & Authority Specs (`MemoryMax=8G`, `MemorySwapMax=0`)

`sh scripts/check/check-stage2-parse-rss.shs --selftest`: **PASS** (`PASS Stage 2 parse RSS measurement controls`).

Note: Stage-2 slim-core rejects `$S2 test` (`CORE-E-OPTIONAL-TOOL`); specs ran via `$S2 run --mode=interpreter` with `SIMPLE_PHASE_RSS=1 SIMPLE_COMPILER_PHASE_PROFILE=1 SIMPLE_TEST_RESULT_FILE=...` (matching `check-stage2-parse-rss.shs`).

| Spec | Exit | Result | Wall | `process_ops.spl` parse `peak_kib` | `phase2:parse:returned` `rss_kib` / `peak_kib` | `/usr/bin/time -v` MaxRSS | Swaps | Notes |
|---|---|---|---|---|---|---|---|---|
| `interpreter_mut_param_copyout_direct_spec.spl` | `0` | `2/2` PASS | `1:13.02` | `534396` | `883116` / `883116` (`ok=true errors=0`) | **`2,594,464 KiB` (`2.47 GiB`)** | `0` | 7.7 GB parse jump absent; **exceeds `1,000,000 KiB` cap in `phase3:hir`** |
| `macho_internal_linker_darwin_flags_xray_spec.spl` | `1` | `0/8` FAIL | `6:52.18` | `860888` | `2184396` / `2184400` (`ok=true errors=0`) | **`6,714,200 KiB` (`6.40 GiB`)** | `0` | **Exceeds `6,000,000 KiB` cap**; 2× `[W-TYPE-ARRAY-ELEM]` in `compiler.backend.linker.elf.elf_boot_link:1157:39,1168:16` |
| `app_interface_authority_query_spec.spl` | `1` | `0` exec | `4:16.11` | `626840` | `1579576` / `1579580` (`ok=true errors=0`) | `4,318,516 KiB` (`4.12 GiB`) | `0` | `0` `E_ATTR_REQUIRED_UNINIT`; failed `phase3:hir` on `[W-TYPE-ARRAY-ELEM]` in `app.llm_caret.workbench.key_resolver:68:20` |

## 2. Phase 2 — Stage-2 `compiler_cli_build` (`native-build --mode dynload`, `MemoryMax=63500M`, `MemorySwapMax=0`)

Exact flags (matching `scripts/bootstrap/phase-c-backend-commands.shs`, strict `file -> obj` environment with `SIMPLE_FILE_WORKERS=1`, `SIMPLE_HIR_SHARDING`/`SIMPLE_MIR_SHARDING`/`SIMPLE_MIR_SHARD_INTERFACE_HIR`/`SIMPLE_ALLOW_PHASED_DEBUG_BUILD`/`SIMPLE_BOOTSTRAP_WHOLE_PROGRAM` unset):

```sh
SIMPLE_LIB=/home/yoon/dev/wt-vp-a2/src \
SIMPLE_BINARY=/home/yoon/.cache/vp-close-20261230/stage2/bin/simple \
SIMPLE_FILE_WORKERS=1 SIMPLE_FILE_WORKER_BATCH=64 SIMPLE_PHASE_RSS=1 \
SIMPLE_MIR_RETRACT_PROVIDER_TYPES=1 \
systemd-run --user --scope -p MemoryMax=63500M -p MemorySwapMax=0 \
  /home/yoon/.cache/vp-close-20261230/stage2/bin/simple native-build \
    --entry src/app/cli/_CliMain/main_and_help.spl \
    --backend=llvm --low-memory --mode dynload --entry-closure \
    --runtime-bundle core-c-bootstrap \
    --runtime-path /home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap \
    --threads 2 --cache-dir /home/yoon/.cache/vp-close-20261230/a2/cache/native \
    --timeout 14400 -o /home/yoon/.cache/vp-close-20261230/a2/simple_cli
```

Note: even with `SIMPLE_FILE_WORKERS=1` and `SIMPLE_HIR_SHARDING` unset, the coordinator (`--file-worker=0/2`) spawned one serial child with `--hir-shard=0/2` (`pid=775524`).

### Measured Totals (stopped cleanly at `3946s` / `65.8 min`, `242/4701 .o`, ~21h projected full completion)

| Metric | Value | Notes |
|---|---|---|
| Samples (1 Hz `/proc` walk) | `3900` | `elapsed=3946s` (`65.8 min`) |
| Progress at stop | `242 .o`, `1269 .hir*`, `265 .done`, `5` units picked (`64` each) | `0` `E_ATTR_REQUIRED_UNINIT`, `0` `RSS-CAP`, `0` compile errors |
| Coordinator `peak_kib` | `1,917,184 KiB` (`1.83 GiB`) | steady ~`1.07 GiB` RSS |
| **Peak single-worker RSS** | **`42,639,388 KiB` (`40.66 GiB` / `43.66 GB` dec)** | `@3758s`, `pid=775524`, `BOOTSTRAP-PHASE peak_kib=42,636,604` |
| **Peak process-tree RSS (sampler)** | **`43,873,336 KiB` (`41.84 GiB` / `44.93 GB` dec)** | `@3758s` (only **1** active worker + coordinator) |
| **Kernel cgroup v2 `memory.peak`** | **`45,086,232,576` B (`44,029,524 KiB` / `41.99 GiB` / `45.09 GB` dec)** | `memory.max=66584576000`, `memory.swap.max=0` |
| `memory.events` | `low 0 high 0 max 0 oom 0 oom_kill 0 oom_group_kill 0` | Did not hit `63500M` cap |
| Min `MemAvailable` | `71,874,536 KiB` (`68.54 GiB`) | Host remained healthy |

### Single-Worker RSS Climb & Culprit Module (`compiler.frontend.generated.ast_semantic_value`)

| Stage / Module | `rss_kib` | `peak_kib` | Notes |
|---|---|---|---|
| `pool.begin` (coordinator) | `1,069,840` (`1.02 GiB`) | `1,917,184` (`1.83 GiB`) | coordinator |
| `phase2:surface:loop:done` (`steps=8040 released=4695`) | `5,337,672` (`5.09 GiB`) | `5,337,672` (`5.09 GiB`) | worker |
| `phase2:surface:registry:done` | `5,479,584` (`5.23 GiB`) | `5,861,028` (`5.59 GiB`) | already > `5,767,168 KiB` (`5.50 GiB`) |
| `phase3:hir:file:done` | — | `9,253,984` (`8.83 GiB`) | worker |
| `aot:native_compile:pool_prefetch:done` | `9,273,012` (`8.84 GiB`) | `11,469,888` (`10.94 GiB`) | worker |
| `aot:lower_to_mir:module:start` `ast_semantic_value` | `8,388,760` (`8.00 GiB`) | `8,744,012` (`8.34 GiB`) | 67 functions |
| `aot:lower_to_mir:module:done` `ast_semantic_value` | `11,325,948` (`10.80 GiB`) | **`18,109,832` (`17.27 GiB`)** | `+8.93 GiB` MIR lowering spike |
| `mir_verify` (2 modules, 76 fns, `688,763` insts) | `12,211,244` (`11.65 GiB`) | `18,109,832` (`17.27 GiB`) | `MIRV-006=6094 MIRV-004c=158` |
| `[NATIVE] codegen` batch 12 entry (`concurrency=2`) | `13,164,568` (`12.55 GiB`) | `18,109,832` (`17.27 GiB`) | serial LLVM IR translation in worker |
| **LLVM IR translation peak (`ast_semantic_value`)** | **`42,639,388` (`40.66 GiB`)** | **`42,636,604` (`40.66 GiB`)** | **`+28.1 GiB` transient spike (+~3.2 GiB/4s)!** |
| `aot:staged_codegen:batch:done index=12` | `16,653,700` (`15.88 GiB`) | `42,636,604` (`40.66 GiB`) | `+3.33 GiB` retained post-batch |

`[unit-tldr]` fallback reuse lines (3 unique):
- `[unit-tldr] fallback import interface-hir reuses=0 refused[absent=16,binding-mismatch=0,owned=0,entry=0,full-row=0,disabled=0,load-miss=0,other=0]`
- `[unit-tldr] fallback import interface-hir reuses=0 refused[absent=0,binding-mismatch=0,owned=0,entry=0,full-row=0,disabled=0,load-miss=0,other=0]`
- `[unit-tldr] fallback import interface-hir reuses=0 refused[absent=141,binding-mismatch=0,owned=0,entry=0,full-row=0,disabled=0,load-miss=0,other=0]`

## 3. Per-Bug Verdict Summary (All 10 Held `verification_pending`)

1. `cli_closure_required_field_init_omitted_2026-12-12`: HELD (`0` `E_ATTR_REQUIRED_UNINIT` in partial Phase 2 + `authority_s2`, but full CLI build did not finish; ~21h projected).
2. `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17`: HELD (single worker exceeded `5,767,168 KiB` already at `phase2:surface:registry:done` = `5,861,028 KiB`, then peaked `42,639,388 KiB` / `40.66 GiB`; `rsf_body_flags_cache` landed after `6092edd06d1c`).
3. `mir_builder_take_window_whole_copy_superlinear_lowering_rss_2026-12-20`: HELD (stopped at `242/4701 .o` before reaching `_MirLoweringExpr/expr_dispatch`; no full `compiler_cli_build` PASS).
4. `mir_lowering_hir_codec_generated_file_over_10gb_2026-12-24`: HELD (before reaching `hir_codec`/`expr_dispatch`/`switch_operators_calls`, `ast_semantic_value` peaked `17.27 GiB` in MIR lowering and `40.66 GiB` in LLVM IR translation).
5. `per_file_worker_rss_runaway_stage2_producer_2026-12-17`: HELD (single worker peaked `42,639,388 KiB` / `40.66 GiB`, **2.54× over** `16,777,216 KiB` cap).
6. `release_stage2_parse_rss_jump_7gb_2026-12-14`: HELD (`crit_selftest` PASS; `copyout` `2/2 PASS` but MaxRSS `2,594,464 KiB > 1,000,000 KiB`; `xray` `rc=1` `0/8` on 2× `[W-TYPE-ARRAY-ELEM]` in `elf_boot_link.spl:1157,1168` and MaxRSS `6,714,200 KiB > 6,000,000 KiB`).
7. `shard_worker_fallback_import_hir_relowered_2026-12-16`: HELD (`SIMPLE_MIR_SHARDING=1` forbidden by guardrail; `file -> obj` partial run logged `reuses=0`, `absent=16,0,141`, `binding-mismatch=0`; full 12h timing unmeasured).
8. `stage2_compiler_cli_build_rss_exceeds_63gib_cap_aarch64_2026-12-19`: HELD (partial peak `41.84 GiB` sampler / `41.99 GiB` cgroup `memory.peak` stayed under `63,500,000 KiB` with `oom_kill=0`, but incomplete at `242/4701 .o` / ~21h projected).
9. `stage2_whole_program_mir_memory_growth_2026-11-01`: HELD (default `--mode dynload` peaked **`43,873,336 KiB` / `41.84 GiB` / `44.93 GB` dec** tree RSS and **`45,086,232,576` B / `41.99 GiB` / `45.09 GB` dec** cgroup `memory.peak` — **exceeds `38.31 GB` threshold** with 1 active worker, incomplete at `242/4701 .o`).
10. `stage2_compiler_tests_rss_cap_memory_growth_2026-12-24`: HELD (out-of-scope `os=windows`, `environment_specific`; appended `linux_aarch64` telemetry).
