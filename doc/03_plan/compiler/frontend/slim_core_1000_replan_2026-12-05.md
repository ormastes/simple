# Slim-Core 1,000-File Replan & Execution Status (2026-12-05)

**Parent plan:** [slim_core_1000_frontend_backend_plugin_plan_2026-12-02.md](slim_core_1000_frontend_backend_plugin_plan_2026-12-02.md)
**Baseline report:** [slim_core_closure_baseline_2026-12-02.md](../../../10_metrics/perf/slim_core_closure_baseline_2026-12-02.md)
**Branch:** `release/1.0.0`

---

## 1. Measured Progress vs 1,000-File Target

| Milestone | `main.spl` (`core-host-slim` Linux P4) | `main.spl` (ratchet walk) | `bootstrap_main.spl` (Linux) | Key changes |
|---|---:|---:|---:|---|
| R0 baseline (2026-12-02) | 4,318 | 4,318 | 1,756 | Pre-slim baseline |
| PR #14257 (2026-12-04) | ~1,851 | 1,851 | 1,667 | `core_host_slim` default in P3/P4; optional apps & non-host backends removed |
| PR #14430 (2026-12-05) | 1,674 | 1,770 | 1,644 | `simple test` routed to native `simple_test_runner` sibling (-69) |
| PR #14452 (2026-12-05) | 1,656 | ~1,752 | 1,625 | Eliminated `app.io.mod` hub (-18/-19) + wired `core-host-slim` & `--closure-budget` into RC scripts |
| PR #14458 / Wave 2 (2026-12-05) | 1,608 | ~1,708 | 1,528 | Eliminated `std.nogc_sync_mut.io` (-23 real), `spec/engine_probe` (-12), `std.platform` barrel (-8), and last `os.kernel.errno` edge in `dynlib.spl` (`os/kernel/*` = 0 on host) |
| **Wave 3 (2026-12-05)** | **1,578** | **~1,678** | **1,504** | Eliminated `crypto_sffi` (-6), `database/atomic` (-6), `sosix/host_facade` (-6), `50.mir/__init__` barrel (-6), and `60.mir_opt -> 95.interp/tiered_jit` cycle (-6 net) |
| **Wave 4 (2026-12-05)** | **1,443** (nested walk from **1,508**) | **1,460 ceiling** | **1,475** (**1,490 ceiling**) | Added `core_host_slim` overlays for `99.loader/runtime` (`smf-run`, -33), `sprof_collection_profile` (-14), `startup_aspect_packs` (-14 net incl. `aspect_pack` + `compress/*` + `ed25519`), and `app/build/cli_entry` (-4); tightened `slim_core_closure_ratchet_spec.spl` |
| **Remaining gap to R1 (≤1,200)** | **-243** | **-260** | **-275** | WP-5 cache/TLDR/AOP tiering + WP-1/WP-3/WP-6 structural compiler cuts |
| **Remaining gap to R2 (≤1,000)** | **-443** | **-460** | **-475** | Full structural target |

## 2. Why Remaining Cuts Require Structural Compiler/Cache Refactoring

All low-hanging ecosystem/app cuts are already done (`90.tools` = 0, T32 = 0, non-host backends = 0, `15.blocks` = 2, `app.io.mod` = 0, `std.io` barrel = 0, `std.platform` barrel = 0, `spec/engine_probe` = 0).

The remaining **~1,608 files** are concentrated inside `src/compiler/` (**1,203 files** alone — already exceeding 1,000) and `src/lib/` (~300 files):

| Subsystem | Current | Plan §2.2 Target | Excess |
|---|---:|---:|---:|
| `src/compiler/80.driver` + `00.common` + `lib/scv` | **418** (290 + 118 + 10) | 65 | **+353** |
| `src/lib/` (excluding `scv`) | **~300** | 65 | **+235** |
| `src/compiler/70.backend` (codegen + linkers) | **198** | 110 | **+88** |
| `src/app/` (`cli` + `io` + `compiler_entrypoint` + `build` + `check`) | **116** | 15 | **+101** |
| `src/compiler/50.mir` + `20.hir` + `10.frontend` + `35.semantics` + `60.mir_opt` | **497** | 430 | **+67** |

## 3. Ordered Structural Work Packages (WP-1 through WP-6)

| WP | Scope & Boundary Edges | Est. Drop | Risk | Prerequisite / Gate |
|---|---|---:|---|---|
| **WP-1** | Split `driver_aot_optional_packaging_v1.spl` (`--emit-{object,archive,shared}`, `--group`, `dynlib_units`, `go_to_end`) out of core AOT path (`driver_aot_native_output.spl:46-60`), keeping 5 collection-receipt helpers | **-20 to -29** | Low | Separate plugin/overlay for `--emit-shared` / grouped builds |
| **WP-2** | Select single host backend composition (`src/compositions/kernel_llvm`) for `core-host-slim` release/P4 (`--backend=cranelift` / JIT via plugin) | **-23 to -27** | Low–Med | Confirm `simple run` interpreter path & JIT plugin contract |
| **WP-3** | Gate optional codegen/opt/profile hooks: `driver_aot_codegen_outputs` (`cmake_gen`, -6), `sprof_collection_profile` (-15), `mir_opt/{pattern,auto_vectorize}` (-16) | **-37** | Low | Feature/flag guard or optional provider hook |
| **WP-4** | Route `.smf` execution (`99.loader/runtime/__init__.spl` via `run_commands.spl:9`) and `simple build` (`app.build.cli_entry` → existing Stage-5 `simple_build_runner`) through `optional_tool_dispatch_v1` | **-42** | Low–Med | Update `slim_core_optional_tool_and_backend_plugin_spec.spl` + `.smf` runner tool |
| **WP-5** | Consolidate & tier `80.driver/cache/*` (86 files) + `00.common/cache_contract/*` (36 files) + `80.driver/action_graph/*` (7): separate local incremental cache from `tldr`/`aop`/`macro_rr`, `package_*`/`cold_hir`, `daemon`/`gc`, `smf/runtime_std` | **-150 to -240** | Med–High | Keep local incremental cache & HIR/MIR shards intact; split optional cache tiers |
| **WP-6** | Narrow `src/lib/` (`nogc_sync_mut/io` 57, `sffi` 36, `common/crypto` 15, `compression` 8, `sosix` 7) and `80.driver` root (130) + `35.semantics` lint/contract checks deferred to `simple check` | **-180 to -240** | Med | Maintain `check-slim-core-acceptance.shs` + `slim_core_closure_ratchet_spec.spl` |

## 4. Budget Ratchet Rollout

1. **Now (Wave 2):** Ratchet `CLI_MAIN_CLOSURE_CEILING` downward after every merged WP; keep `P4_CLOSURE_BUDGET` / `--closure-budget` reporting live counts in `receipt.sdn`.
2. **After WP-1..WP-5 (≤1,200 files):** Flip `build-phase3-phase4.shs` and RC CI default `--closure-budget` from `0` to `1200` (R1 hard gate).
3. **After WP-6 (≤1,000 files):** Flip `--closure-budget` to `1000` (R2 hard gate) and switch `platform-wide-rc.yml` default `--entry` from `src/app/cli/bootstrap_main.spl` to `src/app/cli/main.spl`.
