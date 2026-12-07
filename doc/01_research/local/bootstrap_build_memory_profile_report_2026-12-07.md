# Pure-Simple Build Memory Profile & Shareable Memory Targets (`release/1.0.0`)

**Date:** 2026-12-07 · **Target branch:** `release/1.0.0` (head `704ea4d97cae11ca116d2f09feb12f94ba526bd6`, containing `3d1b7772b0f844535db888ee474f7d660055e511`)
**Scope:** Linux x86_64 host per-mapping & cgroup v2 memory accounting, existing gate verification, real 260-module HIR cache corpus attribution, and controlled A/B/C1/C2/D sharing experiments.

---

## 1. Executive Summary & Ranked Optimization Targets

On a clean single-process pure-Simple Stage 2 build of `src/app/test_runner_new/main.spl` (260 source files, 517 logical source rows; Run 1a), total cgroup peak memory reaches **9,922.7 MiB (`10,404,737,024` bytes)** with **9,649.7 MiB same-time PSS (`9,636.2 MiB` Private_Dirty)**. Contrary to the assumption that HIR is the dominant bottleneck, **MIR lowering + staged codegen (`batch=8`) accounts for +7,031 MiB (+72.9% of total build peak)** because the native runtime has no tracing collector and `BuildSession.end()` is opt-in (`SIMPLE_BUILD_SESSION_END=1`), causing promoted per-module MIR/codegen allocations and `ctx.mir_modules` graphs to remain live on `[heap]`/`[anon]` until process exit.

Ranked optimization targets by measured impact at the build peak and disposition:

1. **MIR + Staged Codegen Unfreed Promoted Retention (`release earlier`)** — **+7,031 MiB** growth across 260 modules (`1,664.4 MiB` at `staged_codegen:schedule` -> `8,659.4 MiB` at batch 31 cache save; peak `9,649.7 MiB` PSS / `9,922.7 MiB` cgroup). Even with `SIMPLE_NATIVE_STAGED_CODEGEN_BATCH=8` (`retained_objs <= 8`), evicting `ctx.mir_modules` entries only drops Simple references without freeing promoted objects (`build_session_memory_model_v1.md`), and `MirLowering` retains promoted fields across all 260 modules. **Disposition:** release per-batch/per-module `MirModule` + lowering arenas (`rt_session_heap_end` / `rt_rc_release`) instead of sharing.
2. **HIR `SymbolTable` Imported Declaration Replicas (`share within one process` -> `share file-backed RO mmap`)** — On the real 260-module HIR cache corpus (`86.04 MiB`, `18,690,945` codec lines), `SymbolTable` is **57.4%** of all codec lines and `symbols` rows are **46.4%** (`142,412` rows). Of those, **`109,371` rows (76.8% of symbols, 38.8% of corpus)** are per-importer replicas of just **`6,730` unique exported declarations** across `238` providers (**16.25×** average replication; `lib.nogc_sync_mut.io_runtime` is replicated in 141/260 modules; `lib.nogc_sync_mut.io.process_ops` has 10,553 replica rows across 75 importers). In our controlled native corpus probe (4 workers), moving from per-importer decoded replicas (`1,608.1 MiB` PSS) to one in-process provider table cuts PSS by **-93.6%** (`102.6 MiB`), and a read-only `mmap(PROT_READ, MAP_SHARED)` frozen table cuts PSS by **-99.9%** (`1.0 MiB` PSS, `0.14 MiB` Private_Dirty).
3. **Pre-HIR Phase 1 Floor & Alias Walk (`avoid loading` / `release earlier`)** — `prehir_floor_rss_budget.shs` **FAILS** on both closures: **200 MiB > 171 MiB** on `test_runner_new` (517 rows) and **1,567 MiB > 470 MiB** on full CLI `src/app/cli/_CliMain/main_and_help.spl` (1,871 sources / 2,559 logical rows). Full CLI also **FAILS** `preclosed_alias_walk_rss_budget.shs` (**1,084 MiB > 512 MiB** budget), reaching `1,663.9 MiB` RSS before the first parse line (`bulk:done` `+1,085 MiB`, `owner_copy:done` `+93.6 MiB`, `streaming_preparse_source_reclaim` `+388.4 MiB`).
4. **MIR Setup Prescan Transient Spike (`release earlier` / `avoid loading`)** — `aot:mir_setup:struct_prescan` jumps from `1,431.0 MiB` to **`2,033.5 MiB` peak** (`+602.5 MiB` spike in 12.6s) and retains **`+284.0 MiB`** (`1,715.0 MiB` at `composite_inventory:done`) while walking all `ctx.hir_modules` via one phase-wide transient scope.
5. **Runtime / Compiler Executable & Shared Libs (`already shared`)** — `simple` ELF (`57.3 MiB` RSS, `48,836 KiB` `Shared_Clean`) is already physically shared across concurrent processes when executing the same Stage 2 binary (`PSS = 5.0–14.3 MiB` depending on active peer count). `mapped_cache` is currently **0 KiB** across all runs because `.hir`, `.fpc`, and `.o` reads copy into private heap rather than mapping read-only pages.

---

## 2. Pinned Provenance, Environment & Perturbation Check

| Field | Pinned Value |
|---|---|
| Repository / Branch | `ormastes/simple`, `release/1.0.0` at `704ea4d97cae11ca116d2f09feb12f94ba526bd6` (ancestor `3d1b7772b0f844535db888ee474f7d660055e511` verified) |
| Isolated Worktree | `/home/yoon/dev/simple-mem-profile-20261207` (`work/mem-profile-release-1.0.0-20261207`; `/home/yoon/dev/simple` untouched) |
| Producer Binary (Pure-Simple Stage 2) | `/home/yoon/dev/simple/build/bootstrap/pinned-src/pinned-350aabeee470/.simple/storage/build/bootstrap/stage2/x86_64-unknown-linux-gnu/simple` |
| Producer SHA-256 / Size | `9e2402e7796db4399dbcec093b5699a4fb7c0de0392ab95282a2af167ed40fd7` (`196,403,064` bytes, `stage2-provenance: pure-simple`) |
| Producer Source Snapshot SHA-256 | `70545a8f150d21569869639b1d32330f7f9d5a20af5b882792ce2dd37e8a21a8` (`pinned-350aabeee470`) |
| Host Kernel / Arch | `Linux yoonnewxeon 7.0.0-44-generic #44-Ubuntu SMP PREEMPT_DYNAMIC Fri Nov 6 02:38:04 UTC 2026 x86_64` |
| Host Hardware / Limits | 64 CPUs, `64,971,837,440` B RAM (~60.5 GiB), `8,589,930,496` B swap (~8.0 GiB) |
| Cgroup v2 Isolation | `cgroup2fs` via external collector (`systemd-run --user --scope -p MemoryAccounting=yes -p MemoryMax=...`) |
| Backend / LLVM / Allocator | `--backend=llvm --low-memory`, `libLLVM.so.23.1` (`/home/yoon/.simple/sysroot/usr/lib/llvm-23`), vendored `mimalloc` |

### Exact Invocation Commands

- **Run 0 (Low-overlap control, complete):**
  `SIMPLE_CACHE_SCOPE=memprof_run0b SIMPLE_PHASE_RSS=1 SIMPLE_FILE_WORKERS=0 SIMPLE_MIR_SHARDING=0 $STAGE2 native-build examples/01_getting_started/hello_native.spl --backend=llvm --low-memory --entry-closure --cache-dir /tmp/memprof-run0b/cache -o /tmp/memprof-run0b/a.out` (`MemoryMax=4G`, exit 0).
- **Run 1a (260-module direct instrumented, partial at final link):**
  `SIMPLE_CACHE_SCOPE=memprof_run1a SIMPLE_PHASE_RSS=1 SIMPLE_FILE_WORKERS=0 SIMPLE_MIR_SHARDING=0 SIMPLE_MEM_SNAPSHOT_FILE=$OUT/memsnap.bin $STAGE2 native-build src/app/test_runner_new/main.spl --backend=llvm --low-memory --entry-closure --cache-dir /tmp/memprof-run1a/cache -o /tmp/memprof-run1a/test_runner_new` (`MemoryMax=10G`, exit 1 at final `ld.lld` link: `undefined symbol: rt_package_chmod` because `pinned-350aabeee470` Stage 2 predates a `release/1.0.0` `runtime_core_host_services.c` symbol; all 229 module `.o` compiles and `build_cache.sdn` completed).
- **Run 1b (260-module warm frontend+HIR cache, uninstrumented, partial at MIR batch 6):**
  `SIMPLE_CACHE_SCOPE=memprof_run1a SIMPLE_FILE_WORKERS=0 SIMPLE_MIR_SHARDING=0 $STAGE2 native-build src/app/test_runner_new/main.spl --backend=llvm --low-memory --entry-closure --cache-dir /tmp/memprof-run1b-uninstr/cache -o /tmp/memprof-run1b-uninstr/test_runner_new` (`MemoryMax=12G`, stopped manually at 354.7s during batch 6 to honor user stop/land request).
- **Run 5 (Full CLI pre-HIR/parse, partial at Phase 2 parse):**
  `SIMPLE_CACHE_SCOPE=memprof_run5 SIMPLE_PHASE_RSS=1 SIMPLE_FILE_WORKERS=0 SIMPLE_MIR_SHARDING=0 $STAGE2 native-build src/app/cli/_CliMain/main_and_help.spl --backend=llvm --low-memory --mode dynload --entry-closure --cache-dir /tmp/memprof-run5/cache -o /tmp/memprof-run5/cli_main` (`MemoryMax=16G`, stopped manually at 201.1s after completing Phase 1 + entering Phase 2 parse).

### Instrumentation Perturbation & Warm-Cache Comparison (Run 1a vs Run 1b)

| Metric (260-mod `test_runner_new`) | Run 1a (Cold, Instrumented: `PHASE_RSS=1` + `MEM_SNAPSHOT_FILE`) | Run 1b (Warm Frontend/HIR, Uninstrumented) | Delta / Observation |
|---|---:|---:|---|
| Phase 1 `load_sources` wall time | `3.37 s` | `2.31 s` | `-1.06 s` (OS page cache warm + no `log_phase` suffix) |
| Phase 2 `parse` wall time | `97.94 s` | `55.32 s` | `-42.62 s` (207 frontend cache hits, 53 misses) |
| Phase 3 `hir` wall time | `197.76 s` | `42.95 s` | `-154.81 s` (`4.61×` faster on 260 HIR hits) |
| `mir_setup` wall time | `13.20 s` | `13.83 s` | `+0.63 s` (unchanged: cache-independent) |
| Post-HIR / MIR-start cgroup current | `1,533.6 MiB` (`t=300.1s`) | `~1,748 MiB` resident at batch 0 | Warm uninstrumented HIR residency is slightly *higher* or equal; probe overhead (`memsnap.bin` = 615 KB, `collector_cpu_s` = 40.9s over 974s = 4.2% of 1 core) does not distort RSS peaks. |

---

## 3. Stage / Role / Phase Peak Table & VMA Accounting

All runs were monitored from **outside** the target cgroup v2 scope at 1.0s cgroup cadence and 2–3s `/proc/<pid>/smaps_rollup` cadence. `unattributed` is `cgroup_current - sum_pss` (captures kernel slab, page tables, unmapped/reclaimable file cache charged to the cgroup, and minor sampling skew).

| Run / Workload | Phase / Role | Entry RSS / Cgroup | Max RSS / Cgroup Peak | Exit / Post-Phase | Same-Time `sum_pss` | `Private_Dirty` | `Shared_Clean` | `cgroup.stat` (`anon` / `file` / `slab`) | Unattributed (`cg - pss`) | Status |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **Run 0**: `hello_native.spl` | Full build (`coordinator` + `clang`/`lld`) | `12.1 MiB` RSS / `1.7 MiB` cg | `151.8 MiB` sum RSS / `34.8 MiB` cg peak | Exit 0 (`1.54s`), post-exit `0` | `29.2 MiB` | `21.6 MiB` | `58.2 MiB` | `26.6 / - / - MiB` | `+4.5 MiB` | Complete |
| **Run 1a**: `test_runner_new` (260 mod) | **Phase 1**: `load_sources` (`0.00–3.37s`) | `58.5 MiB` RSS | `259.0 MiB` RSS | `259.0 MiB` | — | — | — | — | — | Complete |
| **Run 1a** | **Phase 2**: `parse` (`3.37–101.31s`) | `259.0 MiB` RSS | `680.2 MiB` RSS (`peak_kib`) | `412.3 MiB` RSS | `597.2 MiB` (`116s`) | `542.9 MiB` | `3.7 MiB` | `362.8 / 25.4 / 1.0 MiB` (`60s`) | `+26.7 MiB` (`58s`) | Complete |
| **Run 1a** | **Phase 3**: `hir` (`101.31–299.07s`) | `414.7 MiB` RSS | `1,403.6 MiB` HWM (`1,526 KiB/mod` slope) | `1,267.2 MiB` (`hir-complete`) | `1,300.9 MiB` (`290s`) | `1,250.7 MiB` | `3.6 MiB` | `1,037.0 / 104.6 / 3.6 MiB` (`240s`) | `+81.9 MiB` (`290s`) | Complete |
| **Run 1a** | **Phase 4a**: `mir_setup` (`299.07–312.27s`) | `1,396.0 MiB` RSS | `2,033.5 MiB` RSS (`struct_prescan`) | `1,625.3 MiB` RSS | — | — | — | `1,395.4 / 129.9 / 4.7 MiB` (`300s`) | — | Complete |
| **Run 1a** | **Phase 4b**: `lower_to_mir` + `staged_codegen` (`312.3–970.0s`) | `1,625.3 MiB` RSS | **`9,922.7 MiB` cg peak** (`9,700.8 MiB` HWM) | `8,659.4 MiB` RSS (`cache_save:done`) | **`9,649.7 MiB`** (`964.2s`) | **`9,636.2 MiB`** | `51.5 MiB` | `9,524.7 / 242.4 / 12.2 MiB` (`964s`) | `+152.8 MiB` (`964s`) | Partial (link fail) |
| **Run 1a** | **Phase 5**: `link` (`970.0–974.2s`, `ld.lld` failed `rt_package_chmod`) | `8,659.4 MiB` RSS | `8,895.6 MiB` cg (`4` PIDs) | Post-exit `0 MiB` (`974.2s`) | `8,626.1 MiB` (`970.2s`) | `8,612.0 MiB` | `56.2 MiB` | `8,621.1 / 275.4 / 13.1 MiB` (`971s`) | `+269.5 MiB` (`970s`) | Partial |
| **Run 1b**: `test_runner_new` (Warm, Uninstr) | Parse/HIR hits + MIR batches 0–6 (`0–354.7s`) | — | `4,110.4 MiB` cg peak (`4,041.8 MiB` RSS) | Stopped at batch 6 | `4,086.8 MiB` (`353.7s`) | `4,074.5 MiB` | `57.4 MiB` | `4,169.0 / 8.0 / 0.9 MiB` (`353.7s`) | `+6.4 MiB` (`353.7s`) | Partial (cancelled) |
| **Run 5**: Full CLI (`main_and_help.spl`) | **Phase 1**: `load_sources` (`0–25.3s`, 1,871 files / 2,559 rows) | `57.8 MiB` RSS | **`1,624.9 MiB` RSS** (`bulk:done` `1,143.0 MiB`) | `1,624.9 MiB` (`parse:start`) | — | — | — | `1,706.4 / 4.4 / 0.6 MiB` (`28s`) | — | Complete (Ph1) |
| **Run 5** | **Phase 2**: `parse` (`25.3–201.1s`, file 354/1871) | `1,624.9 MiB` RSS | **`2,329.1 MiB` cg peak** (`2,194.1 MiB` RSS) | Stopped in parse | `2,192.8 MiB` (`180.1s`) | `2,184.2 MiB` | `58.8 MiB` | `2,097.3 / 94.3 / 5.3 MiB` (`201s`) | `+94.2 MiB` (`201s`) | Partial (cancelled) |

### Full `/proc/<pid>/smaps` VMA Breakdown at Peak (Run 1a @ `963.2s` & Run 5 @ `195.1s`)

| Run / PID / Role | `anon_heap` (`[heap]` + `[anon]`) RSS / PSS / `Priv_Dirty` | `executable` (`simple`) RSS / PSS / `Shared_Clean` | `shared_lib` RSS / PSS / `Shared_Clean` | `mapped_cache` | `stack` + `vdso` |
|---|---|---|---|---|---|
| **Run 1a** PID `479273` (`coordinator` @ `963.2s`) | `8,916.7 MiB` (`5,637.7 MiB` `[heap]` + `3,279.0 MiB` `[anon]`) / `8,916.7 MiB` / `8,916.7 MiB` | `57.4 MiB` / `14.3 MiB` / `47.7 MiB` | `3.9 MiB` / `0.34 MiB` / `3.8 MiB` | **`0 KiB`** | `80 KiB` + `8 KiB` |
| **Run 5** PID `487387` (`coordinator` @ `195.1s`) | `2,041.8 MiB` / `2,041.8 MiB` / `2,041.8 MiB` | `51.9 MiB` / `5.5 MiB` / `50.9 MiB` | `4.0 MiB` / `0.33 MiB` / `3.8 MiB` | **`0 KiB`** | `80 KiB` + `8 KiB` |

> **Key VMA Finding:** At peak, **99.3% of Run 1a's PSS (`8,916.7 MiB` of `8,931.4 MiB` at `963.2s`) is private dirty anonymous heap (`[heap]` + `[anon]`)**, and **0 bytes** are mapped file caches. The `simple` executable (`57.4 MiB`) already shares `47.7–50.9 MiB` clean across concurrent processes (`PSS = 5.5–14.3 MiB`). At `t=954.2s` in Run 1a, `smaps` also caught a transient `fork()` COW state where `Shared_Dirty` briefly jumped to `7,541.8 MiB` (`PSS = 3,806.9 MiB`) before child `exec`.

---

## 4. Time-Aligned Memory Chart (Run 1a: `test_runner_new/main.spl`, 0–974s)

```mermaid
xychart-beta
    title "Run 1a Resident & Cgroup Memory Over Build Phases (MiB)"
    x-axis ["0s Init", "60s Parse", "120s HIR0", "240s HIR200", "300s MIRSetup", "420s B4", "540s B10", "660s B16", "780s B22", "900s B28", "964s Peak", "974s Exit"]
    y-axis "Memory (MiB)" 0 --> 10200
    line "Cgroup Current" [3.5, 391.6, 743.0, 1149.2, 1533.6, 2779.6, 4053.8, 5757.5, 6559.6, 7671.3, 9802.6, 0]
    line "Same-Time PSS" [5.0, 609.9, 597.2, 1070.9, 1300.9, 2453.0, 4456.6, 5362.2, 6312.1, 7414.0, 9649.7, 0]
```

*(Note: `Same-Time PSS` points at `58s`, `116s`, `230s`, `290s`, `395s`, `557s`, `666s`, `796s`, `900s`, `964s` align with the nearest 3s `smaps_rollup` sample.)*

---

## 5. Existing Budget Gate Verdicts

| Gate Script | Selftest Verdict | Run 1a (`test_runner_new`, 260 mod) | Run 5 (`main_and_help`, Full CLI, Partial) |
|---|---|---|---|
| `test/05_perf/compiler/hir/hir_rss_slope_budget.shs` (`memsnap.bin`) | `PASS` (17 fixtures) | **`PASS`** — 260 modules, slope **`1,526 KiB/module`** <= `2,200 KiB/module` (floor `414.7 MiB`, end `1,267.2 MiB`, `heap_live_bytes` `67.7 -> 167.4 MB`) | `NOT_RUN` (stopped in Phase 2 parse before HIR) |
| `test/05_perf/compiler/driver/prehir_floor_rss_budget.shs` | `PASS` (21 fixtures) | **`FAIL`** — pre-parse RSS growth **`200 MiB`** (517 rows) > budget **`171 MiB`** (`96 MiB + 150 KiB/row`; start `58.5 MiB`, `parse:start` `259.0 MiB`) | **`FAIL`** — pre-parse RSS growth **`1,567 MiB`** (2,559 rows) > budget **`470 MiB`** (`start` `57.8 MiB`, `parse:start` `1,624.9 MiB`) |
| `test/05_perf/compiler/driver/preclosed_alias_walk_rss_budget.shs` | `PASS` (4 fixtures) | **`PASS`** — alias walk RSS growth **`128 MiB`** <= budget **`512 MiB`** (`seeded` `58.8 MiB` -> `bulk:done` `186.9 MiB`) | **`FAIL`** — alias walk RSS growth **`1,084 MiB`** > budget **`512 MiB`** (`seeded` `58.4 MiB` -> `bulk:done` `1,143.0 MiB`) |

---

## 6. Real 260-Module HIR Cache Corpus Attribution (Run 1a Artifacts)

Walked all 260 real `spl-hircodec-v25` cache files generated by Run 1a (`86.04 MiB`, `90,217,117` bytes, `18,690,945` codec lines):

| HIR Cache Component | Count | Codec Lines | Share of Corpus | Owner / Disposition Insight |
|---|---:|---:|---:|---|
| Pre-`SymbolTable` (`imports`, `exports`, `domain_blocks`) | 260 modules | `29,263` | 0.2% | Module-owned |
| **`SymbolTable` (total)** | **260 tables** | **`10,719,976`** | **57.4%** | Dominates HIR footprint |
| — `symbols` rows: **imported replicas** (`def_mod != module`) | **`109,371` rows** | **`7,245,366`** | **38.8%** | **76.8% of all symbol rows**; replicas of `6,730` unique decls across `238` providers (**16.25× avg**) |
| — `symbols` rows: locals (`def_mod == ""`) | `26,252` rows | `955,633` | 5.1% | 18.4% of rows; module-private, never read after module's own MIR lowering |
| — `symbols` rows: **own declarations** (`def_mod == module`) | **`6,789` rows** | **`466,910`** | **2.5%** | **4.8% of rows** — true unique provider declarations |
| — `scopes` | `37,945` scopes | `990,659` | 5.3% | Module-private lexical scopes |
| — index dicts (`qualified_*`, `exact_symbols`, `module_callables`, `root_scope_symbols`, `union_*`) | `386,342` entries | `776,064` | 4.2% | Index lookups; importer-local replicas of imported callables/types |
| Post-`SymbolTable` (`functions`, `classes`, `structs`, `enums`, `traits`, `impls`, `imported_layouts`, etc.) | 260 modules | `7,941,706` | 42.5% | `functions` bodies already stripped in shard workers (`SIMPLE_MIR_SHARD_INTERFACE_HIR=1` default) |

**Top Replicated Provider Modules in the 260-Module Closure:**
- `lib.nogc_sync_mut.io.process_ops`: **391** unique symbols replicated into **75** importers = **10,553** replica rows (`870,873` lines)
- `compiler.frontend.core._AstExpr.nodes`: **258** unique symbols -> **18** importers = **4,808** rows (`278,542` lines)
- `compiler.frontend.core._Ast.decl_nodes`: **337** unique symbols -> **14** importers = **4,517** rows (`271,673` lines)
- `compiler.frontend.core.types`: **346** unique symbols -> **16** importers = **4,152** rows (`240,850` lines)
- `lib.nogc_sync_mut.io_runtime`: **119** unique symbols -> **141** importers (54.2% of modules) = **1,572** rows (`105,119` lines)

---

## 7. Controlled Corpus Experiment A/B/C1/C2/D (Real 260-Module HIR Corpus)

**Scope note:** The table below measures a standalone C11 native benchmark (`hir_share_exp`, compiled with Clang 23.1 `-O2`) operating on the **exact `109,371` imported symbol replica rows / `6,730` unique exported symbols** extracted from Run 1a's 260 `.hir` files, calibrated at `48 bytes/codec line` (matching Run 1a's observed `47.8 B/line` HIR RSS growth), with 2 alternating repeats per `(mode, workers)` inside `profile_cgroup_tree.pl`. It validates the representation mechanics independently; full-compiler native-build A/B of `SymbolTable` sharing was not rebuilt in this session.

Every run across all modes and repeats produced the identical lookup checksum **`f76df02813236b13`**. Frozen binary size (`hir_frozen.bin`): **`809,207` bytes (`790.2 KiB`)**.

| Mode | Workers | Cgroup Peak KiB Mean (Range) | Same-Time `sum_pss` KiB Mean (Range) | `Private_Dirty` KiB Mean | `sum_rss` KiB Mean | `dt_ms` Mean | `minflt` / Worker | Reduction vs A (`sum_pss`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **A (`replica`)**: per-importer decoded replicas | 1 | 403,062 (402,928–403,196) | 402,064 (402,063–402,065) | 402,016 | 403,872 | 1,625.0 | 100,996 | baseline |
| **B (`inproc_provider`)**: 1 provider table + refs | 1 | 25,842 (25,840–25,844) | 25,715 (25,715–25,715) | 25,664 | 27,520 | 1,232.4 | 6,918 | **-93.6%** |
| **C1 (`priv_read`)**: frozen binary via `read()` | 1 | 1,144 (1,012–1,276) | 951 (951–951) | 904 | 2,572 | 1,201.1 | 721 | **-99.8%** |
| **C2 (`mmap_ro`)**: frozen binary via `MAP_SHARED` RO | 1 | 382 (256–508) | 815 (807–823) | 768 | 2,436 | 1,200.7 | 533 | **-99.8%** |
| **D (`demand`)**: per-module demand + free | 1 | 6,460 (6,328–6,592) | 2,329 (2,327–2,331) | 2,278 | 5,020 | 1,416.7 | 48,562 | **-99.4%** |
| **A (`replica`)** | 2 | 806,518 (806,384–806,652) | 804,106 (804,105–804,107) | 803,934 | 808,280 | 1,590.8 | 100,512 | baseline |
| **B (`inproc_provider`)** | 2 | 52,472 (52,212–52,732) | 51,397 (51,391–51,403) | 51,230 | 55,502 | 1,229.1 | 6,424 | **-93.6%** |
| **C1 (`priv_read`)** | 2 | 2,546 (2,544–2,548) | 1,854 (1,853–1,855) | 1,688 | 5,554 | 1,201.6 | 228 | **-99.8%** |
| **C2 (`mmap_ro`)** | 2 | 1,012 (1,012–1,012) | 920 (887–954) | **88** | 4,968 | 1,200.7 | 37 | **-99.9%** |
| **D (`demand`)** | 2 | 12,508 (12,372–12,644) | 5,117 (4,759–5,475) | 4,658 | 9,178 | 1,395.7 | 48,078 | **-99.4%** |
| **A (`replica`)** | 4 | 1,612,664 (1,612,532–1,612,796) | 1,608,054 (1,608,049–1,608,060) | 1,607,834 | 1,614,794 | 1,573.8 | 100,512 | baseline |
| **B (`inproc_provider`)** | 4 | 104,180 (104,180–104,180) | 102,644 (102,637–102,652) | 102,418 | 109,576 | 1,227.8 | 6,424 | **-93.6%** |
| **C1 (`priv_read`)** | 4 | 4,984 (4,852–5,116) | 3,542 (3,538–3,545) | 3,332 | 9,348 | 1,201.4 | 228 | **-99.8%** |
| **C2 (`mmap_ro`)** | 4 | **1,912** (1,780–2,044) | **1,015** (1,015–1,015) | **140** | 8,508 | 1,200.8 | **38** | **-99.9%** |
| **D (`demand`)** | 4 | 23,586 (23,200–23,972) | 8,138 (7,412–8,864) | 7,622 | 17,756 | 1,391.1 | 48,080 | **-99.5%** |

**Interpretation:** Moving from A (`replica`) to B (`inproc_provider`) eliminates **93.6%** of the symbol-replica RSS (`-1,505 MiB` at `w=4`) purely by stopping per-importer duplication. Compressing to a flat binary index (C1) eliminates the remaining **96.5%** of B's decoded object overhead (`102.6 MiB -> 3.5 MiB` at `w=4`). Finally, switching C1 `read()` -> C2 `mmap(PROT_READ, MAP_SHARED)` saves an additional `2.5 MiB` at `w=4` (`3.5 -> 1.0 MiB` PSS, `Private_Dirty` drops from `3.3 MiB` to `0.14 MiB`) and scales flatly with worker count.

---

## 8. Ranked Candidate Sheet (All 7 Families)

| Rank / Candidate Family | Semantic Key | Simultaneous Readers | Measured Private Bytes | Already Shared Bytes | Lifetime | Estimated Peak Savings Range | Measured A/B Result | Wall-Time Change | Correctness Result | Disposition |
|---|---|---|---|---|---|---|---|---|---|---|
| **1. HIR/MIR bodies, MIR lowering state, `ctx.mir_modules` & backend contexts** | `(module_id, target, backend, profile, action_key)` | 1 per active unit (no cross-worker sharing needed for lowering) | **+7,031 MiB** in Run 1a (`1,625 -> 8,659 MiB`, peak `9,636 MiB` PD); +`602 MiB` spike in `mir_setup:struct_prescan` | `0` (all `[heap]`/`[anon]` PD) | Currently **process lifetime** (promoted, never freed) | **5,000–7,500 MiB** (1 worker) / **N × 5–7 GiB** (N workers) | Not rebuilt; `BUILD_SESSION_END=1` exists in source (`build_session_memory_model_v1.md`) | Expected neutral to faster (less allocator growth) | Preserved if batch `MirModule` + lowering transient state freed after `codegen` | **Release earlier** (per-batch session/RC sweep) |
| **2. TLDR / exported HIR symbols, types, scopes & index tables** | `(declaring_module, variant_digest, hir_codec_v25)` | **14–141** importers in-process; **N** workers (shard/unit) across processes | **~331–480 MiB** per worker (`109,371` imported replicas = 38.8% of HIR; `SymbolTable` = 57.4% of HIR) | `0` (`mapped_cache = 0`) | Phase 3 HIR -> end of Phase 4 MIR | **300–450 MiB** (1 worker) / **1.2–1.8 GiB** (4 workers) | **Corpus probe (w=4):** B `-93.6%` PSS (`1,608 -> 102.6 MiB`); C2 RO mmap `-99.9%` (`1.0 MiB` PSS) | `-22%` to `-24%` lookup/load time in corpus probe | Checksum `f76df02813236b13` identical across all modes | **Share within one process** (B) then **share file-backed RO** (C2) |
| **3. SCV source inventory, source bytes & alias indexes** | `(repo_snapshot_sha256, entry, profile)` | 1 coordinator + N workers | **200 MiB** (`517` rows, Run 1a) / **1,567 MiB** (`2,559` rows, Run 5 full CLI; `1,084 MiB` alias walk) | `0` | Phase 1 -> Phase 4 (`owner_copy`, `bulk`) | **120–1,100 MiB** per worker (full CLI) | `prehir_floor` **FAIL** (`200>171`, `1567>470`); `preclosed_alias` **FAIL** (`1084>512` on full CLI) | Faster (avoids re-scanning/copying full source tree) | Projection must match selected closure | **Avoid loading** (project to closure) + **share file-backed** immutable index |
| **4. Tokens, AST pools & `ParserModule` surfaces** | `(source_sha256, pp_ctx, flatpool_v19)` | N workers parsing same closure | **+153 MiB** retained (`680 MiB` peak) in Run 1a; **+704 MiB** partial in Run 5 (`1,625 -> 2,329 MiB`) | `0` (`35 MB` `.fpc` read into heap) | Phase 2 parse -> end (surfaces kept to MIR setup) | **100–500 MiB** per worker | Run 1b warm `.fpc` cut parse wall time `97.9s -> 55.3s` (`1.77×`) | `-43.5%` parse time on warm cache | Needs per-task parse pool reset & key pinning | **Release earlier** (drop AST after HIR) + **avoid loading** |
| **5. Coordinator, queues, allocator slack & `llvm` / `llc` contexts** | Process-local | 1 coordinator + `2..6` `llc` / `clang` children | `~153–270 MiB` unattributed cgroup overhead (`[anon]` + kernel/slab); `clang` child `~90–145 MiB` | `0` (`anon`) | Coordinator lifetime / short `llc` child | **100–300 MiB** | Unmeasured A/B; `llc` children exit promptly after batch | — | Keep writable solver/reloc state private | **Release earlier** (`malloc_trim` / retire idle workers) |
| **6. Native objects, archives, linker inputs & debug tables** | `(object_action_key, sha256)` | 1 link worker + `ld.lld` | `14 MiB` `.o` cache (229 files) in Run 1a; `build_cache.sdn` `221 KiB` | `0` | End of build (`link`) | **10–150 MiB** (larger on full CLI ~4k `.o`) | Full-CLI link not reached in Run 5 (`NOT_RUN`) | — | SHA-256 verified CAS (`retained_binary_cas.spl`) | **Avoid whole-array read** (stream / `mmap` reused ranges) |
| **7. Runtime / compiler / linker executables & shared libraries** | `(binary_sha256, dev:inode)` | All concurrent `simple` workers (and `clang` siblings) | `1.1–1.2 MiB` `Priv_Dirty` per `simple` | **`47.7–50.9 MiB`** `Shared_Clean` for `simple` ELF; `libLLVM` shared among `clang`s | Process lifetime | **0–20 MiB** (already shared!) | Run 0 (`PSS=5.5–14.3 MiB` vs `57.3 MiB` RSS) | None | OS page-cache / ELF text RO sharing | **Already shared** (no action beyond keeping one image) |

---

## 9. Freezing Safety Checklist & Explicit Unknowns

### Freezing Safety Checklist (for Candidate #2: Frozen HIR Provider Declarations)

Before replacing `HirModule.symbols` replicas with a frozen RO-mapped provider representation (`C2`), the implementation must enforce:
- [ ] **Transitive immutability & no implicit writes:** verify zero lazy memoization, refcount bumps, or visited flags inside `HirSymbol`/`HirType` during MIR lowering (`mprotect(PROT_READ)` / `MAP_SHARED` read-only mapping catches any write via SIGSEGV).
- [ ] **Relocatable references:** replace raw heap pointers with `(provider_id: u32, sym_idx: u32)` or page-relative byte offsets; validate bounds (`off + len <= mapped_size`) on every read.
- [ ] **Cache keys & revision pins:** include `(declaring_module, variant_digest, hir_codec_version, source_sha256)` in provider key; pin open fd/generation across fiber yields and concurrent worker publication (atomic write-temp + rename).
- [ ] **Writable overlays private:** keep importer-local scope bindings, locals (`26,252` rows), and MIR lowering symbol mutation ledgers (`symbol_write_ledger`) in private per-module/per-worker tables.
- [ ] **Unicode & invalidation tests:** test multi-byte UTF-8 identifiers/spans, `SIMPLE_RC_CYCLE_CHECK=1`, target/feature changes, and `@advice`/macro invalidation independently (RO page trap does not detect stale semantic keys).

### Explicit Unknowns & Unrun Matrix Items

The following items from the broader matrix were **not run** in this bounded campaign and remain explicitly labeled as unmeasured:
- **Concurrent 2/4/8-worker Stage 2 `native-build` (`SIMPLE_FILE_WORKERS=0` vs `1` and `INTERFACE_HIR=1` vs `0`)**: `NOT_RUN` in this session (single-process Runs 1a/1b and Corpus Experiment w=1/2/4 ran instead; historical 8-shard slope `1,003–1,226 KiB/mod` is cited from `hir_mir_shard_retention_symbol_tables_2026-12-07.md`).
- **Buildrunner-on vs Runner-off multi-build lifetime (`src/app/buildrunner/cli.spl`)**: `NOT_RUN` (requires SCV-pinned git manifest execution; `builder_cli_persist_v1` per-dispatch `journal.sdn` write overhead remains unmeasured here).
- **Full-CLI Phase 3/4/5 (`main_and_help.spl`) completion & `ld.lld` link**: Run 5 was intentionally stopped at `201s` in Phase 2 parse (`partial`), and Run 1a failed at final `ld.lld` link (`rt_package_chmod` missing from `pinned-350aabeee470` Stage 2 runtime objects).
- **In-process split of Run 1a's `+7,031 MiB` MIR+codegen growth** between `MirLowering` promoted fields vs `ctx.mir_modules` promoted graphs vs LLVM IR/object buffers vs `mimalloc` unreturned arena slack requires opt-in C runtime allocation counters (`rt_memtrack` / `runtime_native.c`) on a rebuilt Stage 2 binary.
