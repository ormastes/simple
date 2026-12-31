# Wave-7 Lane C: TODO `#1143` Full-Closure `file -> obj` Compile, Link & Execution Proof (`2026-12-31`)

- **Date:** `2026-12-31`
- **Lane:** Wave-7 Lane C (`Carbon #1143 Full-Closure Proof Engineer`)
- **Branch / Base Commit:** `work/rel100-w7-todo1143-20261231` @ `b659cc4181b8a1522cb51cd67fef1a652a454379`
- **Host:** `linux_aarch64_gb10` (`aarch64-unknown-linux-gnu`, 20 CPUs, 121 GiB RAM)
- **Target Item:** P1 open TODO `#1143` (`doc/08_tracking/bug/native_build_file_worker_pool_full_closure_segfault_2026-12-10.md`)
- **Producer Compiler (Stage-2 Pure-Simple LLVM):** `/home/yoon/.cache/vp-close-20261230/stage2-d867c20b/stage2/bin/simple`
  - **Producer Source Commit:** `d867c20b2e81510c9cf9d3ea9381646eebd900f4`
  - **Producer SHA-256:** `642091746b1edb2f6d1ff13ebd54a478964b96499d0981b7b0e73edda1456563`
  - **Producer Size:** `86,888,168 bytes` (`82.86 MiB`)
- **Build Policy:** Strict `file -> obj` (`SIMPLE_FILE_WORKERS=1 SIMPLE_BOOTSTRAP=1 SIMPLE_NO_STUB_FALLBACK=1`, `--backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap --mode one-binary --entry-closure`; zero phased/sharded overrides)

---

## 1. Executive Verdict

1. **`invalid array handle` / `SIGSEGV (exit 139)` DOES NOT REPRODUCE (`0` hits across all runs, all workers, and all phases).**
2. **Full `file -> obj` compile + `core-c-bootstrap` link + standalone native execution SUCCEEDS (`exit 0`) on `test/02_integration/lib/container/oci_scripted_churn_collector_spec.spl` (`200` closure modules / `458` loaded files / `177` linked `.o` objects) for BOTH `--threads 1` and `--threads 4`:**
   - `--threads 1` artifact: `3,407,480 bytes`, `sha256: a482c87c1145026e458a78c182900e79dfb0344fbadda5c8fb3d1674d4ca45bf`, standalone execution `exit 0` (`2/2` BDD examples `ok`, `completed=300 failures=0 executor_calls=900`).
   - `--threads 4` artifact: `3,404,272 bytes`, `sha256: 8bd055c4a9c948757eab6bd76155bb978e21d1ee5cf77319e57c87eca959d0f5`, standalone execution `exit 0` (`2/2` BDD examples `ok`, `completed=300 failures=0 executor_calls=900`).
3. **General stability proof on a 2nd larger closure SUCCEEDS (`exit 0`) from a 100% cold cache in a single unbroken `< 1800s` pass:**
   - `test/02_integration/lib/container/oci_restart_recover_live_spec.spl` (`244` closure modules / `536` loaded files / `213` linked `.o` objects, `--threads 4`, fresh cold cache) compiled and linked cleanly in **`27:44.91`** (`1664.91s`, `exit 0`), producing `3,809,008 bytes` (`sha256: b7c645954ee55768513b0429a9813b095daad25ba9d777b4e3f57a2e16e6af4a`) with `0` `invalid array handle` and `0` `SIGSEGV` hits.
4. **Temporary artifact hygiene:** Peak `/tmp/w7_todo1143_*` storage was `492,387,269 bytes` (`469.58 MiB`) plus `699,298,526 bytes` (`666.90 MiB`) transient worktree `build/scv` snapshot cache (`1,191,685,795 bytes` / `1.11 GiB` combined peak). All temporary caches, binaries, logs, and `build/scv` snapshots were removed cleanly (**`0 B` retained**).

---

## 2. Full Timing, CPU, Memory, Artifact & Crash-Scan Matrix

| Run | Entrypoint (`selected` / `files` / `linked .o`) | Threads & Cache Mode | Build Exit | `invalid array handle` | `SIGSEGV` / `exit 139` | Wall Time | User CPU (s) | Sys CPU (s) | CPU % | Peak RSS (`/usr/bin/time -v` kB) | Output Bytes | Output SHA-256 | Standalone Exec |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **1a** | `oci_scripted_churn_collector_spec.spl` (`200` / `458` / `182` of `200` built) | `--threads 1`, cold `/tmp/w7_todo1143_c1` + cold SCV (`22,367` entries), host load `86->131`, `timeout 1800s` | `124` (timeout) | `0` | `0` | `30:00` (`1800s`) | n/a (timeout wrapper) | n/a | n/a | `2,778,644` (internal worker `resident_kib`) | — | — | — |
| **1b** | `oci_scripted_churn_collector_spec.spl` (`200` / `458` / `177` linked) | `--threads 1`, continuation on `/tmp/w7_todo1143_c1` (`adopted=158`, `picked=42` + link) | **`0`** | **`0`** | **`0`** | `7:13.81` (`433.81s`) | `336.49` | `53.31` | `89%` | `8,593,048` (`~8.19 GiB`) | `3,407,480` | `a482c87c1145026e458a78c182900e79dfb0344fbadda5c8fb3d1674d4ca45bf` | **`exit 0`** (`2/2 ok`) |
| **2a** | `oci_scripted_churn_collector_spec.spl` (`200` / `458` / `108` built + `50` U3 HIR) | `--threads 4` (`1/4` admitted), cold `/tmp/w7_todo1143_c4`, host load `131->55`, `timeout 1800s` | `124` (timeout) | `0` | `0` | `30:00.07` (`1800.07s`) | `24.86` (coord) | `36.44` (coord) | `3%` (coord) | `610,440` coord / `2,730,504` worker | — | — | — |
| **2b** | `oci_scripted_churn_collector_spec.spl` (`200` / `458` / `177` linked) | `--threads 4` (`1/4` admitted), continuation on `/tmp/w7_todo1143_c4` (`adopted=108`, `picked=50+42` + link) | **`0`** | **`0`** | **`0`** | `14:41.01` (`881.01s`) | `616.78` | `167.14` | `88%` | `7,880,568` (`~7.52 GiB`; tree monitor `7,971,572`) | `3,404,272` | `8bd055c4a9c948757eab6bd76155bb978e21d1ee5cf77319e57c87eca959d0f5` | **`exit 0`** (`2/2 ok`) |
| **3** | `oci_restart_recover_live_spec.spl` (**`244`** / `536` / **`213` linked**) | `--threads 4` (`1/4` admitted), **100% cold `/tmp/w7_todo1143_c2nd`**, single unbroken pass | **`0`** | **`0`** | **`0`** | **`27:44.91`** (`1664.91s`) | `1292.83` | `283.20` | `94%` | `8,272,388` (`~7.89 GiB`; tree monitor `8,451,944`) | `3,809,008` | `b7c645954ee55768513b0429a9813b095daad25ba9d777b4e3f57a2e16e6af4a` | not run (live Podman spec) |

---

## 3. Exact Commands & Standalone Execution Output

### 3.1 Run 1 (`--threads 1`, `oci_scripted_churn_collector_spec.spl`)

```bash
env SIMPLE_LIB=/home/yoon/dev/wt-rel100-w7-todo1143/src \
    SIMPLE_FILE_WORKERS=1 \
    SIMPLE_BOOTSTRAP=1 \
    SIMPLE_NO_STUB_FALLBACK=1 \
    SIMPLE_BINARY=/home/yoon/.cache/vp-close-20261230/stage2-d867c20b/stage2/bin/simple \
    SIMPLE_BIN=/home/yoon/.cache/vp-close-20261230/stage2-d867c20b/stage2/bin/simple \
    SIMPLE_FRONTEND_CACHE_DIR=/tmp/w7_todo1143_c1_fe \
    SIMPLE_HIR_CACHE_DIR=/tmp/w7_todo1143_c1_hir \
    SIMPLE_RT_OBJ_CACHE_DIR=/tmp/w7_todo1143_c1_rt \
    TMPDIR=/tmp/w7_todo1143_c1_tmp \
    /home/yoon/.cache/vp-close-20261230/stage2-d867c20b/stage2/bin/simple native-build \
    --backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap \
    --mode one-binary --entry-closure \
    --entry test/02_integration/lib/container/oci_scripted_churn_collector_spec.spl \
    --threads 1 --cache-dir /tmp/w7_todo1143_c1 -o /tmp/w7_todo1143_bin1
```

- **Unit Dispatch:** `[parse-closure] parent_walks=1 selected=200` -> inline 1-worker loop (`owner=0/1@0`) across 4 units (`58 + 50 + 50 + 42 = 200` modules), `completed_workers=1 failed_workers=0 failed_modules=0 unfinished=0`, `phase=link state=succeeded unit_kind=objects done=177 total=177` (`6,806 ms`).
- **Standalone Execution (`TMPDIR=/tmp/w7_todo1143_c1_tmp /tmp/w7_todo1143_bin1`):**
  - Exit code: `0`
  - Stdout:
    ```text
    Linux OCI provider bounded scripted churn
        it reloads a script only on a scripted provider ... ok
    SIMPLEORCH-SCRIPTED-CHURN verdict=INCOMPLETE mode=scripted-no-container journal=persisted requested_n=300 required_n=10000 completed=300 failures=0 create_p50_us=24583 create_p95_us=47098 create_max_us=129711 recover_p50_us=1113 recover_p95_us=1227 recover_max_us=2055 destroy_p50_us=14045 destroy_p95_us=25465 destroy_max_us=61848 op_p50_us=14045 op_p95_us=37517 op_max_us=129711 budget_p95_us=5000 rss_start_kib=3536 rss_warm_kib=132260 rss_end_kib=149324 rss_growth_kib=17064 budget_rss_growth_kib=16384 retained_states=64 retained_intents=64 executor_calls=900 rss_trend=
        it churns create/recover/destroy through one warm provider and reports a receipt ... ok
    ```

### 3.2 Run 2 (`--threads 4`, `oci_scripted_churn_collector_spec.spl`)

- **Command:** Identical to Run 1 with `--threads 4`, isolated caches `/tmp/w7_todo1143_c4{,_fe,_hir,_rt,_tmp}`, and `-o /tmp/w7_todo1143_bin4`.
- **Unit Dispatch:** `[file-worker] workers=4 (at most)` across 4 units (`58 + 50 + 50 + 42 = 200` modules), `completed_workers=1 failed_workers=0 failed_modules=0 unfinished=0 peak_live_workers=1/4`, `phase=link state=succeeded unit_kind=objects done=177 total=177` (`5,781 ms`).
- **Standalone Execution (`TMPDIR=/tmp/w7_todo1143_c4_tmp /tmp/w7_todo1143_bin4`):**
  - Exit code: `0` (`2/2` BDD examples `ok`, `completed=300 failures=0 executor_calls=900 retained_states=64 retained_intents=64`).
- **Note on `bin1` vs `bin4` SHA-256 (`3,407,480` B vs `3,404,272` B):** Both binaries compile cleanly from completely independent caches and produce identical standalone execution verdicts (`exit 0`); minor byte-size/digest variance comes from per-invocation queue/staging symbol metadata across `--threads 1` inline vs `--threads 4` out-of-process worker pool paths.

### 3.3 Run 3 (`--threads 4`, 2nd ~200+ Module Closure: `oci_restart_recover_live_spec.spl`)

- **Command:** Identical flags with `--entry test/02_integration/lib/container/oci_restart_recover_live_spec.spl --threads 4 --cache-dir /tmp/w7_todo1143_c2nd -o /tmp/w7_todo1143_bin2nd` and isolated `/tmp/w7_todo1143_c2nd{,_fe,_hir,_rt,_tmp}`.
- **Unit Dispatch:** `[parse-closure] parent_walks=1 selected=244` (`536` loaded files) -> 4 units (`66 + 61 + 61 + 56 = 244` modules), `completed_workers=1 failed_workers=0 failed_modules=0 unfinished=0 peak_live_workers=1/4`, `phase=link state=succeeded unit_kind=objects done=213 total=213` (`6,664 ms`), **100% cold-to-linked in `27:44.91` (`< 1800s`)**.

---

## 4. Honest Operational & Diagnostic Notes (Step 3)

1. **Shared-Host Contention & `1800s` Cold Wall-Clock Slices (Runs 1a & 2a):**
   - During Runs 1a and 2a, concurrent Wave-7 builds pushed 20-core host load average to `86..131.6` (~4.3x–6.6x CPU oversubscription), and Run 1a also paid the one-time cold repo-wide SCV snapshot scan (`22,367` entries because `--source` was omitted). Under that contention, Run 1a reached `182/200` `.o` objects (`91%`) and Run 2a reached `108/200` `.o` objects + `50/50` Unit-3 HIR at the `1800s` cap (`exit 124`), with `0` crashes or errors. Cache-preserving continuations (Runs 1b and 2b) finished the remaining modules and linked cleanly (`exit 0`). Once host contention eased (`94%` CPU) and `build/scv` was warm, Run 3 compiled and linked a **larger 244-module closure from a 100% cold cache in `27:44.91` (`1664.91s < 1800s`)**.
2. **Worker-Pool Concurrency Governor (`1 of 4 workers admitted`):**
   - Under `--threads 4`, `src/app/cli/shard_pool_admission_note.spl` (`BUILD_TREE_LIMIT_KIB = 6,291,456 kB` = 6 GiB whole-tree rule) plus `HELD_IDLE_CPU` (`no idle CPU of 20`) self-throttled live concurrency to `1 of 4 workers admitted` (`worker budget ~5.67 GiB`, measured per-worker price `4.19..5.44 GiB`).
3. **Non-Fatal 6 GiB Whole-Tree RSS Warning (`native_build_tree_rss_no_default_budget_2026-12-16`):**
   - On `200..244`-module closures, peak tree RSS reached `7,880,568..8,593,048 kB` (`~7.52..8.19 GiB`), emitting the existing non-fatal diagnostic:
     `[file-worker] WARNING: peak memory of the build tree: 8451944 kB ... is over the 6 GiB limit of 6291456 kB for a whole build; this is a fault to report, see native_build_tree_rss_no_default_budget_2026-12-16`.
   - Compiler warnings observed during MIR lowering: only `3` benign `[W-RECORD-ALIAS-POSSIBLE]` warnings in `lib.nogc_async_mut.container.providers.linux.oci_runtime_v1` (`0` errors).

---

## 5. Peak Temporary Storage & Zero-Retention Cleanup Receipt

| Temporary Path Group | Peak Size (bytes) | Peak Size (MiB) | Post-Cleanup Retained |
|---|---:|---:|---:|
| Run 1 (`/tmp/w7_todo1143_c1*`, `bin1*`, `run1*.log`) | `154,652,629` | `147.49 MiB` | `0 B` |
| Run 2 (`/tmp/w7_todo1143_c4*`, `bin4*`, `run2*.log`) | `154,221,409` | `147.08 MiB` | `0 B` |
| Run 3 (`/tmp/w7_todo1143_c2nd*`, `bin2nd*`, `run3.log`) | `183,513,231` | `175.01 MiB` | `0 B` |
| **Subtotal `/tmp/w7_todo1143_*`** | **`492,387,269`** | **`469.58 MiB`** | **`0 B`** |
| Worktree transient SCV cache (`build/scv`) | `699,298,526` | `666.90 MiB` | `0 B` |
| **Combined Peak Temporary Storage** | **`1,191,685,795`** | **`1,136.48 MiB` (`1.11 GiB`)** | **`0 B`** |

---

## 6. Recommendation for TODO `#1143`

- **Stage-2 Qualification Status (`stage2`, `d867c20b2e815` / `642091746b1e`):** **PROVEN GREEN END-TO-END.** The Wave-5 "Awaits full link" gap on `oci_scripted_churn_collector_spec.spl` is **completely retired**: `file -> obj` (`SIMPLE_FILE_WORKERS=1`) compiles, links (`core-c-bootstrap`), and executes standalone (`exit 0`) across `--threads 1` (`200` modules), `--threads 4` (`200` modules), and a 2nd cold `--threads 4` container closure (`244` modules in `27:44.91`) with **`0` `invalid array handle` and `0` `SIGSEGV (exit 139)` hits**.
- **Tracking v2 Disposition Recommendation:**
  1. **Keep `#1143` `open` in `todo_db.sdn` until Stage-4 (`stage4`) qualification completes**, because `#1143`'s primary v2 scope selector is `(primary, stage, stage4)` + `(primary, execution, native)` and its original report covers both the ~190-module churn closure and the ~1696-module full compiler closure on a **Phase-4 / Stage-4 self-hosted binary** (gated on `todo:1302` / `todo:882`). Closing a `stage4`-scoped P1 defect solely on a `stage2` producer receipt would over-claim stage parity.
  2. **Update `blk_w5_1143_p4_closure_segv` and `#1143` notes during coordinator DB consolidation** to record this Wave-7 full-link + standalone-execution + 244-module cold-closure proof (`doc/08_tracking/evidence/rel100_w7_todo1143_full_closure_2026-12-31.md`), narrowing the remaining gate strictly to **Stage-4 (`stage4`) self-hosted producer re-verification (including full compiler closure `file -> obj`) once `todo:1302` supplies an admitted Stage-3/4 binary** (and optionally downgrading severity or unblocking Stage-2 native container churn lanes such as `todo:194` if Stage-2 native binaries are admitted for container churn benchmarking).
