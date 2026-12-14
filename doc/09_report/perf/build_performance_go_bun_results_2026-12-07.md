# Build Performance Wave Verification & Go / Bun Comparator Results (2026-12-07)

**Branch:** `release/1.0.0` (verified up to `6df1fc4946bd`, plus W0–W5 & prerequisite fix PRs below)
**Workstream:** Build Performance `W0`–`W6` (`BP-W0` through `BP-W6-CARBON-VERIFY`), integrating [3 SCV Issues](3_scv_issues.md), [Making Simple Competitive with Go on Native Builds](../../03_plan/compiler/perf/making_simple_competitive_with_go_native_builds_2026-12-07.md), and the [Carbon Addendum](../../03_plan/compiler/perf/making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07.md).

## 1. Landed PRs & Verification Ledger (All 16 Blocking Push Gates PASS Each)

| Wave / Item | PR | Merge / Tip SHA | Verified Specs & Gates |
|---|---:|---|---|
| `BP-W0` + `3_scv_issues.md` | `#15215` | Merged (`release/1.0.0`) | `direct-env-runtime-guard` PASS, `0` `_spec.spl` in `doc/06_spec`, `16/16` push gates PASS |
| `BP-W4-RUNNER` | `#15222` | Merged (`release/1.0.0`) | `runner_async_pipeline_spec.spl` `7/7`, unit specs `49/49`, Carbon `--check-versions` `16/16` (`simple_common 1.9.0`), `16/16` push gates PASS |
| `BP-W2-PREBUILT` | `#15225` | Merged (`release/1.0.0`) | `build-carbon-libs --selftest` `6/6`, `prebuilt_library_reuse_spec.spl` `4/4`, Carbon `--check-versions` `16/16`, `16/16` push gates PASS |
| `BP-W3-FASTPATH` | `#15227` | Merged (`release/1.0.0`) | `direct_fast_path_and_variants_spec.spl` `7/7`, Carbon `--check-versions` `16/16`, `16/16` push gates PASS |
| `BP-W1-SCV` | `#15228` | Merged (`ade5016cc0d7`) | `scv_incremental_admission_spec.spl` `6/6`, SCV unit specs `28/28`, Carbon `--check-versions` `16/16`, `16/16` push gates PASS |
| `BP-W0B-GO-NATIVE-PLAN` | `#15230` | Merged (`23968e02bde6`) | `9aaf6941e03b`, `direct-env-runtime-guard` PASS, `0` `_spec.spl` in `doc/06_spec`, `16/16` push gates PASS |
| `BP-W4B-COMP-LINK-OPT` | `#15249` | Merged (`0abb02187b2a`) | `4bfc90ab3db1` (`0` new `src/` files): `compiler_linker_profile_opt_spec.spl` `4/4`, `scv_entry_admission_spec.spl` `4/4`, `stdlib_static_archive_spec.spl` `11/11` (6 host/phase-3 pending), `direct_fast_path_and_variants_spec.spl` `7/7`, Carbon `--check-versions` `16/16` (`compiler_codegen 1.2.0`, `compiler_driver 1.6.0`), 4 pre-push lints PASS, `16/16` push gates PASS |
| `BP-W5-BUN-WEB` | `#15260` | Merged (`4a2ca81ce429`) | `141f68ae4b52`: `build_go_bun_matrix_spec.spl` `8/8`, `cross_language_hello_build.py --selftest` `49/49`, `check-shs-host-constructs` `0` regressed, `16/16` push gates PASS |
| Prereq `P3a` Fix (`cache_host_authority_v1.spl`) | `#15291` | Merged (`b2abf45d3d8a`) | Restored `out: [u8]` on `rt_cache_host_pread_receipt_v1` matching `runtime_cache_host_authority_v1.c`; Carbon `16/16` PASS, 4 pre-push lints PASS, `16/16` push gates PASS |
| Windows Pre-Spawn HIR Refusal | `#15578` | Merged (`27d69441e6a7`) | Pre-spawn `WorkerHirSharedExecPinV1` refusal (`refused_before_spawn=true, all_stopped=true`) in `native_build_main.spl` / `worker_hir_owner_v1.spl` + `worker_hir_pre_spawn_refusal_spec.spl`; `16/16` push gates PASS |
| Stage-Pass AOP Zero-Claim Short-Circuit | `#15800` | Merged (`c86c2d7bb64b`) | Short-circuited zero-forward-claim AOP weaving, added `AopMatchDriverStatsV1` in `aop_match_cache_driver_v1.spl`, bumped `compiler_driver` `1.24.0`, `aop_match_cache_driver_stats_spec.spl`; Carbon + `16/16` push gates PASS |
| Frontend Shared-Target Parse CAS Key | `#15813` | Merged (`dd9f35d212de`) | Added `_frontend_shared_target_identity_for_scope_v1` in `frontend.spl` + `frontend_scope_shared_parse_cas_spec.spl`; `16/16` push gates + 105/106 fast-gates (sole failure pre-existing `sffi_vulkan.spl`) PASS |
| Direct-Warm Edited-Build Perf Fix (`v3` Walk+Stat Memo, Archive Memo, Amortized Sweep & `--target`) | `#15832` | Merged (`799853be9ace`) | `f2eeaa835f43`: `native_build_warm_receipt.spl` + `native_build_direct_warm_v1.spl` + specs; 5 static gates + `16/16` push gates PASS; `NARROW_SELFCHECK_PASS` (`bench_warm_after.exe --mode selfcheck`) + §5E Part A/B recheck PASS |

### Slim-Core Ratchet & Clean Environment Audits
- `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`: `default_composition=26 unresolved=0` PASS (`<= 26`). Pre-existing on `release/1.0.0` before W4B: `cli_main=1681 unresolved=1` vs ceiling `1669`; W4B added `0` new `src/` files and zero imports to `cli/main.spl` or `default_composition.spl`.
- Host disk cleanup reclaimed `22.554 GB` directly (`69` merged worktrees, `25` merged branches, `31` old temp dirs), bringing `C:` from critically low headroom up to `53+ GB` free.

---

## 2. Stage 3 Pure-Simple Bootstrap Qualification & Honest Blocker

- **Seed tested:** `simple-stage2-native.exe` (`76,412,928 B`, SHA-256 `AFF0B5D1683BCC8F8DF33AFEF0FD16E65C6B4F099BB07E97843487FE5C1CD623`).
- **Bootstrap build (`622a42a38666`, `--win-config=mingw --threads=6 --non-interactive`):**
  - First attempt with default `--threads=80` (14 workers) failed on pre-existing `cache_host_authority_v1.spl` MIR borrow check (`385db05ee33a`) and a 14-way worker peak AV (`0xC0000005` at `17.84 GB` commit).
  - After landing PR `#15291` (`8d16377cb015`) and bounding to `--threads=6`, **all 6 workers & all 1,685 / 1,685 modules compiled cleanly** (`completed_workers=6 failed_workers=0 failed_modules=0`, measured worker peak commit `11,781,114 KiB`, duration `2h47m56s`).
  - Linked `phase3-a\simple.exe` (`107,082,752 B`, SHA-256 `98940F901442A478791F3EE2B1EAD5FF8BEE0B72BE17CBBD67B31CF9BC7F6DFD`), `Simple v1.0.0-rc.1` (`--version` exit `0`).
  - **Runtime ABI Blocker on `P3a` Smoke Gate (`run_stage3_hello` & `run`):**
    Executing `phase3-a\simple.exe native-build` OR `phase3-a\simple.exe run test/04_smoke/bootstrap_hello_world.spl` fails inside `driver_source_parse_retained.spl:343-435` (`surface_build` / `surface_freeze`):
    ```
    [simple-runtime][error] rejected invalid array handle before dereference; probable compiler/FFI ABI mismatch (value_bits=0x00000211d8c477a1)
    PANIC: bounds_check intrinsic index=0 len=0
    ```
    Root site: `rt_core_as_array_checked` (`src/runtime/runtime_native.c:3833-3865`) fails `rt_core_is_registered_immortal_ptr(a)` on heap-tagged array handles emitted by the older `simple-stage2-native.exe` seed against current `runtime_native.c`.
  - **Honest Status:** Live Stage 3/4 Hello benchmarks, `2x2x2` factorial cells (`F01`–`F08`: `unavailable`, `compiler-packaging-static/shared-unavailable`), Simple `emit-object` / `link-only` replay (`compiler-not-found` / `link-replay-manifest-unavailable`), and live imported-library companion acceptance remain **BLOCKED** until a fresh Stage 2 seed matching current `runtime_native.c` immortal-registry/transient-scope ABI advances `P3a -> P3b -> P4`.
  - Also note Windows `PATH` requirement discovered during verification: `C:\msys64\clang64\bin` (`libLLVM-23.dll` 23.1.3) MUST precede `llvm-mingw-*-ucrt-x86_64\bin` (`libLLVM-23.dll` 23.1.2) to avoid `-1073741511` (`0xC0000139`) DLL shadowing on `simple-stage2-native.exe`.

---

## 3. Observed Live Benchmarks — Simple Baseline vs Go `1.27.4` & Bun `1.4.5`

### 3A. Earlier Live Windows Host Baseline (`simple-stage2-native.exe`, pre-W4B under ~23.8 GB concurrent `simple-stage3-rc75.exe` host load)

| Tool / Workload | Samples | Cold / p50 | p95 | Artifact Bytes | Notes |
|---|---:|---:|---:|---:|---|
| Simple `simple-stage2-native.exe` Hello `SEED_WARMUP` | 1 | `> 13m` timeout | — | none | Hit `[scv] decode progress=5000/46059`, spawned `simple-stage2-native.exe run native_build_worker.spl`, compiled `47` C runtime files (`runtime_glfw.c`). |
| Go `1.27.4` (`go version go1.27.4 windows/amd64`) `GO_SEED_WARMUP` | 1 | `81,560.74 ms` | — | `2,499,072` | Cold `GOCACHE` under heavy concurrent host load. |
| Go `1.27.4` `GO_HELLO1_REPEAT` (existing exe) | 5 | `4,005.37 ms` | `12,553.85 ms` | `2,499,072` | Same loaded window. |
| Go `1.27.4` `GO_HELLO1_FRESH_EXE` (warm cache, removed exe) | 5 | `5,750.56 ms` | `6,275.16 ms` | `2,499,072` | Same loaded window. |
| Go `1.27.4` `GO_HELLO_FRESH` (warm stdlib, modified `main.go`) | 5 | `7,801.54 ms` | `9,686.92 ms` | `2,499,072` | Same loaded window. |
| Bun `1.4.5` `bun run` | 5 | `1,410.84 ms` | `6,374.71 ms` | `144` (src) | Same loaded window. |
| Bun `1.4.5` `bun build` (JS bundle) | 5 | `352.97 ms` | `3,565.27 ms` | `144` | Same loaded window. |
| Bun `1.4.5` `bun build --compile` | 5 | `2,394.93 ms` | `7,066.73 ms` | `115,368,960` | Same loaded window. |

### 3B. Post-W5 `cross_language_hello_build.py --mode w5-matrix` Comparator Runs (2026-12-07, Host Free RAM ~`69.55 / 127.88 GB`)

Executed with `--runs 5 --warmups 1` on both **Windows** (`go version go1.27.4 windows/amd64`, `bun 1.4.5`) and **WSL `ubuntu-p2`** (`go version go1.27.4 linux/amd64`, `bun 1.4.5`, writable `GOTMPDIR`/`TMPDIR`). Simple factorial & replay rows reported `unavailable` because no passing Stage 3/4 binary exists yet.

| Environment | Workload / Peer / Phase | Samples | Cold (ms) | p50 (ms) | p95 (ms) | Peak RSS (KiB) | Artifact Bytes | Inputs |
|---|---|---:|---:|---:|---:|---:|---:|---|
| Windows x64 | Go `1.27.4` isolated `compile` replay | 5 | `987.343` | `1,575.051` | `3,089.419` | `17,488` | `18,114` | `4` inputs (`13,447,734 B`) |
| Windows x64 | Go `1.27.4` isolated `go-link` replay | 5 | `1,742.762` | `271.165` | `1,754.518` | `74,312` | `2,492,928` | `65` inputs (`33,124,982 B`) |
| Windows x64 | Bun `1.4.5` `bun_run_hello` (`run`) | 5 | `90.812` | `82.714` | `1,597.576` | `18,472` | `23` | Hello JS |
| Windows x64 | Bun `1.4.5` `bun_build_bundle` (`compile`) | 3 | `60.044` | `77.372` | `1,524.057` | `13,076` | `34` | Hello JS |
| Windows x64 | Bun `1.4.5` `bun_build_compile` (`compile`) | 3 | `714.815` | `1,678.318` | `1,685.748` | `236,804` | `115,368,960` | Standalone `.exe` |
| Windows x64 | Bun `1.4.5` `bun_compiled_run` (`startup`) | 5 | `6,812.231` | `96.957` | `3,015.704` | `17,320` | `115,368,960` | Verified `hello` |
| Windows x64 | Bun `1.4.5` `web_app_build` (`compile`) | 3 | `90.895` | `90.181` | `90.895` | `13,480` | `693` | Minimal HTTP bundle |
| Windows x64 | Bun `1.4.5` `web_app_first_200` (`startup`) | 5 | `685.039` | `3,073.788` | `8,111.440` | `22,548` | `693` | Verified `http200-ok` |
| Windows x64 | Go `1.27.4` `web_app_build` (`compile`) | 3 | `18,454.516` | `16,673.602` | `18,454.516` | `23,716` | `8,774,144` | Standalone HTTP `.exe` |
| Windows x64 | Go `1.27.4` `web_app_first_200` (`startup`) | 5 | `770.542` | `3,295.364` | `8,753.840` | `9,684` | `8,774,144` | Verified `http200-ok` |
| WSL `ubuntu-p2` | Go `1.27.4` isolated `compile` replay | 5 | `356.044` | `339.939` | `408.564` | `unavailable` | `18,070` | `4` inputs (`13,671,975 B`) |
| WSL `ubuntu-p2` | Go `1.27.4` isolated `go-link` replay | 5 | `1,152.400` | `1,138.343` | `1,159.206` | `unavailable` | `2,342,308` | `60` inputs (`31,095,472 B`) |
| WSL `ubuntu-p2` | Bun `1.4.5` `bun_run_hello` (`run`) | 5 | `315.211` | `335.964` | `395.195` | `unavailable` | `22` | Verified `hello` |
| WSL `ubuntu-p2` | Bun `1.4.5` `bun_build_bundle` (`compile`) | 3 | `224.569` | `225.170` | `259.467` | `unavailable` | `34` | JS bundle |
| WSL `ubuntu-p2` | Bun `1.4.5` `bun_build_compile` (`compile`) | 3 | `7,091.314` | `7,091.314` | `7,133.728` | `unavailable` | `109,209,776` | Standalone ELF |
| WSL `ubuntu-p2` | Bun `1.4.5` `bun_compiled_run` (`startup`) | 5 | `279.236` | `278.849` | `287.016` | `unavailable` | `109,209,776` | Verified `hello` |
| WSL `ubuntu-p2` | Bun `1.4.5` `web_app_build` (`compile`) | 3 | `219.564` | `219.564` | `221.637` | `unavailable` | `693` | Minimal HTTP bundle |
| WSL `ubuntu-p2` | Bun `1.4.5` `web_app_first_200` (`startup`) | 5 | `392.849` | `62.317` | `62.666` | `unavailable` | `693` | Verified `http200-ok` |
| WSL `ubuntu-p2` | Go `1.27.4` `web_app_build` (`compile`) | 3 | `120,467.032` | `26,546.047` | `120,467.032` | `unavailable` | `8,642,685` | Standalone HTTP ELF |
| WSL `ubuntu-p2` | Go `1.27.4` `web_app_first_200` (`startup`) | 5 | `100.617` | `98.069` | `99.305` | `unavailable` | `8,642,685` | Verified `http200-ok` |

---

## 4. Concrete Next Unblock Action for Stage 3 / Sub-500ms Closure

1. **Rebuild/update Stage 2 seed (`simple-stage2-native`)** against current `src/runtime/runtime_native.c` immortal-registry / transient-scope ABI (`7398076e89bb` / `d0bbb79496ed` / `a87d4f604777`) so `rt_core_as_array_checked` recognizes Stage 3 heap handles cleanly in `driver_source_parse_retained.spl:343-435`.
2. **Re-run `--phase=p3 --threads=6` -> Hello gate -> `--phase=p4`** (with `C:\msys64\clang64\bin` ahead of `llvm-mingw` on `PATH`), then execute `cross_language_hello_build.py --mode w5-matrix --simple <stage4_simple> --link-replay-manifest <captured.link-replay.sdn>` and update `cold_application_warm_library_acceptance_20261203.md`.
---

## 5. Windows GNU local bootstrap and native Hello follow-up (2026-12-09)

This is an additional evidence lane, not a replacement for the earlier W0–W6 matrix or the Stage 3 ABI observations above. The Windows host ran actual native executables from immutable, hash-verified compiler handoffs. All values below are measured on that host; comparisons across different rows/experiments are not controlled speedups. No release tag or publication is implied.

### 5A. Local compiler lineage and bootstrap resource evidence

| Handoff | Exact source revision | Compiler SHA-256 | Executable bytes | Elapsed / peak process-tree RSS | Native gate |
|---|---|---|---:|---|---|
| RC76 P1 predecessor | `7f9f9bc1d5a4fffc69c61d0f775f72b6f231f214` (released RC76 GNU P1) | `63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234` | 106,403,840 | Released predecessor; no matched build measurement | Hash verified, native Hello executed |
| Local P2 (2026-12-08) | `6e4a8c1b387aebfdd9e78d65e7d07716ecba6762` | `c24c635d642f673e6c9ec19f9999e9f5921b03a210a3526260b4b94460bf7957` | 67,656,192 | ~11h29m (log/receipt timestamps); 19,144,888 KiB | `PHASE=2`, 1,892 MIR PASS, `phase-ladder-2-ok`, exit 0, quiescent |
| Corrected sibling P2 (2026-12-09) | `8c263e3bf45246f6cdd74bcd4d5a628aa6a9137a` | `4aaa860e5d59895f1acd0427bb22c7f981d1e237aee6f35f085112788c3ffea9` | 62,123,520 | 8h36m; 17,552,008 KiB | `PHASE=2`, 1,689 MIR PASS, `phase-ladder-2-ok`, exit 0, quiescent |

Both P2 builds requested two threads with the enforced 24 GiB process-tree cap; the final successful sibling attempt admitted one worker. Composition, source revision, cache history and worker scheduling differ, so the elapsed/RSS values are operational observations, not a controlled bootstrap speedup. P2 is a local unsigned compiler handoff; CLI/test/build-runner essentials were explicitly not built below phase 3.

The sibling's explicit seven-module native worker qualification did **not** pass: the parent admitted seven physical sources, two parse shards passed, and the file-owner/unit authority records were admitted, but six legitimate logical aliases produced `post-mir-source-ambiguous` before HIR/MIR claims. The functional fallback is merged in #15583. A sibling rebuild carrying exactly that repair (`d9cfef023307da09fc90628b2b69fe8c00a7822d`) remains in progress as of this report. No GNU P3/P4 handoff has been admitted in this lane. The earlier P2's P3 attempts exposed an inherited SCV generation mismatch, an enforced serial RSS-cap stop, and Windows V4 HIR process-observation `ENOTSUP`. These are distinct from the historical ABI failure in §2. Full native SPipe/core qualification and MSVC progression remain pending.

### 5B. Matched native Hello build measurements (Windows, milliseconds)

Each experiment uses private caches, two configured build threads, fresh cold outputs, five interleaved absent-output warm trials, and an edited-source output check. Every listed executable ran successfully. The host was concurrently building bootstrap work; timings are exploratory loaded-host medians, not idle-host release NFR certification. Simple exact-final-artifact restores and Go cached compile/link are different work classes.

| Matched experiment | Condition | Baseline | Candidate/comparator | Observed result |
|---|---|---:|---:|---|
| RC76 P1 / Go 1.27.4 (Dec 8) | Cold | Simple 54,155.4 | Go 16,208.1 | Simple slower |
| | Unchanged warm median | Simple 384.1 | Go 392.8 | Simple 5/5 exact artifact restores; Go cached compile/link |
| | Edited | Simple 3,514.8 | Go 458.9 | Simple slower |
| RC76 P1 / local P2 (Dec 8) | Cold | 49,421.6 | 18,651.5 | P2 2.65× faster |
| | Unchanged warm median | 395.5 | 628.5 | P1 exact restore, P2 rebuild |
| | Edited | 3,299.7 | 688.5 | P2 4.79× faster |
| Old P2 / sibling P2, explicit bootstrap/file-pool flags (Dec 9) | Cold | 18,668.0 | 18,341.2 | Similar |
| | Unchanged warm median | 551.4 | 332.0 | New 5/5 exact restores, worker skipped |
| | Edited | 621.2 | 2,228.3 | New one-module job takes explicit coordinator/file-pool path |
| Old P2 / sibling P2, ordinary application (Dec 9) | Cold | 17,247.7 | 14,395.9 | New 16.5% faster |
| | Unchanged warm median | 544.3 | **323.1** | New 5/5 exact direct restores, byte-identical to cold |
| | Edited | 646.3 | 1,060.7 | Regression; changed-source target not met |

The ordinary variant omits explicit `SIMPLE_BOOTSTRAP=1` / `SIMPLE_FILE_WORKERS=1`; do not conflate its edited latency with the forced bootstrap-pool variant. The new direct restore log is `[native-build-warm] exact final artifact restored; direct compile skipped`; the original timing harness recognized only the worker-skipped marker. The preserved correction sidecar verifies all five direct log markers and SHA equality with the cold executable (`a916509e25134918c07469eb69e518fd3fd15cee92f2487f00d9e12c3322d70f`). This is real unchanged-output restore below 500 ms, **not** changed-source or cold-application/warm-library acceptance.

### 5C. Memory, output size and cache storage

The following RSS values come from a separate enforced-watchdog experiment on the same P1/local-P2 pairing (not the wall-time trials above); all six builds completed quiescently with correct output.

| Hello condition | RC76 P1 peak RSS (KiB) | Local P2 peak RSS (KiB) | Interpretation |
|---|---:|---:|---|
| Cold | 1,077,080 | 964,872 | 10.4% lower |
| Unchanged warm | 31,704 | 99,756 | P1 exact restore versus P2 rebuild; not equal work |
| Edited | 137,324 | 74,196 | 46.0% lower |

| Storage observation | Baseline bytes | Comparator bytes | Scope |
|---|---:|---:|---|
| RC76 P1 / Go Hello executable | 92,672 | 2,494,976 | Actual linked executables |
| RC76 P1 / Go selected logical cache | 15,925,553 | 33,540,134 | Private selected cache directories; not full toolchain/install size |
| Old / sibling P2 Hello executable | 92,672 | 91,136 | Actual linked executables |
| Old / sibling P2 retained logical cache | 15,679,328 | 8,009,152 | Explicit-bootstrap experiment; cache + storage + SCV + runtime, excludes logs/output; ~49% lower, primarily runtime bundle storage |

No matched sibling-P2 RSS or Go RSS was collected in the wall-time trials in §5B. In a separate earlier Go monitor, cold/warm peak tree RSS was 286,600/103,660 KiB; do not compare that as a matched memory result.

### 5D. Remaining performance acceptance and trace evidence

Five additional equal-size, previously unseen edits (ordinary application, warm caches, concurrent load, all executed output checks) reproduced the edited-build regression: old P2 median 1,125.0 ms, sibling P2 median 1,614.8 ms. One separately traced diagnostic edit yielded old/new wall time 862.6/1,048.5 ms. Compile-start-to-link-done was 537/520 ms; time outside that interval was 325.6/528.5 ms. The residual combines preparation and publication/cleanup, and cannot be attributed exclusively to retention or digest I/O. Merged #15648 adds opt-in direct lifecycle and receipt-finish spans; measure a rebuilt producer with trace on for attribution and trace off for headline timing.

- **PASS (narrow):** unchanged native Hello exact-artifact restore median below 500 ms; actual byte parity/output and exit verified.
- **Not met:** edited-source ordinary build <=500 ms, and cold-application/warm-imported-library companion `STORE`/`HIT` plus invalidation; unchanged executable restore proves neither.
- **Pending:** named module-cache reuse across distinct admitted generations with authenticated alias mapping, relevant edited-module miss and clean-build byte parity (#15647 draft); successful native parallel worker, lease-retirement and SPipe/core gates; P3/P4 Hello and full tool qualification. No Bun or new factorial/link-only result was measured in this follow-up.

Evidence root on the measurement host: `C:/dev/simple-bootstrap-evidence-20261207/` (retained local receipts, not repository-bundled artifacts). Exact receipts:

- `local-phase2-qualified-20261208/`, `sibling-p2-qualified-20261209/provenance.sdn` and `SHA256SUMS` (handoffs, Hello, watchdog and ledgers).
- `perf-20261208/results/measure.sdn`, `perf-p2-20261208/results/measure.sdn`, `memory-p2-20261208/{p1,p2}/evidence/{cold,warm,edited}.env`.
- `perf-sibling-p2-20261209/results/measure.sdn`, `perf-sibling-ordinary-20261209/results/measure.sdn`, `direct-warm-marker-correction.sdn`, `edited-profile/receipt.sdn` and diagnostic trace logs (the latter two under the ordinary experiment).
- `sibling-p2-route-20261209/cold.log` and `cold.env`, `local-p3-20261208/step.log`, `step-warm.log`, `step-clean.log`, and `campaign.sdn` for route failures, storage counts and lineage.

---

### 5E. Windows Phase 2 Edited-Build Slowdown Recheck, Root-Cause Attribution & Fix Verification (2026-12-09)

#### 1. Original Experiment Audit & Commit Ancestry

- **Local evidence root check:** `C:/dev/simple-bootstrap-evidence-20261207/` and the exact P2 compiler binaries (`6e4a8c1b387a` SHA `c24c635d...` and `8c263e3bf452` SHA `4aaa860e...`) are absent from this measurement host (`original_evidence_root_exists: false`), confirming those local receipts reside on the sibling Windows GNU measurement host.
- **Git commit ancestry (`git merge-base 6e4a8c1b387a 8c263e3bf452 = 6e4a8c1b387a`):** `B` (`8c263e3bf452`) is `747` commits ahead of `A` (`6e4a8c1b387a`) and sits on a divergent branch (`+8 / -516` commits vs `cc39912878de`). Two commits on `B` explain the two regressions reported in §5B / §5D:
  1. **Ordinary small-entry edited-build regression (`646.3 -> 1,060.7 ms`, outside compile+link `325.6 -> 528.5 ms`):** Commit `6dfe18d69a53` (cherry-pick of `36a4218b609e`, *"perf: restore final artifact cache on direct native CLI builds"*) routed small-entry `native-build` requests in `src/app/cli/_CliMain/main_and_help.spl` through `run_native_build_direct_warm_v1`. Unchanged builds hit `native_build_warm_try_early_restore_v1` (`323.1 ms`), whereas every edited build paid pre-compile warm lookup miss + post-link `native_build_warm_receipt_finish`. Because `B` lacked `cc39912878de` (`-516` commits on `release/1.0.0`), `B` also lacked `_warm_measure_compiler_with_memo_v1` and RAM `_warm_rt_walk_memo_try_v1`, re-hashing its compiler binary and walking `src/runtime/**` repeatedly on every edit.
  2. **Explicit `SIMPLE_BOOTSTRAP=1 SIMPLE_FILE_WORKERS=1` 1-edit slowdown (`621.2 -> 2,228.3 ms`):** Commit `7d7f2a5b769c` (*"fix: restore authenticated per-file bootstrap pool in unified CLI"*, present on `B` and not merged to `release/1.0.0`) routed 1-module builds with explicit file-pool flags through coordinator + file-worker pool spawn.

#### 2. Live `release/1.0.0` Direct-Warm Bugs Fixed in PR `#15832` (`799853be9ace`, tip `f2eeaa835f43`)

Even on `release/1.0.0` (which already had `cc39912878de`), profiling `src/app/cli/native_build_warm_receipt.spl` against the real `87`-directory / `849`-file (`13.8 MB`) `src/runtime/` tree exposed four edited-build bottlenecks:

1. **Per-process runtime walk miss (`_warm_rt_walk_memo_try_v1` RAM-only) & project-local-only stat cache:** Every fresh CLI invocation walked all `87` directories of `src/runtime/` twice (prepare + miss finish), and any new `--cache-dir` missed project-local `rt-src-stat-*.v1` and re-hashed all `849` files (`13.8 MB`) from disk. **Fix:** Added sealed `simple-warm-rt-walk-stat-v3` (`{machine_cache_root}/warm-rt-walk-v3/` + `{warm_root}` fallback) and `warm-rt-src-stat-v2` validation. Crucially, `src/runtime/test/runtime_timestamp_calendar_oracle.c` (`344` files under `src/runtime/test/`) is `#include`d by `src/runtime/runtime_timestamp.c:66`, so `src/runtime/test/**` is **not** excluded; all `87` dir mtimes and `849` `(size, mtime)` pairs are verified fail-closed (with 3s racy window).
2. **External link-input re-hashing (`libsimple_rt.a` / backend plugins):** `_warm_rows_for_paths` re-hashed settled external archives from disk on every edited build. **Fix:** `_warm_settled_link_input_sha256_v1` caches `>= 64 KiB` settled (`age >= 3s`) external runtime/plugin inputs in RAM + sealed `{machine_cache_root}/warm-link-input-stat-v1/`, while continuing to hash per-project `build_cache.sdn`, `.o`, and `.capsule-receipt` every build.
3. **Every-edit `disk_bound_enforce` directory walk & shell fallback order:** **Fix:** `_warm_enforce_disk_bound_v1` amortizes full sweeps via `<cache-dir>/.warm-artifact-v2-bound-hint-v1` (sweep every `32` writes, `600 s`, or `>= 75%` of the default `4 GiB` cap; bypassed when `cap <= 64 MiB` or `SIMPLE_WARM_CACHE_ALWAYS_SWEEP=1`), and `_warm_file_sha256_fast_v1` tries in-process `file_hash_sha256_or_empty` before `file_hash_sha256_or_shell`.
4. **`--target` direct-warm routing (`native_build_direct_warm_v1.spl`):** Added `--target` to `native_build_direct_warm_args_allowed_v1` + unit assertions (`test/01_unit/app/cli/native_build_direct_warm_route_spec.spl`).

#### 3. Paired Windows Verification & Attribution Experiment (`seed = 20261209`)

- **Host environment:** Microsoft Windows 11 Pro `10.0.26100` (build `26100`), `Intel(R) Xeon(R) CPU E5-2673 v4 @ 2.30GHz` (`40` logical CPUs), `130,951.4 MiB` RAM (`68,581.1–68,685.6 MiB` free), High Performance power plan, `--threads 2`, `PRNG seed = 20261209`, idle host CPU `1.5%` (Part A) / `3.5%` (Part B) with `SetThreadExecutionState` active.
- **Binaries & SHA-256:**
  - Compiler `simple-stage3a.exe`: `eeefaf8c802df82d2803c69cd375f634645de098b7c157d78c6c718e321c2172` (built 2026-12-08 16:30, pre-`6dfe18d69a53` direct compile, `SIMPLE_RUNTIME_C_PROFILE=full`, `core-c-bootstrap`, LLVM GNU).
  - Pre-fix warm lifecycle binary `bench_warm_before.exe` (`470,528 B`, `core-c-bootstrap` native, compiled by `simple-stage3a.exe`): `21df6897040fbb1a9d5ac87c1dcd688a95b8b6dc12deb3611f4a33ee485bf47e`.
  - Post-fix warm lifecycle binary `bench_warm_after.exe` (`470,528 B`, `core-c-bootstrap` native, compiled by `simple-stage3a.exe`): `93f7b6cc4b47749c626b93f5d86dd365d06a406bde4919d2f114874e37ec24d9` (`--mode selfcheck` -> `NARROW_SELFCHECK_PASS`).
- **Part B — Matched Before-Fix vs After-Fix Warm-Receipt Lifecycle vs Real `849`-File / `87`-Dir `src/runtime` & `107 MB` Producer (`scratch/win-recheck-20261209/part_b_results.json`):**

| Condition (all pairs randomized & balanced; 10,000-resample hierarchical paired bootstrap) | Pairs (Sess × N) | Before Median (ms) | After Median (ms) | Paired Diff `After − Before` (ms) | 95% CI Diff (ms) | Ratio `After / Before` | 95% CI Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| Idle same-cache 1-edit lifecycle | `6 × 10 = 60` | `471.425` (`p95 547.694`) | `258.387` (`p95 337.046`) | **`-198.611`** | `[-220.428, -188.211]` | **`0.5671`** | `[0.5319, 0.5831]` |
| Idle fresh `--cache-dir` warm machine | `6 × 5 = 30` | `1,338.124` (`p95 1,798.297`) | `281.190` (`p95 364.663`) | **`-1,054.246`** | `[-1,071.258, -948.581]` | **`0.2114`** | `[0.2017, 0.2309]` |
| Same-binary `A/A` noise control (`before` vs `before`) | `2 × 10 = 20` | `475.274` | `452.376` | `-27.759` | `[-35.776, -6.981]` | `0.9408` | `[0.9257, 0.9850]` |
| Loaded same-cache (`2` SHA-256 workers) | `2 × 10 = 20` | `473.036` | `260.545` | **`-206.297`** | `[-215.456, -181.978]` | **`0.5592`** | `[0.5392, 0.5900]` |
| Sequential `15`-edit series without cache reset | `4 × 15 = 60` | `475.127` | `258.866` | **`-206.525`** | `[-222.305, -198.881]` | **`0.5583`** | `[0.5325, 0.5771]` |
| Unchanged absent-output exact restore | `1 × 10 = 10` | `362.260` | **`166.202`** | **`-196.058`** | `[-202.471, -168.881]` | **`0.4605`** | `[0.4412, 0.5375]` |

  - Per-session idle medians (`s0..s5` Before -> After, paired diff): `474.95 -> 280.51 (-182.16)`, `469.82 -> 256.52 (-195.50)`, `477.06 -> 259.15 (-228.07)`, `468.99 -> 257.65 (-200.28)`, `473.06 -> 257.23 (-205.07)`, `470.20 -> 258.21 (-204.96) ms`. Sequential positions `2..15` stayed steady (`After 251.2–298.6 ms` vs `Before 458.2–492.2 ms`; position `1` had one cold-page outlier `After 913.2 ms`, paired diff `-184.1 ms`). Peak process working set (`GetProcessMemoryInfo`): `10,384 KiB` (`10.1 MiB`, Before) -> `6,860 KiB` (`6.7 MiB`, After).
  - **Same-trial PR `#15648` phase span attribution (`5` traced edited pairs; `SIMPLE_BUILD_TRACE=1`, trace overhead `+6.0 ms` Before / `-7.3 ms` After):**

| Phase (`coordinator:span` median, ms) | Before (`runtime_scans=1, input_hashes=4`) | After (`runtime_scans=0, input_hashes=3`) | Paired Diff (`After − Before`) |
|---|---:|---:|---:|
| `direct_warm_lookup_restore` | `299.0` | `95.0` | **`-205.0`** |
| `warm_finish_runtime_validate` | `68.0` | `67.0` | `-2.0` |
| `warm_finish_source_validate` | `0.0` | `0.0` | `+0.0` |
| `warm_finish_input_validate` | `22.0` | `9.0` | **`-13.0`** |
| `warm_finish_artifact_copy_verify` | `33.0` | `32.0` | `+0.0` |
| `warm_finish_receipt_write` | `4.0` | `4.0` | `+0.0` |
| `warm_finish_disk_bound` | `14.0` | `8.0` | **`-6.0`** |
| Total traced wall time | `477.391` | `251.063` | `-226.328` |

- **Part A — End-to-End Windows GNU Hello Paired Experiment (`simple-stage3a.exe` direct `Arm A` vs pre-fix wrapper `Arm B_before` vs post-fix wrapper `Arm B_after`, all edited executables executed & verified outside timer):**
  - Cold baseline (`Arm A`): `54,245.134 ms`, Peak RSS `841,812 KiB` (`822.1 MiB`), artifact SHA-256 `6deb6c0e7977749c9fe02dead9dadadb35020e52c02cce9262a5c950cec6056b`.

| Comparison (`Arm X` vs `Arm Y`) | Pairs | Median `X` (ms) | Median `Y` (ms) | Paired Diff `Y − X` (ms) | 95% CI Diff (ms) | Ratio `Y / X` | 95% CI Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| Idle 1-edit `B_before` vs `A` (`6 × 4`) | `24` | `4,072.801` | `4,969.730` | **`+1,410.553`** | `[+560.520, +3,593.669]` | **`1.3564`** | `[1.1611, 1.9315]` |
| Idle 1-edit `B_after` vs `B_before` (`6 × 4`) | `24` | `4,969.730` | `4,729.112` | **`-327.781`** | `[-2,003.501, -121.752]` | **`0.9402`** | `[0.6385, 0.9732]` |
| Idle 1-edit `B_after` vs `A` (`6 × 4`) | `24` | `4,072.801` | `4,729.112` | `+1,609.232` | `[+438.539, +1,975.814]` | `1.3680` | `[1.1353, 1.6356]` |
| `A/A` control (`1 × 6`, `A` vs `A`) | `6` | `4,679.601` | `4,522.294` | `+94.234` | `[-10,804.921, +2,970.347]` | `1.0494` | `[0.3156, 1.7624]` |
| Sequential `5`-edit `B_after` vs `B_before` (`3 × 5`) | `15` | `4,984.650` | `5,536.612` | `+687.863` | `[-379.133, +1,270.524]` | `1.1297` | `[0.9214, 1.3795]` |
| Loaded `B_after` vs `B_before` (`2 × 4`) | `8` | `13,960.569` | `15,331.855` | `+2,236.687` | `[-11,546.274, +9,745.604]` | `1.1396` | `[0.4552, 2.3651]` |
| Unchanged restore `B_before` / `B_after` vs `A` (`10`) | `10` | `548.098` (`B_bef`) | `829.103` (`B_aft`, 2 AV spikes; `warm_setup 229.253`) | `-210.450` | `[-274.054, +305.298]` | `0.7195` | `[0.5441, 1.6422]` |

  - Note on Part A `B_after - A`: Edited `Arm A` (`simple-stage3a.exe`, Peak RSS median `42,632 KiB`, max `43,076 KiB`) skips warm receipt setup/finish and avoids the external `bench_warm_after.exe -> cmd.exe -> simple-stage3a.exe` wrapper spawn used in Part A (`10/10` exact byte-identical `6deb6c0e...` unchanged restores on `B_before` and `B_after` vs `4,902.825 ms` `0/10` rebuilds on `Arm A`, `B_after` wrapper max RSS `6,688 KiB`).

#### 4. Updated Verdicts (2026-12-09)

- **Edited-build slowdown reproducibility (`±50 ms` & `±10%` thresholds):** **CONFIRMED (Material Regression Reproduced & Fixed in `#15832`).** Pre-fix direct-warm edited builds added statistically significant outside-compile latency (`+1,410.553 ms` end-to-end with external wrapper in Part A, 95% CI `[+560.520, +3,593.669] ms`; `471.425 ms` same-cache and `1,338.124 ms` fresh-`--cache-dir` warm-lifecycle cost in Part B). PR `#15832` reduced warm-lifecycle overhead to `258.387 ms` (`-198.611 ms` / `0.5671×` same-cache, `-1,054.246 ms` / `0.2114×` fresh `--cache-dir`) and cut end-to-end wrapped edited builds by `-327.781 ms` (`95% CI [-2,003.501, -121.752] ms`).
- **Unchanged direct restore (`< 500 ms` NFR):** **PASS (Preserved & Improved).** Part B unchanged restore dropped from `362.260 ms` to **`166.202 ms`** (`95% CI [-202.471, -168.881] ms`, `0.4605×`), with `10/10` byte-identical output verification.
- **Standalone edited-build NFR (`<= 500 ms`):** **NOT MET.** Direct `simple-stage3a.exe` Hello compile+codegen+link alone takes `4,072.801 ms` (`Arm A` median), remaining the primary bottleneck once direct-warm lifecycle overhead is removed.
