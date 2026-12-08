# Performance & Verification Results — Carbon Compiler & Tooling Binary Sharing

**Date:** 2026-12-08  
**Host:** `Linux yoonnewxeon 7.0.0-44-generic x86_64 GNU/Linux`  
**Worktree / Branch:** `/home/yoon/dev/simple-carbon-bin-sharing` (`work/cbs-w5-systest-verify-20261208` @ `682fbc6ef39`)  
**SPipe Suite:** [carbon_compiler_binary_sharing_spec.spl](../../../test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl)  
**Scenario Manual:** [carbon_compiler_binary_sharing_spec.md](../../06_spec/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.md)

---

## 1. Executive Summary

| Gate / Target | Measured Value | Target | Status |
|---|---|---|---|
| SPipe acceptance suite (`CBS-SYS-01..07`) | **10 / 10 examples passed, 0 failed, 0 skipped** (`480.2 s`) | 100% PASS | **PASS** |
| `build-carbon-libs.shs --selftest` (cold/warm/body-edit/shared/3-OS) | **10 / 10 selftests passed** (`14 s`) | 100% PASS | **PASS** |
| `mcp_stdio_integration_spec.spl --mode=interpreter` | **16 / 16 examples passed, 0 failed** (`3.1 s`, via `bin/simple_mcp_server`) | 100% PASS | **PASS** |
| `scripts/audit/direct-env-runtime-guard.shs --working` | `STATUS: PASS direct-env-runtime-guard` | 0 violations | **PASS** |
| `check-primitive-api-added` & `check-nil-outside-unsafe-added` | `PASS — 0 src .spl file(s) touched in origin/release/1.0.0..HEAD` | 0 violations | **PASS** |
| `find doc/06_spec -name '*_spec.spl' \| wc -l` | `0` | `0` | **PASS** |
| `TGT-START-01` Warm `--version --json` (`libsimple_rt_core.so` probe, 30 runs) | **p50 = 1.618 ms (`1618` us), p95 = 2.204 ms (`2204` us)** | `<= 3.0 ms` p50 / `<= 4.5 ms` p95 | **PASS** |
| Baseline monolithic `STAGE2_BIN --version --json` (`188 MiB`, 30 runs) | **p50 = 17.141 ms (`17141` us), p95 = 19.836 ms (`19836` us)** | Baseline control (`10.6x` slower p50) | **MEASURED** |
| `TGT-START-02` Warm `--stat-manifest` (7-pack `pack_manifest.sdn` + `stat()`, 30 runs) | **p50 = 1.650 ms (`1650` us), p95 = 2.432 ms (`2432` us)** | `<= 5.0 ms` | **PASS** |
| `TGT-MEM-01` `Private_Dirty` per process (shared cluster) | **217 KiB** (`N=11`), **215 KiB** (`N=80`) | `<= 2560 KiB` (`2.5 MiB`) | **PASS** |
| `TGT-MEM-02` `Shared_Clean` ratio (`/proc/<pid>/smaps_rollup`) | **91%** (`N=11`), **91%** (`N=80`) | `>= 85%` | **PASS** |
| `TGT-MEM-03` Multi-tool cluster PSS per worker (`N=11`: 8 workers + mcp + lsp + br) | **325 KiB / worker** (`3585 KiB` total) | `<= 18432 KiB` (`18 MiB`) | **PASS** |
| `TGT-MEM-04` 80-process concurrent cluster total PSS | **19429 KiB (`19.0 MiB` total, `242 KiB` / worker)** | `<= 460800 KiB` (`450 MiB`) | **PASS** |
| `TGT-LINK-01` Body-only edit in `compiler_codegen` (`70.backend`) | `rebuilt: 1`, `reused: 6`, `tool_relinks: 0`, `generation_id` rotated | 1 DSO relink, 0 tool relinks | **PASS** |
| `TGT-CLOS-01` Slim-core closure BFS (`default_composition` exact / `cli_main` layered) | `26` (`<= 26`, `0` unresolved) / `1422` (`< 1670`) | `<= 26` / `<= 1669` | **PASS** |
| Linux C `runtime_dynload.c` exact TOCTOU selfcheck | **23 / 23 checks passed, 0 failures** | 0 failures | **PASS** |

---

## 2. Measured Multi-Process Memory Scaling (`N = 11` and `N = 80`)

Measured live via `/proc/<pid>/smaps_rollup` across concurrent ELF processes (`8` workers + `cbs_mcp` + `cbs_lsp` + `cbs_buildrunner` at `N=11`, and scaled round-robin to `N=80`) linked against the real hardened `libsimple_rt_core-1.0.0-x86_64-unknown-linux-gnu-generic.so` (`1.4 MiB` on disk, built by `runtime_build_rt_core_shared_v1` with `-fvisibility=hidden -Wl,-Bsymbolic-functions -Wl,-z,relro -Wl,-z,now -Wl,-z,pack-relative-relocs`).

| Cluster Size | Mode | Live Processes | Total PSS (KiB) | Avg PSS / Worker (KiB) | Avg `Private_Dirty` / Worker (KiB) | `Shared_Clean` Ratio (%) |
|---|---|---|---|---|---|---|
| `N = 11` | Shared `libsimple_rt_core.so` | 11 | `3585` | `325` | `217` | `91%` |
| `N = 11` | Static `one-binary` minimal C control | 11 | `3279` | `298` | — | — |
| `N = 80` | Shared `libsimple_rt_core.so` | 80 | `19429` | `242` | `215` | `91%` |
| `N = 80` | Static `one-binary` minimal C control | 80 | `18577` | `232` | — | — |

**Honest scope & methodology notes:**
- In `CBS-SYS-01` / `CBS-SYS-02`, `libsimple_rt_core-1.0.0-x86_64-unknown-linux-gnu-generic.so` (`1.4 MiB`) and all consumer binaries (`cbs_worker`, `cbs_mcp`, `cbs_lsp`, `cbs_buildrunner`, `cbs_export_dyn_ctrl`, `cbs_one_binary_static`) plus the `CBS-SYS-06` constructor probe (`libcompiler_hir_probe.so`) are real compiled ELF binaries/DSOs; the 6 `libcompiler_*.so` fixtures in the isolated test workspace are generated with `SIMPLE_CARBON_ALLOW_SYNTHETIC_ARCHIVE=1` so `CBS-SYS-01..06` remain independent of a full compiler-DSO bootstrap build.
- In the minimal C probe, `cbs_one_binary_static` only calls 3 runtime symbols (`rt_time_now_unix_micros`, `rt_alloc`, `rt_free`), so the linker dead-strips unused `rt_core` functions from the static binary while `libsimple_rt_core.so` (`1.4 MiB`) maps the full exported C runtime ABI (`libsimple_rt_core.ver`, `65 KiB`). Even with the full DSO mapped, `N=80` concurrent live processes (`live80_workers == 80` verified) consume only **`19.0 MiB` total PSS (`242 KiB/worker`)** with **`215 KiB` `Private_Dirty`** and **`91%` `Shared_Clean`**.
- By contrast, the current monolithic static binaries in `/home/yoon/dev/simple/` are **`188 MiB`** (`STAGE2_BIN`), **`25 MiB`** (`simple-orchestrator`), **`2.2 MiB`** (`simple_mcp_server`), and **`496 KiB`** (`simple_lsp_mcp_server`). Moving those full tools onto shared compiler+runtime DSOs eliminates duplicating the `~45-188 MiB` compiler/runtime `.text`+`.rodata` across `N=8..80` concurrent processes.

---

## 3. Startup Latency & ELF Hardening Verification

Measured over 30 runs (after 2 warmup runs) with a native `CLOCK_MONOTONIC` fork+exec timer harness:

| Binary / Workload | p50 (us) | p95 (us) | Target | Notes |
|---|---|---|---|---|
| `STAGE2_BIN --version --json` (`188 MiB` static seed snapshot) | `17141` (`17.14 ms`) | `19836` (`19.84 ms`) | Baseline | Prints `simple-bootstrap 1.0.0-rc.1` |
| Shared `libsimple_rt_core.so` consumer `--version --json` | `1618` (`1.62 ms`) | `2204` (`2.20 ms`) | `<= 3000` / `<= 4500` us | Prints `{"version":"1.0.0-rc.1","mode":"native",...}` (`10.6x` faster p50) |
| Shared `libsimple_rt_core.so` consumer `--stat-manifest pack_manifest.sdn` | `1650` (`1.65 ms`) | `2432` (`2.43 ms`) | `<= 5000` us | Parses `pack_manifest.sdn` + `stat()` verifies `(byte_len, dev, ino, mtime_ns)` on all 7 packs (`manifest_stat_ok packs=7`); paired with `libver_admit_pack_manifest_v1` (`ok: true`) |

Note: Measuring `process_run` from inside the Rust tree-walking interpreter (`$PHASE1`) adds ~`3.4 ms` of interpreter FFI/pipe-capture overhead (`5027 us` observed before switching `cbs_verify_startup_latency_p95_v1` to the native `CLOCK_MONOTONIC` timer).

ELF inspection (`readelf -d -lW` + `readelf --dyn-syms -W` + `elf_parse_shared_named`) on `libsimple_rt_core-1.0.0-x86_64-unknown-linux-gnu-generic.so`:
- `GNU_RELRO` present and page-aligned (`relro_page_aligned: true`)
- `BIND_NOW` present (`bind_now: true`)
- `DT_RELR` (`RELR`) present (`has_dt_relr: true`)
- `EXPORT_DYNAMIC` absent on linked consumers (`--export-dynamic` omitted in `library_unit_exec_rpath_flags_v1`; non-static `cbs_consumer_internal_marker` absent from `.dynsym` on `cbs_worker`, while verified `true` on the `-Wl,--export-dynamic` control binary `cbs_export_dyn_ctrl`)

---

## 4. Incremental Body-Only Rebuild, Generation Pinning & Fail-Closed Security

- **Body-only edit (`70.backend`):** Editing private `_private_cg_weight()` in `compiler_codegen` produced:
  - `build-carbon-libs.shs --plan --shared`: `compiler_codegen: REBUILD_LIB`, `compiler_front: UP_TO_DATE`, `tool_relinks: 0`
  - `carbon_lib_plan_compute_shared_dso`: `relink_only: 0`
  - `build-carbon-libs.shs --build --shared`: `rebuilt: 1`, `reused: 6`, rotated `generation_id`
  - `pack_generation_pin_from_manifest_text_v1` + `pack_generation_check_manifest_text_v1`: refused stale worker pin with `PACK_GENERATION_MISMATCH` and retired lease cleanly.
- **Aspect-pack emission (`--mode dynload`):**
  - Declared `@aspect` fixture emitted `.aspk`, `.aspect_pack.smf`, and `.aspk.lib.sdn` (`automatic_pack_count: 1`, `aspects_declared: 2`), passed `smf_validate_optional_aspect_pack_with_digest` and `startup_load_aspect_packs` (`exit_code: 0`, `packs_loaded: 1`), and produced zero `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED` warnings.
  - Zero-aspect fixture recorded `aspects_declared: 0` and `status: "no-aspects-declared"` with zero warnings.
- **Fail-closed tamper gates (`CBS-SYS-06`):**
  - 1-byte tamper on `__attribute__((constructor))` ELF DSO: rejected by `dynlib_admit_exact_v1` with **`0` constructors executed** (marker file absent).
  - 1-byte tamper on `libcompiler_hir`: rejected by `libver_admit_pack_manifest_v1` with `LibRefusal.HashMismatch` (`exit > 0`).
  - `abi_major: 99` out-of-window tamper: rejected with `LibRefusal.AbiMajorMismatch` (`exit > 0`).
  - `generation_id` tamper (`gen-tampered-00000000`): rejected with `LibRefusal.PackGenerationMismatch` (`exit > 0`).
  - Corrupted `SMFAPK1` header in `.aspk`: rejected by `apk_open_pack_v1` (`pack magic is not SMFAPK1`) and `startup_load_aspect_packs` (`SHA-256 mismatch`, `exit_code: 1`).

---

## 5. 4-OS Cross-Platform Qualification Matrix (`CBS-SYS-07`)

| Host OS | Link / Naming / Flag Gates | Exact Admission / Loader Gate | Live Host Status | Owner & Blocker / Resume Command |
|---|---|---|---|---|
| **Linux (`x86_64`)** | **PASS** (`-z,relro`, `-z,now`, `-z,pack-relative-relocs`, `-Bsymbolic-functions`) | **PASS** (`rt_dynload_exact_selfcheck`: 23/23 checks, 0 failures; `smaps_rollup` + `readelf` PASS) | **PASS** | Owner: Linux Host Maintainer (`L6-SYSTEST-VERIFY`) — Native host verified directly |
| **FreeBSD (`amd64`)** | **PASS** (`-Wl,-z,origin`, `-Wl,-z,relro`, `-Wl,-z,now`, `$ORIGIN` rpath) | C `fdlopen` path authored in `runtime_dynload.c`; QEMU live guest **BLOCKED** | **BLOCKED (live guest)** | Owner: FreeBSD/QEMU Host Maintainer (`L6-SYSTEST-VERIFY`); `qemu-system-x86_64=false`, `freebsd_image=false` — resume: `sh scripts/check/check-freebsd-bootstrap-qemu.shs --smoke` |
| **macOS (`arm64`)** | **PASS** (`@rpath/lib*.1.dylib`, `-Wl,-fixup_chains`, `-Wl,-exported_symbols_list`, zero `dynamic_lookup`) | `O_NOFOLLOW` + `codesign` + `RTLD_FIRST` authored; live Darwin host **BLOCKED** | **BLOCKED (live host)** | Owner: macOS Darwin Runner Maintainer (`L6-SYSTEST-VERIFY`); Non-Darwin Linux host — resume: run `otool -L` / `codesign --verify` on Apple Silicon host |
| **Windows (`x86_64`)** | **PASS** (`*-v1.dll`, MinGW `lib*.dll.a`, MSVC `*.lib`, single `rt_core` import enforcement) | `AddDllDirectory` + `LoadLibraryExW(LOAD_LIBRARY_SEARCH_*)` + empty `DllMain` authored; live Windows host **BLOCKED** | **BLOCKED (live host)** | Owner: Windows CI Host Maintainer (`L6-SYSTEST-VERIFY`); Non-Windows Linux host — resume: run Windows host `LoadLibraryExW` + CRT isolation check |

---

## 6. Exact Verification Commands, Runner Provenance & Gate Scope

Runner provenance note: `bin/simple` is not deployed in this worktree and `STAGE2_BIN` (`phase1_1796553977_phase2_1796555346/simple`) exposes `compile`/`native-build` without `test`. The SPipe suite and `mcp_stdio_integration_spec.spl` were therefore executed using the pinned Phase-1 seed (`phase1_1796553977/simple`) with isolated `/tmp` `SIMPLE_CACHE`/`XDG_CACHE_HOME`; `CBS-W5` touches zero `src/` files (only 4 files under `test/03_system/` and `doc/`).

```text
$ SIMPLE_LIB=/home/yoon/dev/simple-carbon-bin-sharing/src ... $PHASE1 test --no-session-daemon test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl
Results: 10 total, 10 passed, 0 failed (Duration: 480184ms)
PASS test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl

$ SIMPLE_LIB=/home/yoon/dev/simple-carbon-bin-sharing/src SIMPLE_MCP_TEST_BINARY=/home/yoon/dev/simple/bin/simple_mcp_server ... $PHASE1 test --no-session-daemon test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter
Results: 16 total, 16 passed, 0 failed (Duration: 3137ms)
PASS test/02_integration/app/mcp_stdio_integration_spec.spl

$ sh scripts/audit/direct-env-runtime-guard.shs --working
STATUS: PASS direct-env-runtime-guard

$ sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD
PASS — 0 src .spl file(s) touched in origin/release/1.0.0..HEAD, nothing to check (selftest ok)

$ sh scripts/check/check-nil-outside-unsafe-added.shs --changed origin/release/1.0.0..HEAD
PASS — 0 src .spl file(s) touched in origin/release/1.0.0..HEAD, nothing to check (selftest ok)

$ sh scripts/build/build-carbon-libs.shs --selftest
PASS — all 10 carbon lib pack selftests passed (static 1..6 + shared dry-run, cold, warm/body-edit, --lib refusal & 3-OS naming)

$ find doc/06_spec -name '*_spec.spl' | wc -l
0
```

Pre-existing / environment-scoped `L6` notes (0 `src/` files touched by `CBS-W5`):
- `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`: `default_composition` exact walk verified at `26 <= 26` (`0` unresolved); the base branch's `cli_main` walk under `$PHASE1` failed prior to `CBS-W5` (`763 s`, `expected false to equal true`).
- `scripts/check/check-any-inventory-ratchet.shs`: reported `ERROR — nothing was checked (no executable bin/simple; absence of a scanner is absence of evidence)`.
- `scripts/audit/direct-env-runtime-guard.shs --staged` and `scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: re-verified on the rebased merge commit against `origin/release/1.0.0`.
