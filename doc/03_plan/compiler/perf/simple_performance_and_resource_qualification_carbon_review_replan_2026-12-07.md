# Carbon Review & Replan – Simple Performance and Resource Qualification Plan

**Date:** 2026-12-07 (KST)  
**Branch / Audited Head:** `release/1.0.0` at `0974fe9f715` (supersedes audit snapshot `e8f402013985`)  
**Source Proposal:** [simple_performance_and_resource_qualification_plan_2026-12-07.md](simple_performance_and_resource_qualification_plan_2026-12-07.md)  
**Superseded Dec 5 Plan:** [native_interp_jit_loader_performance_optimization_2026-12-05.md](native_interp_jit_loader_performance_optimization_2026-12-05.md)  
**Carbon Architecture v1:** [simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../../05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md)  
**Carbon Agent Tasks:** [simple_performance_and_resource_qualification_carbon.md](../../agent_tasks/simple_performance_and_resource_qualification_carbon.md)  
**Prior Carbon Perf Sheet:** [release_1_0_0_perf_carbon.md](../../agent_tasks/release_1_0_0_perf_carbon.md)

---

## 1. Live Carbon Infrastructure & Post-Snapshot Delta Audit (`e8f402013985` → `0974fe9f715`)

Auditing the December 7 **Simple performance and resource qualification plan** against live `origin/release/1.0.0` (`0974fe9f715`) confirms that the six Wave 3 Carbon DOD implementation tracks (`#14600`, `#14603`, `#14604`, `#14605`, `#14606`, `#14610`) and PR `#14231` remain intact, while the 16-pack Carbon library graph and slim-core closure ratchets provide the structural boundaries needed to qualify and optimize the full stack without introducing parallel manifests or closure bloat.

### 1.1 Verified Live Carbon Baseline (`0974fe9f715`)

- **Carbon Library Packs ([carbon_lib_packs.sdn](../../../../config/build/carbon_lib_packs.sdn)):** `sh scripts/build/build-carbon-libs.shs --check-versions` → `PASS — 16 pack(s) verified (rebuild=16 relink_only=0, 0 cycles, versions valid)` across 8 waves (`12,449` pack-owned `.spl` files: `9,525` stdlib across 10 packs + `2,924` compiler across 6 packs; active bumped packs: `simple_common` `1.5.0`, `simple_nogc_sync_mut` `1.5.0`, `simple_nogc_async_mut` `1.4.0`, `compiler_mir` `1.1.0`, `compiler_driver` `1.2.0`).
- **Slim-Core Closure Ratchet ([slim_core_closure_ratchet_spec.spl](../../../../test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl)):** `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26` and `CLI_MAIN_CLOSURE_CEILING = 1669` (`src/app/cli/main.spl`; `bootstrap_main.spl` retired). Qualification harnesses, receipt formatters, and benchmark runners live outside the compiler entry closure (`0` closure growth allowed).
- **Direct Env/Runtime Guard ([direct-env-runtime-guard.shs](../../../../scripts/audit/direct-env-runtime-guard.shs)):** `STATUS: PASS direct-env-runtime-guard` on the clean `origin/release/1.0.0` baseline.

### 1.2 Commits Landed Since the Audit Snapshot (`e8f402013985` → `0974fe9f715`)

Several compiler qualification, memory, and runtime regressions documented in the December 7 audit have already received targeted commits on `release/1.0.0`, while live admitted CI ladder digests remain open:

| Commit / PR | Owner Area | Verified Change on `release/1.0.0` | Remaining Open Qualification Gap |
|---|---|---|---|
| `698e3262976` | Bootstrap sanity | Bound Stage 2/3 sanity `--version` check in [bootstrap-from-scratch.sh](../../../../scripts/bootstrap/bootstrap-from-scratch.sh) (`Simple v${version_expected}`) to `src/app/cli/main.spl` (resolves the code regression in [stage2_cli_entry_version_contract_regression_2026-12-07.md](../../../09_report/compiler/stage2_cli_entry_version_contract_regression_2026-12-07.md)). | Complete passing Linux Phase Ladder + self-hosted smoke run with captured compiler/runtime SHA-256 digests. |
| `#15096` (`fd9da5cf849` / `ccc8480485f`) | Bootstrap CLI timeout | Added `--defer-stage2-compiler-tests` deferral marker lifecycle and executed Stage 4 gate. | Prove full CLI qualification finishes within budget without cancellation or timeout. |
| `#15107`, `#15117` (`274cf5d3261` / `0c484f20744`) | Stage 2 matrix & host lib | Repaired three Stage 2 compiler-test matrix regressions and tightened host-library admission (`layout_unit_ceil_milli`). | Emit an admitted compiler/runtime pair and rerun A01–A16 + 36/36 A16 controls. |
| `#15112`, `#15118` (`9b4159239fd` / `51d371d179e`) | Driver memory | Fixed 7 GiB RSS retention in [driver_preclosed_source_aliases.spl](../../../../src/compiler/80.driver/driver_preclosed_source_aliases.spl) by warming process caches only outside scoped walks. | Verify full fresh-app/warm-library build tree PSS and `≤500 ms` fresh-app build acceptance. |
| `#15095`, `#15121` (`01232b46796` / `82e8f2ee67b`) | MIR lowering closure cost | Promoted 43 `MirLowering` fields out of module transient scope and skipped re-promoting unchanged canonical type symbol dicts per module ([module_lowering.spl](../../../../src/compiler/50.mir/_MirLowering/module_lowering.spl), [transient_owner.spl](../../../../src/compiler/50.mir/_MirLowering/transient_owner.spl)). | Attribute remaining build time outside worker (`11.697 s` of `14.430 s` WSL baseline) and reach `≤500 ms` warm-lib gate. |
| `#15124`, `#15130` (`f647dc281e9` / `36986f0a01d`) | Runtime & qual OOM | Fixed bare `ORCH_QUAL_MEM_MAX` GiB parsing and untagged `flags==0` raw `[u8]` output in `rt_stdout_write`. | Re-qualify native transport/orchestration and byte output suites on the admitted binary. |
| `#15086`, `#15126`, `#15125` (`3ed8e5250d4` / `b4cebd5904f` / `5502cc2d2e1`) | Stage 4 contracts & CLI | Aligned Stage 4 symbol closure and bootstrap phase command owners; completed `snpm` → `spm` CLI/help rename. | Update downstream perf/package harnesses to reference `spm` only and check closure invariance. |

### 1.3 Code-Verified Open Gaps on Live `release/1.0.0`

| Area | Verified Defect / Gap in Source | Impact on Release Qualification | Replan Resolution |
|---|---|---|---|
| **Carbon-96 Runner** ([run-carbon-96-matrix.shs](../../../../scripts/perf/run-carbon-96-matrix.shs)) | Invokes only **9/96** unique IDs in full mode (**8/96** smoke); `CMP-INT-04` executes `fib(24)` instead of catalog `fib(28)`; `CMP-LDR-19` uses `__NONEMPTY__`; `catalog_items: 96` is a constant. | Coverage numbers conflate catalog size with execution and admit wrong oracles. | Fix `CMP-INT-04`/`CMP-LDR-19` immediately; report `defined`, `executable`, `run`, `correct`, `peer_comparable`, and `current_release` counters separately; bind remaining cases incrementally. |
| **Peer Receipt Schema** ([peer_receipt.spl](../../../../src/lib/common/spec/evidence/format/peer_receipt.spl)) | Records only `p50_us`, `peak_rss_kib`, `checksum`, and single-value ratios. | Cannot enforce 4-axis gates (`p95`, private/PSS, live/reserved, storage/closure bytes, startup milestones, actual tier/fallback, 30-block CI, nullable counter reasons). | Add `peer-qualification-v2` SDN schema (`Identity`, `Correctness`, `Samples`, `Resources`, `Verdict`) and atomic immutable-raw + index publication. |
| **SIMD Text Search** ([text_level_kernels.c](../../../../src/runtime/providers/vector/text_level_kernels.c)) | `find_first`/`find_last` use a 2-byte Mula filter (`n[0]` & `n[span]`) with no interior discriminator → 100% false candidates on `aaaaaaaaaaaaaaxa` (`2.459×` glibc vs `0.458×` on `needle-at-end-xy`). | Distribution-sensitive regression in provider and public text search callers. | Select a third interior discriminating byte (or Two-Way/density fallback when all needle bytes match); qualify via scalar oracle + public dispatcher. |
| **Native A01–A16 & TODO 759** | Retained Stage 2 gaps: `A03` `15.80×` (+ checked byte access TODO 759 in [remaining_release_performance_verification_2026-12-02.md](remaining_release_performance_verification_2026-12-02.md)), `A10` `14.92×` (`471.7 ms` gen / `372.6 ms` parse), `A13` `21.60×` prepared FP64 dot, `A14` `8.54×` matmul, `A02` `4.78×`, `A07/A08/A09` `5.36–6.98×`, `A16` ordinary-build 36/36 callback ABI. | Dominates native compute/library ratios and blocks ordinary AOT/JIT/SMF parity. | Prioritize A16 ordinary-build integration, then dense MIR layouts (`DenseLayoutFactV1`), strict FP64 unboxed loops, checked byte access, and fixed-schema JSON. |
| **Build, Loader & Ownership** | Fresh app/warm lib `14.430 s` (`11.697 s` outside worker; gate `≤500 ms`); `M00` `mold` (`49,504 B`) vs `lld` (`23,080 B`); loader destroy `+23.1%` RSS (`279 → 344 MiB`) & cache admission `+30%` p50 (`20.5 → 26.6 ms`); ordinary N-body / binary trees lifetime profiles open. | Memory/storage/startup tradeoffs currently block default promotion and deployment size claims. | Profile concurrent generations, restore real `StaticUnits` + `FiberSchedV1` warm-lib caching, align `mold`/ELF segments, and bound post-drain live bytes. |
| **Application Stack** | JS/SS object-pair fallback (`7.914 s` vs `0.0032 s`), WASM stale baseline, STile `256³` vs `1024³` crossover & public receipts, HTTP/DB full service runs, GUI scratch budget, Chromium `42.58–93.95%` pixel agreement. | Application-level release claims cannot rely on isolated kernel numbers. | Require feature/pixel/DOM/SQL/HTTP correctness before timing wins; separate public API vs provider vs generated routes. |

---

## 2. Carbon Replan Matrix Across All 6 Delivery Orders & All 4 Axes

All original phases (`0–6`) and Appendix B backlog items are consolidated into six strict dependency-ordered delivery orders (`Order 1`–`Order 6`), reusing Carbon packs (`carbon_lib_packs.sdn`), `FiberSchedV1`, `library_unit_static_v1.spl`, `peer_receipt.spl`, and `QualificationReceiptV2`.

| Order | Dec 7 Scope & Original Phases | Owning Carbon Packs & Modules | Carbon DOD Principle | Four-Axis Qualification Gate (Perf / Mem / Storage / Startup) | Exit Acceptance |
|---|---|---|---|---|---|
| **Order 1** (`PERF-Q1-BOOT`) | **Restore Reference Compiler & A16 ABI** (Phases 0, 1 ABI) | `compiler_codegen`, `compiler_driver`, `scripts/bootstrap/` | Single admitted compiler/runtime identity; zero unverified fallback | **Perf:** 36/36 A16; **Mem:** clean ladder RSS; **Storage:** sealed SHA-256 digests; **Startup:** canonical `Simple v<version>` CLI | Passing Phase Ladder + self-hosted smoke; ordinary-build 36/36 A16 across AOT/JIT/SMF; fresh A01–A16 peer checksums. |
| **Order 2** (`PERF-Q2-HARNESS`) | **Close Measurement & Receipt Gaps** (Phase 0) | `simple_common` (`peer_receipt.spl`), `scripts/perf/`, `test/05_perf/` | Dense SDN schemas (`peer-qualification-v2`), atomic index updates | **All 4 axes** captured per workload × peer × producer × platform × boundary; nullable counters with reasons | `CMP-INT-04`=`fib(28)`, `CMP-LDR-19`=`Simple v<version>`; 6 distinct coverage counters; warm fallback barred from JIT column. |
| **Order 3** (`PERF-Q3A/B/C`) | **Fix Largest Native & Runtime Costs** (Phases 1, 2, 3, 4) | `compiler_mir`, `compiler_codegen`, `src/runtime/`, `compiler_rust/runtime/`, `simple_common` | Shared MIR layout/bounds facts (`DenseLayoutFactV1`); unboxed `[f64]`; single-probe dict; zero-copy JSON | **Perf:** A02/A03/A10/A13/A14 + N-body/trees; **Mem:** post-drain live-byte plateau; **Storage:** packed layout bytes; **Startup:** preserve A01/A15 controls | Verified A/B & holdout runs vs C/Rust/Go; TODO 759 checked byte access parity; safepoints, zero-trip & strict FP order preserved. |
| **Order 4** (`PERF-Q4-BUILD-LDR`) | **Reduce Build, Startup, Loader & Ownership Costs** (Phases 4, 5) | `compiler_driver`, `compiler_codegen` (`linker/`), `99.loader/`, `FiberSchedV1` | `StaticUnits` (`lib<unit>.a`) + 7-lane backpressure; lazy cold providers; clean mmap sharing | **Perf:** `≤500 ms` fresh app/warm lib; **Mem:** fix `+23.1%` destroy RSS & 1/10/100 workers; **Storage:** `mold`/`lld` layout parity; **Startup:** cold/hot first use | Every qualifying fresh-app build `≤500 ms` with hit witness; fix `+30%` cache p50; active-frame atomic reload & safe eviction. |
| **Order 5** (`PERF-Q5A/B/C/D`) | **Bring Optimized Paths Into Applications** (Phases 3, 5, 6) | `providers/vector`, `compiler_interp`, `simple_nogc_sync_mut` (`js`, `ui`, `database`), `simple_nogc_async_mut` (`gpu`, `http`), `app/ui.browser` | 3-byte selective SIMD filter; guarded object shapes; crossover tile dispatch; borrowed HTTP spans; durable WAL separation | **Perf:** real dispatch throughput/p99 SLO; **Mem:** scratch/bridge/pool bounds; **Storage:** WAL/plan-cache/code-cache bytes; **Startup:** first request/SQL row/UI frame | Equal output/pixel/DOM/SQL/HTTP parity first; public search both Appendix A corpora; WASM vs V8/Wasmtime; Chrome asset/layout parity. |
| **Order 6** (`PERF-Q6-RELEASE`) | **Multi-Platform Release & Continuous Refresh** (Phase 6) | `release`, CI workflows, `doc/09_report/perf/` | Automated atomic receipt promotion; holdout freeze; QEMU=correctness, physical=perf | All mandatory axes green per target triple; optional host capabilities in own denominator | Physical Linux x86-64/ARM64, Windows x86-64 (MSVC/MinGW), macOS ARM64, GPU/device peers, BSD/SimpleOS/bare-metal receipts current. |

### 2.1 First Acceptance Milestone (Parallel Kickoff Gate)

Before proceeding to broad downstream tuning, deliver two synchronized tracks:
1. **Compiler & Native Baseline (`PERF-Q1-BOOT` → `PERF-Q2-HARNESS` → `PERF-Q3A/B`):** Produce one admitted Linux compiler/runtime pair, run all 16 native families (`A01`–`A16`) including all **36 `A16` controls** through ordinary builds, and publish paired `A02` and `A13` results against matched C and Rust with startup, private peak memory, and installed storage bytes.
2. **Application-Boundary Probes (`PERF-Q5A-SIMD`, `PERF-Q5D-HTTP-DB`):** In parallel, rerun both Appendix A search corpora through the public dispatcher, execute one real HTTP request end-to-end through the HTTP server, and profile one durable database write transaction from API entry through `fsync`.

---

## 3. Four-Axis Scorecard & Statistical Qualification Policy

No single aggregate score may mask a losing mandatory workload, and every release claim reports **Performance × Memory × Storage × Startup** independently per `workload × peer × producer × platform × boundary × axis`.

| Axis | Qualification & Statistical Gate | Milestone Engineering Targets (Ratchet from Verified Baseline) |
|---|---|---|
| **Performance** | `≥30` interleaved/randomized paired blocks across sessions on physical hosts; peer win: upper 95% paired CI `< 1.00×`; parity: 90% CI inside `[0.95, 1.05]×`; throughput at fixed p99 & error SLO. | Scalar native `≤ 1.05×` C/Rust; prepared dense `≤ 1.15×`; native suite `≤ 1.25×` GM & `≤ 1.00×` Go; warm JIT `≤ 1.00×` Bun GM; warm hotspot `≤ 1.15×` Java C2; browser JS/SS/WASM/render `≤ 2.0×` → `≤ 1.15×` → match/beat Chromium; 60 Hz frame budget `16.67 ms` (p95/p99 + missed deadlines). |
| **Memory** | Peak process-tree PSS / private committed, steady warmup, post-drain idle, live vs allocator-reserved, stack committed, code cache, GPU VRAM (virtual reserved separate). | Interim `≤ 1.10×` comparable peer private memory; strict parity (`[0.95, 1.05]×` / win) for parity claim; demonstrated post-drain live-byte plateau over increasing batch counts with leak checks enabled. |
| **Storage** | Executable, loadable image, installed closure, incremental package, debug/Spy extras, generated files, p50/p95 disk cache, DB table/index/WAL + write amp, GPU pipeline/plan cache. | Deterministic byte parity `≤ 1.05×` peer for match, `< 1.00×` for size win; stripped/unstripped & static/shared tracked separately; shared runtime amortized explicitly. |
| **Startup** | Warm-file & cold-page launch, first useful result, first HTTP request / SQL row / UI frame, JIT/SMF first call; explicit page-state provenance. | Compare **p50 and p95** at identical boundaries; SMF fresh `≤ 0.33×` Java; lazy init must meet first-use SLO; preserve every-sample `≤ 500 ms` warm-library fresh-app build gate. |
| **Eligibility** | Qualified manifest, actual executed tier, verified oracle/checksum, matched semantics & limits. | **Fail closed** on wrong output, stale/cancelled CI, unsupported target, or silent tier fallback (e.g. warm fallback barred from JIT column). Unsupported OS/HW counters stay `null` with an explicit reason, never `0`. |

---

## 4. Carbon DOD Constraints, Closure Guarantees & Verification Gates

1. **Zero Parallel Infrastructure:** Extend [carbon_lib_packs.sdn](../../../../config/build/carbon_lib_packs.sdn), [library_unit_static_v1.spl](../../../../src/compiler/80.driver/driver_build/library_unit_static_v1.spl), [fiber_scheduler.spl](../../../../src/lib/common/task_runner/fiber_scheduler.spl), [peer_receipt.spl](../../../../src/lib/common/spec/evidence/format/peer_receipt.spl), and `QualificationReceiptV2` directly. Allocate new workload IDs (`PERF-ARRAY`..`PERF-HOT`) only through the canonical traceability registry.
2. **SDN-First Contracts:** All receipts (`peer-qualification-v2`), budgets (`peer_ratio_budgets.sdn`, `budgets.sdn`, `gpu_offload_perf_budgets.sdn`), and indices emit SDN by default (`--format json` strictly opt-in).
3. **Zero Slim-Core Closure Growth:** `CLI_MAIN_CLOSURE_CEILING` (`1669`) and `DEFAULT_COMPOSITION_CLOSURE_CEILING` (`26`) must not increase.
4. **No `.spl` Specs Under `doc/06_spec`:** All executable SSpec tests live under `test/`; `doc/06_spec/` holds generated/manual Markdown and evidence assets only.
5. **Coverage & Formal Targets:** Aim for `≥95%` branch coverage in changed proof/lowering helpers and `≥85%` in integration targets, backed by differential interpreter/JIT/AOT/SMF checks, sanitizer/allocator runs, and Lean/TLA+ verification for bounds proofs, handle lifetimes, and cache generation state machines.
6. **Mandatory Gate Commands:**
   - `sh scripts/build/build-carbon-libs.shs --check-versions` (`16/16` packs, `0` cycles)
   - `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`
   - `find doc/06_spec -name '*_spec.spl' | wc -l` (`0`)
   - `SIMPLE_LIB=src <runtime> check src/compiler src/lib src/app/mcp src/app/simple_lsp_mcp`
   - `SIMPLE_LIB=src <runtime> test test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl --mode=interpreter`
   - `SIMPLE_LIB=src <runtime> test test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter`

---

## 5. Already-Done Optimization Ledger (Do Not Duplicate)

Verified optimizations already present on `release/1.0.0` (`0974fe9f715`) across all domains that subsequent lanes MUST preserve without line or semantic duplication:

| Domain | Already-Landed Optimization (Preserve) | Exact Unfixed Root Cause Targeted Next |
|---|---|---|
| **Compiler MIR / LLVM / Runtime** | PR `#14606` dense helpers (`@simple.dense.*`), BCE/LICM skeletons; PR `#14604` option-match fast path; PR `#14605` closure devirt & `string_builder_opt`; PR `#14918` `rt_core_closure_new_native_i64_0_v1` | `bounds_check_elim.spl` / `loop_licm.spl` omit `rt_typed_f64_at`/`set` & `rt_bytes_u8_set`; `ArrayRepeat` never packs `F64_PACKED`/`BYTES`; `switch_operators_calls.spl:10860` gates A16 ABI behind env flag; `Option<TreeNode>` lacks niche & recursive free. |
| **JSON / UTF-8 / Crypto / Collections** | `_JSON_TOK_TABLE`, `_json_scan_string`/`number`, zero-alloc clean escape, `utf8.spl` SIMD cached codepoint/ASCII/validate, streaming `sha256_bytes`, flat SoA `HashMap`/`HashSet`/`OrderedMap` | `crc32.spl` & `sha256.spl` re-allocate tables per call; `matched_adler32_bytes` runs 2× `% 65521` per byte (needs `NMAX = 5552`); `matched_json_records` uses per-row string interpolation; `utf8_decode_all` allocates 2-element `[i64]` per scalar. |
| **HTTP Server & Database** | `HttpRequestParser` `buf_pos` cursor & `rx_chunks`; `PureDatabase` `all_vis`, `_pk_flat`, `_tbl_typed`, SELECT cache, `PureDatabaseBitmapReducerV1`, `WriteAheadLog.append_batch` | `http_server/parser.spl` allocates `string_bytes` per header; `response.spl` does `O(H²)` header append; `worker_owner.spl` runs `reap_expired` every poll; `worker_connection_extensions.spl` extracts both text & `[u8]`; `atomic_append_framed` reads+rewrites entire WAL (`O(W²)`); `wal_segmented` re-reads SHA-256 3×; `PureDatabase.put` invalidates entire PK map. |
| **Web / JS / DOM / WASM** | `_js_jir_code_hash` & analysis cache; `ObjectStore` hidden-class shapes & 4-way PIC; `DomIdentityIndex` incremental DOM; WASM flat `[i64]` + 12 `WASM_SOP_*` + `mem_words` | `js_jir_lower.spl` rejects `uses_this` and all object opcodes (`7.914 s`/`26.728 s` fallback); `wasm_exec.spl` is interpreter-only with dual memory & duplicate `max_steps`; `ui.browser/dom_bridge.spl` discards `nodes` & slices 4× single-char strings/char in `extract_attributes`. |
| **Loader / Disk Cache / Driver / Linker** | `99.loader/jit_instantiator.spl` O(N) clear; `disk_cache_bound_v1` `_DcbSweepHeap` & orphan reap; `package_scc_scheduler` Tarjan SCC; `--gc-sections` + `--icf=all` + 1-obj LLD workaround | `loader/jit_instantiator.spl` calls `unmap_symbol` per item (`O(K×N)`) and clears `exec_mapper` before `jit_cache` (`+23.1%` RSS); `disk_cache_bound_v1` re-reads all `.idx` files every admit (`+30.2%` p50); `llvm_native_prefers_size_linker_v1` misses multi-obj prod links & `mold` keeps dead `.symtab`/`.dynsym` from 53 loose `.o` files; `native_build_warm_receipt.spl` hashes 187 MiB ELF + SCV repo. |
| **Rust Seed (`src/compiler_rust/`)** | PR `#14231` `FastFn`, JIT small-fn inlining, lazy string hash, `CowEnv`, `Arc::make_mut`, TLS heap cache | `mir_inline.rs:944` clones entire module `Vec<MirFunction>` in `inline_outlined_lambda_calls`; `function_exec.rs` allocates `Vec`/`HashSet`/`HashMap` writeback structs on every non-`FastFn` call; `calls.rs`/`collections.rs` lack `[f64]`/`[u8]` dense `ArrayRepeat` & inline fast paths. |

---

## 6. Startup & Minimal Binary Ladder + `package.sdn` App Config Hints & `simple spm`

To match C (`6–14 KB`, `~0.6–1.2 ms`, `~668–1024 KiB`) and best-in-class peers across every deployment footprint, builds are stratified into an explicit 6-tier **Startup & Binary Profile Ladder**, driven by declarative SDN hints in `package.sdn` and scaffolded via `simple spm` (npm-like project setup):

| Profile Tier | Fixture / Scope | Dead-Feature Pruning & Runtime Contract | Startup Opponents Benchmark Target |
|---|---|---|---|
| `exit` (`M00`) | Bare exit `0` | Zero argv parsing (`spl_init_args` split from crash handler), zero file/mmap loader, zero startup extensions (`--no-startup-extensions`), `libsimple_rt.a` + `--gc-sections` + `--icf=all` + `--strip-all` + size linker | Match C (`gcc`/`clang -O3`), Rust, Python, Node, Java in `doc/09_report/perf/startup_ladder_opponents_2026-12-07.md` |
| `hello` (`M01`) | Print `"Hello, world!"` | Minimal stdout write only (`rt_println_str` / `rt_fd_write`), zero argv/file/mmap/GC/registry init | Same matched C/Rust/peer ladder |
| `hello-args` (`M02`) | Echo/process CLI `argv` | Argv capture enabled **only** when referenced (`uses_args: true`); file/mmap preloaders still omitted | Matched C `argv` vs Simple `M02` |
| `hello-file` (`M03`) | Read/mmap CLI file arg | Minimal file read/mmap driver enabled **only** when referenced (`uses_file_mmap: true`); lazy provider init | Matched C `open`/`read`/`mmap` vs Simple `M03` |
| `tui-core` / `gui-core` (`M04`) | Minimal terminal / 2D canvas | Core terminal / 2D surface only; zero browser/editor/DB/network bloat; lazy cold providers | Cold launch + first visible frame vs C/native peers |
| `tui-heavy` / `gui-heavy` (`M05`) | Full widget / compositor app | Retained surfaces, dirty-region redraw, fence-ordered GPU residency, bounded scratch pool, `16.67 ms` 60 Hz frame SLO | First-frame, p50/p95/p99 frame time & missed vsync vs native peers |

- **`package.sdn` Config Hints (`app_profile:` / `build_hints:`):** `profile`, `uses_args`, `uses_file_mmap`, `startup_extensions`, `ui_tier`, `gc_mode`, `strip`, `linker_policy`.
- **`simple spm` Scaffolding (`src/app/spm/`):** `simple spm init --profile <kind>` and `simple spm create <name> --profile <kind>` scaffold `src/`, `test/`, `src/main.spl`, and `package.sdn` with the corresponding profile hints while preserving backward compatibility for all existing `package.sdn` files.
- **Startup Opponents Report & Rust Seed Track:** `PERF-Q2-HARNESS` publishes `doc/09_report/perf/startup_ladder_opponents_2026-12-07.md` on live host hardware (`go`/`bun` marked `unavailable` where absent), and `PERF-Q5B-WEB-SEED` fixes the major Rust seed bottlenecks (`mir_inline.rs:944`, `function_exec.rs`) alongside pure-Simple DOM/WASM wins.
