# Agent Tasks – Simple Performance & Resource Qualification (Parallel Carbon Lanes)

**Date:** 2026-12-07 (KST)  
**Base Branch:** `release/1.0.0` (`0974fe9f715`)  
**Source Proposal:** [simple_performance_and_resource_qualification_plan_2026-12-07.md](../compiler/perf/simple_performance_and_resource_qualification_plan_2026-12-07.md)  
**Carbon Review & Replan:** [simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md](../compiler/perf/simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md)  
**Carbon Architecture v1:** [simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md)  
**Prior Perf Carbon Sheet:** [release_1_0_0_perf_carbon.md](release_1_0_0_perf_carbon.md)

---

## 1. Coordination, Stop Guard & Sidecar Policy

- **Merge Owner & Final Reviewer:** Coordinator on `release/1.0.0` (high-capability model).
- **Isolation Rule:** Never modify `/home/yoon/dev/simple` directly; every lane works in an isolated `work/perf-q*-20261207` worktree branched from admitted `release/1.0.0` and lands via a reviewed PR targeting `release/1.0.0`.
- **Stop Guard:** Max **3** verify/fix cycles per lane, max **6** total. Every retry must change code or produce new evidence; never re-run green checks in a loop.
- **Lower-Model Sidecar Policy:**
  - `N/A` for compiler proof/lowering, ABI, bootstrap sanity, C runtime, and benchmark-oracle lanes (`Q1`, `Q2`, `Q3A`, `Q3B`, `Q4`, `Q5A`, `Q6`).
  - Optional bounded fixture/manual draft sidecar permitted only for repetitive SSpec manual prose (`Q5B`, `Q5C`, `Q5D`) after high-capability definition of shared interfaces, `step("...")` helper names, and fail-fast `assert(false)` placeholders; final high-capability review required before merge.

---

## 2. Frozen Shared Contracts & SSpec `step("...")` Helper Names

1. **Frozen Shared Types & Schemas:**
   - `PeerQualificationReceiptV2` / `QualificationAxisVerdictV2` (`schema: "peer-qualification-v2"`, extending [peer_receipt.spl](../../../src/lib/common/spec/evidence/format/peer_receipt.spl)).
   - `DenseLayoutFactV1` (length, capacity, stride, signedness, alignment, ownership in `compiler_mir`).
   - `VectorFindSelectivityPolicyV1` (interior discriminating byte + density fallback in [text_level_kernels.c](../../../src/runtime/providers/vector/text_level_kernels.c)).
   - Canonical traceability workload families (`PERF-ARRAY`, `PERF-ABI`, `PERF-MAP`, `PERF-LIFE`, `PERF-TREE`, `PERF-TEXT`, `PERF-NUM`, `PERF-SYNC`, `PERF-IO`, `PERF-APP`, `PERF-BOOT`, `PERF-HOT`) registered via the existing traceability registry.
2. **Frozen SSpec `step("...")` Helper Names (fail-fast `assert(false)` until implemented, never `pass_todo` or `expect(true).to_equal(true)`):**
   - `"Verify admitted producer identity, version contract, and A16 raw/tagged callback controls"`
   - `"Verify dense typed array bounds, alias invalidation, zero-trip evaluation order, and strict FP64 parity"`
   - `"Verify float overwrite, nested aggregate drop, tree destruction, and post-drain live-byte plateau"`
   - `"Verify Appendix A distinctive and repetitive search corpora plus page-boundary and GPU tile crossovers"`
   - `"Verify HTTP partial-frame backpressure, durable fsync DB recovery, and bounded-scratch rendering"`
   - `"Verify JS object shapes, UTF-16 code-unit indexing, DOM handle release, and WASM bounds invalidation"`
   - `"Verify four-axis aggregation preserves individual losses and null-reason counters"`

---

## 3. Disjoint Carbon Parallel Execution Lanes (`PERF-Q0` – `PERF-Q6`)

| Lane ID | Delivery Order | Exclusive Owned Files / Directories | Lower-Model Sidecars | Exit Gate |
|---|---|---|---|---|
| `PERF-Q0` | Planning | `doc/03_plan/compiler/perf/simple_performance_and_resource_qualification_*`, `doc/05_design/compiler/perf/simple_performance_and_resource_qualification_*`, `doc/03_plan/agent_tasks/simple_performance_and_resource_qualification_carbon.md`, revision banners in Dec 5 plan & `release_1_0_0_perf_carbon.md` | `N/A` | `build-carbon-libs.shs --check-versions` PASS; `direct-env-runtime-guard.shs` PASS; 0 `.spl` in `doc/06_spec/` |
| `PERF-Q1-BOOT` | Order 1 | `scripts/bootstrap/*`, `src/compiler/70.backend/backend/callback_trampoline.spl`, `test/03_system/compiler/qualification/producer_identity_and_a16_spec.spl` | `N/A` | Passing Phase Ladder + self-hosted smoke; captured SHA-256 digests; ordinary-build 36/36 `A16` PASS |
| `PERF-Q2-HARNESS` | Order 2 | `src/lib/common/spec/evidence/format/peer_receipt.spl`, `test/01_unit/lib/perf/peer_receipt_spec.spl`, `scripts/perf/run-carbon-96-matrix.shs`, `test/05_perf/cross_language_suite/**`, `test/05_perf/qualification/statistical_and_storage_gates_spec.spl`, `doc/09_report/perf/startup_ladder_opponents_2026-12-07.md` | `N/A` | `CMP-INT-04`=`fib(28)`, `CMP-LDR-19`=`Simple v<version>`; 6 distinct coverage counters; `peer-qualification-v2` unit specs + startup opponents report PASS |
| `PERF-Q3A-MIR` | Order 3 | `src/compiler/50.mir/**`, `src/compiler/60.mir_opt/**`, `src/compiler/70.backend/backend/llvm*`, `src/compiler/70.backend/backend/cranelift*`, `test/05_perf/qualification/dense_and_strict_arithmetic_spec.spl` | `N/A` | TODO 759 checked byte parity; `A02`/`A03`/`A13`/`A14` A/B + holdout receipts vs C/Rust; `A01`/`A15` parity retained |
| `PERF-Q3B-LIFE` | Order 3 | `src/runtime/runtime_native.c`, `src/compiler_rust/runtime/src/value/**`, `test/01_unit/runtime/**`, `test/05_perf/qualification/ownership_and_reload_spec.spl` | `N/A` | C/Rust runtime parity selfchecks PASS; `N-body` & `Binary trees` post-drain live-byte plateau verified |
| `PERF-Q3C-JSON-STR` | Order 3 | `src/lib/common/json/**`, `src/lib/common/text*`, `src/lib/common/encoding/utf8.spl`, `src/lib/common/crypto/**`, `src/app/compiler_perf/matched_*`, `test/05_perf/qualification/json_utf8_crypto_perf_spec.spl` | `N/A` | `A07`/`A08`/`A09`/`A10` (gen + parse split) paired receipts vs C/Rust; CRC32/SHA256 table cache & Adler-32 NMAX PASS |
| `PERF-Q4-BUILD-LDR` | Order 4 | `src/compiler/80.driver/driver_build/**`, `src/compiler/80.driver/cache/**`, `src/compiler/70.backend/linker/**`, `src/compiler/70.backend/backend/llvm_native_link_hosted_support.spl`, `src/compiler/99.loader/**`, `src/lib/common/task_runner/fiber_scheduler.spl`, `src/app/spm/{manifest,cmd_init,main}.spl`, `test/05_perf/startup/budgets.sdn`, `test/05_perf/qualification/loader_cache_and_spm_hints_spec.spl` | `N/A` | Every qualifying fresh-app/warm-lib build `≤500 ms`; `M00` segment/LLD policy; `+23.1%` destroy RSS & `+30%` cache p50 resolved; `spm` profile hints & scaffolding PASS |
| `PERF-Q5A-SIMD` | Order 5 | `src/runtime/providers/vector/text_level_kernels.c`, `src/runtime/providers/vector/text_kernel_private.h`, `src/runtime/simple_vector_kernel_abi_v1.h`, `test/05_perf/qualification/search_and_tile_boundaries_spec.spl`, `doc/09_report/perf/simd_text_search_selectivity_2026-12-07.md` | `N/A` | Selective interior-byte filter + density fallback beats/matches glibc on both Appendix A corpora via public dispatcher |
| `PERF-Q5B-WEB-SEED` | Order 5 | `src/compiler/10.frontend/core/interpreter/**`, `src/compiler/95.interp/**`, `src/lib/nogc_sync_mut/js/**`, `src/app/ui.browser/{dom_bridge,event_bridge}.spl`, `src/compiler_rust/compiler/src/{codegen/mir_inline.rs,interpreter_call/core/function_exec.rs}`, `test/05_perf/qualification/web_wasm_and_seed_perf_spec.spl` | Optional bounded manual draft (high-cap review) | Object shape caches & DOM bridge zero-copy; WASM rerun vs V8/Wasmtime; Rust seed `mir_inline.rs` move + `function_exec.rs` writeback guard PASS |
| `PERF-Q5C-GPU-GUI` | Order 5 | `src/lib/nogc_async_mut/gpu/**`, `src/lib/nogc_sync_mut/ui/**`, `src/app/ui.browser/{app,backend,main,renderer}.spl`, `test/05_perf/gui/gpu_offload_perf_budgets.sdn` | Optional bounded manual draft (high-cap review) | `256³`/`1024³` STile crossover + VRAM receipts; hard GUI scratch cap; Chromium asset/layout parity before timing claims |
| `PERF-Q5D-HTTP-DB` | Order 5 | `src/lib/nogc_async_mut/http/**`, `src/lib/nogc_sync_mut/database/**`, `test/05_perf/qualification/http_db_and_rendering_spec.spl` | Optional bounded manual draft (high-cap review) | Real HTTP request end-to-end load SLO + private bytes/conn; durable `fsync` DB write + crash recovery verified |
| `PERF-Q6-RELEASE` | Order 6 | `.github/workflows/*perf*`, `scripts/perf/refresh_qualification_index.shs`, `doc/09_report/perf/**`, `doc/06_spec/05_perf/qualification/**` | `N/A` | Physical multi-platform receipts (Linux x86-64/ARM64, Windows, macOS, GPU/device, BSD/SimpleOS) atomically published |

---

## 4. Wave Dependency DAG & First Acceptance Milestone

```mermaid
flowchart LR
    Q0["PERF-Q0: Carbon Replan & Arch"] --> Q1["PERF-Q1-BOOT: Admitted Producer + A16"]
    Q0 --> Q2["PERF-Q2-HARNESS: 4-Axis Receipts + Carbon-96"]
    Q0 --> Q5A["PERF-Q5A-SIMD: Search Selectivity Probe"]
    Q0 --> Q5D["PERF-Q5D-HTTP-DB: HTTP & DB Boundary Probe"]
    Q1 --> Q3A["PERF-Q3A-MIR: Dense & Strict FP64"]
    Q1 --> Q3B["PERF-Q3B-LIFE: Ownership & Runtime"]
    Q1 --> Q3C["PERF-Q3C-JSON-STR: JSON/UTF-8/Adler"]
    Q1 --> Q4["PERF-Q4-BUILD-LDR: <=500ms Build & Loader"]
    Q2 --> Q3A
    Q2 --> Q3B
    Q2 --> Q3C
    Q2 --> Q4
    Q3A --> Q5B["PERF-Q5B-WEB-SEED"]
    Q3B --> Q5B
    Q3A --> Q5C["PERF-Q5C-GPU-GUI"]
    Q4 --> Q5C
    Q3C --> Q5D
    Q5A --> Q6["PERF-Q6-RELEASE: Multi-Platform Refresh"]
    Q5B --> Q6
    Q5C --> Q6
    Q5D --> Q6
```

**First Acceptance Milestone Checklist:**
- [ ] `PERF-Q1-BOOT`: Admitted Linux compiler/runtime pair with SHA-256 digests and `36/36` `A16` controls via ordinary builds (Wave 4 `Q3A` PR `#15152` enabled default ELF `A16`; ARM64 self-hosted release binary remains open).
- [x] `PERF-Q2-HARNESS` (PR `#15143` + Wave 5 `W5-A` PR `#15165`): `peer-qualification-v2` receipts, 6-tier startup ladder vs C/Rust/Python/Node/Java (`hello-args`/`hello-file` `exit_0`, `DT_NEEDED` `libc.so.6` only, `exit` stripped `7,096 B` `lld`).
- [x] `PERF-Q3A-MIR` (PR `#15152`): Shared MIR BCE/LICM dense symbol recognizer, LLVM `memory(read)` + `cold`, packed `f64` `ArrayRepeat`, default ELF `A16` ABI (`5/5` native-build `dense_and_strict_arithmetic_spec.spl`).
- [x] `PERF-Q3C-JSON-STR` (PR `#15142`), `PERF-Q4-BUILD-LDR` (PR `#15145`), `PERF-Q5B-WEB-SEED` (PR `#15140`), `PERF-Q5C-GPU-GUI` (PR `#15148`): Core optimization passes & SPipe qualification specs landed on `release/1.0.0`.
- [x] `PERF-Q5A-SIMD` (PR `#15138`): Both Appendix A corpora rerun via 3-byte selective interior filter (`0.479×` / `0.012×` vs glibc `memmem`).
- [x] `PERF-Q5D` / `Q5E` / `W5-B` / `W5-C` / `W5-D` (PRs `#15141`, `#15149`, `#15161`, `#15166`, `#15162`): Persistent HTTP/1.1 keep-alive (`12,498 req/s` 4T), `1 KiB` vector parser crossover (`1` FFI/req, `18.08×` NEON at 1 MiB), `PureDatabase` in-place PK (`49.5×` SQL update, single-`fsync` checkpoint), and CUDA resident raw bitmask (`140 µs` at 4M rows, `981×` vs Wave 4).
- [x] `Wave 6` (`W6-A #15174`, `W6-B #15177`, `W6-C #15175`, `W6-D #15211`): `.data.rel.ro*` SMF HTTP (`149,086.5 req/s` 4T KA `.smf`), PureDB Prepared-SQL + append-only `.wal` (`105 µs` update, `3.66×` WAL vs checkpoint), minimal `exit` ELF (`3,816 B` < C), `TODO 759` checked-byte BCE + `EmbeddedHttpServer` scratch reuse (`48,835.5 req/s`, `+0 kB` `VmHWM`).
- [x] `Wave 7` (`W7-RVV #15179`, `W7-X86 #15181`, `W7-COMP #15183`, `W7-STDLIB #15216`): Cross-target x86-64 Linux/Win (`SSE2`/`AVX2`/`AVX-512` ELF+COFF+`qemu-x86_64`) & RISC-V (`rv64gcv` RVV 1.0 `qemu-riscv64` `vlen=128..1024`), zero-overhead `@simd` tags, zero-app-change HTTP/DB SIMD (`Sync HTTP 2.1×`, `PureDB LIKE 9.36×`, `IndexManager 4.69×`).
- [x] `Wave 8` (`#15191`, `#15193`, `W8-LEX-SIMD #15195`, `W8-GPU-PARSER #15197`): GPU Frontend & Portable SIMD + Carbon/AMD Vulkan plans, Shared CPU/GPU Parser Interface design, cross-ISA 9-mask lexical SIMD (`3.41×` NEON / live QEMU), and NVIDIA GB10 CUDA warp-ballot lexical scanner (`40 KiB` crossover, `5.63×` at `1 MiB`, `0` divergence blocks).
- [x] `Wave 9` (`W9-NATIVE-COMPOSE #15235`, `W9-VULKAN-AMD #15238`): Native C11 zero-Rust 22-state lexical prefix compose + `StructuralIndex` emission (`437,518 µs → 3,215 µs`, `136.09×` compose / `169.72×` vs W8 WFFI) and C11 Vulkan 1.3 + SPIR-V hybrid lexical scanner (`V0`/`V1` live on GB10 `64 KiB` crossover `1.12×`–`10.49×` + `llvmpipe`, `23/23` combined parity specs PASS; `V2` physical AMD RDNA2/3/4 silicon `pending-physical-amd-qualification`).

**Consolidated Wave 4–8 Profile, Opponent-Gap & Architecture Ledger:**
- [carbon_wave4_gap_and_architecture_ledger_2026-12-07.md](../../09_report/perf/carbon_wave4_gap_and_architecture_ledger_2026-12-07.md)
- Supporting per-lane reports: [simd_text_search_selectivity_2026-12-07.md](../../09_report/perf/simd_text_search_selectivity_2026-12-07.md), [startup_ladder_opponents_2026-12-07.md](../../09_report/perf/startup_ladder_opponents_2026-12-07.md), [web_render_4tier_vs_chrome_2026-12-07.md](../../09_report/perf/web_render_4tier_vs_chrome_2026-12-07.md), [web_db_server_3tier_opponents_2026-12-07.md](../../09_report/perf/web_db_server_3tier_opponents_2026-12-07.md), [puredb_oltp_wal_profile_2026-12-07.md](../../09_report/perf/puredb_oltp_wal_profile_2026-12-07.md), [http_server_ka_vector_profile_2026-12-07.md](../../09_report/perf/http_server_ka_vector_profile_2026-12-07.md), [cuda_db_zerocopy_profile_2026-12-07.md](../../09_report/perf/cuda_db_zerocopy_profile_2026-12-07.md), [w6b_puredb_wal_append_profile_2026-12-07.md](../../09_report/perf/w6b_puredb_wal_append_profile_2026-12-07.md), [w6d_bce_sieve_and_http_arena_profile_2026-12-07.md](../../09_report/perf/w6d_bce_sieve_and_http_arena_profile_2026-12-07.md), [w7_simd_x86_linux_win_report_2026-12-07.md](../../09_report/perf/w7_simd_x86_linux_win_report_2026-12-07.md), [w7_simd_riscv_linux_qemu_report_2026-12-07.md](../../09_report/perf/w7_simd_riscv_linux_qemu_report_2026-12-07.md), [w7_simd_compiler_zero_overhead_2026-12-07.md](../../09_report/perf/w7_simd_compiler_zero_overhead_2026-12-07.md), [w7_simd_zero_app_change_db_http_2026-12-07.md](../../09_report/perf/w7_simd_zero_app_change_db_http_2026-12-07.md), [w8_simd_lexical_provider_report_2026-12-07.md](../../09_report/perf/w8_simd_lexical_provider_report_2026-12-07.md), [w8_gpu_hybrid_parser_profile_2026-12-07.md](../../09_report/perf/w8_gpu_hybrid_parser_profile_2026-12-07.md), [w9_native_lexical_compose_profile_2026-12-07.md](../../09_report/perf/w9_native_lexical_compose_profile_2026-12-07.md), [w9_vulkan_amd_hybrid_parser_profile_2026-12-07.md](../../09_report/perf/w9_vulkan_amd_hybrid_parser_profile_2026-12-07.md)

---

## 5. SSpec Acceptance Suite & Manual Mapping

| Section 7 Acceptance Group | Executable SSpec (`test/`) | Generated Manual (`doc/06_spec/`) | Owning Lane |
|---|---|---|---|
| Producer & runner identity | `test/03_system/compiler/qualification/producer_identity_and_a16_spec.spl` | `doc/06_spec/03_system/compiler/qualification/producer_identity_and_a16_spec.md` | `PERF-Q1-BOOT` |
| Dense & strict arithmetic | `test/05_perf/qualification/dense_and_strict_arithmetic_spec.spl` | `doc/06_spec/05_perf/qualification/dense_and_strict_arithmetic_spec.md` | `PERF-Q3A-MIR` |
| Ownership & reload | `test/05_perf/qualification/ownership_and_reload_spec.spl` | `doc/06_spec/05_perf/qualification/ownership_and_reload_spec.md` | `PERF-Q3B-LIFE` |
| Search & tile boundaries | `test/05_perf/qualification/search_and_tile_boundaries_spec.spl` | `doc/06_spec/05_perf/qualification/search_and_tile_boundaries_spec.md` | `PERF-Q5A-SIMD` |
| HTTP, database & rendering | `test/05_perf/qualification/http_db_and_rendering_spec.spl` | `doc/06_spec/05_perf/qualification/http_db_and_rendering_spec.md` | `PERF-Q5D-HTTP-DB` |
| JS, SS, WASM & Rust Seed | `test/05_perf/qualification/web_wasm_and_seed_perf_spec.spl` | `doc/06_spec/05_perf/qualification/web_wasm_and_seed_perf_spec.md` | `PERF-Q5B-WEB-SEED` |
| Statistical & storage gates | `test/05_perf/qualification/statistical_and_storage_gates_spec.spl` | `doc/06_spec/05_perf/qualification/statistical_and_storage_gates_spec.md` | `PERF-Q2-HARNESS` |

Formal invariants (Lean/TLA+): bounds/range proof soundness (`Q3A`), handle generation/lifetime invariants (`Q3B`), and disk-cache generation state machine (`Q4`).

---

## 6. Mandatory Verification Gates Per Lane

1. `sh scripts/build/build-carbon-libs.shs --check-versions` (`16/16` packs, `0` cycles).
2. `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`.
3. `find doc/06_spec -name '*_spec.spl' | wc -l` equals `0`.
4. `SIMPLE_LIB=src <runtime> check src/compiler src/lib src/app/mcp src/app/simple_lsp_mcp`.
5. `SIMPLE_LIB=src <runtime> test test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl --mode=interpreter` (`CLI_MAIN_CLOSURE_CEILING ≤ 1669`).
6. `SIMPLE_LIB=src <runtime> test test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter`.
7. Lane-owned unit/integration/perf specs (`≥95%` branch coverage in changed proof/lowering helpers, `≥85%` in integration targets) + C/Rust selfchecks where runtime files changed.
