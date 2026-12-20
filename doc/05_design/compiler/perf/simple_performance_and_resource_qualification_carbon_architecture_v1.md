# Design – Carbon-Aligned Performance & Resource Qualification Architecture (v1)

**Date:** 2026-12-07 (KST)  
**Status:** Active  
**Branch / Audited Head:** `release/1.0.0` at `0974fe9f715`  
**Source Proposal:** [simple_performance_and_resource_qualification_plan_2026-12-07.md](../../../03_plan/compiler/perf/simple_performance_and_resource_qualification_plan_2026-12-07.md)  
**Carbon Review & Replan:** [simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md](../../../03_plan/compiler/perf/simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md)  
**Carbon Agent Tasks:** [simple_performance_and_resource_qualification_carbon.md](../../../03_plan/agent_tasks/simple_performance_and_resource_qualification_carbon.md)

---

## 1. System Architecture & Shared Pass Pipeline

Optimization facts live centrally in shared MIR (`compiler_mir`); instruction selection, vector width, calling convention, and cost models live in each backend (`compiler_codegen`); execution tiers (`LLVM AOT`, `Cranelift JIT`, `Interpreter/ExecIR`, `SMF Loader`) share hotness counters and ABI/layout identities; and every executable claim flows through a single fail-closed 4-axis qualification pipeline (`peer-qualification-v2` + `QualificationReceiptV2`).

```mermaid
flowchart TD
    F["Frontend Typed HIR"] --> M["Shared MIR Facts & Passes (DenseLayoutFactV1)"]
    R["Runtime Layout & ABI Contracts (C + Rust Twins)"] --> M
    M --> A["LLVM AOT (clang/lld/mold)"]
    M --> J["Cranelift JIT"]
    M --> I["Interpreter & ExecIR"]
    M --> L["SMF Mmap Loader"]
    J --> H["Shared Hotness & Tier Promotion Policy"]
    L --> H
    H --> O["Optimizing Tier (LLVM / Inliner / Vectorizer)"]
    O --> L
    O --> J
    A --> Q["4-Axis Qualification Harness (run-carbon-96-matrix.shs)"]
    J --> Q
    I --> Q
    L --> Q
    Q --> V["peer-qualification-v2 SDN & Atomic Index"]
    V --> G["QualificationReceiptV2 & Release Promotion Gate"]
```

---

## 2. Component 1 — Shared MIR Representation, Bounds, Alias Proofs & A16 ABI

**Owners:** `compiler_mir` (`src/compiler/50.mir/`, `src/compiler/60.mir_opt/`), `compiler_codegen` (`src/compiler/70.backend/`)

1. **`DenseLayoutFactV1` & Pass Sequence:**
   - Pass order: normalize typed aggregates → representation inference (`u8/i8/u16/i16/u32/i32/u64/i64/f32/f64/bool`, fixed local arrays vs generic tagged arrays) → alias/effect/escape facts → scalar replacement → bounds/range proofs → loop versioning/hoisting → runtime intrinsic selection → inlining/SSA → vectorization/cost model → post-link backend validation.
   - Propagate length, capacity, stride, signedness, alignment, and ownership across typed calls, aliases, returns, and monomorphized generics; invalidate on any unanalyzed call or callback mutation.
2. **Checked Loop Hoisting & Fallback Preservation:**
   - Hoist receiver/type/length/bounds guards to loop preheaders **only** when dominance, non-trapping execution, lifetime, effects, and integer range prove legality.
   - Zero-trip loops must observe original exceptions and evaluation order.
   - Always emit a guarded fast loop alongside the preserved checked original loop on guard failure (`never` disable checks globally).
3. **TODO 759 Checked Byte Access (`A03` Sieve):**
   - Qualify checked byte reads and writes separately (`rt_array_set` / `rt_bytes_u8_at`). Require a discarded dominating bounds guard on the exact same receiver, canonical length, and index with zero intervening effects.
   - Enforce exact error-order parity between bounds panic (`exit 1`) and element-type mismatch (`exit 70`), covering negative indices, out-of-range indices, invalid handles, non-integer values, and packed vs generic layouts while preserving standalone lenient reads.
4. **Strict FP64 & `A16` Callback ABI:**
   - Default FP64 loops (`A13` dot, `A14` matrix) preserve strict accumulation order, NaN/Inf special-value behavior, and zero boxing before introducing an explicitly opted-in relaxed/vectorized contract.
   - Integrate the raw/tagged callback ABI adapter ([callback_trampoline.spl](../../../../src/compiler/70.backend/backend/callback_trampoline.spl) and backend call lowering) into ordinary AOT, JIT, and SMF builds and verify `36/36` `A16` controls on the admitted producer.
   - Cache keys must encode target ISA, runtime ABI, compiler/backend identity, GC/nogc profile, layout version, FP mode, and proof dependencies; validate identities after linking/loading.

---

## 3. Component 2 — Runtime Ownership, Float Unbox & Tree Lifetime

**Owners:** `src/runtime/runtime_native.c`, `src/compiler_rust/runtime/src/value/`, `simple_common`

1. **Unboxed Numeric & Fixed-Array Placement:**
   - Eliminate per-step `[f64]` boxing in `N-body`, `Matmul`, `Spectral norm`, and `A13` via packed `double*` storage, fixed local arrays (`Fannkuch`), and register scalarization.
   - Apply recent native struct, generic-copy, and array-drop fixes identically across pure-Simple, Rust seed, and LLVM/Cranelift backends.
2. **Tree & `Option`/`Result` Representation:**
   - Benchmark `Binary trees` under reference GC, deterministic ownership where legal, and explicit pool/index/arena modes; verify `Option<Box<Node>>` nullable-pointer niche eligibility without breaking shared-node alias or destruction order.
3. **Single-Probe Maps & Zero-Allocation Fixed-Schema JSON (`A06`, `A10`):**
   - Separate insert, lookup, overwrite, and growth; enforce single-probe entry/upsert semantics with bounded slot lifetimes (never retain slot pointers across resize, reentrant callbacks, or concurrent mutation).
   - For `A10` fixed-schema JSON (`471.710 ms` gen / `372.593 ms` parse on 100K records), add borrowed immutable span slices, pre-sized output writers, and zero-intermediate-token fast paths while retaining general DOM-to-DOM comparison.
4. **Residual Live-Byte Accounting:**
   - Track allocation count, bytes allocated/freed, retained capacity, peak live bytes, allocator reserved bytes, large allocations, and per-batch residual live bytes across returns, exceptions, cancellation, hot replacement, GC/nogc modes, float overwrites, and nested aggregate drops.

---

## 4. Component 3 — Compiler Build, Linker Layout & SMF Loader Lifecycle

**Owners:** `compiler_driver` (`src/compiler/80.driver/`), `70.backend/linker/`, `99.loader/`, [fiber_scheduler.spl](../../../../src/lib/common/task_runner/fiber_scheduler.spl)

1. **Sub-500 ms Warm-Library Fresh-App Build (`≤500 ms` Gate):**
   - Eliminate the `11.697 s` non-worker driver startup/metadata overhead measured in WSL (`14.430 s` total fresh-app build): coalesce repeated metadata reads, incrementally freeze accessed inputs, decouple SCV/Git attribution from build critical paths, and bind [library_unit_static_v1.spl](../../../../src/compiler/80.driver/driver_build/library_unit_static_v1.spl) (`StaticUnits` `lib<unit>.a` via [carbon_lib_packs.sdn](../../../../config/build/carbon_lib_packs.sdn)) with `FiberSchedV1` 7-lane byte-bounded backpressure.
   - Prove genuine warm-library `STORE`/`HIT` reuse using unchanged dependency object digests, inodes, mtimes, hit witnesses, and edited-library invalidation tests.
2. **Minimal Binary Footprint & Private RSS Attribution:**
   - Attribute the `M00` same-object link layout gap (`23,080 B` `lld` vs `49,504 B` `mold`) across section headers, page alignment, unwind, rodata, padding, and rooted symbols using `llvm-size`/`llvm-readobj`/linker maps.
   - Compare empty, hello, argv, arithmetic, array, dict, text/file, and tiny TUI/GUI builds with Spy off/on and debug off/on factorially; lazily initialize cold providers without hiding latency spikes inside the first user request; measure 1/10/100 idle and active workers via Linux `smaps`/`smaps_rollup` PSS/private bytes (Windows working set/private committed, macOS physical footprint, BSD/SimpleOS equivalents).
3. **SMF Loader Teardown & Disk-Cache Regressions:**
   - Root-cause and fix the Wave 3 tradeoffs reported in [jit_compiler_mem_storage_perf_wave3_2026-12-06.md](../../../09_report/jit_compiler_mem_storage_perf_wave3_2026-12-06.md): loader destroy `+23.1%` peak RSS (`279,392 → 343,960 KiB`) and disk-cache admission `+30.2%` p50 (`20.451 → 26.628 ms`).
   - Keep read-only sections `mmap`-shareable, batch relocations by page and target, limit concurrent live generations, retire old images atomically only after the final active frame/handle exits, and make byte-bounded cache eviction safe under concurrent readers and interrupted writers.

---

## 5. Component 4 — SIMD Text Search Selectivity & STile GPU Crossover

**Owners:** `src/runtime/providers/vector/` ([text_level_kernels.c](../../../../src/runtime/providers/vector/text_level_kernels.c)), `src/lib/nogc_async_mut/gpu/`

1. **Three-Byte Selective Filter & Density Fallback (`VectorFindSelectivityPolicyV1`):**
   - Current `find_first`/`find_last` filter solely on `eq_mask(n[0]) & eq_mask(n[span])`, causing `100%` candidate verification on `aaaaaaaaaaaaaaxa` (`6,084.57 µs` vs glibc `2,536.43 µs`, `2.459×`).
   - **Design:** Select a third interior discriminating index `mid` at pre-loop setup where `n[mid] != n[0]` and `n[mid] != n[span]` (picking the byte furthest from `0`/`span`, or any differing byte when `n[0] == n[span]`), and evaluate `eq_mask(h + i, n[0]) & eq_mask(h + i + span, n[span]) & eq_mask(h + i + mid, n[mid])` before calling `bytes_equal`.
   - When no differing byte exists (`n` is all identical bytes) or observed candidate density exceeds a frozen threshold on non-holdout corpora, switch to a single-byte SIMD scan / Two-Way scalar fallback rather than running `W` full comparisons per block.
   - Verify against a scalar oracle for `nlen = 0..128`, unaligned haystacks, masked vector tails, page boundaries, misses, near-tail mismatches, both Appendix A corpora, and public dispatcher hit counts.
2. **STile GPU Route & Plan-Cache Separation:**
   - Separate public API, vendor-backed provider (`cuBLAS`/`cuBLASLt`/`CuTe`/`TileLang`), and pure-Simple generated kernels with identical precision/error contracts.
   - Key tuning on device, dtype, shape, alignment, layout, and epilogue; select `256³` small-tile vs `1024³` fused kernels by measured crossover; bound plan-cache bytes and reuse workspace; isolate compilation and H2D/D2H transfers from kernel-only GPU events while including them in first-result timing and peak VRAM receipts.

---

## 6. Component 5 — Application Stack Optimization (Interp/JIT, Web/JS/SS/WASM, HTTP/DB, GUI)

**Owners:** `compiler_interp`, `simple_nogc_sync_mut/{js,ui,database}`, `simple_nogc_async_mut/http`, `src/app/ui.browser/`

1. **Interpreter, ExecIR & JIT:** Cache lexically resolved slots, reuse bounded frames, quicken verified bytecode, and guard monomorphic/bounded-polymorphic ICs; promote only when estimated remaining calls amortize compile CPU and code-cache bytes; verify OSR/deopt frame reconstruction before enabling.
2. **JS, SimpleScript, DOM & WASM:** Add guarded object shapes and bounded polymorphic property caches to eliminate the `7.914 s` / `26.728 s` object fallback; preserve JS UTF-16 code-unit indexing and lone surrogates over UTF-8 internal storage + lossless exception sidecar; batch DOM transfers and release cross-runtime handles on navigation/cancellation; predecode WASM hot streams once per validated module, hoist memory bounds checks (invalidated on `memory.grow`), and rerun identical binaries against V8 and Wasmtime.
3. **HTTP & Database Services:** Wire SIMD CRLF/UTF-8 scan providers into borrowed-span HTTP headers with bounded per-connection backpressure and independent load generation; separate DB index lookup, vectorized scan/bitmap, execution, WAL/`fsync`, group commit, checkpoint, and crash recovery under matched isolation and durability.
4. **GUI & Browser Rendering:** Enforce hard byte budgets on GUI scratch pools, keep offscreen device residency across frames with fence-ordered surface release, and separate on-screen present from pixel readback; close Chromium asset/layout coverage gaps (`42.58–93.95%` tol8 agreement) before claiming browser latency wins or running Speedometer.

---

## 7. Component 6 — 4-Axis Qualification Harness (`peer-qualification-v2`) & Atomic Publication

**Owners:** [peer_receipt.spl](../../../../src/lib/common/spec/evidence/format/peer_receipt.spl), [run-carbon-96-matrix.shs](../../../../scripts/perf/run-carbon-96-matrix.shs), `test/05_perf/`

1. **Additive `peer-qualification-v2` SDN Schema:**
   - Extend `peer_receipt.spl` without breaking existing `cross-language-suite-v1` / `cross-language-full-matrix-v1` / `interp-jit-vs-bun-python-v1` readers.
   - Include all 5 required field groups (`Identity`, `Correctness`, `Samples`, `Resources`, `Verdict`) with explicit `null` + `unavailable_reason` support so unsupported OS/HW counters never coerce to `0`.
   - Enforce statistical aggregation rules in pure Simple: `≥30` paired-block CI computation, individual `win`/`match`/`loss`/`inconclusive`/`invalid`/`missing` verdicts surviving aggregation, and invalidation on checksum failure, tier fallback, or wrong input oracle.
2. **`run-carbon-96-matrix.shs` Repairs & Coverage Counters:**
   - Fix `CMP-INT-04` to `fib(28)` (matching catalog) and `CMP-LDR-19` to assert canonical `Simple v<version>`.
   - Replace the single static `catalog_items: 96` field with explicit machine-discovered counters: `defined_cases`, `executable_cases`, `run_cases`, `correct_cases`, `peer_comparable_cases`, and `current_release_cases`.
   - Separate `latest_attempted_sha` from `latest_qualified_sha`; cancelled or failed CI updates status only and **never** replaces the last validated index.
   - Bind new domain families (`PERF-ARRAY`, `PERF-ABI`, `PERF-MAP`, `PERF-LIFE`, `PERF-TREE`, `PERF-TEXT`, `PERF-NUM`, `PERF-SYNC`, `PERF-IO`, `PERF-APP`, `PERF-BOOT`, `PERF-HOT`) through the existing traceability registry.

---

## 8. Component 7 — Startup Ladder, `package.sdn` App Config Hints, `spm` Scaffolding & Rust Seed Fixes

**Owners:** `src/app/spm/`, `src/compiler/70.backend/backend/llvm_native_link_hosted_support.spl`, `src/compiler_rust/compiler/src/{codegen/mir_inline.rs,interpreter_call/core/function_exec.rs}`

1. **6-Tier Startup & Binary Ladder (`exit`, `hello`, `hello-args`, `hello-file`, `tui-core`/`gui-core`, `tui-heavy`/`gui-heavy`):**
   - Separate crash-handler setup from `spl_init_args` argv capture/filtering and file/mmap preloading so binaries without `uses_args` or `uses_file_mmap` omit those runtime dependencies and sections at link time.
   - Archive C runtime objects (`libsimple_rt.a`), apply `--gc-sections --icf=all`, widen `llvm_native_prefers_size_linker_v1` beyond 1-object links for size/prod Linux `core-c-bootstrap` builds, and default prod builds to `--strip-all` (separate debug symbols).
   - Compare every tier against C (`gcc`/`clang -O3`), Rust, Python, Node, Java (marking absent peers `unavailable`) in [startup_ladder_opponents_2026-12-07.md](../../../09_report/perf/startup_ladder_opponents_2026-12-07.md) (updated in Wave 5A with `spl_init_args`, `--as-needed`, and `runtime_native.c` section splitting), and track remaining >10% opponent gaps and architecture shifts in [carbon_wave4_gap_and_architecture_ledger_2026-12-07.md](../../../09_report/perf/carbon_wave4_gap_and_architecture_ledger_2026-12-07.md).
2. **`package.sdn` Hints & `simple spm` Project Scaffolding:**
   - Extend `SpmManifest` (`src/app/spm/manifest.spl`) with optional SDN `app_profile:` / `build_hints:` sections (`profile`, `uses_args`, `uses_file_mmap`, `startup_extensions`, `ui_tier`, `gc_mode`, `strip`, `linker_policy`) while keeping all existing `package.sdn` manifests valid.
   - Extend `spm init [--profile <kind>] [--dir <path>] [-y|--yes]` and `spm create` / `spm new` (`cmd_init.spl`, `main.spl`) to generate project directories (`src/`, `test/`), a profile-matched `src/main.spl`, and pre-populated `package.sdn` hints.
3. **Rust Seed Big Perf Bugs (`PERF-Q5B-WEB-SEED`):**
   - Eliminate whole-module MIR cloning in `inline_outlined_lambda_calls` (`mir_inline.rs:944`) by moving `MirFunction`s via `std::mem::take` matching `inline_in_pool`.
   - Short-circuit `park_written_back_arguments` / `write_back_mutable_arguments` in `function_exec.rs` whenever no parameter is `mut` or container writeback-eligible, eliminating 5–8 heap allocations (`Vec`, `HashSet`, `HashMap`) per non-`FastFn` call.
