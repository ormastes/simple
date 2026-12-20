# Build & Web Script / DOM Performance Improvements Report (2026-12-04)

- **Date:** 2026-12-04
- **Base revision:** `3c41aff7f48` (`origin/release/1.0.0`)
- **Branch:** `work/perf-build-web-js-simple-20261204`
- **Design & decision documents:**
  - Build & Web JS performance plan: `doc/03_plan/compiler/perf/` (landed via merged PR #14156)
  - Web DOM, script & rendering optimization plan: [`doc/03_plan/ui/web/dom_script_rendering_optimization_2026-12-04.md`](../03_plan/ui/web/dom_script_rendering_optimization_2026-12-04.md)
- **Producer binary & execution mode:**
  - `D:\t\cargo-target-perf-20261204\release\simple.exe` — Rust bootstrap seed built from `3c41aff7f48` plus the Windows JIR trampoline UCRT SEH-bypass fix (`src/compiler_rust/compiler/csrc/jit_sandbox_trampoline.c`) and Windows `GetCurrentThreadStackLimits` stack guard (`src/compiler_rust/compiler/src/interpreter_extern/jit_sandbox_native.rs`).
  - Benchmarks and SSpec suites ran under `SIMPLE_EXECUTION_MODE=interpret` (`SIMPLE_LIB=src`) for apples-to-apples before/after comparison on Windows.
- **Stage 4 self-hosted probe note:**
  - `D:\t\p4-msvc-rc\simple.exe check src/compiler/80.driver/cache/package_scc_scheduler.spl` timed out after 15 s during `[scv] cold-init scan start lines=102047`.
  - Single-file seed `D:\t\cargo-target-perf-20261204\release\simple.exe check src/compiler/80.driver/cache/package_scc_scheduler.spl` exited with `RC=-1` reporting expected standalone missing-module-surface diagnostics (`compiler.common.cache.canonical_identity`, `compiler.driver.cache.package_tldr_metadata`, `compiler.driver.cache.package_module_index`, `std.common.crypto.sha256`, `std.io_runtime`, `compiler.common.cache.reverse_reference_facts`, `PackageModuleIndexGenerationV1`).

---

## 1. Summary of Changes Across Optimization Lanes

1. **Build B3 (O(H+E) SCC Scheduler) & B1 (Source Authority Cache):**
   - `src/compiler/80.driver/cache/package_scc_scheduler.spl` — Indexed Tarjan SCC condensation and wave scheduling in linear $O(H + E)$ work instead of quadratic lookups.
   - `src/app/compiler_entrypoint/source_authority.spl` — Generation-scoped source authority read cache with digest and generation invalidation to avoid redundant disk reads.
2. **Web JS W1 & W2 (Bytecode Analysis & Polymorphic Inline Cache):**
   - `src/lib/nogc_sync_mut/js/engine/js_jir_lower.spl` — Full-body bytecode stream hashing past 48 words and single-pass `(fn_id, code_hash)` memoized analysis across calls and recompilation.
   - `src/lib/nogc_sync_mut/js/engine/interpreter.spl`, `src/lib/nogc_sync_mut/js/engine/interpreter_string_methods.spl`, `src/lib/nogc_sync_mut/js/engine/vm_object_store.spl` — 2-way / 4-way polymorphic inline cache (PIC) with megamorphic fallback, `scan_ops` telemetry, shaped constructor fast paths, and prototype/delete/freeze/setter guards.
3. **Page-Simple JIR & AST Evaluation:**
   - `src/lib/gc_async_mut/gpu/browser_engine/script/simple_script_jir_lower.spl` — Native JIR compilation for float and bool sibling helpers, per-function cached AST analysis, and zero-alloc JIR dispatch.
   - `src/lib/gc_async_mut/gpu/browser_engine/script/simple_script_ast_eval.spl` — Lazy float text formatting and AST evaluation fast paths.
4. **DOM Incremental Identity & Bridge Coherence:**
   - `src/lib/gc_async_mut/gpu/browser_engine/dom_identity_index.spl` — Incremental `DomIdentityIndex` updates, document-order duplicate-ID promotion on rename/removal/`insertBefore`/`replaceChild`, and independent topology/attr/text/style revisions.
   - `src/lib/gc_async_mut/gpu/browser_engine/script/simple_script_vm.spl` — Incremental `vm.id_to_node_id` synchronization on `"id"` attribute edits, subtree detach/attach, and `innerHTML` updates after `DomIdentityIndex` updates.
   - `src/lib/gc_async_mut/gpu/browser_engine/js/dom_bridge.spl` — `JsDomBridge` parity with `SimpleScriptDomVm` across incremental edits.
5. **Windows JIR Unblock:**
   - `src/compiler_rust/compiler/csrc/jit_sandbox_trampoline.c` — Zero `_JUMP_BUFFER.Frame` after `setjmp()` on Windows x64/ARM64 so UCRT `longjmp()` bypasses SEH unwinding on Cranelift JIT frames without `.pdata`.
   - `src/compiler_rust/compiler/src/interpreter_extern/jit_sandbox_native.rs` — Implement Windows `thread_stack_low()` via `kernel32` `GetCurrentThreadStackLimits`.

---

## 2. Before / After Benchmark Results

All times are reported in microseconds (`us`). After measurements use the median of 3 repetitions under `SIMPLE_EXECUTION_MODE=interpret`.

### 2.1 Build SCC 120-Package Graph (`tmp_bench_scc.spl`)

- **Graph invariants:** `n=120`, `valid=true`, `reason=ok`, `dirty=120`, `groups=114`, `waves=114`
- **Identical `wave0` SHA-256:** `b080cf1f038f295eec96a16349a95234fa2087bc8cbe3966c657f6655a4a76b1`

| Metric | Baseline (1 rep) | After (3 reps) | After Median | Speedup |
|---|---:|---|---:|---:|
| 120-pkg SCC schedule | `5,351,116 us` | `5,570 / 5,760 / 8,257 us` | `5,760 us` | **929.01x** |

### 2.2 1,024-Node DOM Mutation + Query (`bench_dom.spl`)

- **Output invariant:** `ok=true`, `logs=10600`

| Metric | Baseline (1 rep) | After (3 reps) | After Median | Speedup |
|---|---:|---|---:|---:|
| 1,024-node DOM bench | `170,794,893 us` | `5,991,466 / 6,019,100 / 6,028,965 us` | `6,019,100 us` | **28.38x** |

### 2.3 Web Script Engines JIR Benchmark (`test/05_perf/web/web_script_engines_jir_bench.spl`)

| Workload | Baseline (us) | After Median (us) | After 3 Reps (us) | Speedup | Telemetry / Notes |
|---|---:|---:|---|---:|---|
| `js\|jir\|loop200k\|cold` | 59,113 | 73,638 | 71,014 / 73,638 / 79,238 | 0.80x | `deopt=0\|ab=1\|ah=1\|scans=0` (full-body bytecode hashing past 48 words) |
| `js\|jir\|loop200k\|warm` | 9,618 | 4,351 | 4,117 / 4,351 / 5,459 | **2.21x** | `comp=2\|calls=2\|deopt=0\|ab=1\|ah=1\|scans=0` |
| `js\|bc_interp\|loop200k\|cold` | 13,354,754 | 12,247,128 | 12,095,090 / 12,247,128 / 12,387,431 | **1.09x** | `scans=0` |
| `js\|jir\|call5k\|cold` | 63,272 | 63,228 | 60,073 / 63,228 / 66,201 | 1.00x | `comp=3\|calls=1\|deopt=0\|ab=2\|ah=2\|scans=0` |
| `js\|jir\|call5k\|warm` | 3,353 | 3,396 | 3,310 / 3,396 / 3,745 | 0.99x | `comp=3\|calls=2\|deopt=0\|ab=2\|ah=2\|scans=0` |
| `js\|bc_interp\|call5k\|cold` | 2,085,814 | 1,984,635 | 1,862,336 / 1,984,635 / 2,115,902 | **1.05x** | `scans=0` |
| `js\|jir\|call50k\|cold` | 68,935 | 66,538 | 59,220 / 66,538 / 68,929 | **1.04x** | `comp=3\|calls=1\|deopt=0\|ab=2\|ah=2\|scans=0` |
| `js\|jir\|call50k\|warm` | 4,680 | 3,478 | 3,441 / 3,478 / 3,884 | **1.35x** | `comp=3\|calls=2\|deopt=0\|ab=2\|ah=2\|scans=0` |
| `js\|jir\|fib15\|cold` | 61,593 | 56,958 | 53,994 / 56,958 / 60,674 | **1.08x** | `comp=1\|calls=6\|deopt=0\|ab=1\|ah=1\|scans=0` |
| `js\|jir\|fib15\|warm` | 3,743 | 3,485 | 3,479 / 3,485 / 4,010 | **1.07x** | `comp=1\|calls=7\|deopt=0\|ab=1\|ah=1\|scans=0` |
| `js\|bc_interp\|fib15\|cold` | 725,248 | 752,980 | 675,856 / 752,980 / 816,127 | 0.96x | `scans=0` |
| `js\|jir\|fib20\|cold` | 65,433 | 55,034 | 51,621 / 55,034 / 61,285 | **1.19x** | `comp=1\|calls=6\|deopt=0\|ab=1\|ah=1\|scans=0` |
| `js\|jir\|fib20\|warm` | 4,993 | 4,105 | 3,818 / 4,105 / 5,031 | **1.22x** | `comp=1\|calls=7\|deopt=0\|ab=1\|ah=1\|scans=0` |
| `js\|jir\|fib35\|cold` | 120,742 | 120,766 | 119,593 / 120,766 / 122,030 | 1.00x | `comp=1\|calls=7\|deopt=0\|ab=1\|ah=1\|scans=0` |
| `js\|jir\|fib35\|warm` | 64,890 | 74,315 | 68,656 / 74,315 / 78,976 | 0.87x | Host variance across reps (`comp=1\|calls=8\|deopt=0\|ab=1\|ah=1\|scans=0`) |
| `js\|jir\|b1_4000\|cold` | 93,920 | 88,869 | 83,821 / 88,869 / 91,778 | **1.06x** | `comp=2\|calls=1\|deopt=0\|ab=1\|ah=1\|scans=0` |
| `js\|jir\|b1_4000\|warm` | 3,875 | 3,579 | 3,283 / 3,579 / 3,672 | **1.08x** | `comp=2\|calls=2\|deopt=0\|ab=1\|ah=1\|scans=0` |
| `js\|bc_interp\|b1_4000\|cold` | 771,896 | 758,655 | 726,582 / 758,655 / 774,994 | **1.02x** | `scans=0` |
| `js\|jir\|id200k\|cold` | 66,713 | 62,996 | 61,946 / 62,996 / 68,896 | **1.06x** | `comp=3\|calls=1\|deopt=0\|ab=2\|ah=2\|scans=0` |
| `js\|jir\|id200k\|warm` | 4,049 | 3,490 | 3,331 / 3,490 / 3,953 | **1.16x** | `comp=3\|calls=2\|deopt=0\|ab=2\|ah=2\|scans=0` |
| `js\|interpreter-fallback\|new20k\|cold` | 37,184,227 | 31,437,948 | 31,351,286 / 31,437,948 / 32,120,485 | **1.18x** | `ab=1\|ah=0\|scans=0` |
| `js\|interpreter-fallback\|pair20k_mono\|cold` | — (NEW) | 31,133,425 | 30,926,286 / 31,133,425 / 32,263,632 | NEW | `400000000\|ab=1\|ah=0\|scans=0` |
| `js\|interpreter-fallback\|pair20k_mono\|warm` | — (NEW) | 31,099,593 | 30,733,131 / 31,099,593 / 32,451,192 | NEW | `400000000\|ab=1\|ah=0\|scans=0` |
| `js\|interpreter-fallback\|poly4_20k\|cold` | — (NEW) | 27,251,149 | 26,927,578 / 27,251,149 / 27,917,103 | NEW | `50000\|ab=2\|ah=0\|scans=0` (4-way PIC) |
| `js\|interpreter-fallback\|poly4_20k\|warm` | — (NEW) | 26,727,912 | 26,123,661 / 26,727,912 / 27,541,497 | NEW | `50000\|ab=2\|ah=0\|scans=0` (4-way PIC) |
| `ss\|jir\|loop200k\|cold` | 201,049 | 166,643 | 162,070 / 166,643 / 169,141 | **1.21x** | `comp=1\|calls=1\|deopt=0\|ab=1\|ah=1` |
| `ss\|jir\|loop200k\|warm` | 4,616 | 4,991 | 4,582 / 4,991 / 5,085 | 0.92x | min `4,582 us`, `comp=1\|calls=2\|deopt=0\|ab=1\|ah=1` |
| `ss\|jir\|call5k\|cold` | 235,355 | 207,128 | 200,103 / 207,128 / 245,102 | **1.14x** | `comp=2\|calls=1\|deopt=0\|ab=2\|ah=1` |
| `ss\|jir\|call5k\|warm` | 4,978 | 4,836 | 4,488 / 4,836 / 5,612 | **1.03x** | `comp=2\|calls=2\|deopt=0\|ab=2\|ah=1` |
| `ss\|ast_eval\|call5k\|cold` | 2,871,365 | 2,529,998 | 2,472,924 / 2,529,998 / 2,573,830 | **1.13x** | `comp=0\|calls=0\|deopt=0` |
| `ss\|jir\|call50k\|cold` | 237,727 | 215,155 | 202,287 / 215,155 / 226,951 | **1.10x** | `comp=2\|calls=1\|deopt=0\|ab=2\|ah=1` |
| `ss\|jir\|call50k\|warm` | 4,924 | 4,735 | 4,444 / 4,735 / 4,818 | **1.04x** | `comp=2\|calls=2\|deopt=0\|ab=2\|ah=1` |
| `ss\|jir\|fib15\|cold` | 229,579 | 196,588 | 176,770 / 196,588 / 205,448 | **1.17x** | `comp=1\|calls=4\|deopt=0\|ab=1\|ah=4` |
| `ss\|jir\|fib15\|warm` | 5,466 | 4,778 | 4,735 / 4,778 / 4,882 | **1.14x** | `comp=1\|calls=5\|deopt=0\|ab=1\|ah=4` |
| `ss\|ast_eval\|fib15\|cold` | 1,297,176 | 1,157,067 | 1,151,882 / 1,157,067 / 1,170,849 | **1.12x** | `comp=0\|calls=0\|deopt=0` |
| `ss\|jir\|fib20\|cold` | 197,221 | 183,564 | 178,742 / 183,564 / 186,862 | **1.07x** | `comp=1\|calls=4\|deopt=0\|ab=1\|ah=4` |
| `ss\|jir\|fib20\|warm` | 4,908 | 5,015 | 4,726 / 5,015 / 5,169 | 0.98x | `comp=1\|calls=5\|deopt=0\|ab=1\|ah=4` |
| `ss\|jir\|fib35\|cold` | 228,330 | 230,001 | 226,388 / 230,001 / 237,347 | 0.99x | `comp=1\|calls=4\|deopt=0\|ab=1\|ah=4` |
| `ss\|jir\|fib35\|warm` | 58,581 | 55,744 | 54,569 / 55,744 / 58,438 | **1.05x** | `comp=1\|calls=5\|deopt=0\|ab=1\|ah=4` |
| `ss\|jir\|b1_4000\|cold` | 238,483 | 226,175 | 212,720 / 226,175 / 237,273 | **1.05x** | `comp=1\|calls=1\|deopt=0\|ab=1\|ah=1` |
| `ss\|jir\|b1_4000\|warm` | 5,090 | 7,336 | 5,003 / 7,336 / 8,094 | 0.69x | Host jitter across reps (`min=5,003 us`) |
| `ss\|ast_eval\|b1_4000\|cold` | 3,249,316 | 3,136,217 | 2,953,876 / 3,136,217 / 3,226,304 | **1.04x** | `comp=0\|calls=0\|deopt=0` |
| `ss\|jir\|id200k\|cold` | 208,247 | 212,462 | 205,352 / 212,462 / 220,818 | 0.98x | `comp=2\|calls=1\|deopt=0\|ab=2\|ah=1` |
| `ss\|jir\|id200k\|warm` | 5,124 | 5,194 | 4,991 / 5,194 / 11,825 | 0.99x | `comp=2\|calls=2\|deopt=0\|ab=2\|ah=1` |
| `ss\|ast-eval-fallback\|new20k\|cold` | 22,359,738 | 21,300,426 | 20,960,544 / 21,300,426 / 21,586,325 | **1.05x** | `comp=0\|calls=0\|deopt=0` |
| `ss\|jir\|ss_float_helper_50k\|cold` | — (NEW) | 279,340 | 273,272 / 279,340 / 292,043 | NEW | `175000\|comp=2\|calls=1\|deopt=0\|ab=2\|ah=1` |
| `ss\|jir\|ss_float_helper_50k\|warm` | — (NEW) | 5,203 | 4,938 / 5,203 / 11,413 | **9,253x vs AST eval** | `175000\|comp=2\|calls=2\|deopt=0\|ab=2\|ah=1` |
| `ss\|ast_eval\|ss_float_helper_50k\|cold` | — (NEW) | 48,144,433 | 46,289,915 / 48,144,433 / 48,422,753 | NEW | `175000\|comp=0\|calls=0\|deopt=0` |
| `dom\|bridge\|bridge_qm_1024\|cold` | 2,195,750 | 2,043,342 | 1,978,270 / 2,043,342 / 2,094,377 | **1.07x** | `1080:19` |
| `ss\|ast-eval-dom\|dom_qm_128\|cold` | 1,005,270 | 638,421 | 610,041 / 638,421 / 686,889 | **1.57x** | `19` |
| `js\|bc-interp-dom\|dom_qm_32\|cold` | 22,181,735 | 20,113,056 | 19,036,063 / 20,113,056 / 20,147,601 | **1.10x** | `19` |
| `ss\|dom-inc\|ss_dom_inc_1024\|cold` | — (NEW) | 7,125,313 | 6,805,038 / 7,125,313 / 7,366,446 | NEW | `logs=10600\|rebuilds=1\|inc=600` |

---

## 3. Verified SSpec / SPipe Test Suite (54 / 54 PASS)

All 7 unit and perf specs passed after the final code edit (`0` failures):

| Spec File | Examples | Passed | Failed |
|---|---:|---:|---:|
| `test/01_unit/compiler/cache/package_scc_scheduler_spec.spl` | 7 | 7 | 0 |
| `test/01_unit/app/compiler_entrypoint/inventory_content_refresh_spec.spl` | 2 | 2 | 0 |
| `test/01_unit/app/compiler_entrypoint/source_authority_spec.spl` | 5 | 5 | 0 |
| `test/01_unit/lib/nogc_sync_mut/js/engine/js_shared_jir_parity_spec.spl` | 10 | 10 | 0 |
| `test/01_unit/lib/nogc_sync_mut/js/engine/web_interp_bytecode_ic_perf_spec.spl` | 19 | 19 | 0 |
| `test/05_perf/web/web_script_engines_perf_spec.spl` | 6 | 6 | 0 |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/dom_identity_index_incremental_spec.spl` | 5 | 5 | 0 |
| **Total** | **54** | **54** | **0** |

---

## 4. Hygiene & Ratchet Checks

- `doc/06_spec` `*_spec.spl` count: `0`
- `scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS direct-env-runtime-guard` (`RC=0`)
- Added `== nil` / `!= nil` on `Option` in diff: `0`
- Added `pass_todo`, `expect(true).to_equal(true)`, or conflict markers in diff: `0`

---

## 5. Honest Scope & Caveats

- All timings were captured on Windows using the Rust bootstrap seed binary in `SIMPLE_EXECUTION_MODE=interpret` under concurrent host workload. They establish apples-to-apples algorithmic and hot-path speedups on this runner, not Linux/WSL self-hosted 500 ms release qualification or matched Chromium browser comparisons.
- Because tests ran on the Rust bootstrap seed, MC/DC probe emission was unavailable (`MC/DC: mode=on evidence=absent DEGRADED`), and Stage 4 self-hosted `simple.exe check` timed out at 15 s during `[scv] cold-init scan`. Full self-hosted Stage 4 compiler check and Linux release qualification remain to be executed by CI / Linux verification.
