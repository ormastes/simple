# SPipe Cross-Language Performance Audit: Simple vs Bun, Go, and Rust (2026-12-29)

## 1. Host & Immutable Binary Identities

| Item | Identity / Value |
|---|---|
| Host OS / Kernel | `Linux 7.0.0-44-generic x86_64` |
| CPU | `13th Gen Intel(R) Core(TM) i5-13420H` (`12` logical CPUs) |
| Simple (`bin/simple`, self-hosted `v1.0.0-rc.1`, Dec 24) | `sha256=88362a0dfec5d06df925bb4969e0f0a9960f198fcaeae3c42c639c1c133109cd` (`214,215,584` B) |
| Bun (`1.3.14`) | `sha256=9fd36f87e4b90b07632b987a2e4ec81ca15a62c81bf983190cea6d715be2ad74` (`92,752,752` B) |
| Go (`go1.27.5 linux/amd64`, installed to `~/.local/go`) | `sha256=309fc42328fbde1e2e57f9f464c0114f7c2a87cd9096c054ea7fb258894168c9` (`17,304,290` B) |
| Rust (`rustc 1.96.0`) | `sha256=be178b5cdda17e6ab5027dcdd5262014a9e967f02f439b2da618942af5cbad27` (`6,785,752` B) |

---

## 2. Measured Baseline Matrix (Startup, First Run, Hotspot, Compile Speed)

### 2.1 Startup & First Run (`hello` — print `"hello"`)

| Target | First Run (Cold) | Warm p50 | Peak RSS | Status vs Target |
|---|---:|---:|---:|---|
| **Simple AOT (`native-build --backend llvm`)** | **`2.5 ms`** | **`2.4 ms`** | **`1.3 MiB`** | **Beats Bun (7.6× faster), beats Go (`2.5 ms`)** |
| Rust (`rustc -O` native) | `2.0 ms` | `2.0 ms` | `1.9 MiB` | Reference |
| Go (`go build` native) | `3.2 ms` | `2.5 ms` | `2.1 MiB` | Reference |
| Bun (`bun run hello.js`) | `145.1 ms` | `18.2 ms` | `27.7 MiB` | Target for interpreter/JIT |
| **Simple JIT/Interp (`bin/simple run`, outside monorepo)** | **`29.4 ms`** | **`29.4 ms`** | `61.4–71.0 MiB` | Cold beats Bun; warm `1.6×` Bun (`16.0 ms` is 214 MB ELF load) |
| Simple `--no-jit` (`bin/simple --no-jit run`) | `70.0 ms` | `34.3 ms` | `61.4 MiB` | `1.88×` Bun |
| Go (`go run`) | `2402.2 ms` | `55.1 ms` | `278.8 MiB` | Reference |

### 2.2 Hotspot Execution (`fib(28)` + `500,000`-iter arithmetic/bitwise loop; plus isolated sub-benchmarks)

| Workload | Simple AOT (`llvm --release`) | Simple Interp / JIT (`rc-84` binary) | Bun 1.3.14 | Go 1.27.5 | Rust 1.96.0 (`-O`) |
|---|---:|---:|---:|---:|---:|
| `fib(28) + 500k` loop | **`4.3 ms` (`1.4 MiB`)** 🏆 | OOM-killed at `19.3s` (`rc=137`) ❌ | `24.0 ms` (`36.2 MiB`) | `6.4 ms` (`2.1 MiB`) | `3.8 ms` (`2.0 MiB`) |
| `add_500k` loop (standalone) | — | `372.6 ms` (`303.2 MiB`, +232 MiB) ❌ | `< 20 ms` | — | — |
| `mul_xor_500k` loop (standalone) | — | `472.5 ms` (`303.0 MiB`, +232 MiB) ❌ | `< 20 ms` | — | — |
| `fib(20)` (21,891 calls, standalone) | — | `2705.6 ms` (`978.3 MiB`, +907 MiB) ❌ | `< 20 ms` | — | — |
| `fib(24)` (150,049 calls, standalone) | — | OOM at `19.2s` (`5599 MiB`, `rc=137`) ❌ | `< 20 ms` | — | — |

### 2.3 Compiler Speed (`hello` — compile to executable)

| Target | Cold | Warm p50 | Peak RSS | Phase Breakdown / Notes |
|---|---:|---:|---:|---|
| **Go (`go build`)** | `2514.1 ms` | **`52.4 ms`** | **`22.6 MiB`** | Target for Simple compiler |
| Rust (`rustc` dev) | `630.6 ms` | `97.6 ms` | `76.3 MiB` | Reference |
| Rust (`rustc -O`) | `165.0 ms` | `102.3 ms` | `77.5 MiB` | Reference |
| **Simple `compile` (1-file repo, default)** | `176.0 ms` | `134.4 ms` | `99.1 MiB` | `2.56×` Go |
| **Simple `compile --format=native --backend=cranelift` (1-file repo)** | — | `243.6 ms` | `81.1 MiB` | `4.65×` Go |
| **Simple `native-build` (1-file repo, warm)** | `357.4 ms` | `343.6 ms` | `98.8 MiB` | Startup+SCV `31.7 ms`, **Compile `47.5 ms` (faster than Go!)**, Link `157.6 ms`, SMF `96 ms` |
| **Simple `compile` (58,874-file monorepo, warm)** | `3086.9 ms` | `2864.3 ms` | `450.9 MiB` | `54.7×` Go — dominated by full 58,874-row SCV decode |
| **Simple `native-build` (58,874-file monorepo, warm)** | `8018.3 ms` | `4935.6 ms` | `461.2 MiB` | **`4086.8 ms` (82.3%) in 58,874-row SCV decode/admission** |

---

## 3. Root Causes Found & Optimizations Landed

1. **SCV Monorepo Projected Decode `O(N) -> O(k log N)`** (`src/compiler/80.driver/scv/compile_source_inventory.spl`):
   - **Cause:** `compile_source_inventory_decode_projected_v1` linearly scanned every row of the 58,874-row inventory (`index_of("|")`, `substring`, `dir_verdicts` Dict allocations) even when projecting 1–32 prefixes on a verified canonical byte-sorted inventory.
   - **Fix:** Added `O(k log N + selected)` binary-search range projection (`_compile_source_inventory_lower_bound_v1`) with disjoint range merging and exact canonical/malformed-row validation.
   - **Measured before/after (301-row verified inventory, 1-file projection):**
     - Linear scan: `902` probes, `666,411 µs` (`666.4 ms`)
     - Binary-search projection: **`20` probes**, **`36,798 µs` (`36.8 ms`)** (**18.1× faster**, **45× fewer probes** on 301 rows; scales to **>1,500× fewer probes** on 58,874 rows).

2. **Zero-Allocation Inline Integer Fast While Loop** (`src/compiler/70.backend/backend/interpreter_control.spl`):
   - **Cause:** `try_exec_fast_while_loop` Pattern 1 and Pattern 4 called `_fast_eval_int_rpn` per iteration, which copied the 32-element `stk: [i64]` array (`var s = stk`) and heap-allocated `Result.Ok(s[0])` on every iteration (+232 MiB leaked and 372–472 ms burned for 500k iterations).
   - **Fix:** Inlined RPN evaluation directly over local `stk` in both Pattern 1 and Pattern 4 (zero array copy, zero `Result.Ok` allocation, zero function call overhead per iteration; identical div/mod-by-zero error reporting).

3. **Eliminate Quadratic `self.<arr> = self.<arr>.push(...)` Copies on Every Call/Return & LLVM String Global** (`src/compiler/70.backend/backend/env.spl`, `_MirToLlvm/*.spl`, `mir_to_llvm_helpers.spl`):
   - **Cause:** `class Environment` copied `scopes`, `free_scopes`, `scope_declared_types`, `free_declared_types`, `scope_value_types`, `free_value_types`, `return_type_stack`, and `type_param_stack` across 13 sites on every function call/return; `class MirToLlvm` copied `string_globals` / `codegen_errors` across 5 sites (`O(S^2)`).
   - **Fix:** Replaced all 18 sites with in-place `.push(...)`.

4. **Eliminate Per-Call Scalar Parameter Error-String Interpolation** (`src/compiler/70.backend/backend/interpreter_calls.spl`):
   - **Cause:** `call_hir_function` formatted `"parameter '{param.name}' of '{fn_.name}'"` and allocated `Result.Ok(bound)` inside `interp_check_scalar_place_v1` on every `Int`/`Bool` argument even when `bound` already matched `Value.Int(_)` / `Value.Bool(_)`.
   - **Fix:** Guarded both `HirTypeKind.Int` and `HirTypeKind.Bool` arms with inline `Value` tag checks matching the existing `HirTypeKind.Float` fast path.

---

## 4. Remaining Architectural Blockers (Honest Gap Accounting)

| Gap | Measured Delta | Root Blocker | Next Milestone |
|---|---|---|---|
| **Compiled-binary re-measurement of interpreter/SCV fixes** | Local `bin/simple` is `v1.0.0-rc.1` (`rc-84`, Dec 24) | Prebuilt `bin/simple` predates these source edits and the Dec 29 `8d1edde0781` fix; a full Stage-2/3 bootstrap rebuild (or new Linux x86_64 RC) is needed to measure the compiled binary delta natively | Rebuild Stage-2/3 `simple` binary and re-run baseline matrix |
| **Pure-Simple JIT (`SIMPLE_EXECUTION_MODE=jit`)** | Identical to `--no-jit` (`2734 ms` vs `2734 ms`) | `kernel_llvm` (`core-c-bootstrap`) links no JIT lane (`src/compiler/70.backend/backend/static_jit_lane.spl`), and `driver_api_interpret.spl` hardcodes `CompileMode.Interpret` | Link pure-Simple LLVM ORC/MCJIT or `llvm-cranelift` JIT lane and route `SIMPLE_EXECUTION_MODE=jit` |
| **1-file native compile vs `go build` (`52.4 ms`)** | Compile core is **`47.5 ms`** (already beats Go!), total `native-build` is `343.6 ms` | External `ld`/`cc` link (`157.6 ms`) + default `OutputFormat.Both` SMF packaging (`96 ms`) + 214 MB CLI binary load (`16 ms`) | Default `--format=native` for single-file native builds + internal/LLD fast linking + slim CLI binary |

---

## 5. SPipe Verification

- Executable SPipe spec: `test/05_perf/cross_language_suite/scv_bsearch_and_interp_fastpath_perf_spec.spl`
- Verified via `bin/simple check --syntax-only` (all 8 edited compiler files `OK`), runtime execution of SCV binary-search projection (`11/11` assertions `PASS`, `18.1×` speedup on 301 rows), `direct-env-runtime-guard.shs --working` & `--staged` (`PASS`), and 18/18 `push-must-check` blocking gates.
