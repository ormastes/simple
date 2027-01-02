# Wave O Lane 1 — Live Stage-2 (`S2_WM2`) Verification & Disposition of Common P2 TODOs `#1474`, `#923`, `#1472` (`2027-01-02`)

## 1. Execution Provenance & Tool Identities

- **Lane / Branch:** `rel100-wO-lane1` (`work/rel100-wO-lane1-s2-todo-verify`)
- **Worktree:** `/home/yoon/dev/wt-rel100-wA-lane2`
- **Base Commit (`origin/release/1.0.0`):** `37f770d3f835b575b9cbec42046c2dd082e8fc25`
- **Environment ID:** `linux_x86_64`
- **Admitted Post-Fix Stage-2 LLVM Pure-Simple Compiler (`S2_WM2`):**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wM2_out/stage2/x86_64-unknown-linux-gnu/simple`
  - Version: `Simple v1.0.2` (slim-core, ELF 64-bit LSB non-PIE executable)
  - Source SHA: `f93d6ac92b2434a926ab648890eca4039f73b76e` (includes PR `#22941`, `#22947`, `#22959`, `#22960`, `#22978`)
  - Candidate SHA-256 (`sha256sum`): `e4579aced2c94bd78b0129a45d5aa2fc8297fd2c553fde1c38a66a456f6d5a07`
  - Admission Identity: `540d7ab885e13091d8323502b3de17858ed1917cef90c866c8f03c7e9fdaa90f`
- **Admitted Pre-Fix Stage-2 LLVM Baseline (`S2_WL`, built before PR `#22941`/`#22947`/`#22960`):**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wL_out/stage2/x86_64-unknown-linux-gnu/simple`
  - Source SHA: `bc55a4a803`
  - Candidate SHA-256 (`sha256sum`): `e22c3cbe25d2aae11e8c1639d913d65d454dcb84371bf51c2cc5d05fa5add227`
- **Pinned Spec SHA-256 Digests:**
  - `test/01_unit/compiler/backend/interp_computed_index_ast_repro_spec.spl`: `f8cc879377ef375b78f3272cbcde63881d53d0f0a78409c06c5c32b1ef9c1a0e`
  - `test/01_unit/compiler/resource/resource_sffi_pilot_spec.spl`: `2ec218f55d97382bc780877e90282411df7b9f234a8f5da050693919ad2fd466`
  - `test/01_unit/compiler/workaround_removal/natural_forms_spec.spl`: `568b3ed3a8ae70f3f160f8368a2bd3e2cc52d8a7bd3f898ca42c4dc626b492e3`

---

## 2. Executive Summary & Honest Dispositions

| TODO | Priority | Applicability | Previous Status | New Status | Verdict / Summary |
|---:|---|---|---|---|---|
| **`#1474`** | `P2` | `common` (`reviewed`) | `verification_pending` | **`closed`** (`allowed_common_global`) | **ALL CRITERIA PASS** live on `S2_WM2` vs `S2_WL`: `copyout_prepin_expr` & `copyout_pin_place` cut to `0.00 allocs/call` (`-100%`), copyout-path total cut `-80.0%` to `-100.0%`, total allocs/call cut `-62.5%` to `-74.7%`, 3-pair alternating ABAB wall time cut `-62.9%` to `-75.3%` (`2.7x`–`4.0x` faster), RSS growth cut `-68.9%` to `-80.6%`; live `S2_WM2` copyout correctness probe `6/6 PASS` (`RC=0`). |
| **`#923`** | `P2` | `common` (`reviewed`) | `verification_pending` | **`verification_pending`** (held honestly) | **Stage-2 compiler fixes VERIFIED live on `S2_WM2`**: Phase 2 `surface_build` fixed on all 7 probes (`p1..p7`); compile-time rejection proven for `p1` double-close, `p2` use-after-close, `p5` call-edge double-close, `p6` loop double-close (`BorrowChecker`), and `p7` pre-loop close; `p3` (`CudaPrimaryContext`) AOT `.o` emits exact `open(1)/retain(1)/release(2)`. **Held honestly** because `p4` (`AtomicCounter`) still lacks runtime hooks (`rt_resource_rc_retain/release`, `rt_resource_arc_retain/release`, `rt_atomic_int_open/close`), `p4` AOT `.o` emits raw `rt_atomic_int_close` on `a1.close()` before `a2`'s `rt_resource_rc_release`, and `resource_sffi_pilot_spec.spl` (`stage4-and-seed`, `all_required_routes`) still carries `@tag:in-development` + `assert_true(false)` and fails `0/4` on seed. |
| **`#1472`** | `P2` | `common` (`reviewed`) | `open` | **`verification_pending`** (advanced honestly) | **Exact `natural_forms_spec.spl` (`568b3ed3...`) PASSES `6/6` (`outcome=OK`, `failed=0`, `RC=0`) live on `$S2_WM2 run`** (first pure-Simple pass of the exact spec after PR `#22960` fixed F6!), and separate standalone LLVM native probe (`bin 7429b4c1...`) passes `6/6` (`RC=0`). **Held honestly at `verification_pending`** because `$S2_WM2 native-build --backend llvm` on exact `natural_forms_spec.spl` still fails MIR lowering on `std.spec` (`no method to_equal on i64` / `cannot materialize lambda`), `$S2_WM2 test` returns `CORE-E-OPTIONAL-TOOL` (`RC=2`), and native AArch64 RC74 / Stage-4 native spec execution (`natural_forms_native_exact`) remains pending. |

---

## 3. TODO `#1474` — `copyout_prepin_expr` / `copyout_pin_place` Stage-2 A/B Verification (`CLOSED`)

### 3.1 Static Symbol & `rt_struct_alloc_typed` Site Comparison (`S2_WL` vs `S2_WM2`)

| Symbol | `S2_WL` Size / `rt_struct_alloc_typed` | `S2_WM2` Size / `rt_struct_alloc_typed` |
|---|---|---|
| `interp_copyout_pin_candidate` | `262 B` / `0` | `2,224 B` / `12` |
| `interp_copyout_prepin_needed` | `5,269 B` / `31` | `2,484 B` / `15` |
| `InterpreterBackendImpl.copyout_prepin_expr` | `1,352 B` / `8` | `75 B` / **`0`** |
| `InterpreterBackendImpl.copyout_pin_place` | `8,829 B` / `56` | `7,688 B` / `48` |

### 3.2 Deterministic `LD_PRELOAD` `backtrace()` Malloc Attribution (`N=1500 - N=500 = 1,000 calls`)

Exact per-call `malloc`/`calloc`/`realloc` counts attributed by runtime callstack PC range on pinned `S2_WL` (`e22c3cbe...`) vs `S2_WM2` (`e4579ace...`):

| Workload | Binary | Total / call | `pin_cand` | `prepin_expr` | `prepin_needed` | `pin_place` | `prepin_place` | Copyout Subtotal | Copyout Delta | Total Delta |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`avar`** (`c.get()`) | `S2_WL` | `1,054.04` | `0.00` | `0.00` | `0.00` | `12.00` | `0.00` | `12.00` | — | — |
| **`avar`** (`c.get()`) | **`S2_WM2`** | **`363.15`** | `0.00` | **`0.00`** | **`0.00`** | **`0.00`** | `0.00` | **`0.00`** | **`-12.00 (-100.0%)`** | **`-690.89 (-65.5%)`** |
| **`afield`** (`h.c.get()`) | `S2_WL` | `1,447.00` | `0.00` | `48.00` | `28.00` | `32.00` | `0.00` | `80.00` | — | — |
| **`afield`** (`h.c.get()`) | **`S2_WM2`** | **`426.07`** | `12.00` | **`0.00`** | **`0.00`** | **`0.00`** | `0.00` | **`12.00`** | **`-68.00 (-85.0%)`** | **`-1,020.93 (-70.6%)`** |
| **`afield2`** (`g.h.c.get()`) | `S2_WL` | `1,895.17` | `0.00` | `80.00` | `48.00` | `40.00` | `0.00` | `120.00` | — | — |
| **`afield2`** (`g.h.c.get()`) | **`S2_WM2`** | **`480.16`** | `24.00` | **`0.00`** | **`0.00`** | **`0.00`** | `0.00` | **`24.00`** | **`-96.00 (-80.0%)`** | **`-1,415.01 (-74.7%)`** |
| **`abvar`** (`xs.len()`) | `S2_WL` | `534.02` | `0.00` | `0.00` | `0.00` | `0.00` | `0.00` | `0.00` | — | — |
| **`abvar`** (`xs.len()`) | **`S2_WM2`** | **`200.16`** | `0.00` | **`0.00`** | **`0.00`** | **`0.00`** | `0.00` | **`0.00`** | `0.00` | **`-333.86 (-62.5%)`** |
| **`abfield`** (`b.xs.len()`) | `S2_WL` | `808.13` | `0.00` | `48.00` | `28.00` | `0.00` | `0.00` | `48.00` | — | — |
| **`abfield`** (`b.xs.len()`) | **`S2_WM2`** | **`244.02`** | `8.00` | **`0.00`** | **`0.00`** | **`0.00`** | `0.00` | **`8.00`** | **`-40.00 (-83.3%)`** | **`-564.11 (-69.8%)`** |

### 3.3 Alternating ABAB Wall, Allocs, and Max RSS (`3` Pairs, `N=2,000` vs `N=12,000`, `delta = 10,000 calls`)

| Workload | Pair / Order | Binary | `Allocs_2k` | `Allocs_12k` | `dAlloc/c` | `dWall (s)` | `RSS_2k (KiB)` | `RSS_12k (KiB)` | `dRSS (KiB)` |
|---|---|---|---|---:|---:|---:|---:|---:|---:|
| `avar` | Pair 1 (`WL->WM2`) | `S2_WL` | `3,656,631` | `14,196,727` | `1,054.01` | `5.01` | `452,456` | `1,405,600` | `+953,144` |
| `avar` | Pair 1 (`WL->WM2`) | **`S2_WM2`** | `2,271,093` | `5,901,188` | **`363.01`** | **`1.88`** | `269,580` | `565,952` | **`+296,372`** |
| `avar` | Pair 2 (`WM2->WL`) | **`S2_WM2`** | `2,271,100` | `5,901,249` | **`363.01`** | **`1.57`** | `268,900` | `566,428` | **`+297,528`** |
| `avar` | Pair 2 (`WM2->WL`) | `S2_WL` | `3,658,528` | `14,196,777` | `1,053.82` | `4.74` | `451,964` | `1,406,320` | `+954,356` |
| `avar` | Pair 3 (`WL->WM2`) | `S2_WL` | `3,656,729` | `14,196,755` | `1,054.00` | `4.34` | `452,284` | `1,406,016` | `+953,732` |
| `avar` | Pair 3 (`WL->WM2`) | **`S2_WM2`** | `2,271,174` | `5,901,261` | **`363.01`** | **`1.78`** | `270,108` | `566,744` | **`+296,636`** |
| `afield` | Pair 1 (`WL->WM2`) | `S2_WL` | `4,446,384` | `18,896,615` | `1,445.02` | `10.21` | `480,308` | `2,179,008` | `+1,698,700` |
| `afield` | Pair 1 (`WL->WM2`) | **`S2_WM2`** | `2,404,545` | `6,664,735` | **`426.02`** | **`2.11`** | `277,172` | `606,628` | **`+329,456`** |
| `afield` | Pair 2 (`WM2->WL`) | **`S2_WM2`** | `2,404,561` | `6,664,757` | **`426.02`** | **`1.90`** | `276,576` | `606,500` | **`+329,924`** |
| `afield` | Pair 2 (`WM2->WL`) | `S2_WL` | `4,446,373` | `18,896,643` | `1,445.03` | `7.22` | `480,420` | `2,178,652` | `+1,698,232` |
| `afield` | Pair 3 (`WL->WM2`) | `S2_WL` | `4,446,400` | `18,896,648` | `1,445.02` | `7.13` | `480,132` | `2,179,748` | `+1,699,616` |
| `afield` | Pair 3 (`WL->WM2`) | **`S2_WM2`** | `2,404,575` | `6,664,745` | **`426.02`** | **`2.14`** | `277,216` | `607,188` | **`+329,972`** |
| `abfield` | Pair 1 (`WL->WM2`) | `S2_WL` | `3,156,098` | `11,236,178` | `808.01` | `3.80` | `344,312` | `1,194,620` | `+850,308` |
| `abfield` | Pair 1 (`WL->WM2`) | **`S2_WM2`** | `2,024,986` | `4,465,121` | **`244.01`** | **`0.83`** | `250,516` | `467,160` | **`+216,644`** |
| `abfield` | Pair 2 (`WM2->WL`) | **`S2_WM2`** | `2,024,996` | `4,465,074` | **`244.01`** | **`1.22`** | `251,156` | `466,916` | **`+215,760`** |
| `abfield` | Pair 2 (`WM2->WL`) | `S2_WL` | `3,156,186` | `11,236,219` | `808.00` | `5.08` | `344,908` | `1,194,196` | `+849,288` |
| `abfield` | Pair 3 (`WL->WM2`) | `S2_WL` | `3,158,026` | `11,236,215` | `807.82` | `3.70` | `344,192` | `1,193,312` | `+849,120` |
| `abfield` | Pair 3 (`WL->WM2`) | **`S2_WM2`** | `2,025,038` | `4,465,090` | **`244.01`** | **`1.06`** | `250,212` | `466,588` | **`+216,376`** |

3-pair mean reductions (`S2_WL` -> `S2_WM2`):
- `avar`: `1,053.94 -> 363.01` allocs/call (`-65.6%`), `4.70 s -> 1.74 s` (`-62.9%`), `+953,744 -> +296,845 KiB` RSS (`-68.9%`).
- `afield`: `1,445.02 -> 426.02` allocs/call (`-70.5%`), `8.19 s -> 2.05 s` (`-75.0%`), `+1,698,849 -> +329,784 KiB` RSS (`-80.6%`).
- `abfield`: `807.94 -> 244.01` allocs/call (`-69.8%`), `4.19 s -> 1.04 s` (`-75.3%`), `+849,572 -> +216,260 KiB` RSS (`-74.5%`).

### 3.4 Live Stage-2 Copyout Correctness Probe (`S2_WM2 run`)

Executed `copyout_correctness_probe.spl` via `$S2_WM2 run`:
- Covers NamedVar `me`, 1-level `Field` `me`, 2-level `Field` `me`, computed-index `arr[next_idx()].inc(2)` (`g_idx_calls == 1`), computed-index builtin `lists[next_idx()].push(3)` (`g_idx_calls == 1`), and `mut` param copy-back.
- Output: `COPYOUT_PROBE_SUMMARY checks=6 fails=0`, `COPYOUT_PROBE_RC=0`.
- **Verdict:** Both criteria (`crit_todo1474_prepin_correctness`, `crit_todo1474_stage2_ab_bench`) PASS -> **`#1474` CLOSED (`allowed_common_global`)**.

---

## 4. TODO `#923` — Resource SFFI Surface, Call-Edge/Loop Solver & 4 Pilot Probes (`HELD: verification_pending`)

All 4 pilot families (`p1..p4`) plus 3 call-edge & loop CFG probes (`p5..p7`) were compiled live on `$S2_WM2` (`native-build --backend llvm` and `check`):

| Probe | Family / Scenario | `S2_WM2 check` | `S2_WM2 native-build --backend llvm` | Verdict |
|---|---|---|---|---|
| `p1_double_close.spl` | `File` double `close()` | `RC=0` (HIR-only) | **`RC=1`**: `MIR lowering error: resource method 'close' after close at ...:7:5` | **PASS** (Phase 2 fixed; compile-time rejected) |
| `p2_use_after_close.spl` | `Image` `img.width()` after `close()` | `RC=0` (HIR-only) | **`RC=1`**: `MIR lowering error: resource method 'width' after close at ...:7:13` | **PASS** (Phase 2 fixed; compile-time rejected) |
| `p3_foreign_rc.spl` | `CudaPrimaryContext` `*R` foreign RC | `RC=0` | Compiler **PASS** (0 HIR/MIR/Borrow errors); emitted `aot-*.o` relocations: `rt_cuda_primary_ctx_open` (1x), `rt_cuda_primary_ctx_retain` (1x), `rt_cuda_primary_ctx_release` (2x). Link fails (external CUDA symbols). | **PASS** (compiler foreign-RC call sequence exact) |
| `p4_wrapper_rc.spl` | `AtomicCounter` `*R` wrapper RC | `RC=0` | Compiler emits `aot-*.o` relocations: `rt_atomic_int_open` (1x), `rt_resource_rc_retain` (1x), **`rt_atomic_int_close` (1x)**, `rt_resource_rc_release` (1x). Link fails: undefined `rt_resource_rc_retain`, `rt_resource_rc_release`, `rt_atomic_int_open`, `rt_atomic_int_close`. | **FAIL** (runtime hooks missing + `a1.close()` emits raw `rt_atomic_int_close` while `a2` holds RC ref) |
| `p5_call_edge_double_close.spl` | `File` close -> helper call -> close | — | **`RC=1`**: `MIR lowering error: resource method 'close' after close` | **PASS** (call-edge closure preserved) |
| `p6_loop_double_close.spl` | `File` open -> `while` loop `f.close()` | — | **`RC=1`**: `Borrow error: 8:9: Use of moved value: local(3) [fn main, mir point 10..12]` | **PASS** (loop double-close rejected by BorrowChecker) |
| `p7_preloop_close_after_loop.spl` | `File` close -> `while` loop -> close | — | **`RC=1`**: `MIR lowering error: resource method 'close' after close at ...:10:5` | **PASS** (pre-loop closure preserved across loop) |

**Honest Disposition (`#923`):** Remains **`verification_pending`**. PR `#22947` fixes are confirmed live in `S2_WM2` (6/7 compiler probes PASS), but closing `#923` still requires:
1. Implementing wrapper RC runtime hooks (`rt_resource_rc_retain/release`, `rt_resource_arc_retain/release`) and `rt_atomic_int_open/close` (or mapping `AtomicCounter` to `rt_atomic_int_new/free`) in `src/runtime/`.
2. Fixing `AtomicCounter` wrapper-RC close lowering so `a1.close()` calls `rt_resource_rc_release` instead of raw `rt_atomic_int_close` while `a2: *AtomicCounter` is live.
3. Completing `resource_sffi_pilot_spec.spl` (`stage4-and-seed`, `all_required_routes`) to verify live foreign + wrapper refcounts end-to-end.

---

## 5. TODO `#1472` — Exact `natural_forms_spec.spl` vs Native Probe on `S2_WM2` (`open -> verification_pending`)

Exact spec path & SHA-256: `test/01_unit/compiler/workaround_removal/natural_forms_spec.spl` (`568b3ed3a8ae70f3f160f8368a2bd3e2cc52d8a7bd3f898ca42c4dc626b492e3`).

### 5.1 Separate Exact-Spec vs Standalone-Probe Results on `S2_WM2` (`e4579ace...`)

| Lane | Target | Result | Exact Output / Diagnostic |
|---|---|---|---|
| **`$S2_WM2 run`** *(Stage-2 HIR interpreter)* | **Exact `natural_forms_spec.spl`** (`568b3ed3...`) | **`6/6 PASS` (`RC=0`)** | `SPEC FILE VERDICT: test/01_unit/compiler/workaround_removal/natural_forms_spec.spl outcome=OK declared>=6 executed=6 passed=6 failed=0 in_development=0 blocked=0 dropped=0` / `Results: 6 total, 6 passed, 0 failed` |
| **`$S2_WM2 native-build --backend llvm`** | **Standalone `natural_forms_probe.spl`** (`bin 7429b4c17a760cf70b0b3b3834557b0771674dbea14ccea129fce2e49406e0ca`) | **`6/6 PASS` (`RC=0`)** | `F1_admit_panic_first=true`, `F2_match_join_empty_list=true`, `F3_untyped_option_match=true`, `F4_scalar_like_after_nil=true`, `F5_result_err_unwrap_enum=true`, `F6_dict_index_coalesce=true`, `NATURAL_FORMS_PROBE_SUMMARY passed=6 failed=0` |
| **`$S2_WM2 native-build --backend llvm`** | **Exact `natural_forms_spec.spl`** (`568b3ed3...`) | **`BUILD FAIL` (`RC=1`)** | MIR lowering errors on `std.spec`: `no method 'to_equal' on 'i64' in this module` (`ExpectScalarMatcher` not imported, lines `56:15`, `59:15`, `61:15`) and `cannot materialize lambda for its declared function slot` (lines `38:46`, `53:58`, `57:60`) |
| **`$S2_WM2 check`** | **Exact `natural_forms_spec.spl`** | **`RC=1`** | `error[E-SSPEC-CHECK]: SSpec command-block files must use bin/simple test ... --mode=interpreter` |
| **`$S2_WM2 test`** | **Exact `natural_forms_spec.spl`** | **`RC=2`** | `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary` |

**Honest Disposition (`#1472`):** Advanced **`open` -> `verification_pending`**. PR `#22960` resolved the F6 `dict key not found: kind` failure in the Stage-2 HIR interpreter, so the **exact unmodified `natural_forms_spec.spl` now passes `6/6` (`outcome=OK`, `RC=0`) on `$S2_WM2 run`** (first-ever pure-Simple 6/6 pass on the exact spec), and all 6 cases pass natively in the separate standalone LLVM probe (`7429b4c1...`). Criterion `natural_forms_native_exact` honestly remains pending native compilation/execution of the exact SSpec file (`$S2_WM2 native-build` MIR failures on `std.spec` `ExpectScalarMatcher` + lambda slot materialization; slim-core lacks Stage-4 `simple_test_runner`, `todo:1302`).
