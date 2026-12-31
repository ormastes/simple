# Plan-2 Lane B Evidence Report: Pure-Simple Compiler / MIR / Semantics / Runtime Fixes

- **Date:** 2026-12-31
- **Branch:** `work/rel100-p2-laneB-compiler-mir` (based on `origin/release/1.0.0` @ `0411cc3f6a`)
- **Host:** `linux_x86_64`
- **Interpreter Test Binary:** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (`sha256: c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`, `SIMPLE_LIB=src`)
- **Carbon Pack Bumps:** `compiler_hir` `3.135.0 -> 3.136.0`, `compiler_mir` `2.266.0 -> 2.267.0`, `compiler_driver` `1.151.0 -> 1.152.0`

## Summary of Assigned Items

| Bug ID | Previous | New Status | Summary |
|---|---|---|---|
| `native_list_of_trait_objects_from_call_not_converted_2026-12-31` | `open` (P2) | `verification_pending` | Fixed `[Concrete]` -> `[Trait]` / `[Trait?]` / `[[Trait]]` conversion in `MirLowering.coerce_native_trait_object`; verified via LLVM IR + native execution. |
| `constant_division_by_zero_not_a_compile_error_2026-12-23` | `open` (P3) | `verification_pending` | Re-implemented reachability-accurate, type-aware (`u64` + narrow types) compile-time `/` and `%` by zero checker in `const_eval.spl`, wired once in `CompilerDriver` HIR passes. |
| `stage2_run_unbound_rt_exit_and_thread_spawn_isolated_2026-12-23` | `open` (P3) | `open` | Confirmed `rt_exit`/`rt_cli_exit`/`exit` bound at `interpreter_run_abi.spl:3684`; `rt_thread_spawn_isolated` remains honestly fail-closed on `blk_c11_hir_interp_thread_isolation`. |
| `weak_runtime_twins_not_in_every_link_2026-12-23` | `open` (P3) | `verification_pending` | Added `-DSIMPLE_RUNTIME_TLS_HOSTED_PROVIDER` single-owner compile guard to `runtime.c` and `runtime_wire_hex.c` + verified single-archive `lld` & `mold` links without `-z muldefs`. |

## Item Details & Verification Results

### 1. `native_list_of_trait_objects_from_call_not_converted_2026-12-31` (`open -> verification_pending`)
- **Code Changes:**
  - `src/compiler/50.mir/_MirLowering/native_trait_conversion.spl`: Added `HirTypeKind.Array` / `HirTypeKind.Slice` arm in `coerce_native_trait_object` delegating to `coerce_native_trait_array_v1`, plus helpers `native_trait_array_target_v1`, `native_trait_type_already_matches_v1`, `native_trait_extract_array_elem_v1`, `native_trait_array_source_elem_v1`, and forwarded `copy_concrete_place` into `Optional(Trait)` conversion.
  - `src/compiler/50.mir/_MirLoweringExpr/method_calls_collection_literals_v1.spl`: Retained `Array(slot)` local HIR metadata in `lower_array_repeat`.
- **Specs Verified:**
  - `test/01_unit/compiler/mir/native_list_of_trait_objects_from_call_repro_spec.spl`: **2/2 PASS** (LLVM IR conversion loop calls + native LLVM execution prints `5\n`).
  - `test/01_unit/compiler/mir/native_list_of_trait_objects_from_call_prevention_spec.spl`: **2/2 PASS** (13 native cases: multi-element call, empty list, local value-copy struct, shared class, parameter, return, mutable assignment, struct field, `[Shape?]` from `[A]` and `[A?]`, nested `[[Shape]]`, passthrough `[Shape]`; plus compile-time rejection of non-implementing struct).
  - `test/01_unit/compiler/mir/trait_containers_native_repro_spec.spl`: **1/1 PASS**.
  - `test/01_unit/compiler/mir/trait_containers_native_prevention_spec.spl`: **2/2 PASS**.
- **Stage-2 Closure Gate:** Rebuilt Stage-2 binary with `simple native-build --backend llvm` compiling and running `val shapes: [Shape] = made(5); print "{shapes[0].area()}"` -> `5` (rc=0).

### 2. `constant_division_by_zero_not_a_compile_error_2026-12-23` (`open -> verification_pending`)

> **Taken back 2026-12-31:** the check refused valid programs. It and its two
> specs are removed and the bug is open again; its record says why.

- **Code Changes:**
  - `src/compiler/35.semantics/const_eval.spl` & `src/compiler/35.semantics/__init__.spl`: Added `check_constant_div_zero_module_v1`, `check_constant_div_zero_module_with_imports_v1`, and `check_constant_div_zero_modules_v1`. Checks ONLY provably unconditionally executed constant integer `/` and `%` reachable from module initializers and `fn main()` (with bounded direct local helper call propagation), handling short-circuit `and`/`or`/`??`, constant-folded `if`/`if-chain`, `return`/`break`/`continue`/`try` termination, exact unsigned 64-bit (`u64`) arithmetic and narrow integer (`i8`/`u8`/`i16`/`u16`/`i32`/`u32`) wrapping, casts, unchanged `var` (with invalidation on conditional mutation), imported constants, and span deduplication.
  - `src/compiler/80.driver/driver_hir_pipeline_passes.spl` & `src/compiler/80.driver/driver_hir_pipeline_lowering.spl`: Wired `run_const_div_zero_pass` / `check_constant_div_zero_module_v1` in `CompilerDriver` HIR passes ONLY (never duplicated in `MirLowering`), guaranteeing one report per division and preserving the MIR runtime trap.
- **Specs Verified:**
  - `test/01_unit/compiler/semantics/constant_zero_divisor_not_executed_spec.spl`: **6/6 PASS** (all PR #22690 regression pins intact).
  - `test/01_unit/compiler/semantics/constant_division_by_zero_compile_error_spec.spl`: **3/3 PASS** (`1 / 0`, `5 % 0`, derived constants, unchanged `var`, casts, `u8` wrap, forced short-circuit RHS, deduplicated helper calls).
  - `test/01_unit/compiler/semantics/constant_division_by_zero_prevention_spec.spl`: **5/5 PASS** (short-circuit `and`/`or`, untaken branches/match arms, dead post-return code, uncalled functions, `src/lib/nogc_async_mut/game2d/render/canvas.spl`, `u64` `18446744073709551615 / 3`, IEEE floats, mutated `var`, runtime divisors, conditional early exit).
- **Stage-2 Closure Gate:** Rebuilt Stage-2 binary rejects `val q = 1 / 0` and `5 % 0` with `error[E2001]` (once) in `simple check`, `simple run`, and `simple native-build`, while accepting `src/lib/nogc_async_mut/game2d/render/canvas.spl`.

### 3. `stage2_run_unbound_rt_exit_and_thread_spawn_isolated_2026-12-23` (`open` — honestly retained)
- Re-verified `rt_exit`/`rt_cli_exit`/`exit` binding at `src/compiler/70.backend/backend/interpreter_run_abi.spl:3684`.
- Re-verified fail-closed `rt_thread_spawn_isolated` contract via `test/01_unit/compiler/backend/interpreter_run_abi_tcp_thread_spec.spl` (**9/9 PASS**).
- Kept `open` honestly on `blk_c11_hir_interp_thread_isolation`: synchronous inline faking deadlocks barriers/channels/loopback accept, and true OS-thread re-entry into `InterpreterBackendImpl` requires thread-isolating process-wide globals in `interpreter_calls.spl`, `interpreter_places.spl`, `fault_detection.spl`, and `env.spl`.

### 4. `weak_runtime_twins_not_in_every_link_2026-12-23` (`open -> verification_pending`)
- **Code Changes:**
  - `src/runtime/runtime.c` & `src/runtime/runtime_wire_hex.c`: Guarded all 6 hosted TLS twin definitions (`rt_byte_char`, `rt_random_i64`, `rt_rsa_decrypt_with_len`, `rt_rsa_decrypt`, `rt_wire_to_hex`, `rt_hex_to_wire`) with `#ifndef SIMPLE_RUNTIME_TLS_HOSTED_PROVIDER` so single-owner links omit them from default runtime objects instead of depending on ELF weak-override archive ordering.
  - `scripts/check/check-web-tls-hosted-abi-provider.shs`: Added single-owner symbol-absence check under `-DSIMPLE_RUNTIME_TLS_HOSTED_PROVIDER` and single-archive (`libcombined.a`, runtime objects before `provider.o`) link+run verification without `-z muldefs` on both `lld` and `mold`.
- **Checks Verified:**
  - `sh scripts/check/check-web-tls-hosted-abi-provider.shs`: **PASS** (`lld` + `mold`, weak-default no-muldefs, muldefs, AND single-archive `libcombined.a`).
  - `sh scripts/check/check-runtime-bundle-duplicate-symbols.shs`: **PASS** (`runtime_bundle_duplicate_symbols_ok=true`, `new=0`, `divergent=0`).
- **Remaining Closure Gate:** Windows COFF and macOS Mach-O link verification on those respective hosts.
