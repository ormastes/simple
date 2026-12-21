# Wave I1 Verification Evidence — Seed JIT & Runtime P3 VP Bugs (2026-12-21)

- **Lane:** Wave I1 (`work/rel100-carbon-wave-i1-p3-seed-jit-rt-20261221`)
- **Base commit (`I_BASE`):** `ec3a81ca2d421df1d3d027f71ec4217c8ce04626`
- **Host / environment:** `linux_aarch64` (NVIDIA GB10)
- **Tip Rust seed binary:** `<tip-seed>` (SHA-256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`)
- **Cargo runs:** None (per Wave I rule; live verification ran `<tip-seed>` directly with `SIMPLE_LIB=<worktree>/src`).

## Summary

| Bug ID | Priority | Scope | Disposition | Live Evidence Summary |
|---|---|---|---|---|
| `BUG-INT-POW-NARROW-WIDTH-NO-WRAP-20261209` | P3 | `common/reviewed`, `compiler.backend` | **HELD (`verification_pending`)** | Interp, strict JIT, and Cranelift native all wrap cleanly (`u8=0 0`, `u16=0 u32=0`, `i32=0 -2147479015`, `RC=0`); `int_pow_semantics_parity_spec.spl` 4/4 PASS with `SIMPLE_RUST_SEED_WARNING=0` (2/4 fail under default seed warning stderr banner); `llvm_integer_pow_wrap_spec.spl` 1/1 PASS; **LLVM native backend is unavailable** in `<tip-seed>` (`error: native backend 'llvm' is not available in this build; rebuild with --features llvm or use --backend cranelift`), and `native-build --backend=llvm` on a `/tmp` entry stops at `SCV-E-ADMISSION` with no artifact. |
| `seed_jit_ufcs_imported_free_fn_unresolved_2026-12-15` | P3 | `configuration_specific/reviewed`, `stage=seed`, `execution=jit` | **CLOSED (P3)** | `imported_free_fn_ufcs_sigs` present in `import_loader.rs:1729` and `expr/mod.rs:2492,2540`. New `seed_jit_ufcs_imported_free_fn_spec.spl` 2/2 PASS (`RC=0`, strict JIT == interpret for struct-receiver imported UFCS and method precedence); `interp_dispatch_77_ufcs_spec.spl` 4/4 PASS (`RC=0`); `ufcs_spec.spl` 17/17 PASS (`RC=0`). |
| `seed_jit_some_constructor_corrupts_value_2026-09-13` | P3 | `configuration_specific/reviewed`, `stage=seed`, `execution=jit` | **CLOSED (P3)** | Full 11-line repro table (lines 1–5 + coercion + declared `i64?` + inline `Some(42)!` + struct fields + `str(o2!)`) matches byte-for-byte between strict JIT and interpret (`RC=0`). New `seed_jit_some_constructor_spec.spl` 2/2 PASS (`RC=0`); `optional_unwrap_payload_spec.spl` 11/11 PASS (`RC=0`); `if_val_optional_text_array_spec.spl` 4/4 PASS (`RC=0`). |
| `worker_thread_panic_escapes_spec_catch_panic_2026-12-01` | P3 | `configuration_specific/reviewed`, `stage=seed` | **CLOSED (P3)** | `join_isolated_thread` (`concurrency.rs:589-609`) propagates `E3017` panic payload. Both `HostRuntime.multi_threaded(1)` + `scheduler.run_one()` and raw `thread_spawn` worker panics are caught cleanly by `expect_panic(...)` (`RC=0`). New `worker_thread_panic_catch_spec.spl` 2/2 PASS (`RC=0`); `interpreter_backend_spec_catch_panic_spec.spl` 10/10 PASS (`RC=0`). |

---

## 1. `BUG-INT-POW-NARROW-WIDTH-NO-WRAP-20261209` — HELD (`verification_pending`)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/codegen/instr/core.rs:882`: Cranelift `narrow_arith_width` includes `BinOp::Pow`.
  - `src/compiler_rust/compiler/src/codegen/llvm/instructions.rs:426`: LLVM `compile_binop` width-normalization match includes `BinOp::Pow`.
- **Existing spec 1 (default env):** `SIMPLE_LIB=<worktree>/src SIMPLE_BINARY=<tip-seed> <tip-seed> test test/01_unit/compiler/95.interp/interpreter/int_pow_semantics_parity_spec.spl --mode=interpreter`
  - Result: `4 total, 2 passed, 2 failed` (`RC=1`). Both failures are solely the Rust bootstrap-seed warning banner printed to stderr failing `expect(err).to_equal("")`.
- **Existing spec 1 (`SIMPLE_RUST_SEED_WARNING=0`):**
  - Result: `4 total, 4 passed, 0 failed` (`RC=0`).
- **Existing spec 2:** `SIMPLE_LIB=<worktree>/src SIMPLE_BINARY=<tip-seed> <tip-seed> test test/01_unit/bugs/llvm_integer_pow_wrap_spec.spl --mode=interpreter`
  - Result: `1 total, 1 passed, 0 failed` (`RC=0`). (Note: covers `i64` overflow wrap, not narrow-width LLVM native.)
- **Direct probes (`ipu8(2,8)`, `ipu8(16,2)`, `ipu16(256,2)`, `ipu32(65536,2)`, `ipi32(65536,2)`, `ipi32(46341,2)`):**
  - `SIMPLE_EXECUTION_MODE=interpreter`: `u8=0 0`, `u16=0 u32=0`, `i32=0 -2147479015` (`RC=0`).
  - `SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit`: `u8=0 0`, `u16=0 u32=0`, `i32=0 -2147479015` (`RC=0`).
  - `compile --native --backend=cranelift`: emitted 3,438,216-byte ELF (`RC=0`, note stale `build/simple-core/libsimple_runtime.a` warning); executed output `u8=0 0`, `u16=0 u32=0`, `i32=0 -2147479015` (`RC=0`).
- **LLVM native gap (why HELD):**
  - `compile --native --backend=llvm`: `error: native backend 'llvm' is not available in this build; rebuild with --features llvm or use --backend cranelift` (exit `0`, no artifact produced).
  - `native-build --backend=llvm --entry <tmp>/pow_narrow.spl`: `SCV-E-ADMISSION: source-inventory-scope-unsupported` (exit `0`, no artifact produced).
  - Because the 2026-12-12 revert explicitly required an LLVM-native execution receipt on a qualified producer, this bug stays `verification_pending`.

## 2. `seed_jit_ufcs_imported_free_fn_unresolved_2026-12-15` — CLOSED (P3)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/hir/lower/import_loader.rs:1729`: records `imported_free_fn_ufcs_sigs` with the same gates as local functions plus a resolved non-`Any` first parameter.
  - `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs:2492,2540`: `ufcs_local_free_fn_callee` and `ufcs_free_fn_return_type` consult `imported_free_fn_ufcs_sigs` when no same-module row exists (for user struct receivers, keeping method/field/trait/local checks).
  - `import_loader.rs:3465,3477`: unit tests `ufcs_of_imported_free_fn_lowers_to_direct_call` and `ufcs_of_imported_free_fn_keeps_method_and_local_precedence` are present (not re-run via `cargo` in this no-cargo lane).
- **New CU-015 spec:** `test/01_unit/compiler/jit/seed_jit_ufcs_imported_free_fn_spec.spl` (uses `std.spec.engine_probe.run_under_engine`, restores `SIMPLE_JIT_STRICT` with `env_remove_process`, temp files under `get_temp_dir()`, cleaned up before `expect(...)`)
  - Result: `2 total, 2 passed, 0 failed` (`RC=0`, strict JIT == interpret: `bd=20 bsum=17`, `method=15 local=local`).
- **Existing spec 1:** `test/03_system/interpreter/interp_dispatch_77_ufcs_spec.spl` (`--mode=interpreter`)
  - Result: `4 total, 4 passed, 0 failed` (`RC=0`), including `use test.fixtures.interp_dispatch_78.ufcs_mod77.{triple_it_77}`.
- **Existing spec 2:** `test/03_system/feature/usage/ufcs_spec.spl` (`--mode=interpreter`)
  - Result: `17 total, 17 passed, 0 failed` (`RC=0`).
- **Honest scope notes:**
  - Primitive receivers (`21.u_double()` / `val x: i64 = 21; x.u_double()`) are intentionally outside the struct-receiver gate in `ufcs_local_free_fn_callee` (`expr/mod.rs:2498-2501`) and fail closed under strict JIT with `Runtime error: Function 'i64.u_double' not found` (`RC=70`).
  - Aliased imports (`use m.{f as g}`) and SMF-symbol imports carry no signature and stay unrewritten (per bug doc).
  - In the flattened CLI `run`/`jit` lane, declaring a free function `u_twice` in both `helper.spl` and `main.spl` (even with identical signatures) triggers a cross-module collision and ambiguity in the flattened module, yielding `Runtime error: Function 'UBox.u_twice' not found` (`RC=70`); non-colliding local free functions (`u_local`) and receiver-method precedence (`u_double`) both pass (`RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit/seed_jit_ufcs_imported_free_fn_spec.spl`
  - `prevention=test/03_system/interpreter/interp_dispatch_77_ufcs_spec.spl`

## 3. `seed_jit_some_constructor_corrupts_value_2026-09-13` — CLOSED (P3)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/mir/lower/lowering_expr_ops.rs:748`: routes `TypeId::ANY` sources through `emit_to_string`.
  - `src/compiler_rust/compiler/src/mir/lower/tests/seed_regression_tests.rs:583`: `str_of_force_unwrapped_nullable_scalar_routes_through_to_string` is present (not re-run via `cargo` in this no-cargo lane).
- **Direct 11-line repro comparison (`interpreter` vs `SIMPLE_JIT_STRICT=1 jit`):**
  - Both engines produced byte-for-byte identical output (`RC=0`):
    `1:[hello]`, `2:false`, `3:true`, `4:[hello] len=5`, `5 len=5`, `6 coerce_eq=true`, `7 decl_i64=42`, `8 inline_some_i64=42`, `9 field_text=[world] len=5`, `10 field_i64=99`, `11 str_unwrap_text=hello`.
- **New CU-015 spec:** `test/01_unit/compiler/jit/seed_jit_some_constructor_spec.spl` (uses `std.spec.engine_probe.run_under_engine`, restores `SIMPLE_JIT_STRICT` with `env_remove_process`, temp files under `get_temp_dir()`, cleaned up before `expect(...)`)
  - Result: `2 total, 2 passed, 0 failed` (`RC=0`).
- **Existing spec 1:** `test/01_unit/interpreter/optional_unwrap_payload_spec.spl` (`--mode=interpreter`)
  - Result: `11 total, 11 passed, 0 failed` (`RC=0`).
- **Existing spec 2:** `test/01_unit/compiler/50.mir/if_val_optional_text_array_spec.spl` (`--mode=interpreter`)
  - Result: `4 total, 4 passed, 0 failed` (`RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit/seed_jit_some_constructor_spec.spl`
  - `prevention=test/01_unit/interpreter/optional_unwrap_payload_spec.spl`

## 4. `worker_thread_panic_escapes_spec_catch_panic_2026-12-01` — CLOSED (P3)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/interpreter_extern/concurrency.rs:589-609`: `join_isolated_thread` extracts `&str`/`String` worker panic payloads and returns `Err(CompileError::panic_raised(&message))` (`E3017`).
- **New CU-015 spec:** `test/01_unit/compiler/interpreter/worker_thread_panic_catch_spec.spl` (`--mode=interpreter`, tests both `HostRuntime.multi_threaded(1)` + `scheduler.run_one()` and raw `thread_spawn` via `expect_panic`)
  - Result: `2 total, 2 passed, 0 failed` (`RC=0`).
- **Existing spec 1:** `test/01_unit/compiler/backend/interpreter_backend_spec_catch_panic_spec.spl` (`--mode=interpreter`)
  - Result: `10 total, 10 passed, 0 failed` (`RC=0`).
- **Additional context (not cited as passing CU-015):**
  - `test/01_unit/lib/nogc_async_mut/async_host_shared_scenarios_spec.spl`: `22 passed, 1 failed` (`RC=1`). The worker-panic reaping case (`reaps a cancelled worker whose body panicked without raising into the next task`) passed; the lone failure (`exposes the package facade names`, `error[E1003] explicit type arguments on PackageFuture`) is unrelated. The `async_host_shared_scenarios_spec` twins are outside this lane's owned files, so the regression case was added as `test/01_unit/compiler/interpreter/worker_thread_panic_catch_spec.spl`.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/interpreter/worker_thread_panic_catch_spec.spl`
  - `prevention=test/01_unit/compiler/backend/interpreter_backend_spec_catch_panic_spec.spl`
