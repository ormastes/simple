# Wave 5B Lane F — LLVM Plugin Specs Windows Surface Missing & Timeout (2026-12-23)

- **Bug ID**: `llvm_plugin_specs_windows_surface_missing_and_timeout_2026-12-24` (`P3`, `open` -> `verification_pending`)
- **Base / HEAD**: `52dcf608d55a0efa372dcaac53ea5cdb54831391` (`origin/release/1.0.0`)
- **Host**: `windows_x86_64`
- **Binaries**:
  - Windows `SEED` (`C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`): sha256 `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` (`21128192` bytes)
  - Pure-Simple Stage-3b observer backup (`simple.exe.w5b1-observer.bak`): sha256 `3d6ae5e40f8c335fc1da88bef8ed2955ba5f2dc9e278e28b2be73081eb6dc9a3` (`124420608` bytes; run via scratch `.exe` copy, removed in `finally:`)

## 1. Windows `SEED` Results (`SIMPLE_LIB=<wt>/src`)

No missing module surface on the Rust seed (`plugins.backend_llvm_lib.llvm_lib_translate_expr` loads cleanly):

| Spec | Command / Env | Exit | Elapsed | Result |
|------|---------------|------|---------|--------|
| `llvm_lib_ssa_phi_nary_join_spec.spl` | `SIMPLE_JIT_STRICT=1 run` (no `SIMPLE_JIT_SPEC_ENTRY`) | 1 | 8.781s | `ERROR` — `jit-bail:no-main-fn` (spec entry synthesis is opt-in) |
| `call_origin_plugins_spec.spl` | `SIMPLE_JIT_STRICT=1 run` (no `SIMPLE_JIT_SPEC_ENTRY`) | 1 | 7.813s | `ERROR` — `jit-bail:no-main-fn` (spec entry synthesis is opt-in) |
| `llvm_lib_ssa_phi_nary_join_spec.spl` | `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 run` | 0 | 4.484s | **2/2 passed** (`cranelift-jit`, `outcome=OK`) |
| `call_origin_plugins_spec.spl` | `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 run` | 0 | 5.406s | **9/9 passed** (`cranelift-jit`, `outcome=OK`) |
| `llvm_lib_ssa_phi_nary_join_spec.spl` | `SIMPLE_JIT_STRICT=1 test --mode=interpreter` | 0 | 7.641s | **2/2 passed** (`outcome=OK`) |
| `call_origin_plugins_spec.spl` | `SIMPLE_JIT_STRICT=1 test --mode=interpreter` | 0 | 7.907s | **9/9 passed** (`outcome=OK`) |
| `llvm_lib_ssa_phi_nary_join_spec.spl` | `SIMPLE_EXECUTION_MODE=interpreter run` | 0 | 4.531s | **2/2 passed** (`outcome=OK`) |
| `call_origin_plugins_spec.spl` | `SIMPLE_EXECUTION_MODE=interpreter run` | 0 | 5.359s | **9/9 passed** (`outcome=OK`) |

## 2. Live Windows Pure-Simple Stage-3b Reproduction

On a cold worktree, Stage-3b `run` first spends >240s inside SCV cold-init scan (`112027` lines / `55272` events) and >240s materializing the full SCV snapshot (`build/scv/snapshots/scv-revision-v2-2fae90c081aeb2aab46fdf4b463fdf61524e4f577bf899dfe675c2c648fadf13`).

Once the snapshot was committed, Stage-3b reproduced the exact historical `v1.0.0-rc.1` failure under `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1`:

- **`llvm_lib_ssa_phi_nary_join_spec.spl`**: exit `1`, `260.297s` (first run finalized snapshot)
  - `[hir-cache] disabled reason=no-compiler-scope`
  - `[ERROR] phase 3 FAILED`
  - `HIR lowering error in test/01_unit/compiler/backend/llvm_lib_ssa_phi_nary_join_spec.spl: missing module surface for plugins.backend_llvm_lib.llvm_lib_translate_expr`
  - Cascading unresolved `MirOperand`, `MirOperandKind`, `MirConstValue`, `MirType`, `llvm_lib_collect_ssa_phi_incomings_v1`, `expect`, `it` (`E-EXECUTION-JIT-REQUIRED`).
- **`call_origin_plugins_spec.spl`**: exit `1`, `23.125s` (warm snapshot)
  - `[tldr-fallback] module=test.01_unit.compiler.backend.call_origin_plugins_spec reason=unsupported:describe`
  - `[hir-cache] disabled reason=no-compiler-scope`
  - `[ERROR] phase 3 FAILED` — `missing module surface` for all 9 braced imports:
    `compiler.mir.mir_instruction_support`, `compiler.backend.backend.backend_types`, `plugins.backend_lua.lua_backend`, `plugins.backend_opencl.opencl_backend`, `plugins.backend_cuda.cuda_backend`, `plugins.backend_cuda.cuda.ptx_builder`, `plugins.backend_llvm_lib.llvm_lib_translate_expr`, `plugins.backend_lean.lean_mir_translate`, `plugins.backend_vhdl.vhdl_backend`
  - `[collect-all] 1 module(s) poisoned, 188 error(s) collected across 1 source(s) in phase 3 (HIR lowering).` (`E-EXECUTION-JIT-REQUIRED`).
- **Stage-3b interpreter contrast** (`SIMPLE_EXECUTION_MODE=interpreter SIMPLE_JIT_SPEC_ENTRY=1`, warm snapshot, timeout `120s`):
  - Did **not** fail in 23s with missing module surface; entered the entry-closure walk and timed out at 120s while loading/interpreting the compiler+plugin closure.

## 3. Root Cause (3-Link Chain) & Fix

1. `SIMPLE_JIT_STRICT=1` dispatches `cli_strict_jit_run_v1` -> `jit_file(source, true)` (`src/app/io/strict_jit_run.spl:45`).
2. `jit_file` sets `options.mode = CompileMode.Jit` (`src/compiler/80.driver/driver_api_compile_single.spl:50`).
3. `src/compiler/80.driver/driver_source_pipeline_loading.spl:487-490` only enabled `interpret_entry_closure` (the transitive import closure walk) for `CompileMode.Interpret`, `cli_mode_text == "interpret"`, and `CompileMode.Check`, omitting `CompileMode.Jit` and `cli_mode_text == "jit"`. Consequently, single-file `jit_file` loaded only `1` source with zero transitive imports and failed phase 3 HIR lowering with `missing module surface` for every braced import.

**Fix (Wall 1 only)** (`src/compiler/80.driver/driver_source_pipeline_loading.spl`):
- Extracted `pub fn driver_single_entry_needs_closure_v1(mode: CompileMode, cli_mode_text: text) -> bool` returning `true` for `interpret`, `check`, and `jit` (with non-empty `cli_mode_text` taking precedence over `mode` since `driver_core_compile_options_default()` defaults `mode` to `CompileMode.Jit` with `cli_mode_text: ""`).
- Extracted `pub fn driver_single_entry_uses_spec_prelude_v1(mode: CompileMode, cli_mode_text: text) -> bool` returning `true` only for `interpret`/`check` (never `jit`/`aot`), gating `driver_set_spec_prelude_entry` so JIT `*_spec.spl` `main()` files are never polluted with `use std.spec.*`.
- Updated `is_interpret_mode` to call `driver_single_entry_needs_closure_v1(self.ctx.options.mode, self.ctx.options.cli_mode_text)`.

## 4. Regression Spec Verification

- Added `test/01_unit/compiler/driver/jit_single_entry_closure_spec.spl` (4 examples covering `driver_single_entry_needs_closure_v1` including `cli_mode_text` precedence overrides `(Jit, "aot")`, `(Check, "aot")`, `(Aot, "check")`, and `driver_single_entry_uses_spec_prelude_v1` across `interpret`/`check`/`jit`/`aot`).
- Executed on Windows `SEED` (`f9e2a738...`):
  `SIMPLE_LIB=<wt>/src simple.exe test test/01_unit/compiler/driver/jit_single_entry_closure_spec.spl --mode=interpreter`
  -> exit `0`, **4 examples, 0 failures** (`outcome=OK`).

## 5. Why `verification_pending` (Not Closed Yet — Remaining Downstream Walls)

This PR fixes **Wall 1** (Phase 1–3 single-entry JIT import closure / `missing module surface`). Two follow-up walls remain before both specs can pass on pure-Simple `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1`:
1. Downstream single-module strict-JIT checks reject multi-module closures (`src/compiler/80.driver/driver_pipeline_execution.spl:84-86`, `src/compiler/70.backend/backend/static_backend_cranelift_jit_lane.spl:29-35`).
2. Pure-Simple has no `SIMPLE_JIT_SPEC_ENTRY=1` synthesizer (it currently exists only in the Rust seed at `src/compiler_rust/driver/src/exec_core.rs:1235`).

Per lane constraints (no heavy full-CLI LLVM compiles), the pure-Simple Stage-3 / P4 CLI binary has not yet been rebuilt with the `driver_source_pipeline_loading.spl` fix. Blocker `blk_w5b_lanef_rebuilt_p4_jit` tracks both rebuilding with Wall 1 fixed and resolving the remaining downstream strict-JIT walls before re-running `llvm_lib_ssa_phi_nary_join_spec.spl` and `call_origin_plugins_spec.spl` on Windows x86_64.
