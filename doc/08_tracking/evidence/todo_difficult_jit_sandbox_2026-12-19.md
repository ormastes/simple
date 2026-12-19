# Difficult TODOs Closure Evidence — `lane-jit-sandbox` (2026-12-19)

- **Branch:** `work/rel100-diff-jit-sandbox-20261219`
- **Base Commit:** `66e4972d35ef1b7b9b4e29b8e6b3cbabc41efeb8`
- **Environment:** `windows_x86_64_msvc` (`x86_64-pc-windows-msvc`, `clang-cl.exe`, `lld-link.exe`, `CFLAGS=-Dstrdup=_strdup`, Windows PowerShell 5.1)
- **Scope:** TODO `#581` (P1), TODO `#588` (P1), TODO `#1124` (P3)
- **Boundaries Respected:** `doc/08_tracking/todo/todo_db.sdn`/`.csm`, `src/compiler_rust/compiler/src/mir/lower/**`, `src/compiler_rust/compiler/src/interpreter_extern/mod.rs`, `src/compiler_rust/runtime/**`, and `C:\dev\simple` were NOT modified.

## Summary of Changes

1. **`src/compiler_rust/compiler/src/interpreter_extern/jit_sandbox_native.rs`**
   - **TODO `#581` (`f64` marshaling):**
     - Added `Kind::Float`, `StagedArg::Float(f64)`, `Inner::result_float: f64`.
     - Mapped `TypeId::F64` in `kind_of` and `"f64"` in `kind_of_declared`.
     - Updated `raw_to_value_checked`, `value_to_raw`, `staged_to_raw`, `invoke`, and `compile_pipeline` for `Kind::Float` using bit-exact IEEE-754 conversion (`f64::from_bits` / `f64::to_bits`).
     - Added `pub fn rt_jit_sandbox_arg_f64` (strictly requires `Value::Float`) and `pub fn rt_jit_sandbox_result_f64` (returns `Value::Float`).
     - Confirmed via `SIMPLE_DUMP_CLIF=second_f64` and `src/compiler_rust/compiler/src/codegen/shared.rs:215-235` that Simple's Cranelift backend lowers all non-runtime parameters and returns (including `f64`, bitcast as raw IEEE-754 bits) as `types::I64`. Thus all 256 mixed `i64`/`f64` parameter combinations (up to 8 args) and all 128 host callback slots work directly over the existing `spl_jit_sandbox_enter` and `host_thunk::<SLOT>` ABI with no C trampoline change (`jit_sandbox_trampoline.c` left untouched).
     - Function/closure objects remain non-marshallable as raw engine objects (per design doc `doc/05_design/ui/web/simple_page_script_shared_execution.md` §4/D11, callbacks cross as `EventLoop` callback ids `i64`); `Value::Function`/`Value::Lambda` are rejected via `arg_any` (`STATUS_CALL_ERROR`) and `fn(...)` extern signatures are refused at compile time.
   - **TODO `#588` (UTF-8 validation, panic/trap lock cleanup, `TRUST_HOSTILE_PAGE` refusal):**
     - Added `raw_text_to_value(raw: i64) -> Result<Value, String>` validating `rt_string_len`, `rt_string_data`, and `std::str::from_utf8(slice)` before exposing text to the host, so invalid UTF-8 bytes crossing the sandbox boundary (either as a `text` return value or as a `text` host callback argument) are rejected with `TRAP_CODE` / `TRAP_HOST` (`"invalid UTF-8 in text value"`) instead of silently decoding to `Value::Nil` / `""`.
     - Added `lock_unpoisoned<T>` and replaced all `.lock().unwrap()` calls on `SANDBOXES`, `NEXT_HANDLE`, and `sandbox.inner` so a poisoned mutex never cascade-panics unrelated sandbox operations.
     - Added `HostCallGuard` (`Drop`) in `host_dispatch` and `InvokeGuard` (`Drop`) in `invoke` to restore `leave_compiled`, `CURRENT`, `HOST_CONTEXT`, `OUTER_HEAPS`, `inner.heap`, `inner.depth`, and `inner.owner` on Rust panic unwind.
     - Preserved `TRUST_HOSTILE_PAGE` fail-closed refusal prior to compilation and preserved `"result nests deeper than 1024 levels"` error text for `Kind::Any` returns.
     - Refactored `create_sandbox` to reuse `build_sandbox_jit`.
     - Audit note (read-only): in `src/compiler_rust/runtime/src/value/collections.rs`, all previously unchecked text-slice `from_utf8_unchecked` sites are already converted to `std::str::from_utf8` / `String::from_utf8_lossy`; the single remaining occurrence at line 7222 is guarded by `Err(e) if e.valid_up_to() > 0` on the preceding `std::str::from_utf8(window)` call. Remaining `from_utf8_unchecked` calls in runtime live in `net_tls.rs` (6) and `sffi_object.rs` (4), outside `LANGUAGE_RUNTIME` and outside owned files.
     - Windows / `panic=abort` honesty note: `jit_sandbox_trampoline.c` already implements Windows VEH (`spl_sandbox_veh`) and `SIGABRT` handling (`spl_sandbox_abort`), but `core::panicking::panic_cannot_unwind` on Windows ends in `__fastfail` (`int 0x29`), which bypasses VEH/`SIGABRT`, and `panic=abort` / `_longjmp` skips Rust `Drop` frames on trapped runtime calls.

2. **`src/compiler_rust/compiler/src/codegen/jit_sandbox.rs`**
   - Changed `RUNTIME_THUNK_NAMES.lock().unwrap()` (line 637) to `unwrap_or_else(|e| e.into_inner())` for mutex poison resilience.

3. **`src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs`**
   - **TODO `#1124`:** Fixed a residual `HeapFloat` leak in `compile_indirect_call` when a float-returning closure (`TypeId::F32 | TypeId::F64`) is called with `dest == None` (discarded return value) on the boxed-door fallback. Previously `float_result` required `dest.is_some()`, so `facts` was not queried (when `owned_boxes` was empty) and the freshly boxed `tagged_result` was never released. Added `discarded_float_result` handling to fetch `facts` and call `emit_release_if(ctx, builder, hit, tagged_result)` when `FRESH_RESULT_BIT` is set.

4. **Tests**
   - `src/compiler_rust/compiler/src/interpreter_extern/jit_sandbox_native_tests.rs`: added 5 tests covering `f64` round-trips (`0.0`, `-0.0`, subnormals, `MIN`/`MAX`, `+/-Inf`, quiet NaN payload, `mixed8`), `f64` host callbacks (`host_scale`, `host_mix`, `host_gt` true+false, `host_pi`), negative type-mismatch & function-value refusal tests (plus 3-arg `f64` host callback), invalid UTF-8 rejection at the sandbox boundary, and poisoned mutex + `TRUST_HOSTILE_PAGE` refusal cleanup.
   - `src/compiler_rust/compiler/tests/closure_boundary_box_release.rs`: added `discarded_float_closure_result_is_freed` (2000 discarded `fn(f64) -> f64` calls with `grown < 100` live `HeapFloat` boxes).

## Verification Commands & Results

Environment setup:
- Note: without `CC=clang-cl`, `cc` selected MSVC `cl.exe`, causing a pre-existing `lld-link` error (`/alternatename: conflicts: rt_array_bytes_basis_ptr=spl_file_view_array_bytes_basis_ptr_default`) between `src/runtime/runtime_file_view.c:107` and `src/runtime/runtime_packed_span.c:66`. Setting `$env:CC = "clang-cl"` (matching repo clang-only policy in `scripts/setup/windows-msvc-bootstrap-env.shs`) and `$env:CFLAGS = "-Dstrdup=_strdup"` (for `src/runtime/runtime_db.c` UCRT `strdup`) resolved linking cleanly without editing `src/runtime/`.

Executed command (in `C:\dev\wt\rel100-diff-jit-sandbox-20261219\src\compiler_rust`):
```powershell
$env:CC = "clang-cl"; $env:CFLAGS = "-Dstrdup=_strdup"
cargo test -p simple-compiler --lib jit_sandbox_native::tests -- --test-threads=1; $lib_rc = $LASTEXITCODE; echo "LIB_RC=$lib_rc"
cargo test -p simple-compiler --test closure_boundary_box_release -- --test-threads=1; $int_rc = $LASTEXITCODE; echo "INT_RC=$int_rc"
```

Exact results:
- `jit_sandbox_native::tests`: **exit code 0** (`LIB_RC=0`), `52 passed; 0 failed; 2 ignored` (48.62s)
  - The 2 ignored tests are pre-existing `#[ignore]` dump helpers (`corpus_import_dump`, `sandbox_flow_dump`).
  - Newly added passing tests (5):
    - `f64_crosses_the_boundary_both_ways_including_special_values`
    - `compiled_code_calls_f64_host_functions`
    - `f64_type_mismatches_and_function_values_are_rejected`
    - `invalid_utf8_text_is_rejected_at_sandbox_boundary`
    - `poisoned_mutex_and_hostile_page_refusal_leave_no_stuck_lock`
- `closure_boundary_box_release`: **exit code 0** (`INT_RC=0`), `30 passed; 0 failed; 0 ignored` (4.08s)
  - Note: on Windows x86_64, `typed_float_fold_links_the_generated_object_to_the_c_runtime` is `#[cfg(all(target_os = "linux", target_pointer_width = "64"))]`, so the suite runs 29 pre-existing tests + 1 new test (`discarded_float_closure_result_is_freed`) = 30 total.

## Remaining Gaps / Blockers (Honest Tracking)

- **TODO `#581` (`keep_open`):**
  - `rt_jit_sandbox_arg_f64` and `rt_jit_sandbox_result_f64` are implemented and unit-tested in `jit_sandbox_native.rs`, but are NOT yet registered in `src/compiler_rust/compiler/src/interpreter_extern/mod.rs` (outside owned files for this lane; 2-line registration follow-up needed to expose them to `.spl` callers).
  - Remaining upstream gaps from TODO `#581`: >8 args / >128 host functions, hybrid JIT (`simple run`) host lookup (status 8), and pure-Simple `rt_jit_sandbox_*` parity (`todo:585`).
- **TODO `#588` (`keep_open`):**
  - `TRUST_HOSTILE_PAGE` intentionally remains refused until `todo:589` closes and the sandbox type guard is fuzzed.
  - On Windows, `core::panicking::panic_cannot_unwind` ends in `__fastfail` (`int 0x29`), bypassing VEH/`SIGABRT`; `panic=abort` bootstrap builds and `_longjmp` trap exits skip Rust `Drop` frames.
  - `net_tls.rs` (6) and `sffi_object.rs` (4) still contain `from_utf8_unchecked` outside owned files (not in `LANGUAGE_RUNTIME`).
- **TODO `#1124` (`keep_open`):**
  - `crit_todo1124_stage23_native_rss` still requires a Stage-2/3 native LLVM rebuild and RSS measurement on `test/02_integration/compiler/hosted_simple_core_scalar_reducer/main.spl` (not runnable in this Windows seed-only lane).
  - Remaining seed/runtime items (>11 params 12-arg `LambdaBoundaryFacts` word limit, generic fold accumulators, LLVM closures, map/filter result array reclamation) remain open outside owned files.
