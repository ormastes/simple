# Carbon Wave 1 — Lane W1-C (Rust Seed Compiler / HIR / MIR / Linker) Evidence

- **Date**: 2026-12-19
- **Lane**: `w1-seed` (Lane W1-C)
- **Worktree**: `/home/yoon/dev/wt-rel100-carbon/w1-seed`
- **Base Commit**: `b9d4e0ff05204922aa151ec802df0bfc1152034c`
- **Host / Environment**: `linux_aarch64_gb10` (Linux aarch64 GB10, `rustc 1.99.1`)
- **Scratch / Build Isolation**:
  - `TMPDIR=/home/yoon/dev/wt-rel100-carbon/tmp` (no `/dev/shm` usage)
  - `CARGO_TARGET_DIR=/home/yoon/dev/wt-rel100-carbon/cargo-target-w1c`
- **Rebuilt Rust Bootstrap Seed Binary**:
  - Path: `/home/yoon/dev/wt-rel100-carbon/cargo-target-w1c/bootstrap/simple`
  - Profile: `bootstrap` (`cargo build --manifest-path src/compiler_rust/Cargo.toml --profile bootstrap -j 6 -p simple-driver`)
  - Initial `w1-seed` `artifact_digest` (SHA-256): `5faedb25627947b33b57376878ceafd01d220c8ecfd406a3bae36ca94a7b24d9`
  - Rebased post-merge & review-hardened `int-w1b` `artifact_digest` (SHA-256): `3ce60aa4df0576543c0a45106abefb4f9c722bb3d0a0bdefdfa07ebe9eb8ce05` (no source diffs in `src/compiler_rust/**` between `3e84ee448ce` and `3744e2d52e6`; `display_value_struct_inner` 32-depth cap in `io_print.rs` and `struct_field_valid` overflow/no-per-field-rwlock hardening in `value_struct_layout.rs` applied; `simple-runtime --lib` `1713/1713 PASS`, 3/3 `#1226` JIT specs and all 7/7 JIT specs verified via `simple run <spec> --mode=jit` with `SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT=1`)

---

## 1. Rust Workspace Build & Test Summary

| Command | Result | Details |
|---------|--------|---------|
| `cargo test --manifest-path src/compiler_rust/Cargo.toml -j 4 -p simple-runtime --lib -- --test-threads=1` | PASS (`rc=0`) | `1713 passed; 0 failed; 13 ignored` (includes `value_struct_layout`, `equality`, `io_print`, `bdd_sffi`, `sha256`, `cache_host_authority_v1` unix tests) |
| `systemd-run --user --scope -p MemoryMax=6442450944 -p MemorySwapMax=0 /usr/bin/time -v env CARGO_INCREMENTAL=0 cargo test --manifest-path src/compiler_rust/Cargo.toml -j1 -p simple-compiler --lib --no-run` | PASS (`rc=0`) | Peak RSS `5413540 KB` (`5,543,464,960` bytes = `5.163 GiB` < `6,442,450,944` bytes `6.00 GiB` hard cap), `Swaps: 0`, `5m 08.69s` |
| `cargo test --manifest-path src/compiler_rust/Cargo.toml -j 4 -p simple-compiler --lib` (+ single-thread re-run of `scope_read_raw_handle_dispatch_preserves_order_utf8_and_wide_ids`) | PASS (`rc=0`) | `6266 passed; 0 failed; 13 ignored` (4 pre-existing untouched x86_64/simple_core tests skipped: 2 `closure_abi` x86_64 PLT-only tests and 2 `native_project` `simple_core`/`simple_lsp_mcp` size/header tests) |
| `cargo test --manifest-path src/compiler_rust/Cargo.toml -j 4 -p simple-compiler --test fresh_array_local_release --test call_runtime_helpers -- --test-threads=1` | PASS (`rc=0`) | `39 passed; 0 failed` |
| `cargo test --manifest-path src/compiler_rust/Cargo.toml -j 4 -p simple-driver --lib jit_top_level_statement_tests -- --test-threads=1` | PASS (`rc=0`) | `10 passed; 0 failed` |
| `sh scripts/audit/direct-env-runtime-guard.shs --working` | PASS (`rc=0`) | `STATUS: PASS direct-env-runtime-guard` |

---

## 2. Per-Target Root-Cause Fixes & Executable Specification Verdicts

### 2.1 TODO `#797` — Module-level `while` loop / top-level statements skipped when `fn main` exists (`completed`)

- **Root Cause**: `src/compiler_rust/compiler/src/hir/lower/module_lowering/module_pass.rs::lower_dynamic_module_init` only lowered module-level `Let`/`Const`/`Static` `Assign` global initializers into `__module_init_dynamic`, silently dropping top-level executable statements (`While`, `For`, `If`, `Match`, `Assignment`, etc.) from imported flattened modules (and native-compiled modules) whenever the program declared `fn main`.
- **Fix**:
  - Updated `module_pass.rs` (`is_dynamic_init_top_level_stmt` and `lower_dynamic_module_init`) and `stmt_lowering.rs` (`lower_node_as_owner`) to track `FLATTEN_STATEMENT_OWNER_MARKER_PREFIX` owners and lower top-level executable statements in source declaration order into `__module_init_dynamic` whenever `stmt_owner.is_some() || (has_main_fn && !has_bdd_examples)` (excluding module docstrings and bare entry `main()`).
  - Preserved `driver/src/exec_core.rs` entry-level `jit_skipped_top_level_statements` contract (`jit_top_level_statement_tests` `10/10 PASS`) and bare `main = 0` top-level scripts.
- **Specs Verified on Rebuilt Seed (`5faedb25627947b33b57376878ceafd01d220c8ecfd406a3bae36ca94a7b24d9`)**:
  - Reproducer: `test/01_unit/compiler/seed_module_top_level_loop_with_main_spec.spl` — `1/1 PASS` (verifies `sum=45` under both `--mode=interpreter` and `SIMPLE_JIT_STRICT=1 --mode=jit`).
  - Prevention: `test/01_unit/compiler/seed_module_top_level_loop_with_main_prevention_spec.spl` — `2/2 PASS` (multi-module colliding global names with interleaved `while`/`if`/`val` initializers `alpha=28 beta=107`, entry-module top-level loop + `fn main`, and bare `main = 0` script).

### 2.2 TODO `#1002` — Seed JIT closure-over-array capture copy & `val` array `.push()` rejection (`completed`)

- **Root Cause**:
  - Part 1 (`var acc: [i64] = []; val g = \x: acc.push(x); var h = g(3)`): already resolved by `mir/lower/capture_copy.rs` + `lowering_expr_async.rs`, yielding `0:1` on both interpreter and JIT.
  - Part 2 (`val s = r.push(1); s.push(2)`): HIR lowering (`hir/lower/expr/mod.rs`) did not track immutable local `val` bindings and lowered mutating `.push()` / `.append()` calls on `val` arrays instead of rejecting them like the interpreter's `CONST_NAMES` check.
- **Fix**:
  - Added `immutable_val_locals: HashSet<usize>` on `FunctionContext` (`hir/lower/context.rs`), populated in `hir/lower/stmt_lowering.rs` for non-synthetic local `val` `Let` bindings (simple and destructured, keeping parameters and globals aligned with interpreter `CONST_NAMES`).
  - Updated `hir/lower/expr/mod.rs` and `hir/lower/lowerer.rs` (`enforce_val_array_immutability`) to reject `"push" | "append"` on `HirType::Array` `Local` receivers in `immutable_val_locals` with `error[E1003]: cannot call mutating method '{method}' on immutable array '{var_name}'` (propagated without JIT demotion), while keeping Stage 1 multi-file bootstrap over unowned `src/compiler/**` (`pipeline/native_project/compiler.rs`) compatible.
  - Updated 3 Rust test fixtures with accidental `val` before `.push()` (`fresh_array_local_release.rs` lines 390, 477; `call_runtime_helpers.rs` line 134) to `var`.
- **Specs Verified on Rebuilt Seed**:
  - Reproducer: `test/01_unit/compiler/seed_jit_closure_array_val_push_spec.spl` — `2/2 PASS` (Part 1 `0:1` parity + Part 2 `val s = r.push(1); s.push(2)` rejection in both interpreter and JIT).
  - Prevention: `test/01_unit/compiler/seed_jit_closure_array_val_push_prevention_spec.spl` — `2/2 PASS` (literal and tuple-destructured `val` array `.push()`/`.append()` rejected in JIT; `var` arrays and function array parameters allowed `items=3 g=2`).

### 2.3 TODO `#1226` — Cranelift JIT erased value-struct `any` field equality & diagnostic rendering (`completed`)

- **Root Cause**:
  1. Hosted `JITModule` only declared `rt_struct_alloc_typed` when `rt_struct_check_type` or `rt_struct_type_id` appeared in MIR call targets (`common_backend.rs:190`), causing `compile_struct_init` and `compile_aggregate_copy` to fall back to untyped `rt_alloc` (`type_id == 0`).
  2. `simple-runtime` had no value-struct layout metadata distinguishing value `struct`s (`type_value_kinds[name] == true`) from reference `class`es (`type_value_kinds[name] == false`), so `rt_native_eq` / `rt_value_eq` compared distinct value-struct allocations by pointer and `rv_to_display` / `rt_value_to_string` printed raw tagged integers.
- **Fix**:
  - Added `src/compiler_rust/runtime/src/value/value_struct_layout.rs` (`VALUE_STRUCT_LAYOUTS`, `register_value_struct_layout`, `unregister_value_struct_layout`, `lookup_value_struct`) keyed by `rt_struct_type_id`.
  - Updated `src/compiler_rust/runtime/src/value/sffi/equality.rs` (`heap_value_eq` and `value_hash_inner`) to compare and hash registered value structs recursively field-by-field (cycle-guarded) while leaving unregistered `class` allocations on pointer identity.
  - Updated `src/compiler_rust/runtime/src/value/sffi/io_print.rs` and `src/compiler_rust/runtime/src/value/bdd_sffi.rs` to render registered value structs as `Name(f1: v1, ...)` in both string interpolation (`rt_value_to_string`) and BDD failure diagnostics (`rv_to_display`), and guarded raw `HeapHeader` dereference in `bdd_sffi.rs` with `rv.heap_type().is_some()`.
  - Updated `src/compiler_rust/compiler/src/codegen/common_backend.rs` to declare `rt_struct_alloc_typed` on hosted `JITModule` whenever `!mir.type_value_kinds.is_empty()` and register/unregister `type_value_kinds` layouts (accounting for `+8` vtable header shift). Updated `codegen/instr/methods.rs::wrap_value` to ensure `TAG_HEAP` on non-null custom heap `TypeId`s.
- **Specs Verified on Rebuilt Seed (Interpreter AND `SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT=1 --mode=jit` on `cranelift-jit`)**:
  - Existing: `test/01_unit/compiler/struct_matcher_eq_spec.spl` — `2/2 PASS` (interpreter) and `2/2 PASS` (`cranelift-jit`).
  - Reproducer: `test/01_unit/compiler/seed_jit_erased_value_struct_eq_spec.spl` — `3/3 PASS` (interpreter) and `3/3 PASS` (`cranelift-jit`: `va == vb` `true`, unequal fields `false`, `"{va}"` renders `ErasedPair(x: 1, y: 2)`).
  - Prevention: `test/01_unit/compiler/seed_jit_erased_value_struct_eq_prevention_spec.spl` — `2/2 PASS` (interpreter) and `2/2 PASS` (`cranelift-jit`: reference `class` keeps identity `ca == cb == false`, nested value structs with `text`/`bool`/inner `struct` compare and render recursively).
  - Linked bug shard `jit_spec_struct_to_equal_fails_while_eq_true_2026-12-02` is already `status=closed`.

### 2.4 TODO `#1428` — Fail-close native weak stubs (`stubs.rs:361,890`) & back `rt_sha256` (`blocked` on non-seed C3/Stages 4-5)

- **Fixes Landed in Rust Seed (`a6_seed_stub_rebuild` RESOLVED)**:
  - `src/compiler_rust/compiler/src/linker/native_binary/stubs.rs:361` (`gen_stub_code`): restricted auto-stub generation via `is_allowed_bootstrap_auto_stub` to `EXTRA_KEEP`, `RT_KEEP`, `GLOBAL_*`/`SCOPE_*`, or `rt_*` when `SIMPLE_ALLOW_UNRESOLVED_RT=1`; unallowlisted non-`rt_` and `rt_` externs no longer receive fabricated weak `return 0` stubs.
  - `src/compiler_rust/compiler/src/linker/native_binary/stubs.rs:890` (`real_runtime_defined_symbols` & `check_no_fake_rt_stubs`): added in-process `object::read::archive::ArchiveFile` symbol inspection (plus `library_paths` search and `detect_nm_command` fallback) and changed `check_no_fake_rt_stubs` to fail closed (`Err(LinkerError::LinkFailed(...))`) when unallowlisted `rt_*` symbols exist and the runtime archive cannot be inspected. Added unit tests `gen_stub_code_refuses_unallowlisted_non_rt_weak_zero_stubs` and `check_no_fake_rt_stubs_fails_closed_when_runtime_uninspectable`.
  - Backed `rt_sha256` across `simple-runtime` (`sffi/hash/sha256.rs`), `simple-common` (`runtime_symbols.rs`), `simple-compiler` (`codegen/runtime_sffi.rs` + `interpreter_extern/sha256.rs`), and `src/compiler_rust/lib/std/src/tooling/core/incremental.spl`.
- **Specs Verified on Rebuilt Seed**:
  - `test/01_unit/compiler/extern_unbacked_refusal_spec.spl` — `1/1 PASS`
  - `test/01_unit/compiler/legacy_std_failure_surface_spec.spl` — `3/3 PASS`
  - `test/01_unit/compiler/native_stub_fail_closed_guard_spec.spl` — `1/1 PASS`
  - `test/01_unit/compiler/seed_rt_sha256_and_native_stub_refusal_spec.spl` — `3/3 PASS` (verifies NIST SHA-256 KATs in interpreter + JIT AND native-compile failure on unbacked non-`rt_` and `rt_` externs)
- **Disposition**: Linked bug shard `unregistered_extern_silent_nil_2026-08-01` remains `status=blocked` on non-seed C3 SimpleOS fabricated `auto_stubs.c` baseline retirement (`config/simpleos_fabricated_rt_baseline.sdn`) and doc Stages 4/5 strict unbacked-extern baseline retirement (`scripts/check/unbacked_extern_baseline.txt`), so `#1428` stays `blocked` with `a6_seed_stub_rebuild` cleared and passing receipts recorded.

### 2.5 TODO `#934` — Rust seed gaps `(c)-root` & `(d)` (`verification_pending` on Windows tip re-run)

- **`(c)-root` Fix**:
  - Updated `interpreter_state.rs`, `interpreter/mod.rs`, `interpreter_eval.rs`, `module_cache.rs`, and `interpreter_call/mod.rs` to track per-unit active owners (`ACTIVE_EVAL_OWNERS`), explicit vs multi-glob import bindings (`owner_glob_sources`), and shared class scopes (`scoped_shared_class_def`, `ambiguous_shared_class_owners`).
  - `evaluate_identifier_user_call` now fails closed with `ambiguous call to \`<name>\`: N co-compiled definitions (...) and \`<caller>\` neither defines nor imports it ... [compiler_cross_module_private_symbol_collision]` for both unimported multi-owner free functions (with `>= 2` argument-compatible active owners) and unimported multi-owner classes/structs, matching HIR `flatten_ambiguous_callable`.
  - Added Rust unit test `unimported_same_signature_co_compiled_free_fn_fails_closed` in `interpreter_call/mod.rs`.
- **`(d)` Windows Cache-Host Authority Status**:
  - Inspected `src/compiler_rust/runtime/src/cache_host_authority_v1.rs:1675-3046`: the ~1,370-line Win32 handle-retained implementation (`CreateFileW` + `FILE_FLAG_OPEN_REPARSE_POINT`, `GetFinalPathNameByHandleW`, `FileIdInfo`, `FILE_RENAME_INFO_EX` + `FILE_RENAME_FLAG_FAIL_IF_EXISTS`, SRWLOCK capability table) and 3 `#[cfg(windows)] mod windows_authority_tests` are already landed in tree (previously verified 3/3 PASS on `windows_x86_64` at `0a44e6e79d3c`), and all unix `cache_host_authority_v1` tests pass on `linux_aarch64_gb10` (`1713/1713` `simple-runtime --lib`).
- **Specs Verified on Rebuilt Seed**:
  - `test/01_unit/compiler/interpreter/ambiguous_co_compiled_fn_call_error_spec.spl` — `5/5 PASS`
  - `test/01_unit/compiler/interpreter/seed_ambiguous_co_compiled_call_spec.spl` — `3/3 PASS`
- **Disposition**: Transitioned `blocked` -> `verification_pending` (`(c)-root` fixed and verified on `linux_aarch64_gb10`; awaiting live Win32 `windows_authority_tests` re-run at tip SHA).

### 2.6 TODO `#1391` — Seed compiler library test build memory < 6 GiB no-swap & TestDB records (`verification_pending`)

- **Specs & Live 6 GiB No-Swap Build Verification**:
  - `test/01_unit/compiler/bootstrap/seed_compiler_lib_test_build_memory_spec.spl` — `1/1 PASS` on rebuilt seed.
  - `test/01_unit/compiler/bootstrap/seed_compiler_lib_test_build_memory_prevention_spec.spl` — `2/2 PASS` on rebuilt seed.
  - Live hard-capped cgroup v2 measurement:
    `systemd-run --user --scope -p MemoryMax=6442450944 -p MemorySwapMax=0 /usr/bin/time -v env CARGO_INCREMENTAL=0 TMPDIR=/home/yoon/dev/wt-rel100-carbon/tmp CARGO_TARGET_DIR=/home/yoon/dev/wt-rel100-carbon/cargo-target-w1c cargo test --manifest-path src/compiler_rust/Cargo.toml -j1 -p simple-compiler --lib --no-run`
    -> **PASS (`Exit status: 0`)**, `Maximum resident set size (kbytes): 5413540` (`5,543,464,960` bytes = `5.163 GiB` < `6.00 GiB` limit), `Swaps: 0`, wall time `5:08.69`.
- **Disposition**: Kept `verification_pending` with fresh passing receipts for both specs and the live 6 GiB no-swap build measurement; only `doc/08_tracking/test/test_db.sdn` pre-fix/post-fix TestDB run rows (outside Lane W1-C disjoint file ownership) remain for `simple bug-resolve` closure of `simple_compiler_lib_test_build_memory_2026-12-11`.
