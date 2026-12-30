# Wave Q1 Evidence — Rust Seed Value Struct, Import Error Propagation & `is_nil` Audit

- **Date:** 2026-12-22
- **Lane:** `wave-q1-rust-fixer` (`linux_aarch64`)
- **Base commit (`Q_BASE`):** `6cf648788ca05b658d01734fd5a251a34648fc90`
- **Branch:** `work/rel100-carbon-wave-q1-rust-seed-value-struct-and-imports-20261222`
- **Frozen bootstrap seed:** SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5` (no seed rebuild needed — no Rust source modified)
- **Cargo constraints:** serial runs only, `CARGO_BUILD_JOBS=2`, `systemd-run --user --scope -p MemoryMax=8G`

## 1. `[P2] value_struct_stored_twice_shares_array_field_2026-12-15` — HELD `verification_pending`

- **Rust unit tests:** `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib stored_array_copy` -> **116 passed; 0 failed; 2 ignored** (0.03s).
- **`test/03_system/compiler/value_struct_shared_array_field_spec.spl`:**
  - default mode (`--no-session-daemon`): **15/15 PASS** (1184ms)
  - `--mode=interpreter`: **15/15 PASS** (1304ms)
  - Direct fixture `test/03_system/compiler/fixtures/value_struct_shared_array_field/main.spl`: all 15/15 keys match between JIT and interpreter (`separate_write=11` .. `put_back_inner_class_copy_before=112`).
- **Direct `test/fixtures/value_struct_put_back/*.spl` fixtures:**
  - `builder_loop.spl`: JIT `calls=16000 count=16000 len=16000 sum=127992000 loop_us=12562 capacity_growth=130944`; interpreter `sum=127992000 len=16000` (12.56ms < 200ms, 130944 B < 4 MiB).
  - `window_shapes.spl`: all 5 shapes (`ret`, `optret`, `self`, `nested`, `forread`) linear (`small=2000,1999000,16256 large=8000,31996000,65408`; 4.02x for 4x calls); matches interpreter sums.
  - `accumulator_shapes.spl`: all 5 shapes (`packpush`, `buflocal`, `locloop`, `sibling`, `packbreak`) linear (`small=2000,1999000,16256 large=8000,31996000,65408`; 4.02x for 4x calls); matches interpreter sums.
- **Why held `verification_pending`:** Running `test/01_unit/compiler/backend/value_struct_put_back_no_copy_jit_spec.spl` itself fails **0/6 (6 failed)** in default (478ms), `--mode=interpreter` (457ms), and `run` due to an unrelated pre-existing symbol collision (`semantic: ambiguous call to env_get: 4 co-compiled definitions` across `std.spipe`, `std.io`, and `std.nogc_sync_mut.io.process_ops`). That spec file is outside Lane Q1 owned files, so no workaround was made and an honest `fail` receipt (`rcpt_q1_seed_put_back_spec_fail_20261222`) was recorded alongside `blk_put_back_spec_env_get_collision_20261222`.

## 2. `[P2] failed_to_load_imported_types_is_only_a_warning_2026-08-07` — CLOSED (`fixed`)

- **Rust integration tests (serial, `MemoryMax=8G`, `CARGO_BUILD_JOBS=2`):**
  - `import_error_propagation`: **6 passed; 0 failed** (0.00s)
  - `reserved_stdlib_root_sibling_module`: **2 passed; 0 failed** (0.00s)
  - `float_into_int_method_slot_is_type_error`: **3 passed; 0 failed** (0.00s)
- **Pure-Simple specs (`--mode=interpreter`, frozen base seed):**
  - `test/01_unit/compiler/driver/native_build_closure_unresolved_dotted_import_spec.spl`: **3/3 PASS** (3666ms)
  - `test/01_unit/compiler/driver/required_bare_imports_spec.spl`: **2/2 PASS** (2278ms)
- **Closure:** Superseded 2026-12-18 failure receipt `rcpt_win_import_sibling_fail_20261218` marked `stale` (historical row preserved). `src/app/tracking/main.spl close bug failed_to_load_imported_types_is_only_a_warning_2026-08-07 --db=... --dry-run` returned `verdict: allowed_route_complete` (`rc=0`).
  - `close_evidence reproducer=test/01_unit/compiler/driver/native_build_closure_unresolved_dotted_import_spec.spl prevention=test/01_unit/compiler/driver/required_bare_imports_spec.spl`
  - Shard updated with `status=closed`, `bug_disposition=fixed`, and `bug_closure` row dated `2026-12-22`.
  - Markdown header updated to `Status: CLOSED (P2)`.

## 3. `[P2] is_nil_is_not_a_language_builtin_2026-07-27` — HELD `verification_pending`

- **Grep audit:** Active non-user `.is_nil()` callers remain outside Lane Q1 owned files:
  - `src/compiler_rust/lib/std/src/fs/mod.spl:103,189`
  - `src/compiler_rust/lib/std/src/lms/sys.spl:26`
  - `src/compiler_rust/lib/std/src/mcp/multi_lang/__init__.spl:664`
  - `src/compiler_rust/lib/std/src/tooling/core/dependency_fetch.spl:39`
  - `src/os/kernel/loader/test/clang_filesystem_pipeline_owner_v1_spec.spl:142`
  - `test/01_unit/os/kernel/loader/elf64_spec.spl:70,77` (fails 2/4 on `Option::None.is_nil()`)
  - `test/01_unit/os/kernel/loader/smf_spec.spl:162`
  - `test/01_unit/os/simpleos_board_hardening_spec.spl:54`
- **Rust seed inspection:** `interpreter_method/mod.rs:2084` and `interpreter_helpers/method_dispatch.rs:1221` handle `"is_none" | "is_nil" | "is_null" => Ok(Value::Bool(true))` on `Value::Nil`. The AST interpreter has no dead-branch static method validator, and HIR/MIR lowering treats unresolved methods as runtime fallbacks. Removing those arms safely without false positives on erased `Any` or user-defined `Value`/`TypeId`/`HirLiteral`/`RuntimeValue.is_nil()` requires caller migration first.
- **Fresh frozen base seed verification:**
  - `test/01_unit/compiler/semantics/is_nil_method_diagnostic_spec.spl` (`--mode=interpreter`): **5/5 PASS** (2824ms)
  - `test/01_unit/compiler/50.mir/is_nil_mir_rejection_spec.spl` (`--mode=interpreter`): **3/3 PASS** (8381ms)
  - Dead-branch probe (`if false: val x: i64? = nil; print x.is_nil()`): `DEAD_REACHED`, `RC=0` in both `jit` and `interpreter`
  - Live `nil.is_nil()`: JIT `Runtime error: Function 'is_nil' not found` (`RC=0`); interpreter `true` (`RC=0`)
  - Live `i64.is_nil()`: JIT `Runtime error: Function 'i64.is_nil' not found` (`RC=0`); interpreter `error: semantic: method 'is_nil' not found on type 'i64' (receiver value: 0)` (`RC=0`)
  - User-defined `MyBox.is_nil()`: `USER_IS_NIL_OK` in both `jit` and `interpreter`
- **Decision:** No Rust source edits made; no seed rebuild performed; held `verification_pending`.
