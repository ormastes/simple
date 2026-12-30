# Wave 5F-47 Rust-Seed Batch Verification Evidence (2026-12-30)

- **Host environment:** `linux-x86_64`
- **Base commit (`origin/release/1.0.0`):** `a231c7d1ececb655c3dcdf89391b2553db4d99b7`
- **Ancestor check (`8d9927b4479`):** `git merge-base --is-ancestor 8d9927b4479 HEAD` exited `0`
- **Post-edit `simple-compiler` lib test binary sha256:** `80aca5f2d4ec52dbbf3f04bddd60daebad6e5ae918276638d188f69d7e1b7152`
- **Post-edit `simple` seed binary sha256:** `cc18b0f8d25f17ac91415a33cc9053a17c6ab755fce76f011ac9ca3f4969e1ee`
- **Cargo resource cap:** every Cargo invocation ran sequentially under `systemd-run --user --scope -p MemoryMax=10G -- env CARGO_BUILD_JOBS=2 CARGO_TARGET_DIR=...`

## 1. `seed_unreachable_format_spec_code_2026-12-23` (P3, `verification_pending` -> `closed`)

- **Dead-variant absence check:** `git grep -n "FStringPart::ExprWithFormat" -- src/compiler_rust/` returned 0 matches (`exit 1` / empty).
- **`cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib --no-run`:** `exit 0`.
- **Filtered `simple-compiler` lib test binary (`string_interp fstring i18n format_spec placeholder`):** `exit 0`, **51 passed, 0 failed, 0 ignored** (6473 filtered out).
- **`cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test interpreter_flattened_module_globals`:** `exit 0`, **51 passed, 0 failed, 0 ignored**.
- **Format-spec Simple specs on rebuilt seed binary (`linux-x86_64`):**
  - `test/01_unit/bugs/f64_contains_and_format_spec_spec.spl`: `exit 0`, **14 passed, 0 failed** (`outcome=OK`).
  - `test/01_unit/compiler/frontend/python_format_spec_warning_spec.spl`: `exit 0`, **3 passed, 0 failed** (`outcome=OK`).
- **Blocker `blk_format_spec_tests`:** all conditions satisfied with 0 failures; cleared and bug closed.

## 2. `jit_caret_392_unregistered_externs_hybrid_splice_2026-11-13` (P2, remains `open`, 60 -> 22 splice names)

- **Code changes (`src/compiler_rust/` only; `version_bump_required: 0`):**
  - `src/compiler_rust/common/src/runtime_symbols.rs`: added `rt_cache_daemon_route_v1` and `rt_cache_daemon_serve_v1` to `RUNTIME_SYMBOL_NAMES` (and registered both in `ALLOWED_KNOWN_GAPS` in `extern_drift_tests.rs`).
  - `src/compiler_rust/runtime/build.rs`: added the 7 portable owned-process V3 C exports (`rt_process_owned_v3_start_value`, `rt_process_owned_v3_start_pinned_value`, `rt_process_owned_v3_poll_value`, `rt_process_owned_v3_input_value`, `rt_process_owned_v3_cancel_value`, `rt_process_owned_v3_result_value`, `rt_process_owned_v3_collect_value`) to `JIT_SCALAR_C_EXPORTS` under `runtime_process_owned.c`; enabled `windows_private_root_provider.c` (`platform/runtime_windows_private_root.h` + `runtime_windows_journal_store_v1.h` + `runtime_windows_private_stage_discard_v2.h`) on all `!native_all_provider` targets so Unix seed builds link the headers' existing `#else` fail-closed `-1`/`0` C stubs natively instead of splicing all 31 `rt_windows_*` symbols.
  - `src/compiler_rust/compiler/src/codegen/jit_sffi_bridges.rs` and `src/compiler_rust/compiler/src/codegen/jit.rs`: registered `rt_process_spawn_session_value` (`jit_rt_process_spawn_session_value` delegating to `bootstrap_runtime::rt_process_spawn_session_value`) and `spl_thread_sleep` (direct `simple_runtime::executor::rt_thread_sleep`) in `COMPILER_OWNED_RUNTIME_SYMBOLS`.
- **Verification commands (`linux-x86_64`):**
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test native_build_and_alias_symbols_registered`: `exit 0`, **3 passed, 0 failed** (verifies all 44 newly registered and sibling symbols resolve via `jit_import_resolves_without_dlsym` plus negative discrimination).
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib extern_drift_tests`: `exit 0`, **4 passed, 0 failed**.
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-driver --test jit_extern_native_link_tests wave5f47`: `exit 0`, **1 passed, 0 failed** (`SIMPLE_JIT_STRICT_ALL=1`, 0 `[engine-demotion]`, 0 `hybrid-interp-splice`).
  - `sh scripts/check/check-jit-runtime-symbol-manifest.shs`: missing count dropped **6 -> 4** (clearing `rt_cache_daemon_route_v1` and `rt_cache_daemon_serve_v1`; remaining 4 are the intentionally interpreter-only `rt_jit_*` sandbox names in `is_interpreter_only_jit_sandbox_extern`).
  - `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 simple run src/app/llm_caret/main.spl --help` splice probe (with local temporary `RUNTIME_PHASE_RUNNING` import in `pure_adapter_v1.spl`, reverted immediately after probe): `hybrid-interp-splice` list dropped **60 -> 22**. Remaining 22 names are exclusively external `libsystemd` (`sd_bus_*`) C library symbols declared in `src/lib/nogc_sync_mut/io/linux_installed_supervisor_abi_v1.spl`. Bug stays honestly `open` until the 22 `sd_bus_*` externs and `llm_caret` visibility/import blockers are resolved and verified on `linux-aarch64`.

## 3. `interp_field_default_resolves_in_importers_selective_list_2026-12-30` (P3, `open` -> `closed`)

- **Root-cause fix already landed on `origin/release/1.0.0`:** commits `1b62fd049ca213115d838701d421daeda1b58ea5` (`fix(seed): resolve defaults and initializers in the module that wrote them`) and `11ac994f17fcae9f4046d137490397a12062c3c1` (`perf(seed): read a default that names a scalar constant without a frame`).
- **Verification commands (`linux-x86_64`):**
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test seed_unlisted_selective_import_global`: `exit 0`, **44 passed, 0 failed, 0 ignored** (covers flattened interpreter, unflattened interpreter, and Cranelift JIT across struct field defaults, brace-literal field defaults, class field defaults, and parameter defaults).
  - `test/01_unit/compiler/interpreter/field_default_selective_import_repro_spec.spl`: `exit 0`, **2 passed, 0 failed** (`outcome=OK`; imports only `DAMAGE_PLAN_LOCAL` and `DAMAGE_PLAN_FULL` from `common.ui.render_opt.damage_plan` while instantiating `OwnerRecord()` and `OwnerClass()` whose defaults reference `DAMAGE_PLAN_NONE`).
  - `test/01_unit/compiler/interpreter/field_default_selective_import_prevention_spec.spl`: `exit 0`, **2 passed, 0 failed** (`outcome=OK`; adds module-level and local `DAMAGE_PLAN_NONE` shadows alongside paren/brace/class/param default checks).
