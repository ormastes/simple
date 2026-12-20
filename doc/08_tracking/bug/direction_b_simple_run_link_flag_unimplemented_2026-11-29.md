# `simple run --link` CLI flag is unimplemented (`direction_b_import_roundtrip_spec`)

- Status: verification-pending (fixed in PR #15352 on release/1.0.0; deployed native CLI verification tracked in todo 1106)
- Severity: P2 (unimplemented CLI flag blocks 1/8 scenario in `direction_b_import_roundtrip_spec.spl`)
- Found: 2026-11-29 (Windows x86_64 GNU-PE SFFI verification sweep)
- Component: `test/02_integration/sffi/direction_b_import_roundtrip_spec.spl`, `src/app/cli/` (`simple run` CLI)

## Symptom

On Windows GNU-PE with PR `#12578` (`llvm-mingw` `clang++`, `SPL_EXPORT` `__declspec(dllexport)`, `.lib` import library emission) and `SIMPLE_RUNTIME_PATH` pointing at the GNU-PE runtime bundle, all Direction A, layout, and callback SFFI roundtrip specs pass:

- `test/02_integration/sffi/direction_a_c_roundtrip_spec.spl`: `7/7 PASS`
- `test/02_integration/sffi/direction_a_cpp_roundtrip_spec.spl`: `13/13 PASS`
- `test/02_integration/sffi/layout_verification_roundtrip_spec.spl`: `18/18 PASS`
- `test/02_integration/sffi/callback_roundtrip_spec.spl`: `18/18 PASS`

However, `test/02_integration/sffi/direction_b_import_roundtrip_spec.spl` scores **7/8 PASS, 1 FAIL**.

## Cause

The single failing scenario invokes `simple run <src> --link <shared-lib>`, expecting `simple run` to pre-link or load the specified shared library when executing the Simple source. The `--link` option on `simple run` is not implemented anywhere in `src/` or `src/compiler_rust/`.

## Next Steps

- Decide whether `simple run --link <shared-lib>` should be implemented on the CLI dispatch path (interpreter/JIT shared library preload + native-run link argument forwarding) or whether `direction_b_import_roundtrip_spec.spl` should invoke the supported SFFI load/build mechanism instead.

## Resolution (2026-12-08, PR #15352)

Implemented repeatable `--link <path>` and `--link=<path>` across `src/compiler_rust/driver/src/cli/commands/misc_commands.rs`, `src/compiler_rust/driver/src/main.rs`, `src/app/run/main.spl`, `src/compiler_rust/compiler/src/interpreter_extern/dynamic_sffi.rs` (`LINKED_LIBRARIES`, `register_linked_library`, `try_call_linked_library`), and `src/compiler_rust/compiler/src/interpreter_sffi.rs` (`has_linked_library_symbol`), with `SIMPLE_BINARY` support in `direction_b_import_roundtrip_spec.spl` and `rsa_sha512_reference_import_spec.spl`. Verified `direction_b_import_roundtrip_spec.spl` `8/8 PASS` and `cargo test -p simple-compiler dynamic_sffi` `23 passed; 0 failed` on `SEED_BIN`; deployed native CLI verification awaits Stage-4 self-hosted deployment (`todo 1106`).

## Pure-Simple CLI + Interpreter Completion (2026-12-08, `goal-fix-p2-open-4`)

Implemented pure-Simple `--link <path>` and `--link=<path>` handling end-to-end across:
- `src/app/io/_CliCommands/run_link_options.spl` (`CliRunParsedArgs`, `parse_cli_run_args`, `cli_run_help_text`, `cli_register_linked_libraries`)
- `src/app/io/_CliCommands/handler_commands.spl` (`cli_handle_run`) and `src/app/io/_CliCommands/run_commands.spl` (`cli_run_file_with_links`)
- `src/app/io/cli_commands.spl`, `src/app/io/__init__.spl`, and `src/app/run/main.spl` (`--link` help + missing/empty value validation)
- `src/compiler/70.backend/backend/interpreter_linked_sffi.spl` (`interpreter_register_linked_library`, `interpreter_try_call_linked_library`, `spl_dlopen`/`spl_dlsym`/`spl_wffi_call_i64` dispatch for `i64`/`bool`/`text`), `interpreter_run_abi.spl`, and `src/compiler/80.driver/driver_api_interpret.spl`

Verified under `bin/local/simple --mode=interpreter`:
- `test/01_unit/app/io/cli_run_link_flag_spec.spl`: `5 total, 5 passed, 0 failed`
- `test/01_unit/compiler/backend/interpreter_linked_sffi_spec.spl`: `2 total, 2 passed, 0 failed` (with `gcc`-compiled shared library)
- `test/01_unit/app/run_cli_argument_boundary_contract_check.spl`: `PASS`
- `test/01_unit/compiler/backend/interpreter_core_host_abi_spec.spl`: `9 total, 9 passed, 0 failed`

Status remains `wait-verify` / `verification-pending` because the prebuilt `bin/local/simple` seed binary predates PR `#15352`, `clang` is absent on this ARM64 host (`direction_b_import_roundtrip_spec.spl` reports `8/8` with 4 early skips), and full subprocess verification awaits a rebuilt seed / Stage-4 CLI binary.


## Verification Addendum (2026-12-17, `carbon-bugclose-20261217`, `linux_aarch64`)

- **Verdict:** Remains `verification_pending` on `dd6ad615d4f`.
- **Empirical results:**
  - `SEED` (`7822808ad2d75b96`, build-commit `f900ca27a82` from 2026-12-05):
    - `test/01_unit/app/io/cli_run_link_flag_spec.spl`: `5 total, 5 passed, 0 failed`
    - `test/01_unit/compiler/backend/interpreter_core_host_abi_spec.spl`: `11 total, 11 passed, 0 failed`
    - `test/01_unit/compiler/backend/interpreter_linked_sffi_spec.spl`: `2 total, 2 passed, 0 failed` (with `gcc`-compiled shared library)
    - `test/02_integration/sffi/direction_b_import_roundtrip_spec.spl`: `8 total, 8 passed, 0 failed` (4/8 examples return early `"skip: no C compiler available"` because `clang` is absent on `thor`; file retains `# @tag:in-development`)
    - `SEED run /tmp/carb-L2/probe_link.spl --link /tmp/carb-L2/liblinkprobe.so`: `FAIL` (`rc=1`, `SEED` predates PR `#15352`)
  - `STAGE2-8056804` (`519d0a7279b1594d`):
    - `run /tmp/carb-L2/probe_link.spl --link /tmp/carb-L2/liblinkprobe.so`: `STAGE2_LINK_OK:42` (`rc=0`)
    - `run /tmp/carb-L2/probe_link_missing.spl --link /tmp/carb-L2/liblinkprobe.so`: `unbound extern function: carb_missing_sym` (`rc=1`)
- **Blocking gap:** `clang` is absent on `thor` (so `direction_b_import_roundtrip_spec.spl` skips its 4 C/execution scenarios), `SEED` predates PR `#15352`, and a Stage-4 full CLI binary is not available on this host.

## 2026-12-18 Verification Check (`lane6_seed_w2`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held on `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`).
- `cargo test -p simple-compiler --lib dynamic_sffi`: `23 passed; 0 failed`.
- `test/01_unit/app/io/cli_run_link_flag_spec.spl`: `5 total, 5 passed, 0 failed` (`RC=0`).
- `test/01_unit/compiler/backend/interpreter_core_host_abi_spec.spl`: `11 total, 11 passed, 0 failed` (`RC=0`).
- `test/01_unit/compiler/backend/interpreter_linked_sffi_spec.spl`: `2 total, 1 passed, 1 failed` (`RC=1`; `clang -shared -fvisibility=default` omits COFF DLL exports without `__declspec(dllexport)` or `--export-all-symbols`, so `spl_dlsym` returns false).
- `test/02_integration/sffi/direction_b_import_roundtrip_spec.spl`: `8 total, 6 passed, 2 failed` (`RC=1`; `shell_run` passes unquoted Windows backslashes to bash, plus `@tag:in-development`).
- **JIT `--link` gap:** Direct `--link` probe with `__declspec(dllexport)` passes in `--mode=interpreter` (`LINK_SUM=42`, `RC=0`), whereas default JIT hits `[engine-demotion] reason=hybrid-interp-splice` returning `336` (`42 << 3`) because `codegen/instr/core.rs:1153` `is_extern_bridge` omits `has_linked_library_symbol(func_name)`.
