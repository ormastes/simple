# native.spl (Lane C) cannot build a program (2026-12-23)

**Status:** OPEN (P2)
**Host:** linux aarch64, seed `7822808ad2d7`.

1. **`aot_c_file` writes an SMF.** `src/compiler/80.driver/driver_api_codegen_backends.spl:24` calls `aot_options(path, output, "c")`,
   which does not set an output format. The driver returns `Success` and writes an SMF container (first bytes `SMF\0`).
   `native.spl` gives that file to clang: `source file is not valid UTF-8`.
2. **`native.spl` misreads its arguments.** `main` decides by `args[1].ends_with(".spl")` whether `args[1]` is the script. The seed
   passes `[script, source.spl, out]`, so the source is taken for the script and the output path is compiled. The user sees
   `C generation failed`, then `Cannot read "out"`.

Reproduce:

```
simple run src/app/compile/native.spl test/03_system/native/runtime_lane_value_representation.spl /abs/out --verbose            # fault 2
simple run src/app/compile/native.spl pad.spl test/03_system/native/runtime_lane_value_representation.spl /abs/out --verbose    # fault 1
```

Done when the first command builds the program and the program exits with 42.
Not known: whether the lane should be repaired or removed. No product script calls `native.spl` today.

This blocks `native_spl_lane_runtime_c_legacy_value_representation_divergence`.

## Investigation update (2026-12-23, lane-b28)

- **Fault 2 fixed** in `src/app/compile/native.spl` (`native_cli_arg_start`): only skip `args[1]` when it equals `native.spl` or ends with `/native.spl` / `\native.spl`, with unit test `test/01_unit/app/compile/native_arg_start_spec.spl`.
- **Fault 1 root cause corrected:** `src/compiler/80.driver/driver_api_codegen_backends.spl:24` is not writing SMF (`driver_core_compile_options_default()` sets `OutputFormat.Native` and `driver_aot_pipeline.spl:472` dispatches `backend == "c"` to `compile_to_c` before inspecting `output_format`). Instead, `native.spl` imports `compiler.driver.driver.{aot_c_file}` -> `driver_public_compile_backends.aot_c_file`, which spawns `<simple_bin> compile <path> --backend=c -o <out>`. The Rust seed (`src/compiler_rust/driver/src/cli/commands/compile_commands.rs:80-94,195-199`) has no C backend emitter (no `compile_file_to_c` in `compile.rs`) and falls through to `compile_file` (SMF, rc 0). `test/03_system/compiler/driver_api_external_facade_spec.spl:83` asserts `rt_file_read_text(out_path) ?? "" == ""`, which only passes on binary SMF bytes. Calling in-process `driver_api_codegen_backends.aot_c_file` on the tip seed also hits a pre-existing `text_to_bytes` ambiguity in `src/compiler/10.frontend/frontend_advisory_preprocess_port_v1.spl`. Status remains `OPEN` pending Fault 1 resolution (or lane retirement decision).

## Investigation update (2026-12-31, lane17-open-bugs-wave, `9f9e98768c9645ddfe2807054289f1fe5e93f158`)

- Fixed three pure-Simple bugs in `src/app/compile/native.spl`:
  1. Imported `aot_c_file` directly from `compiler.driver.driver_public_compile_backends` instead of `compiler.driver.driver`, eliminating the ~95s full compiler driver load on startup.
  2. Updated `native_mold_link_argv` to pass `-fuse-ld=<mold_path>` directly so `clang` 23 works when `mold` is installed without an adjacent `ld.mold` symlink.
  3. Added an explicit SMF/binary artifact guard (`_native_validate_generated_c_file` / `native_is_smf_artifact_text`) right after `aot_c_file` in both `compile_native_source_with_preset` and `compile_gen_c_only` so SMF output from a seed without a C backend fails closed with a clear diagnostic instead of being fed to `clang`.
- Verified `test/01_unit/app/compile/native_arg_start_spec.spl` 4/4 PASS.
- Tested the admitted Stage-2 binary (`0ba51e2803ca...`) directly: `compile test/03_system/native/runtime_lane_value_representation.spl --backend=c` **does** emit real C++ source (not SMF), but compiling it with `clang++` against `src/runtime/runtime.h` fails with type signature mismatches (`rt_enum_discriminant(void*)` vs `int64_t`, `rt_string_data(const char*)` vs `int64_t`). Status remains `OPEN` on C-backend/`runtime.h` ABI parity (or Lane C retirement decision).
