# dupcheck_enum_interpolation_erased_value

- Bug ID: `dupcheck_enum_interpolation_erased_value`
- Status: wait-verify
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/dupcheck_enum_interpolation_erased_value.sdn](db/dupcheck_enum_interpolation_erased_value.sdn) (exact ID `dupcheck_enum_interpolation_erased_value`).
- Source: [src/compiler/90.tools/duplicate_check/tokenizer.spl](../../../src/compiler/90.tools/duplicate_check/tokenizer.spl); historical source line `0`.
- Existing cited test: [test/01_unit/compiler/tools/duplicate_token_key_spec.spl](../../../test/01_unit/compiler/tools/duplicate_token_key_spec.spl).

## Verification Update (2026-12-09 ARM64 Linux `bugs-6` @ `ad8a6ed4c56`)

- Interpreter/MIR/C-runtime/Rust-seed fixes landed (TODO #1007 / PR #15697):
  - `test/01_unit/compiler/tools/duplicate_token_key_spec.spl` (`bin/local/simple --mode=interpreter`): **1 total, 1 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/compiler/interp/enum_interpolation_text_spec.spl` (`bin/local/simple --mode=interpreter`): **3 total, 3 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/compiler/mir/enum_pattern_text_payload_interp_spec.spl` (`bin/local/simple --mode=interpreter`): **3 total, 3 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/compiler/50.mir/generic_enum_result_shapes_decode_spec.spl` (`bin/local/simple --mode=interpreter`): **23 total, 23 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/compiler/50.mir/optional_interpolation_render_spec.spl` (`bin/local/simple --mode=interpreter`, 300s): **102 total, 102 passed, 0 failed**.
  - `src/runtime/test/enum_renderer_selfcheck.c` (compiled with `runtime.c`, `runtime_native.c`, `runtime_memory.c`, `runtime_memtrack.c`): `PASS enum_renderer_selfcheck checks=11`.
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib enum_values_display_through_registered_renderer`: **1 passed; 0 failed**.
- Native e2e status: Stage-3 `native-build` probe compiled and ran via Dec 2 prebuilt `/home/yoon/dev/simple/bin/simple` (`f900ca27a82`, `NATIVE_BUILD_RC=0`, `NATIVE_RUN_RC=0`) but printed `||` because that prebuilt binary predates the Dec 7-9 `__enum_to_text_*` / `rt_enum_register_renderer` fixes. Status updated to `wait-verify` pending a rebuilt self-hosted compiler binary for native e2e confirmation.


## Closure Verification (`2026-12-17`, `carbon-p2w2`, `linux_aarch64`, Stage-2 `9320c88e`)

- **Status:** `closed` (native e2e verified on Stage-2 `9320c88e`).
- **Evidence:**
  - Stage-2 LLVM and Cranelift AOT (`--runtime-bundle core-c-bootstrap`) both compiled and passed `test/fixtures/compiler/dupcheck_enum_interp_native.spl` importing real `compiler.tools.duplicate_check.tokenizer.{SimpleToken, SimpleTokenKind, token_to_string}`: `DUPCHECK_ENUM_INTERP_PASS SimpleTokenKind::Keyword:fn|SimpleTokenKind::Identifier:x|NativeColor::Green|NativeColor::Blue(7)`, `exit=0`.
  - `test/01_unit/compiler/tools/duplicate_token_key_spec.spl`: `1 total, 1 passed, 0 failed`.
  - `test/01_unit/compiler/interp/enum_interpolation_text_spec.spl`: `3 total, 3 passed, 0 failed`.
  - `test/01_unit/compiler/mir/enum_pattern_text_payload_interp_spec.spl`: `3 total, 3 passed, 0 failed`.
  - `test/01_unit/compiler/50.mir/optional_interpolation_render_spec.spl`: `109 total, 109 passed, 0 failed`.
