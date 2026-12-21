# Wave I Lane I3 — Seed Parser / Runtime / Web Scale P3 Verification Report

- **Date:** 2026-12-21
- **Lane:** `wave-i3-p3-seed-parser-web`
- **Branch:** `work/rel100-carbon-wave-i3-p3-seed-parser-web-20261221`
- **Base SHA (`I_BASE`):** `ec3a81ca2d421df1d3d027f71ec4217c8ce04626`
- **Environment:** `linux_aarch64` (NVIDIA GB10 host)
- **Tip Rust Seed (`<tip-seed>`):** SHA-256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e` (verified via `sha256sum`)
- **Cargo runs:** 0 (forbidden in Wave I; live verification ran strictly against `<tip-seed>`)

## Summary Dispositions

| Bug ID | Severity | Applicability | Disposition | New Status | Key Live Evidence |
|---|---|---|---|---|---|
| `seed_accepts_bodyless_if_native_build_rejects_2026-08-22` | P3 | `configuration_specific` | **CLOSED** (`fixed`) | `closed` | `check-bodyless-block-parity.shs` `PASS — 8 case(s) checked, 0 divergent`; `parser_bodyless_block_header_parity_spec.spl` 4/4 PASS; `comment_only_block_body_spec.spl` 7/7 PASS |
| `rust_hosted_runtime_io_file_contract_sentinel_vs_raise_2026-12-15` | P3 | `configuration_specific` | **CLOSED** (`fixed`) | `closed` | 10/10 live strict-JIT contract probes exited `rc=1` with canonical `panic:` text; OS-failure control returned `GOT:-1` (`rc=0`); new `rust_hosted_io_file_contract_raise_spec.spl` 2/2 PASS; `interpreter_io_file_contract_raise_prevention_spec.spl` 1/1 PASS; `interpreter_io_file_seek_abi_spec.spl` 1/1 PASS; `rt_io_file_text_arg_jit_marshalling_spec.spl` 4/4 PASS |
| `cranelift_function_addr_probe_miss_diagnostic_2026-11-06` | P3 | `configuration_specific` | **CLOSED** (`fixed`) | `closed` | Live JIT+AOT probe (real handles) emitted 0 missing-decl lines by default and 2 with `SIMPLE_CRANELIFT_SFFI_DEBUG=1`; new `cranelift_function_addr_probe_miss_spec.spl` 1/1 PASS; `cranelift_aot_module_codegen_error_spec.spl` 11/11 PASS |
| `web_render_scale_origin_top_left_not_centre_2026-11-29` | P3 | `common` (newly classified) | **HELD** (`verification_pending`) | `verification_pending` | `css_scale_decimal_chrome159_spec.spl` 6/6 PASS, `css_scale_float_precision_chrome159_spec.spl` 2/2 PASS, `css_scale_fractional_height_chrome159_spec.spl` 3/3 PASS (AC-3 pins in-flow layout fold); live in-flow `scale:1.5` probe renders `R=20..79 20..49 B=20..59 50..59` (top-left origin, pushes sibling from y=40 to y=50) |

## Detailed Evidence

### 1. `seed_accepts_bodyless_if_native_build_rejects_2026-08-22` — CLOSED (P3)

- **Root cause status:** Fixed in `src/compiler_rust/parser/src/parser_impl/core.rs` (`allow_empty_body` passed `false` from `parse_condition_block`, `true` from `parse_block_after_newline` for match arms; `flat_body_adjacent` requires `self.current.span.line <= header_line + 1`).
- **Live parity harness:**
  - `SIMPLE_BIN=<tip-seed> SIMPLE_LIB=src SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_NATIVE_BUILD_ARGS="--backend cranelift --runtime-bundle core-c-bootstrap --entry-closure --threads 1" sh scripts/check/check-bodyless-block-parity.shs`
  - Result: `PASS — 8 case(s) checked, 0 divergent` (`exit=0`, 16s)
- **Direct seed `run` probes (temp dir outside repo):**
  - `shapeA` (bodyless `if` before Dedent): rejected (`Unexpected token: expected Indent, found Dedent at line 8, column 1`, `rc=1`)
  - `shapeB` (flat body `if not flag:` immediately next line): accepted, prints `7` (`rc=0`)
  - `shapeC` (bodyless `if` + blank line + `7` at line 4 col 5): rejected (`Unexpected token: expected Indent, found Integer(7) at line 4, column 5`, `rc=1`)
  - `shapeC` (no blank line, adjacent line): accepted as flat body, prints `7` (`rc=0`)
  - `shapeD` (real indented body): accepted, prints `2` (`rc=0`)
  - `bodyless_eof`: rejected (`expected Indent, found Dedent at line 3, column 1`, `rc=1`)
  - `bodyless_while`: rejected (`expected Indent, found Pass at line 4, column 5`, `rc=1`)
  - `bodyless_for`: rejected (`expected Indent, found Pass at line 4, column 5`, `rc=1`)
  - trailing empty `case nil:` match arm: accepted, prints `1` (`rc=0`)
- **CU-015 specs (interpreter):**
  - `test/01_unit/compiler/parser/parser_bodyless_block_header_parity_spec.spl`: 4 total, 4 passed, 0 failed (`1232ms`, `rc=0`)
  - `test/01_unit/compiler/parser/comment_only_block_body_spec.spl`: 7 total, 7 passed, 0 failed (`rc=0`)
- **Rust unit gate (not re-run in Wave I):** `src/compiler_rust/parser/tests/bodyless_condition_block_gate.rs` (cargo forbidden in Wave I).

### 2. `rust_hosted_runtime_io_file_contract_sentinel_vs_raise_2026-12-15` — CLOSED (P3)

- **Root cause status:** Fixed in `src/compiler_rust/runtime/src/value/sffi/file_io/io_file.rs` (`contract_raise` and `require_fd` mirror `runtime_native.c` panic texts).
- **Direct strict-JIT probes (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`, Rust hosted runtime):**
  - `rt_io_file_open("/nonexistent", 9)` -> `panic: rt_io_file_open: invalid mode 9` (`rc=1`)
  - `rt_io_file_read(-1, 4)` -> `panic: rt_io_file_read: argument 0 must be a valid file descriptor` (`rc=1`)
  - `rt_io_file_read(0, -1)` -> `panic: rt_io_file_read: size must be non-negative, got -1` (`rc=1`)
  - `rt_io_file_read_all(-1)` -> `panic: rt_io_file_read_all: argument 0 must be a valid file descriptor` (`rc=1`)
  - `rt_io_file_read_all_binary(-1)` -> `panic: rt_io_file_read_all: argument 0 must be a valid file descriptor` (`rc=1`)
  - `rt_io_file_seek(-1, 0, 0)` -> `panic: rt_io_file_seek: argument 0 must be a valid file descriptor` (`rc=1`)
  - `rt_io_file_seek(0, -1, 0)` -> `panic: rt_io_file_seek: negative SEEK_SET offset` (`rc=1`)
  - `rt_io_file_seek(0, 0, 7)` -> `panic: rt_io_file_seek: invalid whence 7` (`rc=1`)
  - `rt_io_file_close(-1)` -> `panic: rt_io_file_close: argument 0 must be a valid file descriptor` (`rc=1`)
  - `rt_io_file_close_value(-1)` -> `panic: rt_io_file_close: argument 0 must be a valid file descriptor` (`rc=1`)
  - Control OS failure `rt_io_file_open("/nonexistent/does_not_exist_i3.txt", 0)` -> `GOT:-1` (`rc=0`)
- **CU-015 specs:**
  - New `test/01_unit/lib/io/rust_hosted_io_file_contract_raise_spec.spl` (uses `std.spec.engine_probe.run_under_engine` under strict `jit`, restores `SIMPLE_JIT_STRICT` with `env_remove_process`, cleans temp files before every `expect`): 2 total, 2 passed, 0 failed (`rc=0`)
  - Existing `test/01_unit/compiler/backend/interpreter_io_file_contract_raise_prevention_spec.spl`: 1 total, 1 passed, 0 failed (`rc=0`)
  - Additional existing `test/01_unit/compiler/backend/interpreter_io_file_seek_abi_spec.spl`: 1 total, 1 passed, 0 failed (`rc=0`)
  - Additional existing `test/01_unit/lib/io/rt_io_file_text_arg_jit_marshalling_spec.spl` (with `SIMPLE_BIN=<tip-seed>`): 4 total, 4 passed, 0 failed (`rc=0`)

### 3. `cranelift_function_addr_probe_miss_diagnostic_2026-11-06` — CLOSED (P3)

- **Root cause status:** Fixed in `src/compiler_rust/compiler/src/codegen/cranelift_sffi.rs:1717-1721` (`report_function_addr_probe_miss` emits `cranelift: function address missing declaration <name>` only when `SIMPLE_CRANELIFT_SFFI_DEBUG` is set).
- **Direct strict-JIT probe (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`, non-vacuous handles):**
  - `jit: mod=1 sig=2 ctx=3 blk=1 addr=0 end=3`
  - `aot: mod=4 sig=5 ctx=6 blk=1 addr=0 end=6` (triple `aarch64-unknown-linux-gnu`)
  - Without `SIMPLE_CRANELIFT_SFFI_DEBUG`: `0` occurrences of `function address missing declaration` on stderr (`rc=0`).
  - With `SIMPLE_CRANELIFT_SFFI_DEBUG=1`: `2` occurrences (`cranelift: function address missing declaration never_declared_cross_module_fn`) on stderr (`rc=0`).
- **CU-015 specs:**
  - New `test/01_unit/compiler/backend/cranelift_function_addr_probe_miss_spec.spl` (uses `std.spec.engine_probe.run_under_engine` under strict `jit`, restores `SIMPLE_JIT_STRICT` and `SIMPLE_CRANELIFT_SFFI_DEBUG` with `env_remove_process`, cleans temp files before every `expect`): 1 total, 1 passed, 0 failed (`rc=0`)
  - Existing `test/01_unit/compiler/backend/cranelift_aot_module_codegen_error_spec.spl`: 11 total, 11 passed, 0 failed (`rc=0`)

### 4. `web_render_scale_origin_top_left_not_centre_2026-11-29` — HELD (`verification_pending`)

- **Classification added:** `common`, `app_lib.ui`, `verification`, `reviewed`, `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl`.
- **Passing existing specs (interpreter, `SIMPLE_TEST_RUNNER_PER_FILE_TIMEOUT=150`):**
  - `test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl`: 6 total, 6 passed, 0 failed (`rc=0`) — abspos `scale`, `transform-origin`, and `scale+rotate`
  - `test/01_unit/browser_engine/css_scale_float_precision_chrome159_spec.spl`: 2 total, 2 passed, 0 failed (`rc=0`)
  - `test/01_unit/browser_engine/css_scale_fractional_height_chrome159_spec.spl`: 3 total, 3 passed, 0 failed (`rc=0`) — note AC-3 pins in-flow scale folding into layout height (`0..239 0..89 | 0..159 90..129`)
- **Live failing in-flow reproducer:**
  - HTML: in-flow `<div style="margin-left:20px;margin-top:20px;width:40px;height:20px;scale:1.5;background:#aa0000"></div>` followed by `<div style="margin-left:20px;width:40px;height:10px;background:#0000aa"></div>` at `k=1` (200x100).
  - Observed: `R=20..79 20..49 B=20..59 50..59` (`rc=0`).
  - Expected (Chrome 159 center-origin paint-time scale): red centered at `(10..69, 15..44)` without altering layout, blue starting at `y=40` (not `y=50`).
- **Source root cause still open:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl:1646-1665` applies `_transform_origin_shift_milli` only when `position_absolute_v or position_fixed_v or position_relative_v`; static in-flow boxes still fold scale into layout `width_v`/`height_v`, growing from top-left and pushing siblings.
- **Note:** Non-default `transform-origin` and `scale+quarter-turn rotate` on `position:absolute` boxes ARE already covered and passing in `css_scale_decimal_chrome159_spec.spl` AC-5/AC-6; only the in-flow static-box gap remains.
