# Plan-2 Stage-3 Verification & Closure Evidence (2026-12-31)

- **Branch / Base:** `release/1.0.0`
- **Host:** `linux_x86_64`
- **Admitted Pure-Simple Stage-2 LLVM Binary:**
  - `source_sha`: `85e9fcf75ee6f4a43ddff82397caa9df6bc78dca` (includes Plan-2 Stage-1 PRs `#22699`, `#22701`, `#22703`, `#22707`, plus `#22688`)
  - `candidate_sha256`: `6dfcc7694dddf3d040b9ee471ccbb008e21f45db4c289177f34bab0f597c4676`
  - `admission_receipt_sha256`: `6796b83135838d2c78eaa552cd2e223d44444c735b0c85e89adc465e5974fc37`
  - Sanity: `2058 modules rebuilt`, `PASS — 1 binary(ies) checked, 0 tombstone reference(s)`, `PASS - 7 of 7 form(s) compared`, `BOOTSTRAP_P2_RC=0`.
- **Matched Fresh Bootstrap Seed (`85e9fcf75ee6f4a43ddff82397caa9df6bc78dca`):**
  - `sha256`: `baf194c73b00bef13eb31c983b29f8c2ac32b3d2429782ce8e0ecf2bdbaf3775`

---

## 1. Closed Items (3 Bugs + 1 TODO)

### 1.1 `native_list_of_trait_objects_from_call_not_converted_2026-12-31` (`verification_pending -> closed`, `common`)
- **Stage-2 Native LLVM Probe (`$S2 native-build --backend llvm`):**
  - Compiled and ran `val shapes: [Shape] = made(5); ...` exercising call return `[A] -> [Shape]` and optional `[Shape?]`: output `a0=5 a1=6 o0=7`, `P1_NATIVE_RC=0`.
- **Stage-2 HIR Interpreter Probe (`$S2 run`):**
  - Output `a0=5 a1=6 o0=7`, `P1_RUN_RC=0` (exact parity).
- **Unit Reproducer & Prevention Specs:**
  - `test/01_unit/compiler/mir/native_list_of_trait_objects_from_call_repro_spec.spl`: 2/2 PASS.
  - `test/01_unit/compiler/mir/native_list_of_trait_objects_from_call_prevention_spec.spl`: 2/2 PASS (13 native cases + non-implementing rejection).

### 1.2 `cli_parse_args_get_command_nil_as_plain_tuple_2026-12-31` (`verification_pending -> closed`, `common`)
- **Stage-2 HIR Interpreter Probe (`$S2 run`):**
  - Composed `src/lib/nogc_sync_mut/cli/flags.spl` with leading flag (`--verbose --out=a.txt`), leading positional (`input.spl -v`), and known command (`run -v`):
    - Output:
      ```
      r1:cmd= v=true out=a.txt errs=0
      r2:cmd= v=true target=input.spl errs=0
      r3:cmd=run v=true errs=0
      ```
    - Exit code: `P3_COMP_RUN_RC=0`.
  - Composed `src/lib/nogc_sync_mut/cli/commands.spl` checking `get_command` Some/None return:
    - Output: `found=some missing=none`, `P3_CMD_RUN_RC=0`.
- **Unit Reproducer & Prevention Specs:**
  - `test/01_unit/lib/nogc_sync_mut/cli_parse_args_unknown_command_repro_spec.spl`: 2/2 PASS.
  - `test/01_unit/lib/nogc_sync_mut/cli_parse_args_unknown_command_prevention_spec.spl`: 2/2 PASS.

### 1.3 `linux_installers_lack_native_build_sources_2026-12-23` (`verification_pending -> closed`, Linux `.deb`/`.rpm` packaging)
- **Live `.deb` Packaging + Extraction + Native-Build Probe:**
  - First `.deb` build following `.github/workflows/release.yml` failed during `simple native-build` with `src/runtime/runtime_backend_plugin.c:2:10: fatal error: '../compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h' file not found`.
  - Audited all `#include "../..."` across `src/runtime/` (excluding `test/` and `vendor/`); the only external headers outside `src/runtime/` are `tools/counterpart/sdk/c/simple_counterpart_abi.h` (already staged) and `src/compiler/70.backend/backend_plugin/abi/{simple_backend_plugin_v1.h,simple_llvm_ir_object_v1.h}`.
  - Added `src/compiler/70.backend/backend_plugin/abi` staging to `.github/workflows/release.yml` (`staging-deb`, shared by `.deb`, `.rpm`, `.pkg`, `.txz`), all 3 `src/lib/{nogc_sync_mut,nogc_async_mut,gc_async_mut}/package/installer/staging.spl` modules, and `scripts/check_release_payload.shs`.
  - Rebuilt `.deb` with `dpkg-deb --root-owner-group --build`, extracted with `dpkg-deb -x` to an isolated `/tmp` root, initialized a scratch Git project (`simple.sdn` + committed `src/main.spl`), and ran:
    `env -u SIMPLE_LIB -u SIMPLE_BINARY SIMPLE_ASSET_ROOT=<extracted>/usr/local/share/simple <extracted>/usr/local/share/simple/bin/simple native-build --backend llvm --source src --entry-closure --entry src/main.spl -o hello_bin`
    -> `DEB_NATIVE_BUILD_RC=0` (802 ms), `./hello_bin` -> `deb_native_ok=1`, `DEB_NATIVE_RUN_RC=0`.
- **Reproducer & Prevention Specs (Fresh Seed `baf194c7...`):**
  - `test/01_unit/app/release/installer_deb_native_build_headers_repro_spec.spl`: 2/2 PASS.
  - `test/01_unit/app/release/installer_unix_native_build_layout_spec.spl`: 2/2 PASS.

### 1.4 TODO `#48` (`verification_pending -> closed`, `common` — Lambda default parameters)
- **Stage-2 HIR Interpreter Probe (`$S2 run`):** `a1=15 a2=25 t0=123 t1=423 t2=453 t3=456`, `RC=0`.
- **Stage-2 Native LLVM Probe (`$S2 native-build --backend llvm`):** `a1=15 a2=25 t0=123 t1=423 t2=453 t3=456`, `RC=0`.
- **Fresh Matched Bootstrap Seed (`baf194c7...` from `85e9fcf75e`):**
  - `test/03_system/feature/usage/parser_default_keyword_spec.spl`: **24/24 PASS** (`RC=0`), including all enabled lambda default parameter cases.
  - `test/01_unit/compiler/hir/lambda_param_default_spec.spl`: **9/9 PASS**.

---

## 2. Stage-2 Receipts Recorded (Honest Non-Closures)

### 2.1 `same_named_type_or_module_val_accepted_silently_2026-12-23` (`open -> verification_pending`)
- Verified on admitted Stage-2 (`6dfcc769...`) with the exact Log 0 probe (`struct P` declared twice, `val LIMIT` declared twice):
  - `$S2 compile p7_dup.spl --format=native --backend=cranelift -o x`: `P7_CL_RC=1` (rejected both duplicate `struct P` and duplicate `val LIMIT` with line numbers, wrote no output).
  - `$S2 native-build --backend llvm --entry p7_dup.spl -o x`: `P7_LL_RC=1` (rejected both duplicate `struct P` and duplicate `val LIMIT` with line numbers, wrote no output).
- Self-hosted Stage-2 blocker `blk_r2b_stage2` satisfied; kept `verification_pending` (Rust seed half is out of scope under Rust-seed fade-out policy).

### 2.2 `native_struct_assignment_shares_value_2026-12-30` (remains `open` for Open 2)
- Verified Open 3 (`Option<Struct>` field store and constructor copy) on admitted Stage-2 (`6dfcc769...`):
  - `$S2 native-build --backend llvm`: output `assign=4 ctor=4 e=9 g=9`, `P5_NATIVE_RC=0`.
- Kept `open` honestly for Open 2 (JIT, baremetal, wasm).

### 2.3 `truth_of_empty_and_absent_values_differs_per_lane_2026-12-31` (remains `open` for unruled empty-container rule)
- Verified unambiguous native defects (`not None`, `not nil`, `"{not n}"`) on admitted Stage-2 (`6dfcc769...`):
  - `$S2 native-build --backend llvm`: output `if_none=false not_none=true not_nil=true interp_zero=true interp_nonzero=false`, `P6_NATIVE_RC=0`.
  - `$S2 run`: output `if_none=false not_none=true not_nil=true interp_zero=true interp_nonzero=false`, `P6_RUN_RC=0`.
- Kept `open` honestly awaiting language-owner decision on empty-container `if []` / empty-text-in-`any`.
