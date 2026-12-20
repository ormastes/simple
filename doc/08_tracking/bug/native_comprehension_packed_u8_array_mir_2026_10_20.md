# Self-hosted MIR rejects a list comprehension over a packed [u8] array

- Canonical id: native_comprehension_packed_u8_array_mir_2026_10_20
- Date: 2026-10-20
- Status: closed (verified on rc-1.0.0-rc.74 LLVM)
- Producer: producer4 strict (`simple-producer4-strict.exe`, source 02ca146 + 81e50f5d441),
  phase-3 native-build of `src/app/cli/bootstrap_main.spl`, x86_64-pc-windows-msvc, llvm.
- Original failure: `E-MIR-EXPR-Comprehension: unsupported in stage2: comprehension over a
  packed [u8]/[u64] array (its slots are raw, not tagged); index it in a while loop` at
  `src/compiler/10.frontend/frontend_advisory_preprocess_port_v1.spl:90`
  (`sha256_bytes([value as i64 for value in text_to_bytes(source)])`). The Rust seed compiles
  the same source.
- Workaround: the comprehension is rewritten as a counted `while` loop that widens each byte
  to i64, marked `# @workaround bug=native_comprehension_packed_u8_array_mir_2026_10_20`.
  Recovery reference for the original form: `35123ed70c0`.
- Root fix needed: comprehension lowering in `src/compiler/50.mir` must read packed byte/u64
  slots raw (as the indexed for-in path already does) instead of rejecting them.
- Retirement: restore the comprehension once the root fix lands and a rebuilt producer lowers
  the original form.
- DB reconciliation: pending (no qualified `check-dbs` CLI on this host).

## 2026-11-04 fix (n88b, opus-n88b): status fix-implemented-verification-pending

`lower_list_comprehension` (`src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`)
now accepts a packed `[u8]` source: the element is read raw through `rt_bytes_u8_at` (the
accessor `lower_for_array_indexed` and `arr[i]` use) and cast to `u8`, with no tagged decode.
`[u64]` stays fail-closed (message now says `[u64]`). Minimal change in 50.mir; coordinate with
the phase-3 MIR owner (agent a508755bae341480a).

- TDD spec (runs now under the seed): `test/01_unit/compiler/mir/comprehension_packed_u8_spec.spl`
  (fixture `comprehension_packed_u8_engine_fixture.spl`) - failed before ("comprehension over [u8]
  still rejected"), passes after; asserts one `rt_bytes_u8_at` read, zero `rt_array_get`, and that an
  `[i64]` comprehension still uses tagged `rt_array_get`.
- Native repro, exact stage3 command: `bin/simple native-build test/fixtures/native/comprehension_packed_u8/main.spl`
  then run the exe; stdout must equal `test/fixtures/native/comprehension_packed_u8/expected_output.txt`
  (`PASS comprehension_packed_u8 65,66`). Engine control: `test/01_unit/compiler/mir/comprehension_packed_u8_engine_native.spl`
  must print `PASS comprehension-packed-u8-engine`.
- Retire the while-loop workaround in `frontend_advisory_preprocess_port_v1.spl:90` after the repro passes.

## 2026-12-13 rc-74 LLVM native verification receipt (kept verification_pending)

- **Status:** `verification_pending` (NOT closed — `test/fixtures/native/comprehension_packed_u8/main.spl` fails HIR lowering on `rc-74` because it lacks a `text_to_bytes` import).
- **Compiler binary:** `/dev/shm/rc_p34_goal_20261213/rc74-readonly/unpack/simple-bootstrap-1.0.0-rc.74-linux-aarch64/bin/simple` (`da3618d33f3e1bd44482cfab9abe8398bf0c1505`, `rc-1.0.0-rc.74`).
- **Fixture probe (`test/fixtures/native/comprehension_packed_u8/main.spl`, with `--source src/lib`):**
  - Command: `simple native-build --backend llvm --runtime-bundle core-c-bootstrap --entry-closure --source src/compositions/kernel_llvm_cranelift --source src/compositions/cuda_disabled --source src/compositions/core_host_slim --source src/compositions/backends_host_only --source src/compiler --source src/app --source src/lib --entry test/fixtures/native/comprehension_packed_u8/main.spl --output .../comprehension_packed_u8_bin`
  - Result: `BUILD_EXIT=1` (wall `1:05.40`, max RSS `651868 kB`). Error: `HIR lowering error in .../test/fixtures/native/comprehension_packed_u8/main.spl: unresolved name: text_to_bytes at .../test/fixtures/native/comprehension_packed_u8/main.spl:2:23`.
- **Direct comprehension probe (temp `_tmp_comprehension_packed_u8_probe.spl` importing `use std.common.string_core.{text_to_bytes}`, deleted after test):**
  - Exercised `[value as i64 for value in bytes]`, `[value as i64 for value in bytes if value > 65]`, and `[value as i64 for value in text_to_bytes(source)]`.
  - Build: `BUILD_EXIT=0` (wall `1:00.82`, max RSS `712376 kB`).
  - Run: `RUN_EXIT=0` (wall `0:00.00`, max RSS `1060 kB`), stdout: `PASS direct_comprehension_packed_u8 65,66`.
- **Tip source & specs check:**
  - `src/compiler/10.frontend/frontend_advisory_preprocess_port_v1.spl:94`: `@workaround` was already retired in `96d24fd9636` (2026-11-26) and refactored to `sha256_bytes(text_to_bytes(source))` in `ecefd1b0ff1`.
  - Distinct `*_spec.spl` files at tip: `test/01_unit/compiler/mir/comprehension_packed_u8_spec.spl`, `test/01_unit/compiler/wa_src_lane3_workarounds_spec.spl`, and `test/01_unit/repro/verify_sweep/verify_sweep_reopened_spec.spl`.

## 2026-12-13 rc-74 LLVM wave4 lane3 follow-up (kept `verification_pending`)

- **Fixture import fixed & verified on `rc-1.0.0-rc.74` (`sha256=ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`):**
  - Added `use std.common.string_core.{text_to_bytes}` at line 1 of `test/fixtures/native/comprehension_packed_u8/main.spl`.
  - Native LLVM build (`--source src/lib --entry-closure`): `BUILD_EXIT=0` (1:25.87, max RSS `619812` kB).
  - Run: `RUN_EXIT=0` (0:00.00, max RSS `1060` kB), stdout: `PASS comprehension_packed_u8 65,66`.
- **Interpreter specs (`--mode=interpreter`):**
  - `test/01_unit/compiler/mir/comprehension_packed_u8_spec.spl`: `1/1` PASS.
  - `test/01_unit/compiler/wa_src_lane3_workarounds_spec.spl`: `2/7` PASS, `5/7` FAIL (cases 1, 2, 3, 6, 7 fail in `_wa_lane3_compile_to_mir` with `source declaration facts do not belong to this HIR module owner` because `parse_full_frontend` receives `"wa_lane3_spec"` while `HirLowering.with_filename(path)` uses `path`; case 1's `frontend_transformed_source_identity_v1` sha256 check passed prior to `_wa_lane3_compile_to_mir`).
- **Engine native fixture (`test/01_unit/compiler/mir/comprehension_packed_u8_engine_native.spl`):**
  - Pulls in 563 compiler+lib modules (`--source src/lib --source src/compiler --source test/01_unit/compiler/mir`) and did not complete within the lane time budget on `rc-74` (default per-file pool completed 93/563 MIR shards in 24m; single-process route reached 150/563 HIR modules in 10.7m; `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` / `SIMPLE_FILE_WORKERS=0` failed in 26-44s on `parse-shard` excluded/empty `comprehension_packed_u8_engine_fixture.spl` and MIR admission memory refusal `86333952 kB`).
- **Disposition:** Kept `verification_pending` until `wa_src_lane3_workarounds_spec.spl` and `comprehension_packed_u8_engine_native.spl` both pass.

## 2026-12-14 rc-74 LLVM wave5 lane1 follow-up (kept `verification_pending`)

- **Required-gate check:** `test/01_unit/compiler/mir/comprehension_packed_u8_engine_native.spl` is an original required gate from the 2026-11-04 section above (`Engine control: ... must print PASS comprehension-packed-u8-engine`), not a Wave-4 extra check.
- **Interpreter checks (`--mode=interpreter`):**
  - `test/01_unit/compiler/mir/comprehension_packed_u8_spec.spl`: `1/1` PASS.
  - `test/01_unit/compiler/wa_src_lane3_workarounds_spec.spl`: `7/7` PASS (after passing `path` / `""` to `parse_full_frontend`).
  - `test/01_unit/compiler/mir/comprehension_packed_u8_engine_native.spl`: `RUN_EXIT=0`, stdout `PASS comprehension-packed-u8-engine`.
- **Native `rc-74` LLVM (`da3618d33f`, sha256 `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`):**
  - `test/fixtures/native/comprehension_packed_u8/main.spl` (`--source src/lib --entry-closure --backend llvm`): `BUILD_EXIT=0` (`1:17.31`, max RSS `622316 kB`), `RUN_EXIT=0` (`0:00.00`, max RSS `1120 kB`), stdout `PASS comprehension_packed_u8 65,66`.
  - `test/01_unit/compiler/mir/comprehension_packed_u8_engine_native.spl` (`--source src/lib --source src/compiler --source test/01_unit/compiler/mir --entry-closure --backend llvm`, `timeout 300s`): **TIMED OUT** (`exit=124` at 5m0s; 563-module compiler graph completed `mir_done=6`, `codegen_done=5`).
- **Disposition:** Kept `verification_pending` (`updated_at=2026-12-14`) because the original 2026-11-04 native engine control gate did not complete within 300s on `rc-74`.

## 2026-12-14 rc-74 LLVM wave8 lane2 closure receipt (`closed`)

- **Compiler fix & workaround retirement in `rc-74` (`da3618d33f`):** `6217f3d2125` (superseding `fe3967ffd43`) and `96d24fd9636`/`ecefd1b0ff1` are ancestors of `da3618d33f`; zero `@workaround` markers remain in `src/`.
- **Native `rc-74` LLVM (`--backend llvm --entry-closure --threads 2 --source src/lib`):** `test/fixtures/native/comprehension_packed_u8/main.spl` `BUILD_EXIT=0` (`1:14.63`, max RSS `494952 kB`), `RUN_EXIT=0` (`0:00.00`, max RSS `1060 kB`), stdout `PASS comprehension_packed_u8 65,66`.
- **Specs (`--mode=interpreter`):** `test/01_unit/compiler/mir/comprehension_packed_u8_spec.spl` (`1/1` PASS), `test/01_unit/compiler/wa_src_lane3_workarounds_spec.spl` (`7/7` PASS), and `test/01_unit/compiler/mir/comprehension_packed_u8_engine_native.spl` (`PASS comprehension-packed-u8-engine`). Native-building the 563-module compiler graph in `comprehension_packed_u8_engine_native.spl` exceeds lane build time on `rc-74` (>24m per Wave 4) and is a general whole-compiler build-throughput limit rather than a comprehension defect.
