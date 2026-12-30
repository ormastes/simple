# Lane A1 — Stage-2 Fast Fixture/Driver VP Close (`2026-12-30`)

- **Host:** `spark-f0ce` (`linux_aarch64`, 20 CPUs, 121 GiB RAM)
- **Worktree base commit:** `f192200e23c19d9b2d10f749006a86d4c80a80fa` (`origin/release/1.0.0`, `DUP_COUNT=0`)
- **Branch:** `work/rel100-close-vp-a1-20261230` (PR targeting `release/1.0.0`)

## Binaries (read-only)

| Label | Path | Source SHA | SHA-256 |
|-------|------|------------|---------|
| Stage-2 LLVM (`Simple v1.0.2`) | `/home/yoon/.cache/vp-close-20261230/stage2/bin/simple` | `6092edd06d1c694e8d178b9288e4bdf03f578e97` | `d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81` |
| Stage-1 Rust seed | `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple` | built from `6092edd06d1c694e8d178b9288e4bdf03f578e97` | `60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21` |

`6092edd06d1c694e8d178b9288e4bdf03f578e97` is an ancestor of `f192200e23c19d9b2d10f749006a86d4c80a80fa` and contains `field_read_declared_type_v1`, `lower_text_parse_to_numeric`, `7ac48376cc10` (`HirBlock.has`), `4a79516b41f` (MCP score tagged text), and `_driver_serial_codegen_announce_module_v1`. `07e8a12d69a` is not an ancestor of HEAD.

## Per-Bug Summary

| # | Bug ID | Verdict | Summary |
|---|--------|---------|---------|
| 1 | `native_field_arithmetic_to_int_parses_as_text_2026-12-30` | **CLOSED** | Stage-2 LLVM fixture `BUILD_RC=0`, `RUN_RC=0`, exact `expected.txt` match; unit spec 20/20 PASS; new prevention spec 3/3 PASS |
| 2 | `native_text_to_i32_casts_the_text_handle_2026-12-30` | **CLOSED** | Stage-2 LLVM fixture `BUILD_RC=0`, `RUN_RC=0`, exact `expected.txt` match; `text_to_fixed_width_int_spec` 11/11 PASS; `interpreter_text_ord_spec` 5/5 PASS |
| 3 | `native_some_of_optional_into_optional_slot_is_address_2026-12-25` | **CLOSED** | Stage-2 positive control rejected (`E-SOME-OF-OPTIONAL`, `RC=1` on both `check` and `native-build`); full Stage-2 `check --no-progress src/compiler/30.types/type_infer/inference_expr.spl` passed 394/394 HIR modules + typecheck + semantic check (`RC=0`, `0` hits, `0` `E_ATTR_REQUIRED_UNINIT`); warning spec 2/2 & prevention spec 2/2 PASS |
| 4 | `BUG-UI-PROVIDER-ROOT-ROUTING-20261012` | **HELD_VP** | `bug_scope_selectors` requires `stage=stage3, execution=native` (`blk_r2b_stage3` refuses Stage-2 receipts); no Stage-3 binary on this host |
| 5 | `mcp_score_tagged_text_local_provenance_2026_10_12` | **HELD_VP** | `.spl.repro` passes on Stage-2 LLVM (`MCP_SCORE_CAST_NATIVE_PASS`, `1.273s`), but `tagged_text_concat_reassignment_spec.spl` failed 9/10 on Stage-1 seed (`expected 0 to equal 1`), and `blk_r2c3_server_build` (4-6h full `src/app/mcp/main.spl` native-build + live tool probe) remains open |
| 6 | `seed_parser_anonymous_fn_same_line_closer_leaks_indent_2026-11-07` | **HELD_VP** | Requires `stage=stage3, execution=native` on `linux x86_64` (`crit_m2_b1_deployed_and_gdb_qualification` + `blk_r2b_owner_scope` owner decision) |
| 7 | `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28` | **HELD_VP** | Stage-1 seed specs pass (`inventory_refusal_reason_spec` 5/5, `text_byte_len_out_of_scope_free_fn_spec` 4/4), but `lb_byte_len` remains in `src/os/kernel/loader/byte_utils.spl:51-76` (`blk_r3b_rename_and_stage2_20261225`) |
| 8 | `seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15` | **HELD_VP** | `direct_fast_path_admitted_threads_spec` 9/9 PASS on Stage-1 seed, but exact 11-unit MC/DC site-J build under `MemoryMax=6G MemorySwapMax=0` timed out at 300s (`RC=124`) after coordinator peak `3733488 kB`; unqualified `case Native:` arms remain in 8 files (`seed_only_mcdc_oom_jit_demotion`) |
| 9 | `stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12` | **HELD_VP** | Requires `backend=cranelift` self-hosted `native-build` of `src/app/test_runner_new/main.spl` with `SIMPLE_FILE_WORKERS=0` (needs user approval) and external SIGABRT injection (`blk_vpl4_cranelift_native_build`) |

## Closed Bugs — Executed Commands & Outputs

### 1. `native_field_arithmetic_to_int_parses_as_text_2026-12-30`

- **Stage-2 LLVM fixture build + run** (`source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256=d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81`):
  ```sh
  SIMPLE_PROJECT_ROOT=/home/yoon/dev/wt-vp-a1 SIMPLE_LIB=/home/yoon/dev/wt-vp-a1/src \
  SIMPLE_FILE_WORKERS=1 SIMPLE_NO_STUB_FALLBACK=1 \
  /home/yoon/.cache/vp-close-20261230/stage2/bin/simple native-build --backend llvm \
    --source test/fixtures/native/field_arithmetic_to_int \
    --entry test/fixtures/native/field_arithmetic_to_int/main.spl -o <scratch>/b1.bin
  ```
  - `B1_BUILD_RC=0` (`6691ms`), `B1_RUN_RC=0`, `diff -u expected.txt <scratch>/b1_out.txt` -> `B1_DIFF=MATCH`:
    ```text
    508 -1
    505 -1
    11 -1
    94
    12
    3.0
    5 508
    ```
- **Stage-1 Rust seed unit spec** (`sha256=60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`):
  ```sh
  SIMPLE_LIB=/home/yoon/dev/wt-vp-a1/src \
  /home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple test \
    test/01_unit/compiler/50.mir/field_arithmetic_to_int_spec.spl --mode=interpreter --no-db
  ```
  - `B1_SPEC_RC=0`, `SPEC FILE VERDICT: ... outcome=OK declared>=9 executed=20 passed=20 failed=0 skipped=0 blocked=0 dropped=0` (`136071ms`).
- **Stage-1 Rust seed prevention spec** (`test/01_unit/compiler/50.mir/field_arithmetic_to_int_prevention_spec.spl`, added in this PR):
  - `B1_PREV_SPEC_RC=0`, `SPEC FILE VERDICT: ... outcome=OK declared>=2 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` (`32s`).

### 2. `native_text_to_i32_casts_the_text_handle_2026-12-30`

- **Stage-2 LLVM fixture build + run** (`source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256=d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81`):
  ```sh
  SIMPLE_PROJECT_ROOT=/home/yoon/dev/wt-vp-a1 SIMPLE_LIB=/home/yoon/dev/wt-vp-a1/src \
  SIMPLE_FILE_WORKERS=1 SIMPLE_NO_STUB_FALLBACK=1 \
  /home/yoon/.cache/vp-close-20261230/stage2/bin/simple native-build --backend llvm \
    --source test/fixtures/native/text_and_float_to_int \
    --entry test/fixtures/native/text_and_float_to_int/main.spl -o <scratch>/b2.bin
  ```
  - `B2_BUILD_RC=0` (`1891ms`), `B2_RUN_RC=0`, `diff -u expected.txt <scratch>/b2_out.txt` -> `B2_DIFF=MATCH`:
    ```text
    text 42 -7 -300 70000 5000000000 84
    part 100 301 42 9
    float 15 3 8 7 -15
    step 7.5 -7.5 150 15
    ```
- **Stage-1 Rust seed specs** (`--mode=interpreter --no-db`, `sha256=60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`):
  - `test/01_unit/compiler/50.mir/text_to_fixed_width_int_spec.spl`: `B2_SPEC1_RC=0`, `executed=11 passed=11 failed=0` (`66746ms`).
  - `test/01_unit/compiler/backend/interpreter_text_ord_spec.spl`: `B2_SPEC2_RC=0`, `executed=5 passed=5 failed=0` (`6110ms`).

### 3. `native_some_of_optional_into_optional_slot_is_address_2026-12-25`

- **Stage-2 LLVM positive control** (`some_of_opt.spl` under `build/tmp_vp_a1_repro`, removed after run):
  - `check --no-progress build/tmp_vp_a1_repro/some_of_opt.spl`: `B3_POS_CHECK_RC=1`, emitted `error[E1003] [E-OPTION-INTO-PLAIN] [E-SOME-OF-OPTIONAL] (assignment) the value given to Some is already optional, of type i64?, in function main: write it without Some`.
  - `native-build --backend llvm --source build/tmp_vp_a1_repro --entry build/tmp_vp_a1_repro/some_of_opt.spl -o <scratch>/b3_pos.bin`: `B3_POS_BUILD_RC=1` (rejected in HIR/typecheck).
- **Stage-2 LLVM 394-module `inference_expr.spl` check** (`source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256=d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81`):
  ```sh
  SIMPLE_PROJECT_ROOT=/home/yoon/dev/wt-vp-a1 SIMPLE_LIB=/home/yoon/dev/wt-vp-a1/src \
  SIMPLE_FILE_WORKERS=1 SIMPLE_NO_STUB_FALLBACK=1 \
  timeout -k 30 1500 /home/yoon/.cache/vp-close-20261230/stage2/bin/simple \
    check --no-progress src/compiler/30.types/type_infer/inference_expr.spl
  ```
  - `B3_FULL_CHECK_RC=0` (`elapsed_ms=1134460`, wall `19m6s`).
  - `[build] phase=hir state=running unit_kind=modules done=394 total=394 remaining=0 succeeded=394 cached=0 failed=0`
  - `✓ Semantic check passed with complete syntax and semantic coverage (1 file(s))`
  - `grep -c "E-SOME-OF-OPTIONAL"` -> `0`; `grep -c "E_ATTR_REQUIRED_UNINIT"` -> `0`.
  - Note: this verifies the exact 394-module `inference_expr.spl` closure cited in `blk_full_repo_check` (not every file under `test/` or `examples/`).
- **Stage-1 Rust seed specs** (`--mode=interpreter --no-db`, `sha256=60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`):
  - `test/01_unit/compiler/type_infer/some_of_optional_warning_spec.spl`: `B3_WARN_SPEC_RC=0`, `executed=2 passed=2 failed=0` (`16890ms`).
  - `test/01_unit/compiler/type_infer/some_of_optional_prevention_spec.spl`: `B3_PREV_SPEC_RC=0`, `executed=2 passed=2 failed=0` (`6924ms`).

## Held Bugs — Partial Run Notes

- **Bug 5 (`mcp_score_tagged_text_local_provenance_2026_10_12`):** Stage-2 LLVM built `b5_repro.spl` (copied from `.spl.repro` into `build/tmp_vp_a1_repro`, deleted after run) with `B5_BUILD_RC=0` (`1273ms`), `B5_RUN_RC=0`, stdout `MCP_SCORE_CAST_NATIVE_PASS`. Fresh Stage-1 seed `--mode=interpreter --no-db` ran `test/01_unit/compiler/mir/tagged_text_concat_reassignment_spec.spl` -> `B5_SPEC_RC=1` (`executed=10 passed=9 failed=1`; failed: `preserves the tagged fallback when replacing an existing i64 renderer slot: expected 0 to equal 1`). Blocker `blk_r2c3_server_build` remains open.
- **Bug 7 (`seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28`):** Fresh Stage-1 seed passed `inventory_refusal_reason_spec.spl` (`5/5`, `RC=0`) and `text_byte_len_out_of_scope_free_fn_spec.spl` (`4/4`, `RC=0`). `lb_byte_len` remains in `src/os/kernel/loader/byte_utils.spl:51-76` (`blk_r3b_rename_and_stage2_20261225`).
- **Bug 8 (`seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15`):** Fresh Stage-1 seed passed `direct_fast_path_admitted_threads_spec.spl` (`9/9`, `RC=0`). Exact 11-unit MC/DC site-J build (`--entry-closure --threads 2`, `SIMPLE_MCDC_MODE=on`) under `systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0` timed out at `300s` (`RC=124`) inside the 1-worker serial loop after logging `coordinator peak 3733488 kB` (`tree budget=6291456 kB`, `worker budget=2097152 kB`). Unqualified `case Native:` arms remain in all 8 files.
