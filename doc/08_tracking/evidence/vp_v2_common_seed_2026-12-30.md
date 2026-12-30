# Lane V2 Verification Evidence — P0 `common` & Seed/Linux VP Bugs (2026-12-30)

- **Branch:** `work/rel100-close-vp-common-seed-20261230`
- **Base / verified SHA:** `d657b9eea7f810e38ac658181edee1a37572a6c0` (`origin/release/1.0.0`)
- **Host:** `linux_aarch64`
- **Policy:** `SIMPLE_FILE_WORKERS=1` (`file -> obj` only); no full Stage-2 compiler rebuild (owned by Lane V4); Tracking v2 §9 strict honesty.

## Binaries Tested (cached, read-only)

| Label | Path | SHA-256 | Notes |
|-------|------|---------|-------|
| `cached-seed` | `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple` | `60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21` | Stage-1 Rust bootstrap seed (built ~2026-12-30 01:02Z) |
| `cached-stage2` | `/home/yoon/.cache/vp-close-20261230/stage2/bin/simple` | `d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81` | Pure-Simple Stage-2 slim-core LLVM (built 2026-12-30 01:22–02:36Z, **47 min before** `a7dfacd88e67e`) |

## Disposition Summary

| Bug | Severity / Applicability | Disposition | Exact Reason |
|-----|--------------------------|-------------|--------------|
| `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` | P0 / `common` | **HELD `verification_pending`** | All host `linux_aarch64` C/Rust/MIR/Stage-2 native checks PASS (incl. 50/50 stress). Held solely on `blk_bcc1_board_run` -> `crit_board_native_thread_spawn` (`policy=specific_env`, `physical-board-native`). No `/dev/ttyUSB*` or `/dev/ttyACM*` board attached. |
| `ownership_flow_transfer_refinement_verification_2026-11-07` | P0 / `common` | **HELD `verification_pending`** | Seed passes all 3 specs (`14/14`, `22/22`, `6/6`). Stage-2 `run` passes twin (`14/14`) but **FAILS** `ownership_flow_spec.spl` (`dict key not found: 3 at src/compiler/55.borrow/borrow_check/nll.spl:894:35`) and times out on `ownership_large_array_and_loan_filter_spec.spl` (`RC=124` at 240s). Lean 4.30.0 (`lean`/`lake`/`elan`) is absent on host and no recent GH Actions Lean workflow run exists. |
| `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28` | P1 / `multi_platform` | **HELD `verification_pending`** | `lb_byte_len` IS now retired on `origin/release/1.0.0` (`a7dfacd88e67e`, `2026-12-30 03:23:52Z`). Seed specs pass (`4/4`, `5/5`, `10/10`). Cached Stage-2 completed cold SCV scan on fresh checkout (`events=58999`), but was built 47 min *before* `a7dfacd88e67e`, so `blk_r3b_rename_and_stage2_20261225` awaits Lane V4's post-`a7dfacd88e67e` Stage-2 build. |
| `seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15` | P1 / `configuration_specific` | **HELD `verification_pending`** | Driver unit specs pass (`9/9`, `4/4`). Under `MemoryMax=6G MemorySwapMax=0`, exact 11-unit MC/DC site-J build on cached seed stalled 9m40s inside coordinator (`3,316,820 KiB` RSS / `10.9 GiB` VSZ after `[scv] decode progress=55000/59117`). All 11 unqualified `case Native:` arms remain across 8 files. Blocker `seed_only_mcdc_oom_jit_demotion` stays open. |

## Detailed Evidence

### 1. `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12`
- `CC=clang-23 sh scripts/check/check-rt-thread-owner-contract.shs`: `PASS` (47 core-C objects; `rt_thread_owner_contract_selfcheck` closure slot `checked=52 failed=0`; `rt_thread_raw_worker_arg_selfcheck` `seeds=1..4 checked=4983 failed=0 low_pages=1 shadow=1`).
- `test/01_unit/runtime/rt_thread_code_arg_untag_selfcheck.c` (`clang-23 -O2 -std=gnu11 -D_GNU_SOURCE`): `PASS rt_thread_code_arg_untag_selfcheck par_sum=4168202685` (`EXIT=0`).
- `src/runtime/test/rt_thread_heap_closure_spawn_test.c` (`clang-23 -O2 -std=gnu11 -D_GNU_SOURCE`): `PASS rt_thread_heap_closure_spawn_test` (`EXIT=0`).
- `cargo test -p simple-runtime --lib isolated_thread`: `ok. 26 passed; 0 failed` (`0.20s`).
- `cached-seed test test/01_unit/compiler/50.mir/thread_spawn_tagged_lambda_closure_abi_spec.spl --mode=interpreter`: `4/4 PASS` (`EXIT=0`).
- `cached-stage2 native-build --backend=llvm --entry-closure --entry test/01_unit/lib/nogc_async_mut/thread_spawn_with_args_native.spl` (`SIMPLE_FILE_WORKERS=1`): `BUILD_RC=0`, `0 reused / 6 rebuilt / link=relinked`, peak tree RSS `2,070,932 kB`, binary SHA-256 `5c05974c4ac1c6f351f127c9da69e36cc8847cfc8bce00f38fa62297c663d8b4`, `RUN_RC=0`, stress **50/50 PASS** (`STRESS ok=50 fail=0`).
- Physical board check: `/dev/ttyUSB*` and `/dev/ttyACM*` absent; `crit_board_native_thread_spawn` (`policy=specific_env`) cannot be waived by `allowed_common_global`.

### 2. `ownership_flow_transfer_refinement_verification_2026-11-07`
- Host Lean check: `lean`, `lake`, and `/home/yoon/.elan/bin/` absent.
- GitHub Actions check: `gh run list --limit 100` shows zero recent Lean workflow runs (only workflow `Lean type_inference_compile build (draft diag, never merge)` is registered).
- `cached-seed --mode=interpreter`:
  - `test/00_formal_verification/compiler/ownership_flow_transfer_refinement_spec.spl`: `14/14 PASS` (`EXIT=0`).
  - `test/01_unit/compiler/borrow/ownership_flow_spec.spl`: `22/22 PASS` (`EXIT=0`).
  - `test/01_unit/compiler/borrow/ownership_large_array_and_loan_filter_spec.spl`: `6/6 PASS` (`EXIT=0`).
- `cached-stage2` (`slim-core`; `simple test` returns `CORE-E-OPTIONAL-TOOL`, executed via `simple run`):
  - `test/00_formal_verification/compiler/ownership_flow_transfer_refinement_spec.spl`: `14/14 PASS` (`STAGE2_RUN_RC=0`).
  - `test/01_unit/compiler/borrow/ownership_flow_spec.spl`: **FAIL** (`STAGE2_RUN_RC=1`): `Interpret error in test.01_unit.compiler.borrow.ownership_flow_spec: dict key not found: 3 at src/compiler/55.borrow/borrow_check/nll.spl:894:35` (`var uses: [i64] = self.point_uses[point] ?? []`).
  - `test/01_unit/compiler/borrow/ownership_large_array_and_loan_filter_spec.spl`: **TIMEOUT** (`STAGE2_RUN_RC=124`, 240s limit after 158.9s HIR phase).

### 3. `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28`
- Confirmed `lb_byte_len` is retired in `src/os/kernel/loader/byte_utils.spl` (commit `a7dfacd88e67e015e2b527d3d99c229bab90e60f`, `2026-12-30 12:23:52 +0900`; all 6 `@cfg` arms define `fn byte_len`).
- `cached-seed --mode=interpreter` (with `SIMPLE_BIN` pointing at `cached-seed`):
  - `test/01_unit/compiler/text_byte_len_out_of_scope_free_fn_spec.spl`: `4/4 PASS` (`EXIT=0`).
  - `test/01_unit/app/compiler_entrypoint/inventory_refusal_reason_spec.spl`: `5/5 PASS` (`EXIT=0`).
  - `test/01_unit/os/kernel/loader/byte_utils_spec.spl`: `10/10 PASS` (`EXIT=0`).
- `cached-stage2` cold SCV init in fresh worktree `/home/yoon/dev/wt-close-vp-common-seed` succeeded (`[scv] cold-init scan done events=58999`), but `cached-stage2` finished building at `2026-12-30T02:36:04Z` before `a7dfacd88e67e` (`03:23:52Z`). Kept `verification_pending` on `blk_r3b_rename_and_stage2_20261225` until Lane V4's Stage-2 built from post-`a7dfacd88e67e` source verifies cold SCV start.

### 4. `seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15`
- `cached-seed --mode=interpreter`:
  - `test/01_unit/compiler/driver/direct_fast_path_admitted_threads_spec.spl`: `9/9 PASS` (`EXIT=0`).
  - `test/01_unit/compiler/driver/native_build_mcdc_closure_spec.spl`: `4/4 PASS` (`EXIT=0`).
- Exact 11-unit MC/DC site-J build under `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0` (`SIMPLE_BOOTSTRAP=1 SIMPLE_MCDC_MODE=on SIMPLE_FILE_WORKERS=1 --threads 2`):
  - Attempt 1 (fixture outside checkout): refused by `SCV-E-ADMISSION` after 2m12s (`Maximum resident set size: 3736308 kB`).
  - Attempt 2 (fixture inside checkout `build/test-artifacts/v2_mcdc_6g_20261230`): stalled 9m40s inside interpreted coordinator (`3,316,820 KiB` RSS / `10,921,696 KiB` VSZ, log halted at `[scv] decode progress=55000/59117` for ~6 min); cancelled and scratch dir removed.
- All 11 unqualified `case Native:` arms across the 8 files cited in `seed_mcdc_6gb_verify_2026-12-29.md` remain present on `origin/release/1.0.0`.

## Read-Only Owner-Decision Checks

- `seed_parser_anonymous_fn_same_line_closer_leaks_indent_2026-11-07`: **No new owner decision.** Last commit touching its `.sdn` was `5b6f77eaed65a` (2026-12-27, C14-Seed). `blk_r2b_owner_scope` remains unanswered.
- `native_mut_parameter_replacement_lost_2026-12-24`: **No new owner decision.** Last commit touching its `.sdn` was `de486367776d7` (2026-12-29, Batch V41). `blk_decision_44_mut_param_replace` (Proposal A vs B) remains open.
