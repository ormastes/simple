# Wave 5H-1: Fresh Tip Native Compiler P1 `verification_pending` Closure Sweep (2026-12-29)

- **Host:** Linux x86_64
- **Base commit (`origin/release/1.0.0`):** `33f0ebbe8e` (initial worktree created at `01068547bbf7cceeeb42bea20dc0417df2e46c5d`, rebased onto `33f0ebbe8e` after concurrent PRs `#22154` and `#22159` landed)
- **Fresh Tip Native Compiler (`TIP_BIN`):** `/home/yoon/dev/wt-tip-stage1-file-obj/build/bootstrap/stage1/simple`
  - **Source SHA:** `de200d5e0bd1efb3d1fc730e710e35bc090655a4`
  - **Binary SHA256:** `9ef49f3ad0dfdead886a8eb68e6da45e0ec177fb14d6b40b4d779c48d5268bcf`
  - **Build mode:** pure seed-native `file -> obj` (2037/2037 compiled, 0 failed, 5.37 GiB peak RSS)
- **Fresh Rust Seed (`SEED`):** `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple`
  - **Binary SHA256:** `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`

## Summary Table (9 Candidates)

| # | Bug ID | Status on `origin/release/1.0.0` (`33f0ebbe8e`) | Wave 5H-1 Action | Exact Measurement / Verdict |
|---|---|---|---|---|
| 1 | `stage2_generic_tail_unwrap_reboxes_record_2026-11-19` | `closed` | `ALREADY_CLOSED` | Already closed on `origin/release/1.0.0` (W21-Close-2, 2026-12-29); skipped |
| 2 | `stage2_if_val_text_option_transport_tls_end_2026-11-04` | `closed` | `ALREADY_CLOSED` | Already closed on `origin/release/1.0.0` (W21-Close-2, 2026-12-29); skipped |
| 3 | `native_module_initializers_sorted_by_name_2026-12-23` | `verification_pending` | `HELD` | `TIP_BIN` (built from `de200d5e`, predating PR `#22159` / `71a9e69a75`) `native-build --backend llvm` on `test/fixtures/compiler/native_module_order/main.spl`: `BUILD_RC=0`, `RUN_RC=0`, stdout=`z 10` (expected `z 50`); `blk_stage2_rebuild_verify` remains active awaiting a Stage-2 rebuild past `71a9e69a75` |
| 4 | `native_struct_or_list_bound_from_unwrapped_place_aliases_it_2026-12-24` | `closed` | `ALREADY_CLOSED` | Already closed on `origin/release/1.0.0` (w21c1, 2026-12-29); skipped |
| 5 | `array_element_type_invariance_warning_2026-12-23` | `closed` | `ALREADY_CLOSED` | Already closed on `origin/release/1.0.0` (w21c1, 2026-12-29); skipped |
| 6 | `native_u8_array_as_i64_array_reads_an_eighth_2026-12-23` | `closed` | `ALREADY_CLOSED` | Already closed on `origin/release/1.0.0` (w21c1, 2026-12-29); skipped |
| 7 | `native_some_of_optional_into_optional_slot_is_address_2026-12-25` | `verification_pending` | `HELD` | `TIP_BIN check` and `native-build --backend llvm` both reject `some_of_opt.spl` (`RC=1`, `error[E1003] [E-OPTION-INTO-PLAIN] [E-SOME-OF-OPTIONAL]`), but `TIP_BIN check --no-progress src/compiler/30.types/type_infer/inference_expr.spl` reached only `15/394` HIR modules at 120s (`RC=124`); full-repo check blocker `blk_full_repo_check` remains unmet |
| 8 | `release_stage2_parse_rss_jump_7gb_2026-12-14` | `verification_pending` | `HELD` | `check-stage2-parse-rss.shs --selftest` PASS; `TIP_BIN` on `interpreter_mut_param_copyout_direct_spec.spl`: `2/2 PASS` (`RC=0`, `process_ops.spl` parse peak `477192 KiB`, `phase2:parse:returned` `rss_kib=813960 peak_kib=814344 swap_kib=0`), but whole-run `TIME_PEAK_KIB=2833936` exceeds `< 976562 KiB` (`1,000,000,000` byte) cap in `phase3:hir`, and `TIP_BIN` lacks `stage2-provenance.receipt` |
| 9 | `native_replaced_boxed_number_never_freed_2026-12-26` | `closed` (via concurrent PR `#22154`) | `ALREADY_CLOSED` (plus x86_64 `TIP_BIN` 20M receipt recorded) | Independently verified ALL 6/6 criteria PASS on Linux x86_64 including 4x 20M-iteration native LLVM RSS checks on `TIP_BIN` (1.17-1.62 MiB peak, 0 leak); PR `#22154` closed it on `origin/release/1.0.0` concurrently; appended x86_64 `TIP_BIN` 20M receipt; canonical `tracking_policy_v2` dry-run: `allowed_common_global` |

## Detailed Verification: `native_replaced_boxed_number_never_freed_2026-12-26` (x86_64 `TIP_BIN` Confirmation)

PR `#22154` (`f520f76287`) landed concurrently on `origin/release/1.0.0`, repairing both stale runtime spec files and closing the bug with `linux_aarch64_thor` Stage-2 20M receipts. Wave 5H-1 independently verified all 6 acceptance criteria on Linux x86_64 using `TIP_BIN` + `$SEED` + `clang-23` and appended the Linux x86_64 `TIP_BIN` 20M-iteration zero-leak receipt:

1. **`crit_native_20m_e2e` (`TIP_BIN native-build --backend llvm`, 20,000,000 overwrites each):**
   - `Dict<i64, f64>`: `BUILD_RC=0`, `RUN_RC=0`, `OUT=200000000000000.0`, `MAX_RSS_KB=1432`, `WALL=3.35s` (was 306 MB)
   - `struct Box<f64>`: `BUILD_RC=0`, `RUN_RC=0`, `OUT=200000000000000.0`, `MAX_RSS_KB=1428`, `WALL=2.00s` (was 306 MB)
   - `class Opt<f64>` over `Dict<i64, f64>`: `BUILD_RC=0`, `RUN_RC=0`, `OUT=200000000000000.0`, `MAX_RSS_KB=1624`, `WALL=4.16s` (was 306 MB)
   - `struct Box<i64>` wide `4e18 + i`: `BUILD_RC=0`, `RUN_RC=0`, `OUT=199999990000000`, `MAX_RSS_KB=1172`, `WALL=2.80s` (was 867 MB)
2. **`crit_rt_boxed_num_selfcheck` (`clang-23 -std=gnu11 -O1 -g -no-pie -fsanitize=address,undefined`):**
   - `src/runtime/test/rt_boxed_number_release_selfcheck.c` (50,000 iters): `PASS rt_boxed_number_release_selfcheck`, exit 0, 0 ASan/UBSan errors.
3. **`crit_rt_num_box_rc_selfcheck` (plain `cc -no-pie` + `clang-23 -no-pie -fsanitize=address,undefined`):**
   - `src/runtime/test/rt_num_box_rc_selfcheck.c`: `PASS: rt_num_box_rc_selfcheck (all 11 groups passed)` on both plain cc and ASan+UBSan, exit 0.
4. **`crit_boxed_num_repro_spec` (`$SEED test --mode=interpreter`):**
   - `test/01_unit/runtime/boxed_number_release_repro_spec.spl`: `1 total, 1 passed, 0 failed`, exit 0.
5. **`crit_boxed_num_prevention_spec` (`$SEED test --mode=interpreter`):**
   - `test/01_unit/runtime/boxed_number_release_prevention_spec.spl`: `1 total, 1 passed, 0 failed`, exit 0.
6. **`crit_mir_boxed_num_rc_spec` (`$SEED test --mode=interpreter`):**
   - `test/01_unit/compiler/50.mir/boxed_number_rc_repro_and_prevention_spec.spl`: `12 total, 12 passed, 0 failed`, exit 0.

## Detailed Verification: Held `verification_pending` Candidates

### `native_module_initializers_sorted_by_name_2026-12-23` (HELD)
- `TIP_BIN native-build --backend llvm --entry test/fixtures/compiler/native_module_order/main.spl -o build/wave5h1_probes/native_module_order_bin` -> `BUILD_RC=0` (`[mir-shard] link modules=4 objects=4 objectless=0`).
- Running the resulting native binary printed `z 10` (`RUN_RC=0`, expected `z 50`).
- Blocker `blk_stage2_rebuild_verify` remains active (`TIP_BIN` at `de200d5e` predates PR `#22159` / `71a9e69a75`).

### `native_some_of_optional_into_optional_slot_is_address_2026-12-25` (HELD)
- `TIP_BIN check build/wave5h1_probes/some_of_opt.spl` -> `RC=1`, `error[E1003] [E-OPTION-INTO-PLAIN] [E-SOME-OF-OPTIONAL] (assignment)`.
- `TIP_BIN native-build --backend llvm --entry build/wave5h1_probes/some_of_opt.spl` -> `RC=1`, same compile error.
- `TIP_BIN check --no-progress src/compiler/30.types/type_infer/inference_expr.spl` (120s timeout) -> `RC=124` after `done=15 total=394` HIR modules (`elapsed_ms=117997`).
- Blocker `blk_full_repo_check` remains active.

### `release_stage2_parse_rss_jump_7gb_2026-12-14` (HELD)
- `sh scripts/check/check-stage2-parse-rss.shs --selftest` -> `PASS Stage 2 parse RSS measurement controls`.
- `TIP_BIN run --mode=interpreter test/01_unit/compiler/backend/interpreter_mut_param_copyout_direct_spec.spl` with `SIMPLE_PHASE_RSS=1 SIMPLE_COMPILER_PHASE_PROFILE=1`:
  - `RC=0`, `2/2 PASS` (`simple-bdd-v1 / 2 / 0`)
  - `process_ops.spl` parse peak: `rss_kib=388580 peak_kib=477192 swap_kib=0` (7.7 GB parse transient absent)
  - `phase2:parse:returned`: `ok=true errors=0 rss_kib=813960 peak_kib=814344 swap_kib=0`
  - Whole-run peak (`TIME_PEAK_KIB` and `phase3:hir` `peak_kib`): `2833936 KiB` (~2.70 GiB), exceeding the `1,000,000,000` byte (`976,562 KiB`) cap in `check-stage2-parse-rss.shs`.
  - No `stage2-provenance.receipt` exists alongside `TIP_BIN`.
- Blocker `blk_tip_stage2_and_phase3_typecheck` remains active.
