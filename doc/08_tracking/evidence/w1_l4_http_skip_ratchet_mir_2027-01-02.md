# Wave 1 Lane 4 Verification & Tracking Evidence (2027-01-02)

- **Lane:** `rel100-w1-l4` (`work/w1-l4-http-skip-close-20270102`, base `origin/release/1.0.0` at `6d8225df8a4be0e0666c761002d15933b15149a6`)
- **Host Environment:** `linux_x86_64`
- **Rust Seed Binary:** `sha256=01556c6179c614405f79a5ff2a09ba37e03f73e0a5bdb1abcda876d9a8879fa2`
- **Admitted Stage-2 Pure-Simple LLVM Binary (`S2_V4`):**
  - Source SHA: `bf4a6ea820a86e198d304f2965cb8a3bdd43779e`
  - Candidate SHA-256: `970cac46e3870774fe6b69be11c50df26cb298dad2046173b39dc462d5b06fe1`
  - Contains commits `6fc22186c2` (`rc3_moved_operand_rejected_2026-12-30`) and `1fd8f46cfc` (`rc3_owned_struct_list_table_never_filled_2026-12-31`); predates `3feba6ec0b` (`native_list_literal_of_local_numbers_kept_2026-12-31`) and `a41bbc9aaa` (`native_same_or_fresh_text_kept_2026-12-31`).

## Bug Status Summary (7 P2 Bugs)

| # | Bug ID | Prior Status | New Status | Verdict / Summary |
|---|---|---|---|---|
| 1 | `native_http_serve_keeps_every_request_2026-12-30` | `open` | `in_progress` | Applied Wave 5F-103 (`db86fec490`) cleanly onto `6d8225df8a`; `http_server_per_request_memory_spec.spl` 3/3 PASS + 11 `http_core`/`http_server` specs 157/157 PASS (160/160 total). Residual 5-6 user-visible objects/req await compiler RC destructors. |
| 2 | `spec_skip_reported_as_pass_2026-11-19` | `open` | `open` | Applied Wave 5F-116 (`ccefe612b8`, 23 non-OS system specs); fixed `src/lib/nogc_sync_mut/spec.spl` describe-level `skip()` & `skip_via_ref()` default-run accounting (`_should_report_skip()`), preserved in-body skip reason text, exposed `get_skipped_test_count()`, and added `spec_describe_skip_count_spec.spl` (2/2 PASS, 1 skipped). Remaining OS/QEMU printed-skip backlog stays open. |
| 3 | `raw_sffi_unsafe_baseline_not_maintained_2026-12-26` | `open` | **`closed`** | Updated `scripts/check/check-raw-sffi-unsafe-ratchet.shs` (`src/` strict, `test/` info-only per 2026-12-26 review decision, selftest expanded), synced `scripts/check/raw_sffi_unsafe_baseline.tsv` to 3,986 `src/` identities (0 new, 0 stale; 6,626 `test/` info-only). Added `raw_sffi_unsafe_ratchet_repro_spec.spl` (1/1 PASS) and `raw_sffi_unsafe_ratchet_prevention_spec.spl` (2/2 PASS). |
| 4 | `native_list_literal_of_local_numbers_kept_2026-12-31` | `in_progress` | `verification_pending` | Fix `3feba6ec0b` landed on `6d8225df8a`; `native_list_literal_locals_spec.spl` 1/1 PASS (in-tree MIR+LLVM lowering + clang native exec with `M_PERTURB=165`). Held awaiting Stage-2 compiler rebuilt at/after `3feba6ec0b` (`S2_V4` is at `bf4a6ea820`). |
| 5 | `native_same_or_fresh_text_kept_2026-12-31` | `in_progress` | `verification_pending` | Fix `a41bbc9aaa` landed on `6d8225df8a`; `native_text_same_or_fresh_spec.spl` 1/1 PASS (in-tree MIR+LLVM lowering + clang native exec with `M_PERTURB=165`). Held awaiting Stage-2 compiler rebuilt at/after `a41bbc9aaa` (`S2_V4` is at `bf4a6ea820`). |
| 6 | `rc3_moved_operand_rejected_2026-12-30` | `in_progress` | **`closed`** | Fix `6fc22186c2` landed on `6d8225df8a` and present in `S2_V4`. Verified `rc_stage3_moved_operand_spec.spl` 6/6 PASS (seed) and `native_rc_level3_moved_operand_spec.spl` 2/2 PASS (`S2_V4`, RC=3 and RC=0 under `MALLOC_PERTURB_=165`). |
| 7 | `rc3_owned_struct_list_table_never_filled_2026-12-31` | `in_progress` | **`closed`** | Fix `1fd8f46cfc` landed on `6d8225df8a` and present in `S2_V4`. Verified `native_rc_level3_owned_struct_list_spec.spl` 1/1 PASS (`S2_V4`, RC=3 under `ulimit -v 163840; MALLOC_PERTURB_=165`) and `native_rc_level3_owned_struct_list_prevention_spec.spl` 2/2 PASS (seed). |

## Verification Receipts

- **Bug #1 (`native_http_serve_keeps_every_request_2026-12-30`):**
  - `test/01_unit/lib/nogc_sync_mut/http_server/http_server_per_request_memory_spec.spl`: 3/3 PASS
  - `http_core_spec` (26/26), `http_core_limits_bounds_spec` (6/6), `http_core_adversarial_spec` (36/36), `range_numeric_guard_spec` (3/3), `server_harden_perf_spec` (17/17), `static_dir_multibyte_spec` (2/2), `vector_parser_utf8_spec` (5/5), `response_parser_zero_alloc_hotpath_spec` (5/5), `parser_limits_spec` (23/23), `path_safety_spec` (30/30), `request_framing_strict_spec` (4/4): 157/157 PASS.
- **Bug #2 (`spec_skip_reported_as_pass_2026-11-19`):**
  - `test/01_unit/lib/nogc_sync_mut/spec_skip_in_body_spec.spl`: PASS (1 passed, 0 failed, 2 skipped)
  - `test/01_unit/lib/nogc_sync_mut/spec_describe_skip_count_spec.spl`: PASS (2 passed, 0 failed, 1 skipped)
  - `test/01_unit/lib/spec/skip_in_it_body_spec.spl`: PASS (1 passed, 0 failed, 2 skipped)
  - `test/01_unit/lib/spec/describe_level_skip_counts_spec.spl`: PASS (1 passed, 0 failed, 1 skipped; `Results:` now matches `SPEC FILE VERDICT`)
  - `test/01_unit/app/test_runner_new/body_skipped_single_run_spec.spl`: 5/5 PASS
  - `test/01_unit/app/test_runner_new/body_skipped_daemon_result_spec.spl`: 7/7 PASS
  - `test/01_unit/app/test_runner_new/single_structured_evidence_precedence_spec.spl`: 9/9 PASS
  - `sh scripts/check/check-spec-vacuity.shs <23 modified system specs>`: `PASS -- 23 spec(s) checked, 0 new vacuous finding(s), 0 returned skip texts`
  - Spot-checked 5 converted system specs (`macos_seatbelt_benchmark_v1`, `pure_appcontainer_confinement_v1`, `gui_low_res_readability`, `collections_qemu`, `ghdl_rv32_jit_e2e`): all cleanly `SKIPPED (all examples skipped)`.
- **Bug #3 (`raw_sffi_unsafe_baseline_not_maintained_2026-12-26`):**
  - `sh scripts/check/check-raw-sffi-unsafe-ratchet.shs --selftest`: `PASS — raw SFFI unsafe ratchet selftest: clean/test-info/new/stale/multiline/empty cases and 15 delta cases checked`
  - `sh scripts/check/check-raw-sffi-unsafe-ratchet.shs`: `PASS — 3986 untagged raw SFFI declaration identities under src/ checked, 0 new, 0 stale (6626 under test/ info-only)`
  - `test/01_unit/check/raw_sffi_unsafe_ratchet_repro_spec.spl`: 1/1 PASS
  - `test/01_unit/check/raw_sffi_unsafe_ratchet_prevention_spec.spl`: 2/2 PASS
  - `test/01_unit/os/kernel/boot/riscv_qemu_heap_policy_contract_spec.spl`: 4/4 PASS
  - `test/01_unit/os/kernel/arch/x86_runtime_owner_contract_spec.spl`: 4/4 PASS
- **Bugs #4–#7:**
  - `test/01_unit/compiler/50.mir/native_list_literal_locals_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/50.mir/native_text_same_or_fresh_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/50.mir/rc_stage3_moved_operand_spec.spl`: 6/6 PASS
  - `test/01_unit/compiler/mir/native_rc_level3_moved_operand_spec.spl` (`SIMPLE_NATIVE_COMPILER=S2_V4`): 2/2 PASS
  - `test/01_unit/compiler/mir/native_rc_level3_owned_struct_list_spec.spl` (`SIMPLE_NATIVE_COMPILER=S2_V4`): 1/1 PASS
  - `test/01_unit/compiler/mir/native_rc_level3_owned_struct_list_prevention_spec.spl`: 2/2 PASS
- **Carbon Lib Packs:**
  - `config/build/carbon_lib_packs.sdn`: bumped `simple_common` `3.94.0 -> 3.95.0` (`abi_minor 95`) and `simple_nogc_sync_mut` `1.254.0 -> 1.255.0` (`abi_minor 255`); `sh scripts/build/build-carbon-libs.shs --check-versions --base 6d8225df8a4be0e0666c761002d15933b15149a6` -> `PASS — 16 pack(s) verified (rebuild=8 relink_only=0, 0 cycles, versions valid)`.
