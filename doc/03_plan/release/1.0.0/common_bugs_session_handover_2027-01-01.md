# Release 1.0.0 Common Non-Platform Bugs — Claude Session Handover (2027-01-01)

Date: 2027-01-01 (Asia/Seoul)
Target: `release/1.0.0` (base observed at `69a8847290c0c4dccd97c0367067a2ec9939378a`)
Handed-over session: local Claude Code session `16463031-5eb8-44b6-aed8-9b2ad034c051`

## 1. Hang Root Cause

The local Claude Code session (`PID 2145174`, `claude --dangerously-skip-permissions --resume 16463031-5eb8-44b6-aed8-9b2ad034c051`) halted due to two stacked blockers (the process and its `gh` polling child have since exited):

1. **GitHub CLI authentication expired / keyring FD exhaustion:** `gnome-keyring-daemon` exhausted its `1024/1024` open file descriptor limit (`Too many open files` opening `login.keyring`), causing `gh auth status` and `git push` (via `gh auth git-credential`) to block indefinitely (`rc=124`), while read-only HTTPS `git fetch` / `git ls-remote` continued to work. Restarting `gnome-keyring-daemon.service` cleared the hang, exposing `HTTP 401: Bad credentials` for `ormastes` (rotating `expiring_credentials` invalidated during interrupted refreshes / locked headless keyring).
2. **Claude weekly API usage limit reached:** Both the coordinator session (`2026-12-31T14:44:03Z`) and the resumed memory/performance/storage subagent `ad97869cb38397f21` (`2026-12-31T23:13:06Z`) stopped with HTTP 429 `rate_limit_error` (`usage_limit_reached`, resets `Jan 4, 2027, 12pm Asia/Seoul`).

Session goal (`/goal`):
> work on release/1.0.0 when simple repo. close common none platform specific bugs. research, plan pherallel fix them all and land with need verification, and then close each and land.

Additional user directive during the session: enforce strict host memory caps (`<=2` heavy jobs across the host via `capped`) and include memory, performance, and storage bugs.

## 2. Worktree and Branch Inventory

All original `wt-common-*` worktrees were preserved untouched. Isolated landing and handover worktrees were created and rebased onto `origin/release/1.0.0` (`69a8847290`).

### A. Ready-to-land work (reconciled onto `origin/release/1.0.0`)

| Worktree | Branch | Base / Tip | Status |
|---|---|---|---|
| `<dev>/wt-common-land-20270101` | `work/common-integration-land-20270101` | `69a8847290` -> `b17fb6201a8279510cf6ef95c2030ff24eb22ee6` | Reconciled 1-commit squash of `work/common-integration-20261231` (`1edc7a6228`, 91 commits / 66 non-merge commits, which exceeded the 64-commit push bound). Resolves all conflicts + `security_policy_hir.rs` cross-merge fix. Rebased onto `69a8847290`, verified + Carbon-reviewed; awaiting `gh auth` refresh to push/PR. |
| `<dev>/wt-common-handover-20270101` | `work/common-session-handover-20270101` | `69a8847290` | Dedicated 1-commit PR carrying this handover document. Awaiting `gh auth` refresh to push/PR. |

### B. Original session worktrees already merged into `work/common-integration-20261231` (`1edc7a6228`)

| Worktree | Branch | Tip SHA | Disposition |
|---|---|---|---|
| `<dev>/wt-common-integration` | `work/common-integration-20261231` | `1edc7a6228` | Clean; 91 commits ahead / 133 behind `origin/release/1.0.0`. Superseded for landing by 1-commit `work/common-integration-land-20270101`. |
| `<dev>/wt-common-seed-interp` | `work/common-seed-interp-20261231` | `a9abc1bfa0` | Clean; fully merged into `1edc7a6228`. |
| `<dev>/wt-common-seed-jit` | `work/common-seed-jit-20261231` | `aa231c45d1` | Clean; fully merged into `1edc7a6228`. |
| `<dev>/wt-common-compiler` | `work/common-compiler-20261231` | `5fa2f6aa0d` | Clean; fully merged into `1edc7a6228`. |
| `<dev>/wt-common-verify-compiler` | `work/common-verify-compiler-20261231` | `54c7455d34` | Clean; fully merged into `1edc7a6228`. |
| `<dev>/wt-common-verify-lib` | `work/common-verify-lib-20261231` | `f9cbc02618` | Clean; fully merged into `1edc7a6228`. |
| *(no dedicated worktree)* | `work/common-struct-refill-box-20261231` | `8a9130ede6` | Fully merged into `1edc7a6228`. |
| `<dev>/wt-common-base` | *(detached HEAD)* | `ee0092cebe` | Clean; baseline worktree used for gate comparison. |

### C. Unmerged WIP branches and nested scratch worktrees (DO NOT land as-is)

1. **`work/common-guarded-option-copy-20261231` (`a0a39b44a8`)** in `<dev>/wt-common-resource/build/lane/wtr` (parent `cfba56e9c8`):
   - **Commit:** `wip(mir): copy a struct out of a guarded option at a store and a typed binding` (explicitly marked *Not for landing*).
   - **Bug:** P1 guarded-option struct copy aliasing (proposed id `native_struct_store_after_presence_guard_shares_option_2026-12-31`, bug row not yet written). After `if o.is_none(): return` or inside `if o.?:`, `f = o` and `var f: S = o` alias the struct inside `o` in native MIR lowering (`src/compiler/50.mir/_MirLoweringStmts/assignments_v1.spl` and `src/compiler/50.mir/mir_lowering_stmts.spl`), so mutating `f` mutates `o`.
   - **State:** Draft v1 produced right values (including under ASan) but leaked 427 MB over 4M copies (vs 1.7 MB baseline). Committed v2 (`a0a39b44a8`) unwraps before the store so refill can reuse the block, but **has never been compiled or leak-measured**. Worktree also has 5 untracked spec/probe files (`struct_local_release_per_return_size_spec.spl`, `native_struct_local_last_block_{prevention,repro}_spec.spl`, `struct_local_release_modules_native_spec.spl`, `zz_drv_spec.spl`).
   - **Next steps:** Rebase onto current `release/1.0.0`, compile and run 1,000,000-round leak measurements separating store vs typed binding, verify ASan + zero leak, file the P1 bug row, remove stray `zz_*`/duplicate specs, and land via its own PR.

2. **`work/common-resource-20261231` (`199c226ccd`)** in `<dev>/wt-common-resource`:
   - Contains 3 commits not directly merged into `1edc7a6228`:
     - `cb241a0b6a`: `wip(interpreter): pass HIR nodes by reference instead of copying them per call` — WIP investigation for P1 `stage2_run_memory_grows_with_every_call_2026-12-31`.
     - `4d9cbd4f00`: `docs(bug): struct store row: the RC=3 use after free is a scope without a promote` — investigation note for P1 `native_struct_store_leaks_old_block_2026-12-30`.
     - `199c226ccd`: `test(mir): keep only the probe scan examples of the release size spec` — already cherry-picked into integration as `103507d1b1`.
   - Untracked scratch directory: `test/fixtures/zz_drv/`.
   - Nested scratch worktrees under `<dev>/wt-common-resource/build/lane/`:
     - `wtb`, `wtf`, `wtm` (detached at `5c2d91e0df`, dirty MIR/LLVM struct-local release experiments + `zz_*` specs)
     - `wtn` (detached at `5c2d91e0df`, dirty `src/compiler/70.backend/backend/interpreter*.spl` HIR-by-reference experiment + 2 untracked specs)
     - `wtr0` (detached at `68ce9992b5`, untracked `zz_*` and refill-boxed specs)

## 3. Scope of Reconciled Landing Branch (`work/common-integration-land-20270101`)

### Reconciliation fixes applied on top of `1edc7a6228` vs `origin/release/1.0.0` (`69a8847290`)
1. `config/build/carbon_lib_packs.sdn`: taken from `origin/release/1.0.0` and bumped +1 minor for the 4 packs with interface changes (`simple_nogc_sync_mut` `1.246.0`, `compiler_codegen` `2.142.0`, `compiler_mir` `2.301.0`, `compiler_driver` `1.159.0`), resealed (`xxh3_ccaa1602ea52cce5`).
2. `doc/08_tracking/bug/db/seed_empty_accessor_reads_zero_and_index_pop_refused_2026-12-24.sdn`: preserved `origin/release/1.0.0`'s linux-aarch64 investigation log as line 2 and renumbered the linux-x86_64 repair log to line 3, resealed (`xxh3_fc9b9eec2c86d8fe`).
3. `doc/08_tracking/bug/db/native_struct_store_leaks_old_block_2026-12-30.sdn`: preserved `origin/release/1.0.0` PR `#22851`'s Step Three investigation log (line 2) plus classification/receipts/blockers tables, and renumbered the `common-resource` `mir_coverage_probe_admission.spl` scan note to line 3, resealed (`xxh3_8f6aead83c819161`).
4. `src/compiler_rust/compiler/tests/security_policy_hir.rs`: added `declared_optional: false` to `capability_param`'s `hir::LocalVar` initializer (cross-merge break caught by `cargo check`; `security_policy_hir` test suite passes 43/43).

### 27 Closed Bugs (9 P2, 18 P3)

**P2 (9):**
- `check_passes_file_the_frontend_refused_2026-12-31`
- `interp_uint_mixed_int_arith_diverges_from_jit_2026-11-06`
- `interpolation_struct_tuple_dict_print_labels_not_values_2026-12-26`
- `seed_interpreter_loses_change_through_unwrap_of_list_entry_2026-12-26`
- `seed_jit_optional_scalar_text_shows_some_2026-12-24`
- `seed_jit_prints_optional_scalar_wrong_2026-12-23`
- `seed_jit_static_optional_parameter_text_2026-12-24`
- `seed_native_interp_call_switch_returns_nil_2026-12-23`
- `theme_snapshots_stale_against_packages_2026_12_22`

**P3 (18):**
- `assignment_before_toplevel_declaration_accepted_2026-12-23`
- `closer_after_nested_if_or_for_block_refused_2026-12-24`
- `interpreter_struct_dict_key_float_not_compared_as_eq_2026-12-24`
- `same_named_type_or_module_val_accepted_silently_2026-12-23`
- `seed_export_use_does_not_bind_own_calls_2026-12-24`
- `seed_import_binds_to_unrelated_src_without_repository_2026-12-24`
- `seed_interp_accessor_argument_of_a_call_result_unchecked_2026-12-23`
- `seed_interp_f64_call_refuses_u64_value_2026-12-24`
- `seed_interp_set_on_nested_byte_list_not_found_2026-12-25`
- `seed_jit_generic_enum_payload_field_type_lost_2026-12-24`
- `seed_jit_partial_generic_alias_payload_type_lost_2026-12-24`
- `seed_jit_record_field_of_erased_result_falls_back_2026-12-24`
- `seed_parser_integration_tests_seven_failing_2026-12-23`
- `seed_spec_println_deprecated_or_unregistered_rt_println_2026-12-24`
- `seed_test_assert_keyword_and_call_error_span_differ_2026-12-23`
- `seed_test_bool_parameter_takes_integer_literal_2026-12-23`
- `seed_test_main_result_wider_than_c_int_2026-12-23`
- `seed_test_user_enum_named_option_is_refused_2026-12-23`

Additionally, 55 other bug DB rows were updated with Stage-2 receipts, investigation logs, or `verification_pending` status (14 `open`, 40 `verification_pending`, plus real-store Stage-2 verification log appended to already-closed `scv_chunk_store_never_shrinks_2026-12-30`).

## 4. Open Owner Decisions and Deferred Follow-ups

1. **`native_exists_beside_bool_value_compares_payload_2026-12-31` (P1, open):** Owner decision needed on the language rule for `x.? == flag` beside a boolean value. Commit `95002f751f` was reverted by `fd4ea321d4` pending owner ruling.
2. **`native_struct_store_after_presence_guard_shares_option_2026-12-31` (P1, unfiled):** Continue from WIP `a0a39b44a8` on `work/common-guarded-option-copy-20261231`.
3. **`stage2_run_memory_grows_with_every_call_2026-12-31` (P1, open):** Continue from WIP `cb241a0b6a` on `work/common-resource-20261231`.
4. **`native_struct_store_leaks_old_block_2026-12-30` (P1, open):** Continue from `4d9cbd4f00` (`RC=3` use-after-free in scope without promote).
5. **Admitted Stage 2 / Stage 3 re-verification:** Rows repaired in self-hosted source (`selfhosted_run_misses_core_interpreter_externs_2026-12-31`, `unit_plan_drops_relative_unbraced_member_import_2026-12-31`, `question_mark_in_plain_return_function_2026-12-31`, `native_build_link_input_digest_trusts_size_and_mtime_seconds_2026-12-25`, and other `verification_pending` rows) await a newer admitted Stage 2/3 binary built from a commit after `work/common-integration-land-20270101` lands.

## 5. Verification Status

On `work/common-integration-land-20270101` (initially `f8ccbf528b97e6f54c9a43e299fc752d5bae5267` on `d61852c02f`, rebased to `b17fb6201a8279510cf6ef95c2030ff24eb22ee6` on `69a8847290`):
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: **PASS** (`16/16` packs, `0` cycles, versions valid)
- `sh scripts/check/check-sdn-crc32-sealed.shs origin/release/1.0.0..HEAD`: **PASS** (`0` stale seals)
- `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD`: **PASS** (`27` transitions, all with distinct reproducer + prevention specs)
- `sh scripts/check/check-tree-size-push.shs origin/release/1.0.0 HEAD`: **PASS** (`1` commit, `0` structural faults)
- `sh scripts/check/check-no-conflict-tree-push.shs origin/release/1.0.0 HEAD`: **PASS** (`1` commit, `0` conflict trees)
- `find doc/06_spec -name '*_spec.spl' | wc -l`: `0`
- Local governance gate suite (`gates.sh` on `f8ccbf528b`): `69/71 PASS`, `0` regressions vs `origin/release/1.0.0` (only `core-lib-purity` and `rtl-inventory` fail identically on base due to missing host `rg`)
- `cargo check --locked -j4 -p simple-driver -p simple-parser -p simple-compiler --tests`: **PASS** (exit 0)
- `cargo test --locked -j4 -p simple-compiler --test security_policy_hir`: **PASS** (`43/43`)
- Independent Gemini Carbon (High) review: `APPROVE_CLEAN` on `f8ccbf528b` (`P0=0, P1=0, P2=1`) and `20f962ceb5` (`P0=0, P1=0, P2=0`); re-verified on rebased `b17fb6201a` after reconciling onto `69a8847290`.
- Prior Claude session test receipt on `1edc7a6228` before reconciliation: `60/60` specs PASS, `simple-parser` Rust tests PASS (`rc=0`), `simple-compiler` Rust tests `6525` passed / `0` new failures beyond known baseline.

## 6. Resume and Landing Procedure

1. **Restore GitHub authentication on this host:**
   ```bash
   gh auth login -h github.com -p https --insecure-storage --no-expiring -w && gh auth setup-git && gh auth status
   ```
2. **Land this handover document first on `release/1.0.0`:**
   Push `work/common-session-handover-20270101`, open PR `--base release/1.0.0`, verify required checks & exact-SHA diff, merge (`gh pr merge <n> --admin --merge`), delete remote branch, confirm with `git ls-remote origin refs/heads/release/1.0.0`.
3. **Land the reconciled common-bugs integration branch on `release/1.0.0`:**
   Confirm `work/common-integration-land-20270101` carries the final Carbon-reviewed SHA (including `security_policy_hir.rs`), verify against latest `origin/release/1.0.0` if it advanced, push, open PR `--base release/1.0.0`, wait for `Code Idiom & Structural Ratchet Gates`, merge (`gh pr merge <n> --admin --merge`), delete remote branch, confirm with `git ls-remote`.
4. **Cleanup after landing:**
   Remove temporary worktrees (`wt-common-land-20270101`, `wt-common-handover-20270101`, and merged `wt-common-{integration,seed-interp,seed-jit,compiler,verify-compiler,verify-lib,base}`). Keep `wt-common-resource` and `wt-common-resource/build/lane/wtr` until WIP branches `cb241a0b6a` and `a0a39b44a8` are finished and landed.
