# Lane VP-L3 — Common Essential VP Bug Verification & Closure Evidence (Front / HIR / Seed)

- **Date:** 2026-12-27
- **Lane:** `VP-L3` (`work/rel100-vp-l3-front-hir-seed-20261227`)
- **Host / Environment:** `linux_aarch64`
- **Base Source SHA:** `1224139c659904c737009910f86a85f791d1b580`
- **Compiler / Runner Binaries Verified:**
  - Local Seed (`/home/yoon/dev/simple/bin/local/simple`): SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
  - Admitted Stage-2 (`/home/yoon/.cache/rel100-boot/out/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`, built from `b4765dcc2d56fc09a4574cf05ff552e1090870c7`): SHA-256 `058249da04f49b2f6206e256aa301aa6cf440cb0d9f674a5cc67857a14352779`
  - Stage-2 Runtime Authority Seed (`/home/yoon/.cache/rel100-boot/out/stage3/aarch64-unknown-linux-gnu/stage2-runtime-authority/simple`, built from `b4765dcc2d56fc09a4574cf05ff552e1090870c7`): SHA-256 `d74d3a2fe0d874ff3d4493130c3b2211687629dca872658cc36011dc200d0f89`

---

## Summary Matrix (10 Assigned Shards)

| # | Bug ID | Final Status | Reproducer / Prevention Specs & Native Evidence |
|---|---|---|---|
| 1 | `ctor_unnamed_argument_paired_by_index_in_presence_scan_2026-12-24` | **`closed`** | `ctor_spread_class_native_spec.spl` `5/5 PASS`; `ctor_unnamed_arg_presence_scan_prevention_spec.spl` `5/5 PASS`; admitted Stage-2 LLVM `native-build` + run of `optional_places.spl` (`BUILD_RC=0`, `RUN_RC=0`) and `optional_sources.spl` (`BUILD_RC=0`, `RUN_RC=0`) |
| 2 | `linked_directory_module_refused_as_foreign_owner_2026-12-25` | **`closed`** | `linked_directory_module_spec.spl` `6/6 PASS`; `frontend_overlay_module_name_binding_spec.spl` `6/6 PASS`; admitted Stage-2 `run`, `compile --format=smf`, and LLVM `native-build` + run (`RC=0`) on `directory_alias_import.spl` (`alias import ok`) and dual linked-directory `t32_cli` + `mcp_t32` module-var probe (`t32 linked ok: session= core= unk=true`) |
| 3 | `duplicate_top_level_function_lane_divergence_2026-12-22` | **`closed`** | `duplicate_top_level_function_repro_spec.spl` `5/5 PASS` (confirms deduplicated `src/app/office/file_formats.spl` parses with 0 errors, clearing `blk_c21fb_dup`); `duplicate_top_level_function_prevention_spec.spl` `7/7 PASS`; `duplicate_function_definition_spec.spl` `22/22 PASS`; admitted Stage-2 (`run` & LLVM `native-build` `RC=1`) and rebuilt seed (`run` `RC=1`) reject `duplicate_function.spl` and agree (`pick=101`, `RC=0`) on `duplicate_function_bodyless.spl` |
| 4 | `enum_bare_name_collision_registry_2026-08-01` | `verification_pending` | `enum_bare_name_discriminant_owner_spec.spl` `3/3 PASS`; held on `blk_coordinated_abi_lane` (whole-repo compile-error promotion for reachable divergent same-name enums across all lanes + Rust seed + frozen `src/os` `TaskState`) |
| 5 | `option_into_plain_place_accepted_silently_2026-12-24` | `verification_pending` | `option_into_plain_spec.spl` `27/27 PASS`; `option_into_plain_prevention_spec.spl` `6/6 PASS`; held on `blk_steps` (`SIMPLE_BOOTSTRAP=1` counted-warning fallback in `hir_typecheck_consumer_v1.spl:542`, full P4 `SIMPLE_OPTION_CENSUS=1` replay, Step 2 guarded-value handoff, and Step 3 Rust seed parity) |
| 6 | `option_pattern_accepted_on_non_option_scrutinee_2026-07-27` | `verification_pending` | Admitted Stage-2 (`058249da04f4`) and authority seed (`d74d3a2fe0d8`) both pass `option_on_non_option_scrutinee_class_spec.spl` `4/4 PASS`; Stage-2 rejects `unwrap_or_on_i64.spl`, `match_some_on_i64.spl`, `if_val_some_on_i64.spl`, and `dead_unwrap_or.spl` (`RC=1`) and passes `check file_ops.spl` (`RC=0`); held on `blk_p1c_optpat_stage3_flip_20261217` (`primary` route requires `stage=stage3` post-`87fc077c8b2b` self-hosted rebuild, `SIMPLE_BOOTSTRAP=1` fallback removal, and `@tag:in-development` retirement) |
| 7 | `placeholder_lambda_as_fn_param_callback_unevaluated_2026-07-20` | `verification_pending` | `placeholder_lambda_fn_param_value_spec.spl` `7/7 PASS` (seed); admitted Stage-2 passes `b5_placeholder_lambda.spl` (`R=5 / R2=5`), `run placeholder_untyped_callback.spl` (`once=11 / nested=5`), and `native-build --runtime-bundle core-c-bootstrap` (`once=11 / nested=5`); held on `blk_p1c_ph_untyped_native_20261217` (default-runtime `native-build` untyped callback adapter refusal + Stage-2 `untyped function returns a value` on `placeholder_lambda_fn_param_value_spec.spl` `call_once`) |
| 8 | `seed_coalesce_local_optional_type_context_2026-12-23` | `verification_pending` | Authority seed (`d74d3a2fe0d8`) passes `seed_coalesce_static_default_spec.spl` `1/1 PASS` and `seed_coalesce_declaration_prevention_spec.spl` `2/2 PASS` and built admitted Stage-2 green; held on `blk_seed_fix_rebuild` (rebuilt seed deployment to `bin/local/simple` and removal of `: ModuleSurfacesByName` annotation workaround in `src/compiler/80.driver/driver_aot_native_output.spl:371`, gated on fenced `config/build/carbon_lib_packs.sdn`) |
| 9 | `seed_unwrap_of_array_accessor_reads_user_enum_payload_2026-12-25` | `verification_pending` | Reproducer `test/fixtures/compiler/enum_list_unwrap.spl` passes interpreter (`RC=0`), but FAILS on authority seed (`d74d3a2fe0d8`) JIT at case 15 (`r.last().expect("none")` on `Reply.Err(5)` -> `panic: none`, `RC=1`: `lowering_expr_method.rs:1227` `enum_has_variant_for_method_receiver(_, "Ok")` misclassifies user enum `Reply` as `Result`), FAILS seed AOT at case 23 (`parts.last().expect("none").n` -> `struct 'ANY' field 'n'`, `RC=1`: `hir/lower/expr/mod.rs:4995` `.expect(msg)` lacks `is_slot_yielding_array_accessor` typed lowering), and FAILS Stage-2 at line 69 (`rs.pop().unwrap_err()` under Decision 21 `[Result].pop() -> Option<Result>`) |
| 10 | `declared_return_type_not_enforced_2026-08-09` | `verification_pending` | `return_type_mismatch_spec.spl` `14/14 PASS`; `declared_return_type_prevention_spec.spl` `7/7 PASS`; admitted Stage-2 `check return_early_of_another_type.spl` exits `1`, but `check return_question_mark_of_another_error_type.spl` exits `0` because fix commit `94c73f677550` landed after Stage-2 (`b4765dcc2d56`); held on `blk_w3_return_census_and_app` (post-`94c73f677550` Stage-2/P4 zero-hit replay + `_is_bootstrap_selfhost_env_v1()` fallback removal) |

---

## Detailed Transcripts for Closed Shards (3)

### 1. `ctor_unnamed_argument_paired_by_index_in_presence_scan_2026-12-24`
- `bin/local/simple test --no-session-daemon test/01_unit/compiler/mir/ctor_spread_class_native_spec.spl`: `5/5 PASS` (`Results: 5 total, 5 passed, 0 failed`).
- `bin/local/simple test --no-session-daemon --mode=interpreter --no-db test/01_unit/compiler/hir/ctor_unnamed_arg_presence_scan_prevention_spec.spl`: `5/5 PASS` (`Results: 5 total, 5 passed, 0 failed`).
- Admitted Stage-2 (`058249da04f49b2f6206e256aa301aa6cf440cb0d9f674a5cc67857a14352779`) `native-build --backend llvm`:
  - `test/fixtures/compiler/constructor_spread_classes/optional_places.spl`: `BUILD_RC=0`, `RUN_RC=0`, stdout:
    `in order 7,1 -,1 / behind name 7,1 / behind name empty -,1 / behind two 7,2,4 / behind two empty -,2,4 / behind spread 7,5 / behind spread empty -,5`
  - `test/fixtures/compiler/constructor_spread_classes/optional_sources.spl`: `BUILD_RC=0`, `RUN_RC=0`, stdout:
    `list 71 -1 / dict 72 -2 / call 73 -3 / class w74 -74 w-4 --4 / spread w75 -75`

### 2. `linked_directory_module_refused_as_foreign_owner_2026-12-25`
- `bin/local/simple test --no-session-daemon test/01_unit/compiler/driver/linked_directory_module_spec.spl`: `6/6 PASS`.
- `bin/local/simple test --no-session-daemon test/01_unit/compiler/driver/frontend_overlay_module_name_binding_spec.spl`: `6/6 PASS`.
- Admitted Stage-2 (`058249da04f49b2f6206e256aa301aa6cf440cb0d9f674a5cc67857a14352779`):
  - `directory_alias_import.spl`: `run` (`RC=0`, `alias import ok`), `compile --format=smf` (`RC=0`), `native-build --backend llvm` (`BUILD_RC=0`, `RUN_RC=0`, `alias import ok`).
  - Dual linked-directory probe importing `app.t32_cli.access_error`, `app.t32_cli.error_codes`, and `app.mcp_t32.session_state.{MCP_T32_CURRENT_SESSION, MCP_T32_CURRENT_CORE}` across both `src/app/t32_cli` and `src/app/mcp_t32` symlinks: `run` (`RC=0`), `compile --format=smf` (`RC=0`), and `native-build --backend llvm` (`BUILD_RC=0`, `RUN_RC=0`, `t32 linked ok: session= core= unk=true`).
  - Full `src/app/t32_cli/main.spl` closure check on Stage-2 lowered `322/323` modules including every `t32_cli` and `mcp_t32` linked-directory module with `0` owner/provider diagnostics (the sole poisoned module in the 323-module closure is unrelated Win64 `src/lib/nogc_sync_mut/io/windows_named_pipe_v1.spl` `[E-HIR-IMPORT-NAME-004]`).

### 3. `duplicate_top_level_function_lane_divergence_2026-12-22`
- Blocker `blk_c21fb_dup` verified resolved in `src/app/office/file_formats.spl` (`b8eb7569deeb` renamed the second `_ff_is_digit` to `_ff_is_digit_ch` at line 539; `0` duplicate top-level functions remain).
- `SIMPLE_BIN=$SEED_BOOT bin/local/simple test --no-session-daemon --mode=interpreter --no-db test/01_unit/compiler/hir_wave1/duplicate_top_level_function_repro_spec.spl`: `5/5 PASS`.
- `bin/local/simple test --no-session-daemon test/01_unit/compiler/hir_wave1/duplicate_top_level_function_prevention_spec.spl`: `7/7 PASS`.
- `SIMPLE_BIN=$SEED_BOOT bin/local/simple test --no-session-daemon --mode=interpreter --no-db test/01_unit/compiler/10.frontend/duplicate_function_definition_spec.spl`: `22/22 PASS`.
- Admitted Stage-2 (`058249da04f4`) `run` (`RC=1`) and `native-build --backend llvm` (`RC=1`), plus authority seed (`d74d3a2fe0d8`) `run` (`RC=1`), all reject `test/fixtures/repro/rel100_c21f_b/duplicate_function.spl` naming lines 1 and 4; both Stage-2 and authority seed print `pick=101` (`RC=0`) on `duplicate_function_bodyless.spl`.
