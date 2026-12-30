# Stage 4a `simple-debug` Verification & Closure Evidence (Batch V1, 2026-12-27)

- **Lane:** `V1-P4A-VERIFY-CLOSE`
- **Host:** `linux_x86_64`
- **Target branch:** `release/1.0.0` (worktree base `4d10e1d9b80a768329e343aa651de8114a635ac6`)
- **Stage 4a compiler binary (read-only):** `/home/yoon/dev/wt-rel100-bootstrap/build/phased-selfhost-p4/p4-from-p3b/bin/simple-debug`
  - **Version:** `Simple v1.0.0-rc.1`
  - **Artifact SHA-256:** `eecfd67abd6eed2d8c06c9582a2d149bfd12c73c175e27655588cfc2473124b9`
  - **Compiler source SHA:** `d3668692dd140e206c39f4bafbf9e35c8cbf72fe`
- **Runtime archives (read-only):** `/home/yoon/dev/wt-rel100-bootstrap/build/seed-runtime`
- **Official invocation invariant:** Every verification run used `env -u SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL` (default interval `16`) and `--cache-dir /tmp/v1_p4a_cache`.

## Systemic Stage 4a Finding (Blocking 8 of 18 Bugs)

Under default `env -u SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL` (interval `16`), Stage 4a `simple-debug` (`eecfd67abd6e`) aborts with glibc heap corruption (`SIGABRT`, exit `-134`/`134`: `free(): invalid size`, `double free or corruption (!prev)`, `double free or corruption (out)`, `corrupted size vs. prev_size while consolidating`) in `mir_lower` on modules containing `>= 16` functions (e.g. `lib.common.sdn.value`, `lib.common.text_bytes`, `lib.common.sdn.parser`, `lib.nogc_sync_mut.sffi.concurrent`, `lib.nogc_sync_mut.sffi.host_heap`, `lib.nogc_sync_mut.concurrent.thread`, `lib.nogc_async_mut.sffi.transient`, `app.dashboard.main`, `entries.spl`, `optional_arm_joins.spl`, `exists_bool_results.spl`).

Diagnostic control only (NOT used as an acceptance receipt): running `entries.spl` (18 functions) with `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0` compiled cleanly with `--backend=cranelift` (`RC=0`) and ran (`RC=0`, `report=1111111111111111111111111111`, `more=15 15 15 1520 15 15 35 15 15 35`). All bugs blocked by this default-env abort were kept `verification_pending`.

## Summary Table (18 Bugs)

| # | Bug ID | Action | Verdict on Stage 4a (`eecfd67abd6e`) |
|---|---|---|---|
| 1 | `native_parameter_struct_fields_all_read_at_offset_zero_2026-12-24` | Kept `verification_pending` | BLOCKED: `mir_lower` SIGABRT (-134) on `sdn.value`/`text_bytes`/`sdn.parser` (normal + `--low-memory`); also needs 2nd `_spec.spl` |
| 2 | `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` | Kept `verification_pending` | BLOCKED: `mir_lower` SIGABRT (-134) on `sffi.concurrent`/`sffi.host_heap`/`concurrent.thread`; `blk_bcc1_board_run` also open |
| 3 | `stage4_debug_cli_native_build_objectless_module_name_segv_2026-12-22` | Kept `verification_pending` | PARTIAL PASS: `native_reexport_only_module` (`--emit-object` + full binary -> `7`) & `Future`/`Poll` `run` (`ok`) PASS; `dashboard/main.spl` passed HIR (95/95) then SIGABRT 134 in `mir_lower`; also needs 2nd `_spec.spl` |
| 4 | `ctor_misspelt_argument_name_dropped_in_silence_2026-12-24` | **Closed (`fixed`)** | PASS: `run` & `native-build --backend llvm` both reject `S(b: 1, vv: ...)` and `U(n: 1, bb: 7)` with `E_CTOR_UNKNOWN_FIELD` naming unknown arg + declared fields |
| 5 | `dotq_match_arm_value_compiled_reads_true_2026-12-24` | Kept `verification_pending` | PARTIAL/FAIL: minimal `i64?` match-arm (`F T T`) & `kept_exists_join_truth` PASS, but `exists_bool_places.spl` & `FlagBox(flag: a.?)` FAIL with `E-OPTION-INTO-PLAIN` (`bool?` -> `bool`), and `optional_arm_joins`/`exists_bool_results` SIGABRT 134 in `mir_lower` |
| 6 | `cranelift_f32_value_demoted_again_verifier_error_2026-12-25` | Kept `verification_pending` | BLOCKED under default env: SIGABRT 134 in `mir_lower` on 18-fn `entries.spl` (Cranelift + LLVM); diagnostic `CHECKPOINT_INTERVAL=0` Cranelift PASS 28/28 + `more` 10/10 |
| 7 | `span_intern_path_freed_with_transient_scope_2026-12-24` | Kept `verification_pending` | PARTIAL/BLOCKED: `objdump` confirms `transient_array_scope_state_v1` call at `0x536fa95` in `span_intern_file_v1`, `main.spl` codegens ok, but `lib.nogc_async_mut.sffi.transient` SIGABRT -134 in `mir_lower` |
| 8 | `native_generic_field_text_default_prints_address_2026-12-24` | **Closed (`fixed`)** | PASS: `generic_field_text_default.spl` builds & prints `x` on BOTH LLVM (`native-build`) and Cranelift (`compile --format=native --backend=cranelift`) |
| 9 | `native_array_repeat_shares_one_value_2026-12-23` | Already `closed` | Already closed on `origin/release/1.0.0` (`4d10e1d9b8`, Wave 2, 2026-12-27); untouched |
| 10 | `selfhosted_u64_divide_and_order_signed_2026-12-23` | **Closed (`fixed`)** | PASS: `u64_divide_order.spl` prints all 3 exact header lines on `run` (`check-stage2-interp-scope-reuse.shs` PASS 7/7), Cranelift (`compile --format=native --backend=cranelift`), and LLVM (`native-build`) |
| 11 | `sort_by_key_function_not_refused_2026-12-25` | Kept `verification_pending` | P4a PASS (`blk_stage_sort_by` cleared): `run sort_by_key_function.spl` exits 1 with `sort_by takes a comparison with two parameters...`; kept on `blk_code_seed_sort_by` (seed `c41163d8` still prints `[2, 1, 3]`) |
| 12 | `match_on_builtin_read_stops_on_empty_list_2026-12-26` | **Closed (`fixed`)** | PASS: typed `last`/`first`/`pop` wildcard (`other,three,other|other,three|other,three`) on `run`, LLVM `native-build`, and Cranelift `compile`; untyped `last` wildcard (`other,three,other`) on `run`; no-wildcard `last` on `[]` stops with `last on empty array` |
| 13 | `untyped_param_callback_needs_single_statement_body_2026-12-24` | **Closed (`fixed`)** | PASS: `fn twice(callback): callback(); callback()` + `apply_twice` pass `run` (`tick/tick/lam/lam/r=16`), LLVM `native-build --runtime-bundle core-c-bootstrap` (`r=16`), and Cranelift `native-build --runtime-bundle core-c-bootstrap` (`r=16`); zero `dynamic callable requires proven arity` errors |
| 14 | `selfhosted_run_u64_pow_large_exponent_refused_2026-12-23` | **Closed (`fixed`)** | PASS: `run u64_pow_large_exponent.spl` (`RC=0`, last line `1`) and `run power_remainder.spl` (`RC=0`, `PASS power remainder checks=31`); supersedes pre-fix fail receipt `rcpt_vpl4_upow_s2c` |
| 15 | `credential_store_key_list_never_wiped_2026-12-24` | Kept `verification_pending` | BLOCKED: `secret_memory.shs` exits 2 (`ed25519_signs_main does not build`: `sffi.transient` SIGABRT -134, `sysinfo_ops.path_basename` SSA violation, `file_ops:300` `SPL-PAT-001`) |
| 16 | `credential_password_returned_as_unwipeable_text_2026-12-24` | Kept `verification_pending` | BLOCKED: same `secret_memory.shs` exit 2 |
| 17 | `option_into_plain_place_accepted_silently_2026-12-24` | Kept `verification_pending` | P4a probe PASS (`error[E1003] [E-OPTION-INTO-PLAIN]` fires on `val y: i64 = x`); kept on `blk_steps` (bootstrap census, fallback removal, Steps 2-3; also noted `exists_bool_places.spl` `a.?` interaction) |
| 18 | `text_cast_to_int_differs_by_lane_2026-12-25` | Kept `verification_pending` | P4a PASS (`blk_stage2_native_verify` cleared): Open 2 exact-width `rt_any_cast_int_checked` (`cast_any_i32("A")`=`65`, `cast_any_u8("Z")`=`90`, `cast_any_i32("123")` -> exit 1 `cannot cast str to i32`) + `[W-TEXT-CAST-INT]` warning PASS; kept on `blk_adr005_char_type` |

## Detailed Per-Bug Verification Transcripts

### Closed Bugs (6)

#### Bug 4 — `ctor_misspelt_argument_name_dropped_in_silence_2026-12-24`
- Probe 1 (`S(b: 1, vv: Some(k + 5))` where `struct S: b: i64; v: i64?`):
  - `$P4A_BIN run`: `RC=1`, `HIR lowering error ... E_CTOR_UNKNOWN_FIELD: unknown field \`vv\` in constructor for \`S\` (declared fields: b, v)`
  - `$P4A_BIN native-build --backend llvm`: `RC=1`, `E_CTOR_UNKNOWN_FIELD: unknown field \`vv\` in constructor for \`S\` (declared fields: b, v)`
- Probe 2 (`U(n: 1, bb: 7)` where `struct U: n: i64; b: i64 = 9`):
  - `$P4A_BIN run`: `RC=1`, `E_CTOR_UNKNOWN_FIELD: unknown field \`bb\` in constructor for \`U\` (declared fields: n, b)`
  - `$P4A_BIN native-build --backend llvm`: `RC=1`, `E_CTOR_UNKNOWN_FIELD: unknown field \`bb\` in constructor for \`U\` (declared fields: n, b)`
- CU-015 close specs: `test/01_unit/compiler/hir/ctor_unknown_field_repro_spec.spl` + `test/01_unit/compiler/50.mir/ctor_unknown_field_prevention_spec.spl`.

#### Bug 8 — `native_generic_field_text_default_prints_address_2026-12-24`
- Fixture: `test/fixtures/repro/vpclean_r2d/generic_field_text_default.spl`
- `$P4A_BIN native-build --runtime-path="$RT_PATH" --source src/lib --entry-closure --entry test/fixtures/repro/vpclean_r2d/generic_field_text_default.spl --cache-dir /tmp/v1_p4a_cache --backend llvm -o /tmp/v1_p4a_bin/generic_field_llvm`: `BUILD_RC=0`, `RUN_RC=0`, stdout=`x`
- `$P4A_BIN compile --format=native --backend=cranelift test/fixtures/repro/vpclean_r2d/generic_field_text_default.spl -o /tmp/v1_p4a_bin/gf_cl_compile`: `BUILD_RC=0` (codegen `backend=cranelift`), `RUN_RC=0`, stdout=`x`
- Note: `native-build --backend cranelift` without `--runtime-bundle core-c-bootstrap` returns `BUILD-MODE-E-CAPABILITY`; `compile --format=native --backend=cranelift` invokes Cranelift directly.

#### Bug 10 — `selfhosted_u64_divide_and_order_signed_2026-12-23`
- Fixture: `test/fixtures/repro/rel100_value_gaps/u64_divide_order.spl`
- Expected output:
  ```
  div=3725290298 rem=784 third=5333333333333333333 half=9223372036854775807
  lt=false le=false gt=true ge=true big_gt_5=true
  mixed: below=true below_big=true above=true under=false
  ```
- `$P4A_BIN run`: `RC=0`, exact match on all 3 lines.
- `sh scripts/check/check-stage2-interp-scope-reuse.shs --stage2 "$P4A_BIN"`: `RC=0`, `PASS - 7 of 7 form(s) compared, no name of a finished call is visible`.
- `$P4A_BIN compile --format=native --backend=cranelift`: `BUILD_RC=0`, `RUN_RC=0`, exact match on all 3 lines.
- `$P4A_BIN native-build --backend llvm`: `BUILD_RC=0`, `RUN_RC=0`, exact match on all 3 lines.
- Pre-fix fail receipt `rcpt_r2a_u64_20261224` (seed `c0c02d58`, 2026-12-24, predating seed JIT repair + `rcpt_c10_u64_seed_jit_20261225` pass) marked `stale`.

#### Bug 12 — `match_on_builtin_read_stops_on_empty_list_2026-12-26`
- Typed probe (`last()`, `first()`, `pop()` with `case 3: "three"` and `case _: "other"` on `[]`, `[1, 3]`, `[4]`):
  - `$P4A_BIN run`: `RC=0`, stdout=`other,three,other|other,three|other,three`
  - `$P4A_BIN native-build --backend llvm`: `BUILD_RC=0`, `RUN_RC=0`, stdout=`other,three,other|other,three|other,three`
  - `$P4A_BIN compile --format=native --backend=cranelift`: `BUILD_RC=0`, `RUN_RC=0`, stdout=`other,three,other|other,three|other,three`
- Untyped probe (`fn f(xs): match xs.last(): case 3: "three", case _: "other"`):
  - `$P4A_BIN run`: `RC=0`, stdout=`other,three,other`
- No-wildcard control (`match xs.last(): case 3: "three"` on `[]`):
  - `$P4A_BIN run`: `RC=1`, `Interpret error ... last on empty array`
- CU-015 close specs: `test/01_unit/compiler/hir/match_builtin_read_wildcard_spec.spl` + `test/01_unit/compiler/mir/match_optional_read_native_spec.spl`.

#### Bug 13 — `untyped_param_callback_needs_single_statement_body_2026-12-24`
- Probe: `fn twice(callback): callback(); callback()` and `fn apply_twice(cb, x: i64) -> i64: val a = cb(x); cb(a)`
- `$P4A_BIN run`: `RC=0`, stdout=`tick / tick / lam / lam / r=16`
- `$P4A_BIN native-build --runtime-path="$RT_PATH" --runtime-bundle core-c-bootstrap --source src/lib --entry-closure --entry cb_scalar_probe.spl --cache-dir /tmp/v1_p4a_cache --backend llvm`: `BUILD_RC=0`, `RUN_RC=0`, stdout=`r=16`
- `$P4A_BIN native-build --runtime-path="$RT_PATH" --runtime-bundle core-c-bootstrap --source src/lib --entry-closure --entry cb_scalar_probe.spl --cache-dir /tmp/v1_p4a_cache --backend cranelift`: `BUILD_RC=0`, `RUN_RC=0`, stdout=`r=16`
- Control (`fn once(callback): callback()` without `--runtime-bundle core-c-bootstrap`): hits the same runtime-bundle gate (`tagged callback adapter requires the admitted core-c-bootstrap runtime owner`), confirming the single-statement arity restriction (`dynamic callable requires proven arity before indirect emission`) is completely eliminated.
- CU-015 close specs: `test/01_unit/compiler/hir/untyped_callback_multi_stmt_spec.spl` + `test/01_unit/compiler/50.mir/untyped_param_callers_agree_spec.spl`.

#### Bug 14 — `selfhosted_run_u64_pow_large_exponent_refused_2026-12-23`
- `$P4A_BIN run test/fixtures/repro/vpclean_l4/u64_pow_large_exponent.spl`: `RC=0`, stdout:
  ```
  8.0 0.5 3.0 -8.0 8.0 81
  81 1
  1
  ```
- `$P4A_BIN run test/fixtures/compiler/cranelift_arithmetic/power_remainder.spl`: `RC=0`, stdout=`PASS power remainder checks=31`
- Historical pre-fix fail receipt `rcpt_vpl4_upow_s2c` (Stage 2 `e5941fe64de1` from `f0fec100fc75`, predating `4e0ebf62746d`) marked `stale`.

### Kept `verification_pending` (11)

- **Bug 1 (`native_parameter_struct_fields_all_read_at_offset_zero_2026-12-24`):** `sdn_probe.spl` `native-build --backend llvm` (normal & `--low-memory`) exited `1` with worker `SIGABRT (-134)` in `mir_lower` (`free(): invalid size` on `lib.common.sdn.value`, `double free or corruption (!prev)` on `lib.common.text_bytes`, `CRASH` on `lib.common.sdn.parser`).
- **Bug 2 (`isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12`):** `native-build --backend llvm` on `thread_spawn_with_args_native.spl` and `thread_join_value_probe.spl` exited `1` with worker `SIGABRT (-134)` in `mir_lower` (`lib.nogc_sync_mut.sffi.concurrent`, `lib.nogc_sync_mut.sffi.host_heap`, `lib.nogc_sync_mut.concurrent.thread`). `blk_bcc1_board_run` (`physical-board-native`) also remains open.
- **Bug 3 (`stage4_debug_cli_native_build_objectless_module_name_segv_2026-12-22`):** `native_reexport_only_module/main.spl` (no `--low-memory`, `--emit-object` and full binary) PASSED (`BUILD_RC=0`, `RUN_RC=0`, stdout=`7`) and `Future`/`Poll` import `run` PASSED (`RC=0`, stdout=`ok`). `src/app/dashboard/main.spl --entry-closure --backend llvm --threads 2 --emit-object` (no `--low-memory`) completed HIR across 95/95 modules (no old HIR SIGSEGV 139) then aborted (`RC=134`) in `mir_lower:first_module:app.dashboard.main` with `corrupted size vs. prev_size while consolidating`. Second distinct CU-015 `_spec.spl` also still needed.
- **Bug 5 (`dotq_match_arm_value_compiled_reads_true_2026-12-24`):** Minimal `fn show(a: i64?)` match-arm probe passed LLVM & Cranelift (`F T T`, `RC=0`) and `kept_exists_join_truth.spl` passed LLVM (`RC=0`, empty output). However, `exists_bool_places.spl` and `dotq_probe.spl` (`FlagBox(flag: a.?)`) failed HIR typecheck with `error[E1003] [E-OPTION-INTO-PLAIN]` (`bool?` -> `bool`), and `optional_arm_joins.spl` + `exists_bool_results.spl` aborted (`RC=134`) in `mir_lower` (`free(): invalid size` / `double free or corruption (out)`).
- **Bug 6 (`cranelift_f32_value_demoted_again_verifier_error_2026-12-25`):** Under default `env -u SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL`, `entries.spl` (18 functions) aborted (`RC=134`) in `mir_lower` on both Cranelift (`double free or corruption (!prev)`) and LLVM (`free(): invalid size`). Diagnostic `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0` Cranelift run passed (`RC=0`, `report=1111111111111111111111111111`, `more=15 15 15 1520 15 15 35 15 15 35`).
- **Bug 7 (`span_intern_path_freed_with_transient_scope_2026-12-24`):** `objdump -d "$P4A_BIN"` confirmed `compiler.common.diagnostics.span_intern_v1.span_intern_file_v1` calls `lib.nogc_async_mut.sffi.transient.transient_array_scope_state_v1` at `0x536fa95`. `test/fixtures/span_intern_scope/main.spl` codegen succeeded, but `lib.nogc_async_mut.sffi.transient` died with worker `SIGABRT (-134)` in `mir_lower` (`BUILD_RC=1`).
- **Bug 11 (`sort_by_key_function_not_refused_2026-12-25`):** `$P4A_BIN run test/fixtures/repro/vpclean_r2d/sort_by_key_function.spl` PASSED (`RC=1`, `sort_by takes a comparison with two parameters, such as \x, y: x - y; for a key function use sort_by_key of std.nogc_sync_mut.collection_helpers`), clearing `blk_stage_sort_by`. Local Rust seed `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9` still prints `[2, 1, 3]` (`RC=0`), keeping `blk_code_seed_sort_by` open.
- **Bugs 15 & 16 (`credential_store_key_list_never_wiped_2026-12-24`, `credential_password_returned_as_unwipeable_text_2026-12-24`):** `sh test/01_unit/lib/crypto/native/secret_memory.shs` (via read-only `$P4A_BIN` wrapper) exited `2` (`ERROR - nothing was checked: ed25519_signs_main does not build`): (1) `lib.nogc_async_mut.sffi.transient` worker `SIGABRT (-134)` in `mir_lower`, (2) `llvm-emitter-ssa-violation:@lib.nogc_sync_mut.io.sysinfo_ops.path_basename:%l5`, (3) `error[SPL-PAT-001]` in `lib.nogc_sync_mut.io.file_ops:300` and `lib.nogc_sync_mut.io_runtime`.
- **Bug 17 (`option_into_plain_place_accepted_silently_2026-12-24`):** `$P4A_BIN native-build --backend llvm` on `opt_plain_probe.spl` (`val x: i64? = Some(5); val y: i64 = x`) exited `1` with `error[E1003] [E-OPTION-INTO-PLAIN] (binding) a value of type i64? goes into a place of type i64`. Kept `verification_pending` on `blk_steps` (full P4 bootstrap census with `SIMPLE_OPTION_CENSUS=1`, removal of `SIMPLE_BOOTSTRAP=1` fallback, Steps 2-3, plus resolving `exists_bool_places.spl` `a.?` interaction).
- **Bug 18 (`text_cast_to_int_differs_by_lane_2026-12-25`):** `$P4A_BIN native-build --backend llvm`: `cast_any_i32("A")`=`65`, `cast_any_u8("Z")`=`90` (`RC=0`); `cast_any_i32("123")` exited `1` with `error: semantic: type mismatch: cannot cast str to i32` (exact target width); `"123" as i64` emitted `[W-TEXT-CAST-INT]` at compile time and exited `1` (`PANIC: type mismatch: cannot cast str to i64`) at runtime. Clears `blk_stage2_native_verify`; kept `verification_pending` on `blk_adr005_char_type` (`native_char_value_is_text_handle_2026-12-23.sdn` still `open`).
