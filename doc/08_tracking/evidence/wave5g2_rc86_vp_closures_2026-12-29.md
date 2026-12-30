# Wave 5G-2: Stage-2 `rc.86` `verification_pending` Bug Verification and Closure Sweep (Batch 2)

- **Date:** 2026-12-29
- **Host:** `linux_x86_64` (Ubuntu, LLVM/clang 23.1.9 on PATH)
- **Worktree:** `/home/yoon/dev/wt-wave5g2-vp-rc86-batch2` (branch `work/close-vp-rc86-batch2-20261229`, base `9dacf17387`)
- **Resource Envelope:** Every Simple command ran sequentially under `systemd-run --user --scope -p MemoryMax=6G -- timeout 300s ...`

## Verified Binaries

| Role | Path | Source SHA | SHA-256 | Version Output |
|---|---|---|---|---|
| Fresh local seed (`SEED`) | `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple` | `7ceca7d5543f57c0c3ddada936494fdb983cd3fe` | `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395` | `Simple Language v1.0.0-rc.1` (`build-commit: 7ceca7d5543f57c0c3ddada936494fdb983cd3fe`) |
| Admitted Stage-2 `rc.86` (`RC86`) | `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/rc-compiler/unpacked/simple-bootstrap-1.0.0-rc.86-linux-x86_64/bin/simple-runtime` | `4c7b648b53d18a2c19e631a76b28204191ebf08c` | `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930` | `Simple v1.0.0-rc.1` |

### Baseline Stage-2 Scope-Reuse Gate

- Command: `systemd-run --user --scope -p MemoryMax=6G -- timeout 300s sh scripts/check/check-stage2-interp-scope-reuse.shs --stage2 "$RC86"`
- Exit code: `0`
- Output: `PASS - 7 of 7 form(s) compared, no name of a finished call is visible`

---

## Summary Verdict (13 Candidate Bugs)

- **Closed (4):**
  1. `gzip_optional_collection_payload_provenance_2026_10_21`
  2. `native_if_val_optional_u64_element_is_address_2026-12-24`
  3. `selfhost_loop_variable_named_fn_parsed_as_lambda_2026-12-23`
  4. `summary_misses_callback_behind_parenthesised_visibility_2026-12-24`
- **Held `verification_pending` (unmodified) (9):**
  1. `cross_directory_private_braced_import_accepted_2026-12-23`
  2. `hir_rejects_return_unit_in_untyped_main_2026-09-01`
  3. `interp_frontend_gap_chain_2026-12-14`
  4. `native_build_shared_hir_cache_provider_entry_vanishes_2026-12-23`
  5. `native_sspec_four_failures_exit_zero_2026-09-29`
  6. `selfhosted_nested_fn_self_call_unresolved_2026-12-22`
  7. `smf_packaging_refuses_match_jump_table_2026-12-24`
  8. `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13`
  9. `text_accum_release_walk_grows_cfg_2026-12-24`

---

## Detailed Receipts

### Closed Bugs (4)

#### 1. `gzip_optional_collection_payload_provenance_2026_10_21` — CLOSED
- Dependency check: `native_script_main_toplevel_state_split_2026-12-22` is `closed`, and `16cc103ecc3` is an ancestor of `4c7b648b53d18a2c19e631a76b28204191ebf08c` (`rc.86`).
- Command 1 (native LLVM qualification via `rc.86`):
  `SIMPLE_BIN="$RC86" SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/02_integration/compiler/backend/optional_collection_provenance_native_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `SPEC FILE VERDICT: test/02_integration/compiler/backend/optional_collection_provenance_native_spec.spl outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 1 total, 1 passed, 0 failed`; native LLVM binary compiled by `rc.86` with `SIMPLE_NO_STUB_FALLBACK=1` printed `BEGIN optional collection provenance` / `END optional collection provenance checks=25`).
- Command 2 (distinct prevention spec):
  `SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/01_unit/lib/nogc_sync_mut/compression/gzip_decompress_owner_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `SPEC FILE VERDICT: test/01_unit/lib/nogc_sync_mut/compression/gzip_decompress_owner_spec.spl outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0` (`5 total, 5 passed, 0 failed`).
- Command 3 (additional prevention spec):
  `SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/01_unit/lib/nogc_sync_mut/compression/gzip_header_plain_array_arg_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `SPEC FILE VERDICT: test/01_unit/lib/nogc_sync_mut/compression/gzip_header_plain_array_arg_spec.spl outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0` (`5 total, 5 passed, 0 failed`).
- Close evidence:
  - Reproducer: `test/02_integration/compiler/backend/optional_collection_provenance_native_spec.spl`
  - Prevention: `test/01_unit/lib/nogc_sync_mut/compression/gzip_decompress_owner_spec.spl`

#### 2. `native_if_val_optional_u64_element_is_address_2026-12-24` — CLOSED
- Ancestor check: both `f9fc828fa4cc9a470be17716afde5e0542ed037c` and `03cbe1003403ce6e593daaace6904a69b4501503` are ancestors of `4c7b648b53d18a2c19e631a76b28204191ebf08c` (`rc.86`).
- Command 1 (`rc.86` LLVM native-build + run):
  `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$RC86" native-build --backend llvm --entry-closure --entry test/fixtures/repro/vpclean_r2c/u64_array_values.spl -o /tmp/wave5g2_u64v && /tmp/wave5g2_u64v`
  - Exit codes: build `0`, run `0`
  - Observed stdout:
    ```
    typed 3 9223372036854775809 9223372036854775809
    printed 3 9223372036854775809 9223372036854775809
    copies 18446744073709551000 18446744073709551000 18446744073709551000
    copied parameter 18446744073709551000
    element 9223372036854775809
    absent none
    ```
- Command 2 (`rc.86` Cranelift compile + run):
  `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$RC86" compile test/fixtures/repro/vpclean_r2c/u64_array_values.spl --format=native --backend=cranelift -o /tmp/wave5g2_u64v_cl && /tmp/wave5g2_u64v_cl`
  - Exit codes: build `0`, run `0`
  - Observed stdout: identical 6 lines (`element 9223372036854775809`, `absent none`).
- Command 3 (reproducer spec on fresh seed):
  `SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/01_unit/compiler/mir/array_accessor_element_types_native_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `outcome=OK declared>=0 executed=12 passed=12 failed=0 skipped=0 blocked=0 dropped=0` (`12 total, 12 passed, 0 failed`).
- Command 4 (prevention spec on fresh seed):
  `SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/01_unit/compiler/mir/native_if_val_optional_elements_prevention_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `outcome=OK declared>=0 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0` (`1 total, 1 passed, 0 failed`).
- Command 5 (additional `[u64?]` unsigned `if val` spec on fresh seed):
  `SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/01_unit/compiler/50.mir/if_val_u64_list_read_unsigned_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0` (`6 total, 6 passed, 0 failed`).
- Close evidence:
  - Reproducer: `test/01_unit/compiler/mir/array_accessor_element_types_native_spec.spl`
  - Prevention: `test/01_unit/compiler/mir/native_if_val_optional_elements_prevention_spec.spl`

#### 3. `selfhost_loop_variable_named_fn_parsed_as_lambda_2026-12-23` — CLOSED
- Ancestor check: `8ab6f261d22` is an ancestor of `4c7b648b53d18a2c19e631a76b28204191ebf08c` (`rc.86`).
- Command 1 (`rc.86` Cranelift compile of `.md` reproducer program):
  `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$RC86" compile /tmp/wave5g2_for_fn.spl --format=native --backend=cranelift -o /tmp/wave5g2_for_fn_cl`
  - Exit code: `1`, output binary created: `no`
  - Observed diagnostic: `line 5:9: keyword \`fn\` cannot be used as a loop variable name; choose another name`
- Command 2 (`rc.86` LLVM native-build of `.md` reproducer program inside checkout `build/wave5g2_for_fn/main.spl`):
  `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$RC86" native-build --entry build/wave5g2_for_fn/main.spl --backend llvm -o /tmp/wave5g2_for_fn_llvm`
  - Exit code: `1`, output binary created: `no`
  - Observed diagnostic: `line 5:9: keyword \`fn\` cannot be used as a loop variable name; choose another name`
- Command 3 (reproducer spec on fresh seed):
  `SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/01_unit/compiler/parser/for_loop_fn_keyword_rejected_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` (`4 total, 4 passed, 0 failed`).
- Command 4 (prevention spec on fresh seed):
  `SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/01_unit/compiler/frontend/unit_identifier_expression_statement_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` (`4 total, 4 passed, 0 failed`).
- Close evidence:
  - Reproducer: `test/01_unit/compiler/parser/for_loop_fn_keyword_rejected_spec.spl`
  - Prevention: `test/01_unit/compiler/frontend/unit_identifier_expression_statement_spec.spl`

#### 4. `summary_misses_callback_behind_parenthesised_visibility_2026-12-24` — CLOSED
- Ancestor check: `0001d4effc0` is an ancestor of `4c7b648b53d18a2c19e631a76b28204191ebf08c` (`rc.86`).
- Exact 2-file `pub(package)` callback probe (`build/wave5g2_pubpkg_cb/lib.spl` and `build/wave5g2_pubpkg_cb/main.spl`, deleted after run):
  ```simple
  # build/wave5g2_pubpkg_cb/lib.spl
  pub(package) fn k(f, x) -> i64:
      f(x)

  pub(package) fn k_line(f, x) -> i64: f(x)

  pub(package) fn k_bool(f, flag) -> i64:
      f(flag)
  ```
  ```simple
  # build/wave5g2_pubpkg_cb/main.spl
  use build.wave5g2_pubpkg_cb.lib.{k, k_line, k_bool}

  fn inc(n: i64) -> i64:
      n + 1

  fn dbl(n: i64) -> i64:
      n * 2

  fn bool_to_i64(b: bool) -> i64:
      if b:
          1
      else:
          0

  fn main() -> i64:
      val a = k(inc, 41)
      val b = k_line(dbl, 50)
      val c = k_bool(bool_to_i64, true)
      val d = k_bool(bool_to_i64, false)
      print "pubpkg_cb_cold={a},{b},{c},{d}"
      0
  ```
- Command 1 (`rc.86` cold LLVM native-build + run):
  `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- timeout 180s "$RC86" native-build --backend llvm --runtime-bundle core-c-bootstrap --entry-closure --cache-dir build/wave5g2_pubpkg_cb/cache --entry build/wave5g2_pubpkg_cb/main.spl -o /tmp/wave5g2_cb_cold && /tmp/wave5g2_cb_cold`
  - Exit codes: build `0`, run `0`
  - Observed cache/summary log:
    - `[tldr-fallback] module=build.wave5g2_pubpkg_cb.lib reason=calls-bare-param` (proves summary refused stub for `pub(package)` callback module)
    - `Cache: reused 0 modules; rebuilt 2.`
    - Populated cache artifacts under `build/wave5g2_pubpkg_cb/cache/` (`build_cache.sdn`, `default/frontend/artifacts/v1/.../*.spab`, `default/hir/*.parser-v5.hir`, `sde7d2b60369e138587b512468b7dc29a/aot-*.o`, `warm-artifact-v2/*.artifact`).
  - Observed stdout: `pubpkg_cb_cold=42,100,1,0` (discriminates raw `i64` and `bool` `true -> 1`, `false -> 0` across `pub(package)` boundary).
- Command 2 (`rc.86` warm LLVM native-build after modifying `main.spl` only (`pubpkg_cb_cold=` -> `pubpkg_cb_warm=`) while keeping `lib.spl` untouched in cache + run):
  `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- timeout 180s "$RC86" native-build --backend llvm --runtime-bundle core-c-bootstrap --entry-closure --cache-dir build/wave5g2_pubpkg_cb/cache --entry build/wave5g2_pubpkg_cb/main.spl -o /tmp/wave5g2_cb_warm && /tmp/wave5g2_cb_warm`
  - Exit codes: build `0`, run `0`
  - Observed cache/summary log:
    - `[tldr-fallback] module=build.wave5g2_pubpkg_cb.lib reason=calls-bare-param`
    - `[NATIVE] cache hit: build.wave5g2_pubpkg_cb.lib`
    - `Cache: reused 1 modules; rebuilt 1.` (proves `lib.spl` was reused from cache while `main.spl` freshly recompiled against it)
  - Observed stdout: `pubpkg_cb_warm=42,100,1,0` (identical `42,100,1,0` values cold and warm).
- Command 3 (reproducer spec on fresh seed):
  `SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/01_unit/compiler/50.mir/untyped_param_callers_agree_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `outcome=OK declared>=18 executed=18 passed=18 failed=0 skipped=0 blocked=0 dropped=0` (`18 total, 18 passed, 0 failed`).
- Command 4 (prevention spec on fresh seed):
  `SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/01_unit/compiler/driver/module_tldr_lexical_sections_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `outcome=OK declared>=11 executed=11 passed=11 failed=0 skipped=0 blocked=0 dropped=0` (`11 total, 11 passed, 0 failed`).
- Command 5 (additional prevention spec on fresh seed):
  `SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/01_unit/compiler/hir/imported_untyped_param_callable_row_prevention_spec.spl --mode=interpreter`
  - Exit code: `0`
  - Observed: `outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0` (`6 total, 6 passed, 0 failed`).
- Close evidence:
  - Reproducer: `test/01_unit/compiler/50.mir/untyped_param_callers_agree_spec.spl`
  - Prevention: `test/01_unit/compiler/driver/module_tldr_lexical_sections_spec.spl`

---

### Held Bugs (`verification_pending`, unmodified) (9)

#### 5. `cross_directory_private_braced_import_accepted_2026-12-23` — HELD
- Ancestor check: `fff08444163` is an ancestor of `rc.86`.
- `rc.86` blocker checks ALL 4 PASSED (fixture copied to `build/wave5g2_priv_braced/` outside `test/`):
  - Cranelift default: build `rc=0`, run `rc=0`, stdout `secret=41`, log contains `[W-HIR-PRIVATE-IMPORT-001]`.
  - LLVM default: build `rc=0`, run `rc=0`, stdout `secret=41`, log contains `[W-HIR-PRIVATE-IMPORT-001]`.
  - Cranelift strict (`SIMPLE_STRICT_PRIVATE_IMPORTS=1`): build `rc=1`, log contains `[E-HIR-PRIVATE-IMPORT-001]`.
  - LLVM strict (`SIMPLE_STRICT_PRIVATE_IMPORTS=1`): build `rc=1`, log contains `[E-HIR-PRIVATE-IMPORT-001]`.
  - `test/01_unit/compiler/hir/private_fn_import_cross_module_visibility_spec.spl` on fresh seed: `18/18 PASS` (`rc=0`).
- **Hold reason:** The row's `reproducible_by` spec `test/01_unit/compiler/driver/driver_hir_private_import_warning_spec.spl` FAILED on fresh seed (`rc=1`, `outcome=ERROR declared>=2 executed=2 passed=1 failed=1`: `wires private-import warning emission into every driver warning-replay site: expected 0 to equal 5`) because `src/compiler/80.driver/driver_hir_pipeline_lowering.spl` refactored the 5 inline `if driver_hir_is_written_any_warning_v1(` checks into a shared helper (line 452). Because `test/` cannot be modified in this wave and the `reproducible_by` spec did not pass cleanly, left `verification_pending`.

#### 6. `hir_rejects_return_unit_in_untyped_main_2026-09-01` — HELD
- Source check: `ast_expr_is_unit_literal_v1` is present in `rc.86` (`module_callable_types.spl:1361,1447`).
- Fresh seed specs: `return_unit_in_untyped_main_spec.spl` `3/3 PASS` (`rc=0`); `bare_return_in_valued_fn_spec.spl` `10/10 PASS` (`rc=0`).
- Command (`rc.86` blocker check):
  `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- /usr/bin/time -v timeout 300s "$RC86" run examples/09_embedded/simpleos_nvme_fw/fw/admin_transport_check.spl`
  - Exit code: `143` (SIGTERM, reproduced twice).
  - Observed: HIR lowering completed cleanly with zero `untyped function returns a value` errors, and 37 module selftests printed `PASS`, then the process terminated with `rc=143` before printing `ADMIN TRANSPORT OK`.
- **Hold reason:** Blocker `blk_p3p4_compiler_with_fix` requires `ADMIN TRANSPORT OK` from `simple run` of `admin_transport_check.spl`. Left `verification_pending`.

#### 7. `interp_frontend_gap_chain_2026-12-14` — HELD
- Command:
  `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- /usr/bin/time -v timeout 300s "$RC86" run test/01_unit/compiler/backend/interpreter_backend_index_store_owned_spec.spl`
  - Exit code: `124` (300s timeout; elapsed `5:00.28`, peak RSS `4,151,704 KiB` = `3.96 GiB`, reached `phase=hir done=191/544`).
- **Hold reason:** Did not complete the 3 Stage-2 gate specs within the 300s cap (and has an open BG4 `spec.spl:1904` requirement). Left `verification_pending`.

#### 8. `native_build_shared_hir_cache_provider_entry_vanishes_2026-12-23` — HELD
- Ancestor check: `cac273a20ef`, `5641b795c58`, and `5834341710c` are ancestors of `rc.86`.
- Fresh seed spec `test/01_unit/compiler/driver/unit_tldr_decl_only_provider_gate_spec.spl`: `2/2 PASS` (`rc=0`).
- Command 1 (`rc.86` blocker sweep):
  `SIMPLE_CACHE_SCOPE=vanish SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$RC86" native-build --entry test/fixtures/lib/caret_cs_host_alias/main.spl --backend llvm -o /tmp/wave5g2_vanish_bin` with concurrent 2s `find "$DIR" -type f -mmin +0.1 -delete`
  - Exit code: `124` (300s timeout; `VANISHED_LINES=0`, `FATAL_TLDR_LINES=0`).
- Command 2 (`test/01_unit/compiler/80.driver/unit_vanished_provider_hir_spec.spl` on fresh seed):
  - Exit code: `124` (300s timeout).
- **Hold reason:** Both the blocker command (with zero observed `import interface-hir vanished path=` lines) and the reproducer spec exceeded the 300s cap. Left `verification_pending`.

#### 9. `native_sspec_four_failures_exit_zero_2026-09-29` — HELD
- Source check: `__simple_runtime_shutdown` BDD failure exit check is present in `rc.86` (`src/runtime/runtime_native.c:28182`).
- Fresh seed spec `test/01_unit/runtime/runtime_bdd_exit_status_spec.spl`: `1/1 PASS` (`rc=0`).
- Command (`rc.86` blocker spec, attempted cold and warm):
  `SIMPLE_NATIVE_COMPILER="$RC86" SIMPLE_LIB=src SIMPLE_BINARY="$SEED" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$SEED" test test/03_system/compiler/native_spec_exit_code_spec.spl --mode=interpreter`
  - Exit code: `124` (300s timeout on both runs while compiling two full `--source src/lib --entry-closure` native binaries).
- **Hold reason:** Blocker spec timed out at 300s (`rc=124`). Left `verification_pending`.

#### 10. `selfhosted_nested_fn_self_call_unresolved_2026-12-22` — HELD
- Ancestor check: both `98869126fbf` and `353d0d48f1b` are ancestors of `rc.86`.
- Passing checks:
  - `check-stage2-interp-scope-reuse.shs --stage2 "$RC86"`: `PASS - 7 of 7` (`rc=0`).
  - `rc.86 run` on nested `fact(5)`: `rc=0`, stdout `120`.
  - `rc.86 compile --format=native --backend=cranelift` on nested `fact(5)`: build `rc=0`, run `rc=0`, stdout `120`.
  - Fresh seed `test/01_unit/compiler/mir/nested_fn_self_call_spec.spl`: `14/14 PASS` (`rc=0`).
  - Fresh seed `test/01_unit/compiler/backend/selfhosted_program_shapes_prevention_spec.spl`: `5/5 PASS` (`rc=0`).
- Failing required check (`persistent_sorted_map_spec.spl` on self-hosted compiler):
  - `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$RC86" run test/01_unit/lib/common/immut/persistent_sorted_map_spec.spl`
    - Exit code: `1`
    - Observed: compiled cleanly and passed 25+ examples past `get`, then stopped with `Runtime error in test/01_unit/lib/common/immut/persistent_sorted_map_spec.spl: Interpret error in test.01_unit.lib.common.immut.persistent_sorted_map_spec: indexing requires an array at test/01_unit/lib/common/immut/persistent_sorted_map_spec.spl:240:20` (before reaching nested `llrb_height` at line 594).
  - `rc.86 compile --format=native --backend=cranelift` on `persistent_sorted_map_spec.spl`: `rc=1` (HIR unresolved `expect`/`it`).
- **Hold reason:** Required `persistent_sorted_map_spec.spl` run on self-hosted compiler exited `1`. Left `verification_pending`.

#### 11. `smf_packaging_refuses_match_jump_table_2026-12-24` — HELD
- Ancestor check: `c31ed86c4` is an ancestor of `rc.86`.
- Passing checks on `linux_x86_64`:
  - `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s "$RC86" compile build/wave5g2_smf_obs/main.spl --format=smf -o /tmp/wave5g2_obs.smf` (imports `std.io_runtime` -> `lib.common.process.observation_v4`): `rc=0`, `2,409,868 bytes`, `phase=smf_package state=complete done=80/80`.
  - Built `/tmp/wave5g2_smf_run` from `src/app/smf_run/main.spl` using `rc.86` (`--backend llvm --runtime-bundle core-c-bootstrap --entry-closure`): `rc=0`, `1,770,520 bytes`.
  - Executed `/tmp/wave5g2_smf_run /tmp/wave5g2_obs.smf`: `rc=0`, stdout `smf-io-runtime-ok`.
- Failing blocker check:
  - `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- timeout 300s sh scripts/check/check-smf-image-native.shs --runner /tmp/wave5g2_smf_run --compiler "$RC86" --work build/wave5g2_smf_work`
  - Exit code: `1` (`FAIL — 22 check(s) run, failed: name-table`). All 14 compiled SMF programs and library/wrongarch/damaged checks passed (21/22), but `name-table` failed because `rc.86`-built `simple_smf_run` lacked 19 symbols from `src/runtime/runtime_alloc_observer.c` (`rt_collection_get`, `rt_dict_has`, `rt_object_field_get`, `rt_string_hash`, `rt_value_add/cmp/div/format/ge/gt/hash/is_uint/le/lt/mod/mul/ne/neg/sub`).
  - Additionally, `.md` "Done when" notes no dedicated `_spec.spl` packages `lib.common.process.observation_v4` itself.
- **Hold reason:** `check-smf-image-native.shs` exited `1` (`name-table` failure on `rc.86`-built runner; requires Stage-3a/P4 runner). Left `verification_pending`.

#### 12. `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13` — HELD
- Command:
  `SIMPLE_LIB=src SIMPLE_BINARY="$RC86" systemd-run --user --scope -p MemoryMax=6G -- /usr/bin/time -v timeout 300s "$RC86" run test/01_unit/compiler/backend/interpreter_backend_index_store_owned_spec.spl`
  - Exit code: `124` (300s timeout; elapsed `5:00.28`, peak RSS `4,151,704 KiB` = `3.96 GiB` at `phase=hir done=191/544`).
- **Hold reason:** Timed out at 300s after only 191/544 HIR modules without completing HIR lowering or executing examples under 6 GB; referenced commit `387ad1e4421` is not an ancestor of `rc.86`. Left `verification_pending`.

#### 13. `text_accum_release_walk_grows_cfg_2026-12-24` — HELD
- Ancestor check: `5e425f784d` is an ancestor of `rc.86`.
- Command 1 (`test/01_unit/compiler/mir/text_accum_release_spec.spl` on fresh seed):
  - Exit code: `1` (`outcome=ERROR declared>=15 executed=0 passed=0 failed=0`, `Results: 1 total, 0 passed, 1 failed`).
- Command 2 (`rc.86` native-build of standalone `tar_site_reachable` CFG-invariance probe importing `compiler.mir.array_move.text_accum_release_v1`):
  - Exit code: `124` (300s timeout during compiler-closure surface parse).
- **Hold reason:** Reproducer spec failed on fresh seed, native probe build timed out at 300s, blocker specifies post-P4 self-hosted compiler verification, and no distinct second `_spec.spl` exists for `tar_site_reachable` CFG invariance. Left `verification_pending`.
