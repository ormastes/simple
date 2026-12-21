# Wave G2 Verification Evidence — Seed Test Runner / Traceability / Manifest VP Bugs (2026-12-21)

- **Lane:** Wave G Lane G2 (`work/rel100-carbon-wave-g2-seed-runner-vp-20261221`)
- **Base commit (`G_BASE`):** `c23de26135515b4a9963467718abc1f849deb40d`
- **Host / environment:** `linux_aarch64_gb10` (NVIDIA GB10 GPU)
- **Tip Rust Seed (`<tip-seed>`):** `sha256:a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`
- **Phase 0 Cargo Test (run serially at `G_BASE`, not re-run in lane):**
  - `cargo test -p simple-compiler --lib interpreter_call::bdd`: **14/14 PASS** (`0.00s`, `RC=0`), including `two_failing_expects_in_one_example_both_reported`, `huge_failure_message_is_bounded`, `failures_are_bounded_with_more_note`, `totals_accumulate_and_survive_count_reset`, `bdd_dsl_names_cover_builtin_arms`, and `serializes_authoritative_snapshot`.

## Disposition Summary

| Bug ID | Priority | Scope | Disposition | Live Evidence at `G_BASE` |
|---|---|---|---|---|
| `test_runner_drops_example_names_after_21_2026_11_10` | P2 | `configuration_specific/reviewed` (`testing.spipe`, `verification`) | **CLOSED (`fixed`)** | Cargo `interpreter_call::bdd` 14/14 PASS (Phase 0); `mir_lowering_new_spec.spl` 32/32 PASS (`RC=0`, `277ms`); new prevention spec `test_runner_bounded_failure_preserves_names_spec.spl` 2/2 PASS (`RC=0`, `931ms`) |
| `trace_seed_interp_refuses_owned_process_v3_2026-11-06` | P2 | `configuration_specific/reviewed` (`interpreter.eval`, `verification`) | **HOLD (`verification_pending`)** | `mod.rs:2241-2274` still stubs `start_pinned_value`, `observation_value`, `set_capture_limits_value`, `capabilities_value`, and pin helpers; `trace_query_p0_spec.spl` 3/12 (`RC=1`), `trace_query_authority_spec.spl` 2/4 (`RC=1`), `trace_query_refs_spec.spl` 0/3 (`RC=1`) due to missing locator `src/lib/nogc_sync_mut/test_runner/test_db_compat.spl` |
| `trace_seed_lacks_owned_process_v3_adapter_2026-11-06` | P2 | `configuration_specific/reviewed` (`toolchain.bootstrap_seed`, `verification`) | **HOLD (`verification_pending`)** | Tracks Windows `bin/simple.exe` seed redeploy (cannot verify on `linux_aarch64_gb10`); tip Linux seed has basic `process_owned_v3.rs` marshalling (`no invalid 4-word receipt`), but `trace_query_p0_spec.spl` still fails 3/12 due to missing locator `src/lib/nogc_sync_mut/test_runner/test_db_compat.spl` |
| `source_manifest_membership_unicode_byte_slice_2026_11_14` | P2 | `common/reviewed` (`compiler.driver`, `verification`) | **HOLD (`verification_pending`)** | Newly classified; `source_manifest_membership_spec.spl` 1/1 PASS (`RC=0`); `source_manifest_ordered_merge_spec.spl` 6/6 PASS (`RC=0`); held because explicit exit criterion requires full Stage-2/3 SCV compiler admission `native-build` using a rebuilt CLI |

## Detailed Live Measurements

### 1. `test_runner_drops_example_names_after_21_2026_11_10` — CLOSED (`fixed`)

- **Source inspected:** `src/compiler_rust/compiler/src/interpreter_call/bdd.rs:60-78` defines `MAX_BDD_FAILURE_MSG_BYTES = 2000` and UTF-8 char-boundary-safe `bound_bdd_failure` invoked by `push_bdd_failure`.
- **Phase 0 Cargo unit tests (`rust_cargo_test`, `stage=seed`):** `14/14 PASS` (`0.00s`, `RC=0`). No `artifact_digest` recorded on Cargo receipt.
- **Reproducer spec (`interpreter`, `stage=seed`, `<tip-seed>`):**
  - `SIMPLE_LIB=src <tip-seed> test test/01_unit/compiler/mir/mir_lowering_new_spec.spl --mode=interpreter`
  - Result: `32 total, 32 passed, 0 failed` (`RC=0`, `277ms`).
- **Prevention spec added (`interpreter`, `stage=seed`, `<tip-seed>`):**
  - Added `test/01_unit/lib/test_runner/test_runner_bounded_failure_preserves_names_spec.spl` using `std.spec.engine_probe.{run_under_engine}` (temp probes cleaned up before assertions).
  - Verifies 36-example ASCII ~320 KB failure truncates with `failure message truncated: ... bytes omitted]`, stays `< 65536` bytes, and preserves all 36 example names (`example_01_huge_failure` through `example_36_ok`).
  - Verifies 36-example multibyte UTF-8 (~491 KB Korean) failure truncates cleanly on a char boundary and preserves `example_22_ok` and `example_36_ok`.
  - Result: `2 total, 2 passed, 0 failed` (`RC=0`, `931ms`).
- **CU-015 satisfied:** `reproducer=test/01_unit/compiler/mir/mir_lowering_new_spec.spl`, `prevention=test/01_unit/lib/test_runner/test_runner_bounded_failure_preserves_names_spec.spl`.
- **Historical blocker row** `blk_cu015_two_spl_specs_post_dec05_seed` preserved intact in the shard.

### 2. `trace_seed_interp_refuses_owned_process_v3_2026-11-06` — HOLD (`verification_pending`)

- **Source inspected:** `src/compiler_rust/compiler/src/interpreter_extern/mod.rs:2210-2274`:
  - Basic opaque lifecycle (`rt_process_owned_v3_start_value`, `poll_value`, `input_value`, `cancel_value`, `result_value`, `collect_value`, `release_value`) IS wired to `process_owned_v3::*`.
  - **Still failing closed to unavailable stubs** (`mod.rs:2241-2274`):
    - `rt_process_owned_v3_capabilities_value` -> `system::rt_process_owned_v3_capabilities_unavailable`
    - `rt_process_owned_v3_set_capture_limits_value` -> `system::rt_process_owned_v3_adapter_unavailable`
    - `rt_process_owned_v3_observation_value` -> `system::rt_process_owned_v3_adapter_unavailable`
    - `rt_process_pin_executable_owned_value` (non-macOS) -> `system::rt_process_owned_v3_adapter_unavailable`
    - `rt_process_close_pinned_executable_owned_value` (non-macOS) -> `system::rt_process_owned_v3_adapter_unavailable`
    - `rt_process_pinned_executable_sha256_value` (non-macOS) -> `system::rt_process_owned_v3_adapter_unavailable`
    - `rt_process_pinned_executable_producer_sha256_value` (non-macOS) -> `system::rt_process_owned_v3_adapter_unavailable`
    - `rt_process_owned_v3_start_pinned_value` -> `system::rt_process_owned_v3_adapter_unavailable`
- **Live runs on `<tip-seed>` (`linux_aarch64_gb10`, `interpreter`, `stage=seed`):**
  - `test/03_system/app/traceability/feature/trace_query_p0_spec.spl`: `12 total, 3 passed, 9 failed` (`RC=1`). No `OwnedProcessV3 opaque adapter is unavailable` or `invalid 4-word receipt` error appeared; 8 failures reported `TRACE-WORKTREE-CAPTURE: select real repository-relative files without symlinks` and `git:HEAD` reported `TRACE-SNAPSHOT-INCOMPLETE: selected path is absent from immutable tree`.
  - `test/03_system/app/traceability/feature/trace_query_authority_spec.spl`: `4 total, 2 passed, 2 failed` (`RC=1`, `TRACE-WORKTREE-CAPTURE`).
  - `test/03_system/app/traceability/feature/trace_query_refs_spec.spl`: `3 total, 0 passed, 3 failed` (`RC=1`, `TRACE-WORKTREE-CAPTURE`).
  - `SIMPLE_LIB=src <tip-seed> run src/app/traceability/query_main.spl list requirements --snapshot=git:HEAD --format=sdn`: `RC=2`, `code: TRACE-SNAPSHOT-INCOMPLETE, message: "selected path is absent from immutable tree"`.
  - Root cause of the worktree/snapshot failure: canonical declaration `doc/08_tracking/trace/features/simple_traceability_sdn_slop.sdn` lists `src/lib/nogc_sync_mut/test_runner/test_db_compat.spl`, which is absent both on disk and in `HEAD` (now located under `src/app/test_runner/...` and `src/app/test_runner_new/`).

### 3. `trace_seed_lacks_owned_process_v3_adapter_2026-11-06` — HOLD (`verification_pending`)

- Record specifically targets deployed Windows `bin/simple.exe` missing the PR #7214 `process_owned_v3.rs` adapter.
- Host is `linux_aarch64_gb10`; Windows `bin/simple.exe` replacement and full Windows checkout re-verification cannot be performed here (`not_run` receipt recorded with empty `artifact_digest`).
- On `<tip-seed>` (`linux_aarch64_gb10`), basic `process_owned_v3.rs` marshalling is present (no `invalid 4-word receipt`), though `trace_query_p0_spec.spl` fails `3/12` due to the stale `test_db_compat.spl` locator documented above (and the index fixture scenario requires `scripts/check/check-trace-query-p0.shs`).

### 4. `source_manifest_membership_unicode_byte_slice_2026_11_14` — HOLD (`verification_pending`)

- **Classification added:** `applicability=common`, `component_id=compiler.driver`, `work_kind=verification`, `confidence=reviewed`, `root_owner_ref=src/app/compiler_entrypoint/source_manifest_membership.spl`.
- **Source inspected:** `src/app/compiler_entrypoint/source_manifest_membership.spl` consistently uses byte-oriented `substring(0, separator)` at all three separator-derived identity extractions.
- **Live runs on `<tip-seed>` (`linux_aarch64_gb10`, `interpreter`, `stage=seed`):**
  - `test/01_unit/app/compiler_entrypoint/source_manifest_membership_spec.spl`: `1 total, 1 passed, 0 failed` (`RC=0`, covers >32-row ordered merge with non-ASCII path `test/fixtures/lsp_utf8/données/módulo.spl`).
  - `test/01_unit/app/compiler_entrypoint/source_manifest_ordered_merge_spec.spl`: `6 total, 6 passed, 0 failed` (`RC=0`).
- **Why held:** Explicit exit criteria in both the `.md` record and `bug_fix_claims` require a full Stage-2/3 SCV compiler admission `native-build` using a rebuilt CLI (`not_run` receipt recorded with empty `artifact_digest`, explicit blocker `blk_scv_full_compiler_admission_build_20261221`).
