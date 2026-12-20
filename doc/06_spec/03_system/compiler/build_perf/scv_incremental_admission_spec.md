# SCV Incremental Admission Specification

> Validates lockless, near-zero-cost warm SCV admission across `compile_source_inventory`, `compile_incremental_admission`, `source_authority`, and `native_build_warm_receipt`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / Build Performance |
| Status | Active |
| Design | `doc/05_design/compiler/scv/lockless_refresh.md` |
| Source | `test/03_system/compiler/build_perf/scv_incremental_admission_spec.spl` |
| Updated | 2026-12-07 |

## Overview

`scv_incremental_admission` eliminates repeated Git subprocess executions and redundant inventory hash/decode passes on warm unchanged closures while keeping SCV admission 100% lockless and fail-closed:

- **Single Admitted-Generation Handle Reuse:** `CompileSourceAdmittedHandleV1` carries normalized path index (`normalized_path_index`), logical-file index (`logical_file_index`), directory presence index (`known_dirs`), and memoized tool manifest identity (`CompileSourceToolManifestIdentityV1`) across coordinator, `source_authority`, and `native_build_warm_receipt`.
- **Incremental Dirty-Path, Witness & Negative-Lookup Journal:** `ScvIncrementalJournalV1` persists content-addressed dirty digests, untracked paths, directory membership digests, symlink targets, dependency witnesses, and negative lookups; automatically runs full Git reconciliation on `overflow`, `unknown`, or `checkout_reset`; and isolates `commit_only` mode from uncommitted worktree edits.
- **Early Exact-Artifact Return:** `native_build_warm_try_early_restore_v1` and `native_build_warm_artifact_restore_revalidated_v1` revalidate publication on the admitted generation and restore missing output executables atomically before worker or graph startup with `0` compile/link actions.
- **Telemetry Counters:** `ScvAdmissionTelemetryV1` tracks `git_execs`, `stat_calls`, `open_calls`, `read_calls`, `hash_calls`, `decode_calls`, `dir_visits`, `generation_reuse_hits`, `lock_attempts`, `lock_waits`, `retries`, and `decoded_rows`.
- **Projected Decode:** `compile_source_inventory_read_projected_v1` and `compile_source_inventory_read_admitted_projected_v1` verify the inventory SHA-256 once and decode only rows matching explicit `--source` / entry prefixes, keeping narrow builds `O(selected)` instead of decoding the full repository inventory.

## Scenarios

### REQ-SCV-INC-01 — Unchanged Exact Hit Runs Zero Compile/Link Actions and Zero Git Execs

- Initializes a git checkout, admits an initial generation, and promotes a warm executable artifact receipt.
- Re-runs incremental admission, `compiler_source_authority_admitted_handle_v1`, and `native_build_warm_try_early_restore_v1`.
- Verifies `compile_actions == 0`, `link_actions == 0`, `git_execs == 0`, `lock_attempts == 0`, `lock_waits == 0`, `disk_source_hashes == 0`, `snapshot_manifest_reads == 0`, `generation_reuse_hits > 0`, and memoized tool manifest hit.

### REQ-SCV-INC-02 — Missing Output Restores Exact Cached Executable Without Recompilation

- Deletes the output binary and its launch metadata sidecar after promoting the warm artifact.
- Invokes `native_build_warm_try_early_restore_v1(..., require_current_match: true)`.
- Verifies publication revalidation succeeds, the exact cached executable and launch sidecar are restored atomically (`missing_output_restored == true`), and `compile_actions == 0`, `link_actions == 0`, `git_execs == 0`.

### REQ-SCV-INC-03 — Same-Length Source Edit with Preserved Mtime Invalidates and Yields New Checksum

- Overwrites an admitted source file with an equal-length body and restores the exact original OS `LastWriteTime`.
- Asserts identical `file_size_raw` and `file_modified_time`, then invokes `scv_incremental_probe_paths_v1` and `native_build_warm_receipt_prepare_with_snapshot_v1`.
- Verifies content-based invalidation (`changed == true`, `hit == false`), new inventory generation/digest, and distinct promoted receipt checksum.

### REQ-SCV-INC-04 — Newly Added Import Invalidates Negative Lookup and Overflow Reconciles

- Records a negative lookup (`src/new_import.spl` -> `src/main.spl`) and dependency witness (`src/main.spl` -> `["src/util.spl"]`).
- Creates `src/new_import.spl` and feeds a `"created"` event: verifies `invalidated_dependents` contains `"src/main.spl"` with `git_execs == 0`.
- Verifies `"symlink_retargeted"` invalidation and automatic full reconciliation (`reconciled == true`, `git_execs > 0`, `watcher_state == "ok"`) on `"overflow"`.

### REQ-SCV-INC-05 — Concurrent Generation Capture Consistency and Commit-Only Isolation

- Exercises lockless CAS concurrent generation capture via `scv_incremental_concurrent_capture_v1`: verifies pinned generation G0 remains readable, winner advances to G1, follower retries (`retries_observed > 0`) onto G1 and publishes G2 with both entries intact, and zero `*lock*` files exist.
- Exercises `commit_only = true`: verifies uncommitted edits and untracked files are ignored across incremental events, path probes, and `checkout_reset` until committed to `HEAD`.

### REQ-SCV-INC-06 — Projected Decode and Cross-Process Early Warm Hit

- Publishes a 62-row repository inventory alongside a 2-file narrow `tmp/hello_seed` target.
- Verifies `compile_source_inventory_read_projected_v1` decodes only the `2` rows matching `tmp/hello_seed` (`decoded_rows == 2`, `git_execs == 0`).
- Promotes a warm receipt for `--source .../tmp/hello_seed`, clears all process memos and `SIMPLE_SCV_*` env vars to simulate a fresh process, deletes the output binary, and invokes `native_build_warm_try_early_restore_v1`: verifies exact restoration (`missing_output_restored == true`, `compile_actions == 0`, `link_actions == 0`, `git_execs == 0`, `decoded_rows < 20`) and immediate invalidation on live disk edits.
