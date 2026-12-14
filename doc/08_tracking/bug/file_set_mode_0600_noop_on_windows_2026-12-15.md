# file_set_mode(_, 0o600) is a successful no-op on Windows (2026-12-15)

Status: PARTLY FIXED — fixed in the 2 modules below; 5 other callers OPEN.

## Symptom

`test/03_system/app/orchestrator/feature/host_helper_owner_spec.spl` failed 2 of 7
examples on Windows with `expected 420 to equal 384` (0o644 vs 0o600).

## Causes

- **Writer:** `file_set_mode` (`src/lib/nogc_sync_mut/file_system/permissions.spl`)
  calls `rt_package_chmod`, which returns success and does nothing on Windows
  (`src/runtime/runtime_package_chmod.c` `_WIN32` branch; Rust twin
  `src/compiler_rust/runtime/src/value/sffi/package.rs` `not(unix)` branch). Files
  meant to be private kept the parent directory's inherited, readable ACL.
- **Reader:** `rt_file_mode` (seed `interpreter_extern/file_io.rs`) synthesizes
  0o644 / 0o444 from the read-only attribute on non-unix hosts, so
  `file_mode_bits(p) == 0o600` can never hold on Windows, even for a private file.
  Not patched (prebuilt seed).

## Fixed (scope of this record's fix claim)

Both now use SOSIX `secret_file_restrict_v1` (chmod 0600 on POSIX, protected
single-ACE current-user DACL on Windows; canonical paths mapped with
`host_path_native` on Windows only):

- `src/lib/nogc_sync_mut/orchestration/host_helper_request_v1.spl` —
  `helper_request_publish_v1` (removes the created file when restriction fails).
- `src/lib/nogc_sync_mut/task_runner/distributed_operation_journal_v2.spl` —
  legacy-path `operation_publish_held_v3` (restricts the staged file before the
  no-replace publish).

Evidence (Windows, seed interpreter):
- Reproducer: `host_helper_owner_spec.spl` now asserts `secret_file_is_owner_only_v1`
  (exactly `mode == 0o600` on POSIX). With only the spec changed: 5/7 (`got false`),
  so the files were really not private. With the fix: 7/7. The journal-published
  execution proof is covered by the same spec (`host-helper-execution-proofs/`).
- Generalization: `test/01_unit/lib/nogc_sync_mut/sosix/secret_file_v1_spec.spl`
  example "restrict and check accept a canonical /tmp path on Windows" — 6/7 on the
  source without `host_path_native`, 7/7 with it.

## OPEN — other callers still affected

- Silent no-op (file stays readable on Windows, call reports success):
  - `src/lib/nogc_sync_mut/orchestration/host_enrollment_claim_v1.spl:86`
  - `src/lib/nogc_sync_mut/orchestration/host_local_root_v1.spl:123`
  - `src/os/apps/smux/runtime_binding_store_v3.spl:50`
- Read back `file_mode_bits != 0o600`, so they always fail on Windows:
  - `src/lib/nogc_sync_mut/orchestration/host_parent_budget_v1.spl:168` (also :173, :188)
  - `src/lib/nogc_sync_mut/orchestration/host_service_reconciliation_v2.spl:122` (also :131)

Unblock: move each to `secret_file_restrict_v1` / `secret_file_is_owner_only_v1`
(mind the `sosix-base` unit placement in `scripts/check/lib_unit_graph/unit_map.txt`).
Directories created with `rt_mkdir(_, 0o700)` (`directory_create_private`) are
likely not private on Windows either; unverified.
