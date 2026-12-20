# file_set_mode(_, 0o600) is a successful no-op on Windows (2026-12-15)

Status: PARTLY FIXED — every literal `file_set_mode(_, 0o600)` call under `src/`
is fixed (7 modules below); `file_atomic_write_mode(_, _, 0o600)` writers, their
specs' `file_mode_bits == 0o600` assertions, and private directories are still OPEN.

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

### Follow-up (work/goal-hostmode2): the remaining 5 callers

Same pattern, POSIX unchanged (chmod 0600 and `rt_file_mode == 0o600`; every
check kept, error codes unchanged):

- `src/os/apps/smux/runtime_binding_store_v3.spl` — restrict the staged record;
  the owner-only readback (staged and published) is no longer POSIX-only, so
  Windows now enforces it. Binding artifacts stored on Windows before this fix
  are refused (`binding-artifact-mode`) at the final check.
- `src/lib/nogc_sync_mut/orchestration/host_enrollment_claim_v1.spl` — the claim
  (:86) and `host_claim_publish_v1`. Newly found: the claim root objects and the
  claim rewrite go through `file_atomic_write_mode(_, _, 0o600)`; the atomic
  replace discards a DACL set at :86, and that writer's Windows owner-only lane
  is runtime-dependent (see OPEN), so the publish path now restricts too (a
  redundant chmod 0600 on POSIX).
- `src/lib/nogc_sync_mut/orchestration/host_local_root_v1.spl` —
  `host_local_publish_new_v1`.
- `src/lib/nogc_sync_mut/orchestration/host_parent_budget_v1.spl` — restrict +
  readback of the staged record, the published record and the load check.
- `src/lib/nogc_sync_mut/orchestration/host_service_reconciliation_v2.spl` —
  restrict + readback of the staged receipt and the published receipt.

Evidence (Windows, seed interpreter `simple-local-20261205-lazyjit-beta.exe`):
- `test/01_unit/os/apps/smux/runtime_binding_store_v3_spec.spl` 2/2 before and
  after (after: the unconditional DACL check runs on the staged and the
  no-replace-published file and holds); `runtime_primary_store_v4_spec.spl` 3/3
  before and after.
- The orchestration specs do not reach the changed code on this host; their
  failing examples and first errors are identical before and after:
  `host_enrollment_claim_spec` 0/5, `host_local_command_spec` 1/6,
  `host_parent_budget_spec` 0/5, `host_parent_budget_owned_v2_spec` 0/6 — all
  stop in the fixture (`host_enrollment_claim_fixture_v1.spl:126`
  `local-policy-root-not-private`); `host_service_reconciliation_spec` 2/8 —
  `unknown extern function: rt_windows_private_alloc_v1` (prebuilt seed). The
  Windows behaviour of these four modules is UNVERIFIED.

## OPEN — still affected

- `file_atomic_write_mode(_, _, 0o600)` on Windows: the current seed source
  (`interpreter_extern/file_io.rs` `atomic_write_file_mode`, `cfg(windows)`)
  routes owner-only modes to `rt_hosted_fs_private_atomic_write_utf8`
  (private DACL before the first byte); whether the prebuilt
  `simple-local-20261205` seed carries it, and whether its DACL satisfies
  `secret_file_is_owner_only_v1`, is UNVERIFIED. Their specs still assert
  `file_mode_bits(_) == 0o600`, which cannot hold on Windows
  (`controller_dispatch_config_spec.spl:83-108`,
  `host_execution_common_contract_spec.spl:69,124`, fixture
  `controller_dispatch_config_native_probe.spl:89-90`). Writers:
  `src/app/ci/pipeline_runner.spl`,
  `src/lib/nogc_async_mut/container/providers/linux/engine_exec_record_v3.spl`,
  `src/lib/nogc_async_mut/container/providers/linux/oci_runtime_v1.spl`,
  `src/lib/nogc_sync_mut/orchestration/controller_dispatch_config_v1.spl`,
  `desired_input_objects_v1.spl`, `host_execution_archive_v3.spl`,
  `host_execution_intent_v1.spl`, `host_execution_observation_v2.spl` (same dir).
- The orchestration fixture fails on Windows with `local-policy-root-not-private`
  (`test/fixtures/orchestration/host_enrollment_claim_fixture_v1.spl:126`), which
  blocks every spec above from reaching the fixed code. Cause:
  `src/lib/nogc_sync_mut/io/local_authority_policy_v1.spl:126`
  `file_mode_bits(root) != 0o700` (a directory mode, synthesized on Windows) —
  the private-directory gap below.
- Directories created with `rt_mkdir(_, 0o700)` (`directory_create_private`) are
  likely not private on Windows either, and `host_enrollment_claim_spec` still
  asserts `file_mode_bits(root) == 0o700`, which cannot hold on Windows.

### Follow-up (work/win-private-writers-20261216): the eight `file_atomic_write_mode` writers

Each writer now also calls `secret_file_restrict_v1(path)` on the written (or staged)
file and fails with its existing error code when it returns false (redundant chmod
0600 on POSIX; protected current-user DACL on Windows). Staged files are restricted
before the hard link / no-replace publish. Fixed: `app/ci/pipeline_runner.spl`
(stdout + receipt), `engine_exec_record_v3.spl`, `oci_runtime_v1.spl` (3 sites),
`controller_dispatch_config_v1.spl`, `desired_input_objects_v1.spl`,
`host_execution_archive_v3.spl`, `host_execution_intent_v1.spl`,
`host_execution_observation_v2.spl` (2 sites).
Retry path: the four existing-file branches (desired object, archive, intent,
observation) now also restrict an already-present file, so a failed restrict is
sticky across retries. Staged files are removed on every failure path.
Window: direct-to-path sites (`pipeline_runner.spl:339-340`, `oci_runtime_v1.spl:1825/1872`,
`engine_exec_record_v3.spl:111`, `host_execution_observation_v2.spl:218`, and the first-create
path of the desired-object, archive, intent and observation stores) restrict AFTER the
atomic publish, so every create/overwrite has a window (same as #17463). A failed restrict
at a direct-to-path site returns an error but leaves the unrestricted file on disk; the
retry restricts it (sticky) but nothing removes it. On POSIX the exists-branch restrict can
fail an otherwise idempotent put when the file is owned by another uid or the filesystem is
read-only; accepted as fail-closed because these stores sit under same-owner 0700 roots.
In `desired_object_put_v1` the no-follow read runs before the restrict, so a planted
symlink is rejected before `chmod` could follow it. Other specs' `file_mode_bits == 0o600`
assertions are untouched and still fail on Windows (`host_execution_common_contract_spec`
3/5, `expected 420 to equal 384`); no baseline run on `origin/release/1.0.0` was made to
confirm they predate this change.
Spec: `controller_dispatch_config_spec.spl` file-mode assertions use
`secret_file_is_owner_only_v1`, but `controller_dispatch_config_v1` is unobservable on
Windows: the module fails closed at `file_mode_bits(root) != 0o700` (line 47). New
`desired_object_owner_only_spec.spl` pre-creates the object unrestricted, calls
`desired_object_put_v1`, asserts owner-only afterwards; 1/1 on the Windows seed only,
and it fails 0/1 with the exists-branch restrict removed. The seed's atomic writer
already applies a protected DACL (`interpreter_extern/file_io.rs` ~1583-1610), so the
gap closed here is the retry/exists path and non-seed writers.
Still OPEN: private directories (`file_mode_bits(root) != 0o700` in
`controller_dispatch_config_v1.spl:47`, `io/local_authority_policy_v1.spl:126`); the
dispatch spec still fails 8/9 on Windows with `dispatch-root-not-private`. Durable gap:
the native Rust runtime (`src/compiler_rust/runtime/src/value/sffi/file_io/file_ops.rs`
~:637) only sets the read-only bit for the mode.
`rt_package_chmod` weak fallback (`runtime_core_host_services.c` ~:185): POSIX does a real
chmod (0 / -1); the pre-fa97ebcaa21 core-only weak variant and the `_WIN32` branch return 0
unconditionally, so a core-only link reports success without restricting. Not changed;
`secret_file_restrict_v1` avoids it on Windows by using the ACL path.

### Follow-up (2026-12-17, work/host-execution-common-owner-only-spec-20261217)

- **Spec update:** `test/03_system/app/orchestrator/feature/host_execution_common_contract_spec.spl`
  now asserts `secret_file_is_owner_only_v1` for the intent, observation, and inspection
  stores (matching `host_helper_owner_spec.spl` and `controller_dispatch_config_spec.spl`;
  POSIX stays exact `mode == 0o600`, Windows checks protected single-ACE current-user
  DACL) and passes 5/5 on Windows.
- **Private-directory (`0o700`) audit:**
  `src/lib/nogc_sync_mut/io/local_authority_policy_v1.spl:126`
  (`local-policy-root-not-private`) and
  `src/lib/nogc_sync_mut/orchestration/controller_dispatch_config_v1.spl:47`
  (`dispatch-root-not-private`) are documented POSIX-only path-mode loaders that
  intentionally fail closed on Windows (pinned by
  `test/01_unit/lib/nogc_sync_mut/fs/host_path_local_root_spec.spl:181`), because Windows
  private state is owned by handle-relative `io.windows_private_file_v1` in
  `orchestration.host_windows_deployment_v2`. Admitting Windows path-mode roots there
  would weaken TOCTOU isolation and violate the pinned contract; left intentionally
  untouched.
- **Native probe fixture update:**
  `test/fixtures/orchestration/controller_dispatch_config_native_probe.spl` (lines 90-91,
  formerly 89-90) now also uses `secret_file_is_owner_only_v1` for the two `0o600` file
  assertions (`dispatch-config.sdn` and `authority-policy.sdn`), while leaving the
  POSIX-only `0o700` root check untouched.
