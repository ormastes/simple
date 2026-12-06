# macOS Seatbelt Container Live Specification

> System specification manual for real macOS Seatbelt (`sandbox-exec`) containment, Pure-Simple immutable-store view execution (`pure_macos_seatbelt_runtime_v1`), typed `api_v2` / `MacOsSeatbeltAdapterV1` lifecycle, and `container_backend_candidates_macos_v1` selection.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

## Overview

- **Darwin Seatbelt SOSIX Owner (`darwin_seatbelt_contain_owner_v1`)**: Backs `sosix/macos/{containment_v1,contained_write_v1}.spl` without adding files or exports under `sosix/macos/` and with zero new `rt_*` C externs. Enforces write confinement (`(deny file-write*)` + canonical `/bin/realpath` `writable_dirs` allows + trailing `readonly_dirs` denies), network isolation (`(deny network*)`), dedicated session/process-group cancellation (`process_spawn_session` + `process_kill_tree_result`), SHA-256 program verification, and live macOS canary qualification.
- **Pure-Simple macOS Seatbelt Runtime (`pure_macos_seatbelt_runtime_v1`)**: Sibling to `pure_appcontainer_runtime_v1`. Materializes a hardlinked read-only `lower/` + writable `upper/` `StorageViewV1` over `ImmutableStoreV1`, executes confined workloads under `sosix/macos/containment_v1` with `native-sandbox` isolation, checks `container_capability_v1_admission_reason` fail-closed before allocating runtime state, and tears down view and attempt directories with zero residue.
- **Provider & Facade Integration (`seatbelt_provider_v1`, `api_v2`, `api_v2_macos`, `backend_select_v1`)**: Preserves `simple_container_open_v2("macos-seatbelt-process", ...)` fail-closed semantics while adding live `MacOsSeatbeltAdapterV1` host observation/qualification/execution, typed `simple_container_observe_macos_seatbelt_v2` / `simple_container_open_macos_seatbelt_v2`, `SimpleContainerOwnerV2.MacOsSeatbelt`, and `container_backend_candidates_macos_v1`.

## Scenarios

### macOS Seatbelt live container runtime

#### qualifies live macOS Seatbelt host and enforces view confinement with zero residue

- Qualify the running macOS host with `pure_macos_seatbelt_qualify_v1`
  - Expected: `qres.evidence_revision` starts with `"macos-seatbelt:"`
  - Expected: `qres.write_confinement_observed.value` equals `true`
  - Expected: `sup.network_isolation.value` equals `true`
  - Expected: `qres.launch_observed.value` equals `true`
  - Expected: `qres.cleanup_observed.value` equals `true`
  - Expected: `qres.read_confinement_observed.value` equals `false`
- Run confined `/bin/sh` workload over an `ImmutableStoreV1` split view
  - Expected: `res.status` equals `"exited"`, `res.exit_code.value` equals `0`, `res.cleanup_ok.value` equals `true`
  - Expected: `res.linked_count >= 1`
  - Expected: `res.stdout` contains `"LOWER_IMMUTABLE"`, `"OUTSIDE_DENIED"`, and `"NET_DENIED"`
  - Expected: `file_read(base_dir + "/inside.txt")` equals `"IMMUTABLE_CONTENT"` and outside escape file does not exist
  - Expected: view directory and attempt directory are removed on teardown
- Verify fail-closed rejection when caller requires unprovided `required_memory_hard_limit`
  - Expected: `refused.status` equals `"rejected"` with non-empty `refused.reason`

#### executes typed api_v2 macOS Seatbelt lifecycle and keeps generic open_v2 fail-closed

- Observe and open via `simple_container_observe_macos_seatbelt_v2` and `simple_container_open_macos_seatbelt_v2` while verifying generic `simple_container_open_v2` stays refused
  - Expected: `simple_container_open_v2("macos-seatbelt-process", ...)` returns `Err`
  - Expected: `simple_container_backend_v2(owner)` equals `"macos-seatbelt-process"`
- Execute `prepare -> create -> start -> wait -> logs -> destroy -> absence -> execution_user -> close`
  - Expected: every phase succeeds (`"ok"`), `wait` reports `exit_code == 0`, `logs` contains `"MACOS_SEATBELT_LIVE_OK"`
  - Expected: `simple_container_absence_v2` returns `"exact-native-object-absence-v1"` receipt and `simple_container_execution_user_v2` returns `"exact-native-execution-user-v1"` receipt
  - Expected: `simple_container_close_v2` releases the owner cleanly and removes `state_root/attempts/pod-sys-a1`

#### selects macos-seatbelt-process via container_backend_candidates_macos_v1 and refuses off-host

- Qualify live Seatbelt capability report and select among macOS candidates
  - Expected: `sb_report.launch_qualified.value` equals `true`
  - Expected: `container_backend_select_v1` admits `"macos-seatbelt-process"` on `"macos"`
  - Expected: `container_backend_candidates_macos_v1("linux", ...)` returns empty list `[]`

</details>
