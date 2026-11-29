# Pure AppContainer Confinement V1 Specification

> System specification manual for Windows AppContainer real confinement qualification, capability report mapping (`filesystem_confinement`), and fail-closed container execution over an immutable-store view (`pure_appcontainer_runtime_v1`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Pure AppContainer Confinement V1 Specification

## Overview

- **Backend support (`pure_appcontainer_support_v1`)**: Reports `"windows-appcontainer+job"` on Windows with `write_confinement: true`, `read_confinement: true`, `kill_all_descendants: true`, `unprivileged: true`, and `memory_hard_limit: false` (off Windows returns `sosix_contain_support_none_v1("windows-appcontainer+job")`).
- **Capability report gate (`pure_container_capability_report_v1`)**: `report.filesystem_confinement` is `true` **only** when both `support.write_confinement` and `support.read_confinement` are `true` **and** `evidence.read_confinement_observed` is `true`. Pairing the same evidence with `sosix_contain_support_v1()` (`windows-job+restricted-token`, where `read_confinement` is `false`) or with `read_confinement_observed == false` keeps `filesystem_confinement` `false`.
- **Host qualification (`pure_appcontainer_qualify_v1`)**: Runs `windows_appcontainer_confinement_probe_run_v1` inside a capability-free AppContainer SID. Only `WindowsAppContainerConfinementVerdictV1.Confined` produces a non-empty `evidence_revision` (`pure:...`) and sets `read_confinement_observed`, `write_confinement_observed`, `launch_observed`, and `cleanup_observed` to `true`. `NotConfined` returns all-false evidence with an empty `evidence_revision`.
- **Fail-closed workload execution (`pure_appcontainer_run_v1`)**: Checks `container_capability_v1_admission_reason(report, spec.requirement)` before preparing any view or launching any child, prepares a per-container `StorageViewV1` (`container_view_create_v1`), runs the child under `sosix_app_sandbox_run_v1` with `readonly_dirs: [stage_dir, view.lower_dir]` and `writable_dirs: [view.upper_dir]`, and tears down the view (`container_view_remove_v1`) with zero residue.
- **Probe staging**: The system spec compiles a minimal `KERNEL32`-only native probe (`probe.exe`) inside `STAGE` when `clang`/`gcc` is available (falling back to `seed.exe` + `test/fixtures/container/app_sandbox_probe.spl`) so AppContainer children run reliably even when the host test runner executes on an isolated desktop (`WinSta0\exebox-*`) that denies `user32.dll` initialization.

## Scenarios

### pure appcontainer qualification and capability report

#### qualifies Windows AppContainer read confinement via pure_appcontainer_qualify_v1

- Verify host setup and AppContainer probe qualification
  - Expected: `SETUP_OK` equals `true`
  - Expected: `QUALIFIED_EVIDENCE.read_confinement_observed.value` equals `true`
  - Expected: `QUALIFIED_EVIDENCE.write_confinement_observed.value` equals `true`
  - Expected: `QUALIFIED_EVIDENCE.launch_observed.value` equals `true`
  - Expected: `QUALIFIED_EVIDENCE.cleanup_observed.value` equals `true`
  - Expected: `QUALIFIED_EVIDENCE.evidence_revision` starts with `"pure:"`
- Verify an unconfined probe target yields all-false unqualified evidence
  - Expected: `UNCONFINED_EVIDENCE.read_confinement_observed.value` equals `false`
  - Expected: `UNCONFINED_EVIDENCE.write_confinement_observed.value` equals `false`
  - Expected: `UNCONFINED_EVIDENCE.launch_observed.value` equals `false`
  - Expected: `UNCONFINED_EVIDENCE.cleanup_observed.value` equals `false`
  - Expected: `UNCONFINED_EVIDENCE.evidence_revision` equals `""`

#### reports filesystem_confinement true on qualified AppContainer and false on job+token or unmeasured read

- Map qualified AppContainer support and evidence
  - Expected: `appc_support.mechanism` equals `"windows-appcontainer+job"`
  - Expected: `appc_support.read_confinement.value` equals `true`
  - Expected: `appc_report.filesystem_confinement.value` equals `true`
  - Expected: `appc_report.launch_qualified.value` equals `true`
  - Expected: `appc_report.ephemeral_cleanup.value` equals `true`
- Map job+restricted-token support with the same evidence and confirm `filesystem_confinement` stays false
  - Expected: `job_report.filesystem_confinement.value` equals `false`
- Confirm `read_confinement_observed == false` keeps `filesystem_confinement` false
  - Expected: `unmeasured_report.filesystem_confinement.value` equals `false`

### pure appcontainer workload confinement and fail-closed admission

#### allows reading a file inside the immutable-store view and writing in upper

- Run AppContainer child reading `lower/inside.txt` from the materialized store view
  - Expected: `pos_read.reason` equals `""`
  - Expected: `pos_read.status` equals `"exited"`
  - Expected: `pos_read.exit_code.value` equals `0`
  - Expected: `pos_read.cleanup_ok.value` equals `true`
  - Expected: `pos_read.report.filesystem_confinement.value` equals `true`
  - Expected: `pos_read.report.readonly_file_backing_reuse.value` equals `true`
- Run AppContainer child writing `created.txt` inside its granted upper directory
  - Expected: `pos_write.reason` equals `""`
  - Expected: `pos_write.status` equals `"exited"`
  - Expected: `pos_write.exit_code.value` equals `0`
  - Expected: `pos_write.stdout` contains `"TARGET allow"`
  - Expected: `pos_write.cleanup_ok.value` equals `true`

#### denies reading a host-readable outside file while host confirms it exists before and after

- Verify host can read the outside file before launching the AppContainer workload
  - Expected: `host_readable(outside_file)` equals `true`
- Attempt to read the outside file from inside the confined AppContainer workload
  - Expected: `neg.reason` equals `""`
  - Expected: `neg.status` equals `"exited"`
  - Expected: `neg.exit_code.value` equals `WINDOWS_APPCONTAINER_NOT_READABLE_EXIT_V1` (`5`)
  - Expected: `neg.cleanup_ok.value` equals `true`
- Verify host still reads the outside file after teardown
  - Expected: `host_readable(outside_file)` equals `true`

#### refuses unqualified or read-unobserved requests before preparing any view

- Refuse empty evidence when `filesystem_confinement` is required
  - Expected: `refused_empty.status` equals `"rejected"`
  - Expected: `refused_empty.reason` equals `"capability-evidence-missing"`
  - Expected: `refused_empty.cleanup_ok.value` equals `true`
  - Expected: `is_dir(VIEW_ROOT + "/appc-refuse-empty")` equals `false`
- Refuse evidence with `read_confinement_observed == false` before launching
  - Expected: `refused_no_read.status` equals `"rejected"`
  - Expected: `refused_no_read.reason` equals `"filesystem-confinement-missing"`
  - Expected: `refused_no_read.cleanup_ok.value` equals `true`
  - Expected: `is_dir(VIEW_ROOT + "/appc-refuse-noread")` equals `false`

#### leaves zero view or temporary directory residue after all runs

- Verify `VIEW_ROOT` has zero entries and remove temporary `BASE` directory
  - Expected: `tree_entries(VIEW_ROOT)` equals `0`
  - Expected: `dir_remove_all(BASE)` equals `true`
  - Expected: `is_dir(BASE)` equals `false`

</details>
