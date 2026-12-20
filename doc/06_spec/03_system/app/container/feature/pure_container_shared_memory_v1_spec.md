# Pure Container Shared Memory V1 Specification

> Two-container shared-base versus private-copy memory measurement and `ContainerCapabilityReportV1` capability diff for the pure-Simple Windows container backend (Increment 4).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

## Observed Windows Host Measurements (2026-11-29)

- Runner: `C:/dev/keep/seeds/simple-local-20261129a.exe test test/03_system/app/container/feature/pure_container_shared_memory_v1_spec.spl`
- Base payload size: `8388608` bytes (8 MiB, `big.bin`)
- **Shared base (`ctr-a` and `ctr-b` concurrently mapping hard-linked `lower/big.bin` to the same NTFS store object)**:
  - `proc_a_commit_delta`: `57344` bytes
  - `proc_b_commit_delta`: `53248` bytes
  - `total_commit_delta`: `110592` bytes (`< 4194304`)
  - `proc_a_working_set_delta`: `8523776` bytes
  - `proc_b_working_set_delta`: `8527872` bytes
- **Private unshared (two concurrent processes each reading a separate 8 MiB file into process heap)**:
  - `proc_a_commit_delta`: `8421376` bytes
  - `proc_b_commit_delta`: `8417280` bytes
  - `total_commit_delta`: `16838656` bytes (`> 12582912`)
  - `proc_a_working_set_delta`: `8568832` bytes
  - `proc_b_working_set_delta`: `8572928` bytes
- **Commit-charge savings (`private_unshared.total_commit_delta - shared_base.total_commit_delta`)**: `16728064` bytes (`> 8388608`)

### Honest Metric Distinction (`PrivateMemorySize64` vs `WorkingSet64`)

- `PrivateMemorySize64` (commit charge): read-only `MemoryMappedFile` views are backed by the NTFS file itself (section object) and incur near-zero private commit charge once `MemoryMappedFile` CLR types are warmed, whereas `File.ReadAllBytes` commits ~8 MiB+ per process in private virtual memory.
- `WorkingSet64` (resident working set): counts all resident pages mapped into a process's address space, including shared file-backed pages from the Windows OS cache. Both shared-base processes show ~8 MiB+ `WorkingSet64` growth when touching every page, proving every page was faulted in while the OS shares the underlying physical pages.

<details>
<summary>Full Scenario Manual</summary>

# Pure Container Shared Memory V1 Specification

## Scenarios

### pure container two-container shared memory and capability diff

#### shares an 8 MiB base across two views and cuts concurrent commit charge vs private copies

- Seed immutable store with an 8 MiB base payload and create `ctr-a` and `ctr-b`
  - Expected: `ctr_a.status` equals `"ok"` and `ctr_a.linked.value` equals `3` (`copied.value` equals `0`)
  - Expected: `ctr_b.status` equals `"ok"` and `ctr_b.linked.value` equals `3` (`copied.value` equals `0`)
- Prove identical NTFS file id across store object, `ctr-a/lower/big.bin`, and `ctr-b/lower/big.bin`
  - Expected: `container_view_verify_share_v1` reports `same_file_id.value == 3`, `read_only.value == 3`, `write_refused.value == 3` for both views
  - Expected: `container_file_id_v1(ctr-a/lower/big.bin) == container_file_id_v1(obj_big)` and `container_file_id_v1(ctr-b/lower/big.bin) == container_file_id_v1(obj_big)`
- Create two separate 8 MiB private unshared files for the unshared baseline
  - Expected: both files exist with distinct NTFS file ids
- Compare concurrent two-process commit charge: shared base vs private unshared copies
  - Expected: `shared_base.status` equals `"ok"` and `private_unshared.status` equals `"ok"`
  - Expected: `shared_base.total_commit_delta.value < 4194304` (measured `110592`)
  - Expected: `private_unshared.total_commit_delta.value > 12582912` (measured `16838656`)
  - Expected: `private_unshared.total_commit_delta.value - shared_base.total_commit_delta.value > 8388608` (measured `16728064`)
  - Expected: `sync_dir` has 0 remaining signal/script files
- Remove both views and clean temp directories with zero residue
  - Expected: `container_view_remove_v1` succeeds for both views with `container_view_residue_v1 == 0` and temp directory removed

#### builds ContainerCapabilityReportV1 from measured flags and diffs every capability field

- Inspect `SosixContainSupportV1` for `windows-job+restricted-token`
  - Expected: `mechanism` equals `"windows-job+restricted-token"`, `memory_accounting` equals `"job-commit"`, `memory_hard_limit.value` is `true`, `write_confinement.value` is `true`, `read_confinement.value` is `false`, `network_isolation.value` is `false`, `pid_isolation.value` is `false`, `root_remap.value` is `false`, `unprivileged.value` is `true`
- Build `ContainerCapabilityReportV1` with measured evidence flags and diff all 20 fields
  - Expected: `isolation_kind` equals `"native-sandbox"`, `client_authority` equals `"user"`, `launch_qualified.value` is `true`, `filesystem_confinement.value` is `false`, `root_view_kind` equals `"hardlink-lower-split-upper"`, `ephemeral_cleanup.value` is `true`, `durable_recovery.value` is `false`, `memory_accounting` equals `"job-commit"`, `memory_hard_limit.value` is `true`, `memory_limit_update.value` is `false`, `memory_reclaim.value` is `false`, `readonly_file_backing_reuse.value` is `true`, `explicit_shared_memory.value` is `false`, `filesystem_save_load.value` is `true`, `process_checkpoint.value` is `false`, `provider_version` equals `"simple-pure-container-v1"`
- Verify capability flag flips when measured `memory_cap_enforced` or `base_fully_linked` is false
  - Expected: `memory_hard_limit.value` and `readonly_file_backing_reuse.value` become `false`
- Verify fail-closed admission accepts sandbox+reuse+memory and refuses unmeasured confinement
  - Expected: admission returns `""` for sandbox + reuse + memory requirement, `"filesystem-confinement-missing"` when `required_filesystem_confinement` is true, `"isolation-kind-mismatch"` for `"native-container"`, and `"explicit-shared-memory-missing"` when `required_explicit_shared_memory` is true

<details>
<summary>Executable SSpec</summary>

Source: `test/03_system/app/container/feature/pure_container_shared_memory_v1_spec.spl`

</details>

</details>
