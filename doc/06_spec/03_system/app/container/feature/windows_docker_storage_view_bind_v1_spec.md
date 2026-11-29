# Windows Docker StorageViewV1 Bind Specification

> System specification for binding a per-container `storage_view_v1` writable `upper` directory under `policy.workspace_root` into a Windows process-isolated Docker container (`ContainerUser`), saving guest writes to the immutable store on stop, and tearing down with zero residue.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

## Overview

`docker_storage_view_bind_v1` (`std.nogc_async_mut.container.providers.windows.docker_storage_view_bind_v1`) bridges `storage_view_v1` / `view_share_v1` with the Windows Docker process-isolation contract (`docker_contract_v1` + `docker_runtime_v1`):

1. `windows_docker_bound_view_prepare_v1(config: WindowsDockerBoundViewConfigV1) -> Result<WindowsDockerBoundViewHandleV1, text>`
   - Validates `view_root` and `guest_mount_dir` using `windows_docker_mount_path_v1` (canonical Windows drive-rooted `\` paths, no `/`, `..`, `,`, `=`, quotes, or bare drive roots).
   - Creates the per-container `storage_view_v1` via `container_view_create_v1`.
   - Grants `BUILTIN\Users` (`*S-1-5-32-545:(OI)(CI)M`) Modify inheritance on **only** the per-container `upper` directory via `%SystemRoot%\System32\icacls.exe` (resolved through `container_system32_v1()` and never touching parent directories) so `ContainerUser` under `--isolation=process` can write to the bind-mounted workspace.
   - Rolls back (`container_view_remove_v1`) on any post-create failure.
2. `windows_docker_bound_view_mount_v1(handle: WindowsDockerBoundViewHandleV1) -> WindowsDockerMountV1`
   - Projects `WindowsDockerMountV1(host_root: handle.host_bind_dir, guest_root: handle.guest_mount_dir, read_only: false)` for `WindowsDockerRequestV1.mounts`.
3. `windows_docker_bound_view_save_on_stop_v1(handle: WindowsDockerBoundViewHandleV1) -> Result<StoreGenerationV1, text>`
   - Calls `container_view_stop_v1(handle.view)` after container stop/exit, merging `base_root` + `upper/` writes into immutable store root `container.<id>`.
4. `windows_docker_bound_view_destroy_v1(handle: WindowsDockerBoundViewHandleV1) -> Result<WindowsDockerBoundViewCleanV1, text>`
   - Calls `container_view_remove_v1(handle.view)` to retire `container.<id>`, dematerialize `lower/`, remove the view directory, and verify zero residue (`container_view_residue_v1 == 0`).

## Scenarios

### Windows Docker storage_view_v1 bind

#### 1. Prepares a storage_view_v1 bound under policy.workspace_root and includes the mount in request digest V3

- Initialize an immutable store and seed base root `base-unit` (`seed.txt`).
- Prepare a bound view with `view_root == policy.workspace_root`, `container_id == "unit-bind-ctr"`, `base_root == "base-unit"`, and `guest_mount_dir == "C:\\workspace"`.
  - Expected: `host_bind_dir` starts with `<workspace_root>\` and ends with `\unit-bind-ctr\upper`.
  - Expected: `windows_docker_mount_path_v1(host_bind_dir)` is `true`.
- Build `WindowsDockerMountV1` via `windows_docker_bound_view_mount_v1` and attach it to `WindowsDockerRequestV1` (`working_directory: "C:\\workspace"`).
  - Expected: `windows_docker_request_reason_v1(policy, request)` equals `""`.
  - Expected: `windows_docker_request_encode_v1` emits schema `version: 3` with `mounts:`.
  - Expected: `windows_docker_create_command_v1` emits `--mount type=bind,source=<host_bind_dir>,target=C:\workspace`.
  - Expected: Changing `host_root`, `guest_root`, or `policy.workspace_root` produces a distinct 64-hex V3 digest.
- Destroy the bound view via `windows_docker_bound_view_destroy_v1`.
  - Expected: `residue == 0` and the view directory no longer exists.

#### 2. Refuses invalid view_root, guest_mount_dir, missing store, invalid container_id, and outside-root mounts

- Attempt `windows_docker_bound_view_prepare_v1` with:
  - missing store directory -> `Err("docker-bound-view-store-missing")`
  - empty `container_id` -> `Err("docker-bound-view-container-id-invalid")`
  - invalid `view_root` (`relative\ws`, `C:/temp/ws`, `C:\temp\..\ws`, `C:\temp,readonly`, `C:\`) -> `Err("docker-bound-view-root-invalid")`
  - invalid `guest_mount_dir` (`relative`, `C:/workspace`, `C:\work,readonly`, `C:\work\..\escape`, `C:\`) -> `Err("docker-bound-view-guest-mount-invalid")`
- Attempt `windows_docker_request_reason_v1` with a mount outside `policy.workspace_root` or equal to `policy.workspace_root`.
  - Expected: `"docker-workspace-host-outside-protected-root"`.

#### 3. Runs nanoserver ltsc2025 with bound storage_view_v1 upper, saves container root on stop, and destroys with zero residue

- Precondition: Windows host with local Docker pipe `npipe:////./pipe/docker_engine` reachable (`SIMPLE_DOCKER_HOSTED_LIVE=1`); skips only if the pipe is unreachable.
- Initialize an immutable store and seed base root `base-lane-d` (`seed.txt`).
- Prepare bound view `lane-d-ctr-1` under `policy.workspace_root` with `guest_mount_dir = "C:\\workspace"`.
- Run `WindowsDockerRuntimeProviderV1` lifecycle (`prepare_pod` -> `create` -> `start` -> `wait` -> `logs`) with:
  - `pod_uid: "lane-d-bound-view"`, `node_boot_id: "lane-d-boot"`, `working_directory: "C:\\workspace"`, `mounts: [mount]`
  - `command: ["cmd", "/c", "echo lane-d-bound-ok > C:\\workspace\\written.txt && type C:\\workspace\\written.txt"]`
  - Expected: `wait.exit_code == 0` and `logs.stdout` contains `lane-d-bound-ok`.
- Commit writes on stop via `windows_docker_bound_view_save_on_stop_v1(handle)`.
  - Expected: returns `Ok(StoreGenerationV1(1))`.
  - Expected: store root `container.lane-d-ctr-1` exists, its manifest retains `seed.txt` and includes `written.txt`, and its ingested object bytes decode to contain `lane-d-bound-ok`.
- Destroy the Docker container (`provider.destroy(request, true)`) and destroy the bound view (`windows_docker_bound_view_destroy_v1(handle)`) on every execution path.
  - Expected: container phase is `"destroyed"` with reason `"docker-exact-id-absence-confirmed"`.
  - Expected: view directory is removed, `residue == 0`, and store root `container.lane-d-ctr-1` is retired (`status == "missing"`).
