# Native macOS App Sandbox Container Live Specification

> System specification manual for real Apple App Sandbox (`com.apple.security.app-sandbox=true`), inheriting child workloads (`com.apple.security.inherit=true`), `codesign` strict verification and tamper rejection, `local_ipc_v1` `DarwinKernelObservedPeer` authentication, `sosix_app_sandbox_run_v1` confinement, `MacOsNativeSandboxProviderV1` lifecycle receipts, and SDN capability round-trip.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

## Overview

- **Requirements**: `REQ-NMC-001`, `REQ-NMC-002`, `REQ-NMC-003`, `REQ-NMC-005`.
- **Provider & Entrypoints**: `MacOsNativeSandboxProviderV1`, `darwin_appsandbox_owner_v1`, `macos_sandbox_worker`, `macos_sandbox_host`, `macos_xpc_bundle/generator`, and `sosix/macos/app_container_v1`.
- **Host Isolation**: Enforces `macos/macos/native-sandbox` admission, kernel-verified Unix domain socket peer identity, strict Mach-O bundle signing, private host sentinel denial vs granted workspace RW, bounded timeouts, and zero leftover `org.simple.appsandbox.*` container directories.

## Scenarios

### live macOS App Sandbox container qualification

#### REQ-NMC-001 macos/macos/native-sandbox admission — admits macos/macos/native-sandbox and rejects Linux, VM, and cross-OS tuples

- Validate host capability contract via `container_host_admission_reason_v1` and `MacOsNativeSandboxProviderV1.prepare(...).admission.validate_request`
  - Expected: `macos/macos/native-sandbox` is admitted (`""` on host capability; `"blocked"` pre-provision on provider), VM returns `"virtual-machine-not-simple-container"`, and Linux or cross-OS tuples return `RUNTIME_STATUS_REJECTED`

#### REQ-NMC-002 signed bundle verification, tamper rejection, and kernel peer IPC — stages and signs .app + inheriting workload, verifies codesign, and rejects tampered binaries

- Generate signed `.app` bundle and inheriting workload via `generate_macos_appsandbox_bundle`, verify via `verify_macos_appsandbox_bundle`, then bit-flip the last byte of `artifact.workload_path`
  - Expected: initial verification returns `is_ok() == true`; tampered binary verification returns `is_err() == true`; staging directory cleans up cleanly

#### REQ-NMC-002 signed bundle verification, tamper rejection, and kernel peer IPC — authenticates host and peer over local_ipc_v1 DarwinKernelObservedPeer

- Spawn `macos_sandbox_host --ipc-serve` and `--ipc-client` over a temporary Unix socket in `/private/tmp`
  - Expected: `SRV_RC=0`, `CLI_RC=0`, server logs `IPC_PEER_CLASS=DarwinKernelObservedPeer`, matching `IPC_PEER_UID`, and `IPC_STATUS=OK`, and client logs `IPC_CLIENT_PEER_CLASS=DarwinKernelObservedPeer` and `IPC_CLIENT_STATUS=OK`

#### REQ-NMC-003 live App Sandbox confinement, exit, timeout, and teardown — denies host sentinel, permits workspace RW, observes exit 37, enforces timeout, and leaves zero residue

- Execute signed App Sandbox workload (`--probe-sandbox`, `--exit 37`), timeout workload (`--sleep 5000`, `timeout_ms: 700`), and `sosix_app_sandbox_run_v1` (`scope: "live-nmc-003"` and `"live-nmc-to"`)
  - Expected: sandbox runs report `SANDBOX_ACTIVE=1`, `SENTINEL_STATUS=DENIED`, `WORKSPACE_STATUS=OK`, exit code `37`, timeout rejection (`"macos-native-workload-timeout"` / `"app-sandbox-timeout"` with `timed_out.value == true`), matching pre/post `org.simple.appsandbox.*` container count, and removed temp base directory

#### REQ-NMC-005 runtime lifecycle contract and SDN capability receipt — transitions RuntimeIdentityV1/RuntimeOperationV1 through receipts and round-trips SDN capability

- Apply encoded `MacWorkerReceiptV1` sequence (`created -> running -> exited -> destroyed`) and round-trip `ContainerHostCapabilityV1` via `format_container_host_capability_sdn_v1` and `parse_container_host_capability_sdn_v1`
  - Expected: provider transitions through `RUNTIME_PHASE_CREATED`, `RUNTIME_PHASE_RUNNING`, `RUNTIME_PHASE_EXITED`, and `RUNTIME_PHASE_DESTROYED`, and parsed SDN preserves `host_os`, `guest_os`, `isolation_class`, `launch_capable`, and `reason`

</details>
