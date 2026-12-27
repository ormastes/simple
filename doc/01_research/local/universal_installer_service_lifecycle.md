# Local Research — Universal Installer, Service Lifecycle & Deferred Updater

- **Feature:** `universal_installer_service_lifecycle`
- **Plan Reference:** [simple_universal_installer_plan.md](../../03_plan/release/1.0.0/simple_universal_installer_plan.md)
- **Date:** 2026-12-27

## Existing Repository Findings

1. **Package installer staging:** `src/lib/nogc_sync_mut/package/installer/types.spl` defines `InstallerPlatform`, `InstallerConfig`, and `InstallerResult` focused on compiler-centric copy layouts. New runtime providers must bound staging to a transaction-owned root and verify SHA-256 digests instead of copying checkout trees.
2. **Daemon base patterns:** `src/lib/nogc_sync_mut/service/daemon_base.spl` demonstrates explicit ownership checks (`daemon_base_start_owned`, `daemon_base_stop_owned`) so callers never remove a replacement owner's PID file based on a stale receipt. `ServiceProviderV1` generalizes this ownership discipline to native supervisor unit files via the `simple-managed-owner: <stable_id>` marker.
3. **Desktop updater defects:** `src/lib/nogc_sync_mut/desktop/updater.spl` previously compared version strings for inequality (`version == cur_ver`), allowing older versions to look newer, and called `chmod +x` inside `apply_update(binary_path)` without verifying signer, digest, or owner authorization. Both defects are repaired while preserving backward-compatible exports.
4. **Reusable stdlib facades:** `std.common.crypto.sha256.{sha256_text}`, `std.common.sdn.{value,encode,parser}`, `std.nogc_sync_mut.io.{env_ops,file_ops,dir_ops,process_ops}`, and `std.nogc_sync_mut.io_runtime.{file_delete}` eliminate any need for raw `extern fn rt_*` calls.
5. **Frozen-source boundaries:** `src/app/orchestrator/`, `src/app/dev_server/`, `src/os/`, etc. are `phase1_frozen` and untouched. All new contracts and providers live in `src/lib/common/install/` and `src/lib/nogc_sync_mut/install/`.
