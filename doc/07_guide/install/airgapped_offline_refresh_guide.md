# Simple 1.0 Air-Gapped Offline Frozen-Lock Rebuild & Snapshot Refresh Guide

**Release Line:** `release/1.0.0`  
**Related Guides:** [Simple 1.0 Clean-Host Install Guide](simple_1_0_install.md) | [Simple 1.x Compatibility & Rollback Policy](../release/simple_1_x_compatibility_policy.md)  
**Authoritative Modules:** `src/app/pkg/registry_offline.spl`, `src/app/pkg/registry_graph_replay.spl`, `src/app/pkg/registry_graph_lock.spl`, `src/app/pkg/registry_graph_activation.spl`, `src/app/pkg/registry_snapshot.spl`, `src/app/pkg/registry_snapshot_export.spl`, `src/app/install/main.spl`

---

## 1. Security & Determinism Model

Air-gapped Simple 1.0 deployments separate **online resolution and snapshot export** (connected host) from **offline frozen-lock replay and activation** (disconnected host). Every offline read fails closed on path traversal, digest mismatch, missing signatures, expired metadata, or policy/generation rollback:

- **Explicit local snapshot root:** `require_registry_snapshot_directory` rejects relative paths, network/UNC prefixes (`//`), `.` or `..` traversal components, symlinks, and missing directories.
- **Content-addressed object store only:** Package names and URLs never select local files. Every metadata document, detached signature, and `.spk` archive is addressed strictly by its lowercase 64-hex SHA-256 digest beneath `<snapshot-dir>/objects/sha256/`.
- **Exact byte bounds & digest verification:** `read_offline_registry_bound_document`, `read_offline_registry_signature` (exact 64-byte Ed25519 signature), and `read_offline_registry_archive` enforce exact authenticated byte counts before decoding or staging.
- **Monotonic registry floor:** Once a disconnected host verifies snapshot generation `G` and policy revision `P`, `registry_state.spl` refuses any older generation or policy revision (`generation < minimum_generation` or `policy_revision < minimum_policy_revision`).
- **Single atomic graph pointer:** Multi-package installs prepare every node generation first and flip one `active.sdn` (`simple-registry-graph-active/1`) pointer only after every node receipt and policy check passes.

---

## 2. Connected-Host Diamond Lock Freeze & Snapshot Export

For a diamond dependency graph (`app -> {lib_a, lib_b} -> lib_core`), perform dependency solving, lock freezing, and snapshot export on a connected staging host before crossing the air gap.

### 2.1 Resolve & Freeze the Diamond Lock

1. Resolve the exact dependency closure against the scoped registry and emit a canonical graph lock file (`--registry-lock=<ABS_LOCK>`):
   ```bash
   simple pkg install @org/app@1.0.0 \
     --registry=simple.official \
     --registry-binding=/etc/simple/registry_binding.sdn \
     --toolchain-version=/opt/simple/1.0.0/release/version.sdn \
     --registry-lock=/srv/airgap/locks/app-diamond.lock.sdn
   ```
   - `solve_registry_package_graph` intersects constraints globally across both sides of the diamond (`lib_a` and `lib_b`) so one exact compatible version of `lib_core` is selected deterministically, independent of catalog arrival order.
   - `encode_registry_graph_lock` binds the lock to the SHA-256 digest of the canonical `simple-registry-install-inputs/1` record (registry, root package, version, kind, host triple, role, profile, phase, `package_epoch`, and `compiler_abi`) and writes the lock via `write_registry_graph_lock_noreplace`.
   - For workspace manifests (`package.sdn` / `simple.sdn`), freeze `package.lock.sdn` with `simple install` and commit both manifest and lockfile before transfer.

### 2.2 Export the Signed Offline Snapshot Bundle

Export a self-contained snapshot directory whose layout matches `src/app/pkg/registry_offline.spl` and `src/app/pkg/registry_snapshot_export.spl`:

```text
<snapshot-dir>/
├── snapshot.sdn                                # Signed simple-registry-snapshot/1 root (<= 1 MiB)
├── snapshot.ed25519                            # Exact 64-byte detached Ed25519 signature over snapshot.sdn
└── objects/
    └── sha256/
        ├── <policy-sha256>.sdn                 # simple-registry-policy/1 moderation/denial document
        ├── <shard-sha256>.sdn                  # Release shard catalog referenced by snapshot.sdn
        ├── <shard-sha256>.ed25519              # Exact 64-byte detached Ed25519 signature over the shard
        ├── <sidecar-sha256>.sdn                # simple-registry-release/1 sidecar for each diamond node
        └── <archive-sha256>.spk                # Verified package archive for each diamond node
```

Before moving media across the air gap:
1. Verify every object file under `objects/sha256/` matches its filename digest (`sha256sum objects/sha256/*`).
2. Confirm `snapshot.sdn` and `snapshot.ed25519` are present and that `expires_unix_seconds` provides sufficient validity window for transfer and disconnected rebuilds.
3. Transfer the snapshot directory, the frozen lock file (`app-diamond.lock.sdn`), and the scoped registry binding (`registry_binding.sdn`) over approved read-only or integrity-checked media.

---

## 3. Disconnected-Host Frozen-Lock Rebuild (`--frozen --offline`)

On the air-gapped host (with no outbound network access):

### 3.1 Scoped Registry Frozen-Lock Replay & Activation

Run `simple pkg install` (or `simple install` with scoped registry arguments) pointing at the absolute local snapshot directory and the frozen lock file:

```bash
simple pkg install @org/app@1.0.0 \
  --registry=simple.official \
  --registry-binding=/etc/simple/registry_binding.sdn \
  --toolchain-version=/opt/simple/1.0.0/release/version.sdn \
  --registry-snapshot-dir=/mnt/airgap/snapshots/gen-2026-12 \
  --registry-lock=/mnt/airgap/locks/app-diamond.lock.sdn \
  --frozen
```

For workspace-local frozen installs (`src/app/install/main.spl`), run:

```bash
simple install --frozen --offline
```

During disconnected frozen-lock replay:
1. `parse_registry_install_arguments` validates `--frozen` requires `--registry-lock=<ABS_FILE>`, and `--registry-snapshot-dir=<ABS_DIR>` passes `require_registry_snapshot_directory` (absolute, real, no symlinks, no `..`).
2. `open_registry_install_root` selects `PackageRegistryMetadataSource.Offline(<snapshot-dir>)`, verifies `snapshot.sdn` + `snapshot.ed25519` under the local trust binding and monotonic floor, and decodes the pinned policy object.
3. `replay_authenticated_registry_graph` (`src/app/pkg/registry_graph_replay.spl`) replays the frozen diamond without version solving or network I/O:
   - Re-checks the trusted clock against `snapshot.expires_unix_seconds` and `policy.expires_unix_seconds`.
   - Reads each locked node's sidecar from `objects/sha256/<sidecar_sha256>.sdn` via `read_offline_registry_bound_document`, verifying exact length and SHA-256 digest.
   - Re-validates every active host dependency edge, SemVer constraint, role/kind agreement, and policy denial list across all 4 diamond nodes.
   - Refuses any drift between locked nodes/edges and authenticated sidecar declarations.
4. `_apply_registry_graph_plan_with_work` stages every `.spk` archive from `objects/sha256/<archive_sha256>.spk` via `read_offline_registry_archive` (or bounded streaming `open_offline_registry_archive` for large archives), verifies payload receipts, and commits atomically.

### 3.2 Post-Install Local Verification

Verify every installed member byte of the active graph without network access (`src/app/pkg/registry_verify_cli.spl`):

```bash
simple pkg verify @org/app \
  --registry=simple.official \
  --generation-parent=/var/lib/simple/registry-generations-v1/<slot-sha256>
```

Expected output reports `status: "member_bytes_verified"` along with `pointer_sha256`, `packages`, `files`, and `bytes`.

---

## 4. Snapshot Expiry Handling & Air-Gapped Refresh Procedure

Offline snapshots carry explicit `issued_unix_seconds` and `expires_unix_seconds` bounds enforced by both `verify_package_snapshot` (`src/app/pkg/registry_snapshot.spl`) and `replay_authenticated_registry_graph` (`src/app/pkg/registry_graph_replay.spl`).

### 4.1 Fail-Closed Expiry & Tamper Diagnostics

| Condition | Enforcing Owner | Fail-Closed Behavior |
|---|---|---|
| Host clock at or past `expires_unix_seconds` | `verify_package_snapshot` / `replay_authenticated_registry_graph` | Refuses install with `"Signed package registry snapshot is expired or outside its validity window"` or `"Frozen graph snapshot or policy is expired, or the trusted clock moved backwards"` |
| Host clock moved earlier than `issued_unix_seconds` or planning anchor | `verify_package_snapshot` / `replay_authenticated_registry_graph` | Refuses install; never disables clock validation |
| Missing or truncated `snapshot.ed25519` (not 64 bytes) | `read_offline_registry_snapshot` / `verify_package_snapshot` | Refuses install before parsing metadata |
| Tampered `.sdn` or `.spk` bytes or malformed digest | `read_offline_registry_document` / `read_offline_registry_bound_document` / `decode_package_release_sidecar` | Refuses install on invalid SHA-256 hex, length mismatch, or digest mismatch |
| Replayed older snapshot (`generation < floor` or `policy_revision < floor`) | `_bind_package_snapshot` / `registry_state.spl` | Refuses rollback with `"Signed package registry snapshot rolls back accepted metadata or policy"` |

### 4.2 Air-Gapped Refresh Procedure

When a snapshot expires or moderation denials change, **never** bypass expiry checks or reset the local monotonic floor. Perform a clean refresh:

1. **On the connected staging host**, export a successor snapshot with strictly higher `generation` (`generation > previous_generation`) and a fresh validity window (`issued_unix_seconds <= now < expires_unix_seconds`):
   - **Expiry-only renewal:** Keep `policy_revision == previous_policy_revision` only when `denial_content_sha256` is byte-for-byte identical to the previous export (`registry_snapshot_export.spl` enforces this invariant).
   - **Policy/denial update:** Increment `policy_revision > previous_policy_revision` whenever moderation denials change.
2. **Sign detached role artifacts** (`snapshot.ed25519` and each shard's `objects/sha256/<shard_sha256>.ed25519`) with their distinct role keys (`Snapshot` vs `ReleaseShard`).
3. **Preserve or regenerate locks explicitly:**
   - If the diamond package closure is unchanged, the existing frozen lock file (`app-diamond.lock.sdn`) replays cleanly against the refreshed snapshot because `registry_graph_lock.spl` decouples exact package selections from rotating snapshot generations.
   - If upgrading dependencies, generate a new lock file on the connected host (optionally passing `--registry-preference-lock=<OLD_LOCK>` to retain compatible unmodified nodes).
4. **Transfer the refreshed snapshot directory** into a new versioned path on the disconnected host (e.g., `/mnt/airgap/snapshots/gen-2026-13`) and re-run the frozen replay command in Section 3.1.

---

## 5. Interrupted Activation Containment & Deterministic Rollback

### 5.1 Pre-Commit Failure Containment

`src/app/pkg/registry_apply.spl` and `src/app/pkg/registry_graph_activation.spl` isolate every upgrade until the entire dependency graph is verified:

1. Before staging begins, `read_registry_graph_active_digest` captures the exact SHA-256 of the currently active `active.sdn` pointer (generation `A`).
2. Replay (`replay_authenticated_registry_graph`) validates every locked node and edge before any archive is unpacked. If a dependency is missing from the catalog, has a mismatched sidecar digest, violates a constraint, or fails policy, replay aborts and reports the exact offending package identity (e.g., `@drill/lib-core-22@1.5.0`).
3. During apply, each package generation is staged and verified into its own immutable generation slot (`<owned_parent>/<generation>` + `<generation>.sdn` receipt) without modifying `active.sdn`.
4. Only after all nodes pass preparation and a final policy recheck does `activate_registry_graph` write the immutable `graph-<receipt_sha256>.sdn` receipt and atomically update `active.sdn` (recording `previous_receipt_sha256` and `previous_receipt_path`), followed by `directory_fsync`.
5. If staging, digest verification, or activation is interrupted at any point before that final atomic pointer write, **generation `A` remains the sole active generation, completely intact and launchable**.

### 5.2 Deterministic Rollback to Prior Generation

If a newly activated generation `B` fails post-activation application health checks (see also [Defective-Patch Rollback Runbook](../release/simple_1_x_compatibility_policy.md)):

1. **Inspect retained active and rollback roots:**
   `verify_registry_graph_retention` (`src/app/pkg/registry_graph_activation.spl`) verifies both the active generation (`active_payload_roots`) and the immediately previous committed generation (`rollback_payload_roots`) referenced by `previous_receipt_sha256` and `previous_receipt_path` in `active.sdn`.
2. **Quarantine defective generation `B`:**
   Do not delete generation `B` before capturing diagnostics (`active.sdn`, `graph-<receipt_sha256>.sdn`, and failure logs); mark generation `B` quarantined in operator deployment metadata.
3. **Restore generation `A`:**
   - **Toolchain prefix rollback:** Switch the active prefix symlink/`PATH` back to `$HOME/.local/simple/<prev-version>` (or `/opt/simple/<prev-version>`).
   - **Managed graph rollback:** Restore the verified generation `A` active pointer / generation `A` frozen lock + current valid snapshot (note: registry monotonic floor requires a non-regressing snapshot generation, so rollback replays generation `A`'s frozen lock against a current valid snapshot or restores the pinned prefix generation `A` directly).
4. **Re-verify launchability of generation `A`:**
   Run the application health check and `simple pkg verify` against generation `A` and confirm exit code `0` with expected deterministic output before returning the host to service.
