# Offline Frozen-Lock Diamond Rebuild, Expiry/Tamper Rejection & Air-Gapped Refresh Drill

> Verifies Gate 3 air-gapped package replay, tamper/expiry fail-closed containment, and interrupted-activation preservation across a four-package diamond graph (`@drill/app -> {@drill/lib-a-244, @drill/lib-b-217} -> @drill/lib-core-22`): 1. Solves, locks, and replays a frozen diamond graph against a real local offline snapshot directory (`snapshot.sdn`, `snapshot.ed25519`, SHA-256 content-addressed `.sdn` sidecars and `.spk` archives under `objects/sha256/`). 2. Fails closed on path traversal, malformed SHA-256 digests, tampered sidecar bytes, and truncated/padded `.spk` archives without accepting unverified content. 3. Fails closed on expired snapshots/policies, missing or truncated `snapshot.ed25519` signatures, and invalid export validity windows or generation rollbacks. 4. Confirms an interrupted or defective generation B replay identifies the exact failed dependency (`@drill/lib-core-22`, `@drill/lib-b-217`) while leaving active generation A untouched and launchable. 5. Verifies `doc/07_guide/install/airgapped_offline_refresh_guide.md` documents connected-host export, disconnected `--frozen --offline` rebuild, snapshot expiry refresh, and deterministic rollback.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Offline Frozen-Lock Diamond Rebuild, Expiry/Tamper Rejection & Air-Gapped Refresh Drill

Verifies Gate 3 air-gapped package replay, tamper/expiry fail-closed containment, and interrupted-activation preservation across a four-package diamond graph (`@drill/app -> {@drill/lib-a-244, @drill/lib-b-217} -> @drill/lib-core-22`): 1. Solves, locks, and replays a frozen diamond graph against a real local offline snapshot directory (`snapshot.sdn`, `snapshot.ed25519`, SHA-256 content-addressed `.sdn` sidecars and `.spk` archives under `objects/sha256/`). 2. Fails closed on path traversal, malformed SHA-256 digests, tampered sidecar bytes, and truncated/padded `.spk` archives without accepting unverified content. 3. Fails closed on expired snapshots/policies, missing or truncated `snapshot.ed25519` signatures, and invalid export validity windows or generation rollbacks. 4. Confirms an interrupted or defective generation B replay identifies the exact failed dependency (`@drill/lib-core-22`, `@drill/lib-b-217`) while leaving active generation A untouched and launchable. 5. Verifies `doc/07_guide/install/airgapped_offline_refresh_guide.md` documents connected-host export, disconnected `--frozen --offline` rebuild, snapshot expiry refresh, and deterministic rollback.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-010-B |
| Category | Package Management & Air-Gapped Operations |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/pkg/feature/offline_frozen_diamond_drill_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 3 air-gapped package replay, tamper/expiry fail-closed containment,
and interrupted-activation preservation across a four-package diamond graph
(`@drill/app -> {@drill/lib-a-244, @drill/lib-b-217} -> @drill/lib-core-22`):
1. Solves, locks, and replays a frozen diamond graph against a real local offline
   snapshot directory (`snapshot.sdn`, `snapshot.ed25519`, SHA-256 content-addressed
   `.sdn` sidecars and `.spk` archives under `objects/sha256/`).
2. Fails closed on path traversal, malformed SHA-256 digests, tampered sidecar bytes,
   and truncated/padded `.spk` archives without accepting unverified content.
3. Fails closed on expired snapshots/policies, missing or truncated `snapshot.ed25519`
   signatures, and invalid export validity windows or generation rollbacks.
4. Confirms an interrupted or defective generation B replay identifies the exact
   failed dependency (`@drill/lib-core-22`, `@drill/lib-b-217`) while leaving
   active generation A untouched and launchable.
5. Verifies `doc/07_guide/install/airgapped_offline_refresh_guide.md` documents
   connected-host export, disconnected `--frozen --offline` rebuild, snapshot expiry
   refresh, and deterministic rollback.

## Syntax
```simple
use app.pkg.registry_offline.{require_registry_snapshot_directory, read_offline_registry_snapshot,
    read_offline_registry_document, read_offline_registry_bound_document, read_offline_registry_archive}
use app.pkg.registry_graph_replay.{replay_authenticated_registry_graph}
use app.pkg.registry_graph_resolver.{solve_registry_package_graph}
use app.pkg.registry_graph_lock.{encode_registry_graph_lock, decode_registry_graph_lock}
```

## Operator workflow
```bash
SIMPLE_BINARY=bin/simple SIMPLE_LIB=src bin/simple test test/03_system/app/pkg/feature/offline_frozen_diamond_drill_spec.spl
```

## Compatibility and limitations
Exercises offline snapshot admission, SHA-256 content-addressed object reads,
frozen diamond replay, and generation A preservation inside isolated temporary
directories under `/tmp` without network access or live prefix mutation.

## Scenarios

### Offline frozen-lock diamond rebuild, expiry/tamper rejection, and air-gapped refresh

#### valid offline snapshot directory and frozen diamond graph replay

#### reads content-addressed diamond objects and replays app -> {lib_a, lib_b} -> lib_core deterministically

- Build an isolated offline snapshot directory for the four-package diamond graph
- Verify snapshot directory admission and all diamond packages map to the expected shard
   - Expected: validated_root.is_ok() is true
   - Expected: registry_release_shard_key(DRILL_APP).unwrap() equals `DRILL_SHARD`
   - Expected: registry_release_shard_key(DRILL_LIB_A).unwrap() equals `DRILL_SHARD`
   - Expected: registry_release_shard_key(DRILL_LIB_B).unwrap() equals `DRILL_SHARD`
   - Expected: registry_release_shard_key(DRILL_LIB_CORE).unwrap() equals `DRILL_SHARD`
- Read snapshot.sdn, snapshot.ed25519, and content-addressed sidecar .sdn objects offline
   - Expected: _drill_sha256(snap_read) equals `fx.snapshot.sha256`
   - Expected: sig_read.len() equals `64`
   - Expected: core_doc equals `fx.lib_core_pkg.sidecar_bytes`
   - Expected: core_bound equals `fx.lib_core_pkg.sidecar_bytes`
- Replay the frozen diamond lock against PackageRegistryMetadataSource.Offline
   - Expected: replayed.is_ok() is true
   - Expected: plan.nodes.len() equals `4`
   - Expected: plan.graph.edges.len() equals `4`
   - Expected: _find_plan_version(plan.nodes, DRILL_APP) equals `1.0.0`
   - Expected: _find_plan_version(plan.nodes, DRILL_LIB_A) equals `1.0.0`
   - Expected: _find_plan_version(plan.nodes, DRILL_LIB_B) equals `1.0.0`
   - Expected: _find_plan_version(plan.nodes, DRILL_LIB_CORE) equals `1.5.0`
- Read the authenticated .spk archive bytes offline by SHA-256 selection
   - Expected: _drill_sha256(core_spk) equals `fx.lib_core_pkg.archive_sha256`


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build an isolated offline snapshot directory for the four-package diamond graph")
val fx = _build_offline_diamond_fixture("valid")

step("Verify snapshot directory admission and all diamond packages map to the expected shard")
val validated_root = require_registry_snapshot_directory(fx.snap_dir)
expect(validated_root.is_ok()).to_equal(true)
expect(registry_release_shard_key(DRILL_APP).unwrap()).to_equal(DRILL_SHARD)
expect(registry_release_shard_key(DRILL_LIB_A).unwrap()).to_equal(DRILL_SHARD)
expect(registry_release_shard_key(DRILL_LIB_B).unwrap()).to_equal(DRILL_SHARD)
expect(registry_release_shard_key(DRILL_LIB_CORE).unwrap()).to_equal(DRILL_SHARD)

step("Read snapshot.sdn, snapshot.ed25519, and content-addressed sidecar .sdn objects offline")
val snap_read = read_offline_registry_snapshot(validated_root.unwrap(), false).unwrap()
expect(_drill_sha256(snap_read)).to_equal(fx.snapshot.sha256)
val sig_read = read_offline_registry_snapshot(validated_root.unwrap(), true).unwrap()
expect(sig_read.len()).to_equal(64)
val core_doc = read_offline_registry_document(validated_root.unwrap(), fx.lib_core_pkg.sidecar_binding.sha256).unwrap()
expect(core_doc).to_equal(fx.lib_core_pkg.sidecar_bytes)
val core_bound = read_offline_registry_bound_document(validated_root.unwrap(),
    fx.lib_core_pkg.sidecar_binding.sha256, fx.lib_core_pkg.sidecar_binding.length).unwrap()
expect(core_bound).to_equal(fx.lib_core_pkg.sidecar_bytes)

step("Replay the frozen diamond lock against PackageRegistryMetadataSource.Offline")
val source = PackageRegistryMetadataSource.Offline(validated_root.unwrap())
val replayed = replay_authenticated_registry_graph(fx.lock, fx.root, source, fx.host)
expect(replayed.is_ok()).to_equal(true)
val plan = replayed.unwrap()
expect(plan.nodes.len()).to_equal(4)
expect(plan.graph.edges.len()).to_equal(4)
expect(_find_plan_version(plan.nodes, DRILL_APP)).to_equal("1.0.0")
expect(_find_plan_version(plan.nodes, DRILL_LIB_A)).to_equal("1.0.0")
expect(_find_plan_version(plan.nodes, DRILL_LIB_B)).to_equal("1.0.0")
expect(_find_plan_version(plan.nodes, DRILL_LIB_CORE)).to_equal("1.5.0")

step("Read the authenticated .spk archive bytes offline by SHA-256 selection")
val core_sel = _find_selection(plan.nodes, DRILL_LIB_CORE)
val core_spk = read_offline_registry_archive(validated_root.unwrap(), core_sel, 65536).unwrap()
expect(_drill_sha256(core_spk)).to_equal(fx.lib_core_pkg.archive_sha256)

_cleanup_dir(fx.base_dir)
```

</details>

#### tampered digest and malformed digest rejection

#### fails closed on path traversal, malformed SHA-256 references, tampered sidecar bytes, and altered archive sizes

- Reject relative paths, traversal paths, and malformed SHA-256 object digests
   - Expected: require_registry_snapshot_directory("relative/offline/snapshot").is_err() is true
   - Expected: require_registry_snapshot_directory(fx.snap_dir + "/../escape").is_err() is true
   - Expected: read_offline_registry_document(root_dir, "../escape").is_err() is true
   - Expected: read_offline_registry_document(root_dir, "A".repeat(64)).is_err() is true
   - Expected: read_offline_registry_bound_document(root_dir, "deadbeef", 8).is_err() is true
- Tamper lib-core sidecar bytes on disk with identical byte length and expect replay refusal
   - Expected: tampered_replay.is_err() is true
- Restore sidecar and truncate lib-core .spk archive on disk; expect archive read refusal
   - Expected: truncated_spk.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val fx = _build_offline_diamond_fixture("tamper")
val root_dir = require_registry_snapshot_directory(fx.snap_dir).unwrap()

step("Reject relative paths, traversal paths, and malformed SHA-256 object digests")
expect(require_registry_snapshot_directory("relative/offline/snapshot").is_err()).to_equal(true)
expect(require_registry_snapshot_directory(fx.snap_dir + "/../escape").is_err()).to_equal(true)
expect(read_offline_registry_document(root_dir, "../escape").is_err()).to_equal(true)
expect(read_offline_registry_document(root_dir, "A".repeat(64)).is_err()).to_equal(true)
expect(read_offline_registry_bound_document(root_dir, "deadbeef", 8).is_err()).to_equal(true)

step("Tamper lib-core sidecar bytes on disk with identical byte length and expect replay refusal")
val core_sidecar_path = root_dir + "/objects/sha256/" + fx.lib_core_pkg.sidecar_binding.sha256 + ".sdn"
var tampered_sidecar: [u8] = []
for idx in 0..fx.lib_core_pkg.sidecar_bytes.len():
    if idx == 0:
        tampered_sidecar.push(fx.lib_core_pkg.sidecar_bytes[idx] ^ 1u8)
    else:
        tampered_sidecar.push(fx.lib_core_pkg.sidecar_bytes[idx])
assert(file_write_bytes(core_sidecar_path, tampered_sidecar))
val tampered_replay = replay_authenticated_registry_graph(fx.lock, fx.root,
    PackageRegistryMetadataSource.Offline(root_dir), fx.host)
expect(tampered_replay.is_err()).to_equal(true)
match tampered_replay:
    case Err(reason): expect(reason).to_contain("SHA-256 mismatch")
    case Ok(_): panic("Tampered sidecar replay must fail closed")

step("Restore sidecar and truncate lib-core .spk archive on disk; expect archive read refusal")
assert(file_write_bytes(core_sidecar_path, fx.lib_core_pkg.sidecar_bytes))
val core_spk_path = root_dir + "/objects/sha256/" + fx.lib_core_pkg.archive_sha256 + ".spk"
assert(file_write_bytes(core_spk_path, text_to_bytes_linear("SHORT")))
val valid_plan = replay_authenticated_registry_graph(fx.lock, fx.root,
    PackageRegistryMetadataSource.Offline(root_dir), fx.host).unwrap()
val core_sel = _find_selection(valid_plan.nodes, DRILL_LIB_CORE)
val truncated_spk = read_offline_registry_archive(root_dir, core_sel, 65536)
expect(truncated_spk.is_err()).to_equal(true)
match truncated_spk:
    case Err(reason): expect(reason).to_contain("length differs")
    case Ok(_): panic("Truncated offline archive must fail closed")

_cleanup_dir(fx.base_dir)
```

</details>

#### expired snapshot and missing signature rejection

#### fails closed when snapshot or policy is expired, signature is missing/truncated, or export regresses

- Advance trusted replay clock to snapshot expiry and expect fail-closed replay refusal
   - Expected: expired_replay.is_err() is true
- Reject empty detached signature in verify_package_snapshot
   - Expected: unsigned_check.is_err() is true
- Reject missing or truncated snapshot.ed25519 in offline snapshot directory
   - Expected: read_offline_registry_snapshot(root_dir, true).is_err() is true
   - Expected: read_offline_registry_snapshot(root_dir, true).is_err() is true
- Reject expired export window and generation rollback in export_unsigned_package_snapshot
   - Expected: export_unsigned_package_snapshot(expired_export).is_err() is true
   - Expected: export_unsigned_package_snapshot(rollback_export).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 68 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val fx = _build_offline_diamond_fixture("expiry")
val root_dir = require_registry_snapshot_directory(fx.snap_dir).unwrap()

step("Advance trusted replay clock to snapshot expiry and expect fail-closed replay refusal")
var expired_root = fx.root
expired_root.plan = PackageRegistryInstallPlan(
    selection: fx.root.plan.selection,
    policy_context: PackageInstallPolicyContext(
        policy: fx.policy,
        release: fx.app_pkg.shard_ref,
        now_unix_seconds: 2000
    )
)
val expired_replay = replay_authenticated_registry_graph(fx.lock, expired_root,
    PackageRegistryMetadataSource.Offline(root_dir), fx.host)
expect(expired_replay.is_err()).to_equal(true)
match expired_replay:
    case Err(reason): expect(reason).to_contain("expired")
    case Ok(_): panic("Expired snapshot replay must fail closed")

step("Reject empty detached signature in verify_package_snapshot")
val trust = PackageSnapshotTrust(
    registry: DRILL_REGISTRY,
    snapshot_key: _drill_key_bytes(1u8),
    release_shard_key: _drill_key_bytes(2u8),
    now_unix_seconds: 1500,
    minimum_generation: 5,
    previous_sha256: Some(fx.snapshot.sha256),
    minimum_policy_revision: 2
)
val unsigned_check = verify_package_snapshot(fx.snapshot_bytes, [], trust)
expect(unsigned_check.is_err()).to_equal(true)
match unsigned_check:
    case Err(reason): expect(reason).to_contain("detached signature")
    case Ok(_): panic("Unsigned snapshot must fail closed")

step("Reject missing or truncated snapshot.ed25519 in offline snapshot directory")
val sig_path = root_dir + "/snapshot.ed25519"
assert(file_delete(sig_path))
expect(read_offline_registry_snapshot(root_dir, true).is_err()).to_equal(true)
assert(file_write_bytes(sig_path, text_to_bytes_linear("too-short-sig")))
expect(read_offline_registry_snapshot(root_dir, true).is_err()).to_equal(true)

step("Reject expired export window and generation rollback in export_unsigned_package_snapshot")
val expired_export = PackageSnapshotExportInput(
    registry: DRILL_REGISTRY,
    generation: 6,
    previous_generation: 5,
    policy_revision: 3,
    previous_policy_revision: 2,
    previous_denial_content_sha256: Some(_drill_sha256(text_to_bytes_linear("[]\n"))),
    issued_unix_seconds: 1000,
    now_unix_seconds: 2000,
    expires_unix_seconds: 2000,
    snapshot_public_key: _drill_key_bytes(1u8),
    release_shard_public_key: _drill_key_bytes(2u8),
    releases: [],
    denials: []
)
expect(export_unsigned_package_snapshot(expired_export).is_err()).to_equal(true)

var rollback_export = expired_export
rollback_export.generation = 5
rollback_export.now_unix_seconds = 1500
rollback_export.expires_unix_seconds = 2500
expect(export_unsigned_package_snapshot(rollback_export).is_err()).to_equal(true)

_cleanup_dir(fx.base_dir)
```

</details>

#### interrupted activation containment and dependency failure diagnosis

#### keeps active generation A launchable and names the failed dependency when generation B replay fails

- Stage active generation A with a launchable entrypoint and verify it exits 0
   - Expected: a1_rc equals `0`
- Simulate generation B replay where lib-core is absent from the offline catalog
   - Expected: missing_dep_res.is_err() is true
- Simulate generation B replay where lib-b sidecar digest drifts in the catalog
   - Expected: drifted_res.is_err() is true
- Confirm active generation A pointer is untouched and generation A remains launchable
   - Expected: file_read(pointer_path) equals `pointer_a`
   - Expected: a2_rc equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 67 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val fx = _build_offline_diamond_fixture("interrupt")
val root_dir = require_registry_snapshot_directory(fx.snap_dir).unwrap()
val prefix_dir = fx.base_dir + "/prefix"
val gen_a_dir = prefix_dir + "/generations/gen-1.0.0-a"
val pointer_path = prefix_dir + "/active_generation.sdn"
val gen_a_entry = gen_a_dir + "/app.spl"

step("Stage active generation A with a launchable entrypoint and verify it exits 0")
assert(dir_create_all(gen_a_dir))
assert(file_write(gen_a_entry, "fn main():\n    print \"generation: \\\"gen-1.0.0-a\\\"\"\n    print \"status: \\\"launchable\\\"\"\n"))
val pointer_a = "active_generation: \"gen-1.0.0-a\"\nstatus: \"active\"\nentrypoint: \"" + gen_a_entry + "\"\n"
assert(file_write(pointer_path, pointer_a))
val (a1_out, a1_err, a1_rc) = process_run(_simple_bin(), ["run", gen_a_entry])
expect(a1_rc).to_equal(0)
expect(a1_out).to_contain("generation: \"gen-1.0.0-a\"")
expect(a1_out).to_contain("status: \"launchable\"")

step("Simulate generation B replay where lib-core is absent from the offline catalog")
var incomplete_root = fx.root
incomplete_root.catalog = PackageReleaseShardCatalog(
    registry: DRILL_REGISTRY,
    shard: DRILL_SHARD,
    sha256: fx.root.catalog.sha256,
    snapshot_sha256: fx.snapshot.sha256,
    releases: [fx.app_pkg.shard_ref, fx.lib_a_pkg.shard_ref, fx.lib_b_pkg.shard_ref]
)
val missing_dep_res = replay_authenticated_registry_graph(fx.lock, incomplete_root,
    PackageRegistryMetadataSource.Offline(root_dir), fx.host)
expect(missing_dep_res.is_err()).to_equal(true)
match missing_dep_res:
    case Err(reason):
        expect(reason).to_contain(DRILL_LIB_CORE)
        expect(reason).to_contain("1.5.0")
    case Ok(_): panic("Missing dependency replay must fail closed")

step("Simulate generation B replay where lib-b sidecar digest drifts in the catalog")
var drifted_b_ref = fx.lib_b_pkg.shard_ref
drifted_b_ref.sidecar = PackageReleaseSidecarBinding(
    identity: fx.lib_b_pkg.identity,
    sha256: "f".repeat(64),
    length: fx.lib_b_pkg.sidecar_binding.length
)
var drifted_root = fx.root
drifted_root.catalog = PackageReleaseShardCatalog(
    registry: DRILL_REGISTRY,
    shard: DRILL_SHARD,
    sha256: fx.root.catalog.sha256,
    snapshot_sha256: fx.snapshot.sha256,
    releases: [fx.app_pkg.shard_ref, fx.lib_a_pkg.shard_ref, drifted_b_ref, fx.lib_core_pkg.shard_ref]
)
val drifted_res = replay_authenticated_registry_graph(fx.lock, drifted_root,
    PackageRegistryMetadataSource.Offline(root_dir), fx.host)
expect(drifted_res.is_err()).to_equal(true)
match drifted_res:
    case Err(reason):
        expect(reason).to_contain(DRILL_LIB_B)
        expect(reason).to_contain("sidecar digest differs")
    case Ok(_): panic("Drifted dependency sidecar replay must fail closed")

step("Confirm active generation A pointer is untouched and generation A remains launchable")
expect(file_read(pointer_path)).to_equal(pointer_a)
val (a2_out, a2_err, a2_rc) = process_run(_simple_bin(), ["run", gen_a_entry])
expect(a2_rc).to_equal(0)
expect(a2_out).to_contain("generation: \"gen-1.0.0-a\"")
expect(a2_out).to_contain("status: \"launchable\"")

_cleanup_dir(fx.base_dir)
```

</details>

#### air-gapped offline refresh guide

#### publishes connected-host export, disconnected rebuild, expiry refresh, and deterministic rollback procedures

- Verify air-gapped offline refresh guide exists on disk
   - Expected: file_exists(AIRGAP_GUIDE_PATH) is true
- Verify guide covers diamond export, disconnected frozen rebuild, expiry handling, and rollback


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify air-gapped offline refresh guide exists on disk")
expect(file_exists(AIRGAP_GUIDE_PATH)).to_equal(true)

step("Verify guide covers diamond export, disconnected frozen rebuild, expiry handling, and rollback")
val guide = file_read(AIRGAP_GUIDE_PATH)
expect(guide).to_contain("snapshot.sdn")
expect(guide).to_contain("snapshot.ed25519")
expect(guide).to_contain("objects/sha256/")
expect(guide).to_contain(".spk")
expect(guide).to_contain("--frozen --offline")
expect(guide).to_contain("--registry-snapshot-dir=")
expect(guide).to_contain("--registry-lock=")
expect(guide).to_contain("expires_unix_seconds")
expect(guide).to_contain("Air-Gapped Refresh Procedure")
expect(guide).to_contain("Interrupted Activation Containment")
expect(guide).to_contain("Deterministic Rollback")
expect(guide).to_contain("active.sdn")
expect(guide).to_contain("previous_receipt_sha256")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
