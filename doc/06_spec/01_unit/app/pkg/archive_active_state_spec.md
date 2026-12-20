# archive_active_state_spec

> An already-active result depends on an exact, current pointer witness. The fixture creates a real managed generation and receipt under an owned scratch root. It then changes the pointer after inspection and requires refusal of the stale witness without mutation. The POSIX case preserves a literal backslash in the generation parent.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# archive_active_state_spec

An already-active result depends on an exact, current pointer witness. The fixture creates a real managed generation and receipt under an owned scratch root. It then changes the pointer after inspection and requires refusal of the stale witness without mutation. The POSIX case preserves a literal backslash in the generation parent.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/simple_registry_package_distribution.md |
| Research | N/A |
| Source | `test/01_unit/app/pkg/archive_active_state_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

An already-active result depends on an exact, current pointer witness. The fixture creates a real managed generation and receipt under an owned scratch root. It then changes the pointer after inspection and requires refusal of the stale witness without mutation. The POSIX case preserves a literal backslash in the generation parent.

## Examples

Run `simple test test/01_unit/app/pkg/archive_active_state_spec.spl --assert-ran` with a qualified FullCLI. These fixtures cover identity-only pointer inspection and do not assert archive-content integrity.

**Requirements:** N/A
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/simple_registry_package_distribution.md
**Research:** N/A

## Scenarios

### active package pointer witness

#### refuses a stale or unavailable pointer without touching the physical store

- Read a real leaf generation and the exact pointer witness
   - Expected: active.pointer_sha256 equals `activation_fixture_digest(original)`
   - Expected: require_unchanged_package_pointer(parent, active.pointer_sha256).is_ok() is true
   - Expected: registry_root_has_active_graph(parent).unwrap() is false
- Replace the pointer bytes and refuse the old witness
   - Expected: read_file_text_result(parent + "/active.sdn").unwrap() equals `replacement`
   - Expected: require_unchanged_package_pointer(parent, activation_fixture_digest(replacement)).is_ok() is true
- Refuse an invalid or removed witness without removing the generation
   - Expected: require_unchanged_package_pointer(parent, "").is_err() is true
   - Expected: require_unchanged_package_pointer(parent, active.pointer_sha256).is_err() is true
   - Expected: read_file_text_result(active.payload_root + "/metadata/package.sdn").unwrap() equals `fixture descriptor`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read a real leaf generation and the exact pointer witness")
val parent = activation_fixture_parent()
val original = activation_fixture_install(parent)
val active = read_active_package_generation(parent, "fixture", "example").unwrap()
expect(active.pointer_sha256).to_equal(activation_fixture_digest(original))
expect(require_unchanged_package_pointer(parent, active.pointer_sha256).is_ok()).to_equal(true)
expect(registry_root_has_active_graph(parent).unwrap()).to_equal(false)

step("Replace the pointer bytes and refuse the old witness")
val replacement = original + "\n"
assert(file_write(parent + "/active.sdn", replacement))
expect(require_unchanged_package_pointer(parent, active.pointer_sha256).unwrap_err()).to_contain("changed during verification")
expect(read_file_text_result(parent + "/active.sdn").unwrap()).to_equal(replacement)
expect(require_unchanged_package_pointer(parent, activation_fixture_digest(replacement)).is_ok()).to_equal(true)

step("Refuse an invalid or removed witness without removing the generation")
expect(require_unchanged_package_pointer(parent, "").is_err()).to_equal(true)
assert(file_delete(parent + "/active.sdn"))
expect(require_unchanged_package_pointer(parent, active.pointer_sha256).is_err()).to_equal(true)
expect(read_file_text_result(active.payload_root + "/metadata/package.sdn").unwrap()).to_equal("fixture descriptor")
```

</details>

#### classifies a committed graph and rejects the earlier leaf pointer witness

- Read the leaf pointer before a separately prepared graph replaces it
   - Expected: registry_root_has_active_graph(parent).unwrap() is false
- Classify the graph and require the current exact bytes before reporting success
   - Expected: registry_root_has_active_graph(parent).unwrap() is true
   - Expected: require_unchanged_package_pointer(parent, leaf.pointer_sha256).is_err() is true
   - Expected: require_unchanged_package_pointer(parent, activation_fixture_digest(next)).is_ok() is true
   - Expected: read_active_package_generation(parent, "fixture", "example").is_err() is true
   - Expected: read_file_text_result(parent + "/active.sdn").unwrap() equals `next`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read the leaf pointer before a separately prepared graph replaces it")
val parent = activation_fixture_parent()
activation_fixture_install(parent)
val leaf = read_active_package_generation(parent, "fixture", "example").unwrap()
expect(registry_root_has_active_graph(parent).unwrap()).to_equal(false)
val node = SdnValue.Dict({"package": SdnValue.String("example"), "version": SdnValue.String("1.0.0"),
    "kind": SdnValue.String("library"), "archive_sha256": SdnValue.String(leaf.pointer.archive_sha256),
    "sidecar_sha256": SdnValue.String(activation_fixture_digest("fixture sidecar")),
    "receipt_sha256": SdnValue.String(leaf.pointer.receipt_sha256),
    "owned_parent": SdnValue.String(parent), "generation": SdnValue.String(leaf.pointer.generation)})
val graph = sdn_encode_canonical(SdnValue.Dict({"schema": SdnValue.String("simple-registry-graph-generation/1"),
    "registry": SdnValue.String("fixture"), "root_package": SdnValue.String("example"),
    "nodes": SdnValue.Array([node]), "edges": SdnValue.Array([])}))
val graph_digest = activation_fixture_digest(graph)
assert(file_write(parent + "/graph-" + graph_digest + ".sdn", graph))
val next = sdn_encode_canonical(SdnValue.Dict({"schema": SdnValue.String("simple-registry-graph-active/1"),
    "registry": SdnValue.String("fixture"), "root_package": SdnValue.String("example"),
    "receipt_sha256": SdnValue.String(graph_digest), "previous_receipt_sha256": SdnValue.String(leaf.pointer.receipt_sha256),
    "previous_receipt_path": SdnValue.String(leaf.pointer.generation + ".sdn"),
    "snapshot_generation": SdnValue.Int(2), "policy_revision": SdnValue.Int(0),
    "snapshot_sha256": SdnValue.String(activation_fixture_digest("next fixture snapshot"))}))
assert(file_write(parent + "/active.sdn", next))

step("Classify the graph and require the current exact bytes before reporting success")
expect(registry_root_has_active_graph(parent).unwrap()).to_equal(true)
expect(require_unchanged_package_pointer(parent, leaf.pointer_sha256).is_err()).to_equal(true)
expect(require_unchanged_package_pointer(parent, activation_fixture_digest(next)).is_ok()).to_equal(true)
expect(read_active_package_generation(parent, "fixture", "example").is_err()).to_equal(true)
expect(read_file_text_result(parent + "/active.sdn").unwrap()).to_equal(next)
```

</details>

#### reports both byte-verified graph generation roots without authorizing deletion

- Create exact sibling slots containing independently bound root and dependency receipts
- Verify exact physical member bytes and retain both graph payload roots
   - Expected: proof.pointer_sha256 equals `activation_fixture_digest(pointer)`
   - Expected: proof.packages equals `2`
   - Expected: proof.proof.file_count equals `4`
   - Expected: proof.retained_payload_roots equals `[parent + "/.simple-package-stage-fixture", dependency + "/.simple-package-st... (full value in folded executable source)`
- Retain the previous committed generation under the same exact pointer witness
   - Expected: retention.pointer_sha256 equals `proof.pointer_sha256`
   - Expected: retention.active_payload_roots equals `proof.retained_payload_roots`
   - Expected: retention.rollback_payload_roots equals `[parent + "/.simple-package-stage-prior"]`
- Refuse changed rollback bytes without affecting the active graph or prior generation
   - Expected: verify_registry_graph_retention(parent, "fixture", "example").is_err() is true
   - Expected: verify_active_registry_graph_bytes(parent, "fixture", "example").is_ok() is true
   - Expected: read_file_text_result(parent + "/active.sdn").unwrap() equals `pointer`
- Restore the prior bytes and bind a distinct preceding graph receipt
   - Expected: previous_graph_digest == digest is false
- Retain only the distinct prior graph roots in the rollback list
   - Expected: graph_retention.pointer_sha256 equals `activation_fixture_digest(previous_graph_pointer)`
   - Expected: graph_retention.active_payload_roots equals `proof.retained_payload_roots`
   - Expected: graph_retention.rollback_payload_roots equals `[parent + "/.simple-package-stage-prior"]`
- Require refusal after modifying dependency bytes; leave both roots and pointer intact
   - Expected: verify_active_registry_graph_bytes(parent, "fixture", "example").is_err() is true
   - Expected: read_file_text_result(parent + "/active.sdn").unwrap() equals `pointer`
   - Expected: read_file_text_result(parent + "/.simple-package-stage-fixture/metadata/package.sdn").unwrap() equals `fixture descriptor`


<details>
<summary>Executable SSpec</summary>

Runnable source: 58 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create exact sibling slots containing independently bound root and dependency receipts")
val store = host_path_canonical(activation_fixture_parent())
val parent = store + "/" + "a".repeat(64)
val dependency = store + "/" + "b".repeat(64)
val previous_node = activation_graph_fixture_node(parent, "example", ".simple-package-stage-prior")
val previous = read_active_package_generation(parent, "fixture", "example").unwrap()
val root_node = activation_graph_fixture_node(parent, "example")
val dep_node = activation_graph_fixture_node(dependency, "dependency")
val graph = sdn_encode_canonical(SdnValue.Dict({"schema": SdnValue.String("simple-registry-graph-generation/1"),
    "registry": SdnValue.String("fixture"), "root_package": SdnValue.String("example"),
    "nodes": SdnValue.Array([root_node, dep_node]), "edges": SdnValue.Array([])}))
val digest = activation_fixture_digest(graph)
assert(file_write(parent + "/graph-" + digest + ".sdn", graph))
val pointer = sdn_encode_canonical(SdnValue.Dict({"schema": SdnValue.String("simple-registry-graph-active/1"),
    "registry": SdnValue.String("fixture"), "root_package": SdnValue.String("example"),
    "receipt_sha256": SdnValue.String(digest), "previous_receipt_sha256": SdnValue.String(previous.pointer.receipt_sha256),
    "previous_receipt_path": SdnValue.String(previous.pointer.generation + ".sdn")}))
assert(file_write(parent + "/active.sdn", pointer))
step("Verify exact physical member bytes and retain both graph payload roots")
val proof = verify_active_registry_graph_bytes(parent, "fixture", "example").unwrap()
expect(proof.pointer_sha256).to_equal(activation_fixture_digest(pointer))
expect(proof.packages).to_equal(2)
expect(proof.proof.file_count).to_equal(4)
expect(proof.retained_payload_roots).to_equal([parent + "/.simple-package-stage-fixture", dependency + "/.simple-package-stage-fixture"])
step("Retain the previous committed generation under the same exact pointer witness")
val retention = verify_registry_graph_retention(parent, "fixture", "example").unwrap()
expect(retention.pointer_sha256).to_equal(proof.pointer_sha256)
expect(retention.active_payload_roots).to_equal(proof.retained_payload_roots)
expect(retention.rollback_payload_roots).to_equal([parent + "/.simple-package-stage-prior"])
step("Refuse changed rollback bytes without affecting the active graph or prior generation")
assert(file_write(parent + "/.simple-package-stage-prior/metadata/package.sdn", "corrupted prior descriptor"))
expect(verify_registry_graph_retention(parent, "fixture", "example").is_err()).to_equal(true)
expect(verify_active_registry_graph_bytes(parent, "fixture", "example").is_ok()).to_equal(true)
expect(read_file_text_result(parent + "/active.sdn").unwrap()).to_equal(pointer)
step("Restore the prior bytes and bind a distinct preceding graph receipt")
assert(file_write(parent + "/.simple-package-stage-prior/metadata/package.sdn", "fixture descriptor"))
val previous_graph = sdn_encode_canonical(SdnValue.Dict({"schema": SdnValue.String("simple-registry-graph-generation/1"),
    "registry": SdnValue.String("fixture"), "root_package": SdnValue.String("example"),
    "nodes": SdnValue.Array([previous_node]), "edges": SdnValue.Array([])}))
val previous_graph_digest = activation_fixture_digest(previous_graph)
expect(previous_graph_digest == digest).to_equal(false)
assert(file_write(parent + "/graph-" + previous_graph_digest + ".sdn", previous_graph))
val previous_graph_pointer = sdn_encode_canonical(SdnValue.Dict({"schema": SdnValue.String("simple-registry-graph-active/1"),
    "registry": SdnValue.String("fixture"), "root_package": SdnValue.String("example"),
    "receipt_sha256": SdnValue.String(digest), "previous_receipt_sha256": SdnValue.String(previous_graph_digest),
    "previous_receipt_path": SdnValue.String("graph-" + previous_graph_digest + ".sdn")}))
assert(file_write(parent + "/active.sdn", previous_graph_pointer))
step("Retain only the distinct prior graph roots in the rollback list")
val graph_retention = verify_registry_graph_retention(parent, "fixture", "example").unwrap()
expect(graph_retention.pointer_sha256).to_equal(activation_fixture_digest(previous_graph_pointer))
expect(graph_retention.active_payload_roots).to_equal(proof.retained_payload_roots)
expect(graph_retention.rollback_payload_roots).to_equal([parent + "/.simple-package-stage-prior"])
assert(file_write(parent + "/active.sdn", pointer))
step("Require refusal after modifying dependency bytes; leave both roots and pointer intact")
assert(file_write(dependency + "/.simple-package-stage-fixture/metadata/package.sdn", "changed descriptor"))
expect(verify_active_registry_graph_bytes(parent, "fixture", "example").is_err()).to_equal(true)
expect(read_file_text_result(parent + "/active.sdn").unwrap()).to_equal(pointer)
expect(read_file_text_result(parent + "/.simple-package-stage-fixture/metadata/package.sdn").unwrap()).to_equal("fixture descriptor")
```

</details>

### active payload parent spelling on POSIX

#### reads the literal backslash parent without following the slash-shaped sibling

- Create two distinct real parent directories and activate only the literal one
- Read the generation through the literal directory and preserve its bytes
   - Expected: active.payload_root equals `literal + "/.simple-package-stage-fixture"`
   - Expected: read_file_text_result(active.payload_root + "/metadata/package.sdn").unwrap() equals `fixture descriptor`
   - Expected: read_active_package_generation(separate, "fixture", "example").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create two distinct real parent directories and activate only the literal one")
val root = activation_fixture_parent()
val literal = root + "/name\\part"
val separate = root + "/name/part"
assert(dir_create_all(literal))
assert(dir_create_all(separate))
activation_fixture_install(literal)
step("Read the generation through the literal directory and preserve its bytes")
val active = read_active_package_generation(literal, "fixture", "example").unwrap()
expect(active.payload_root).to_equal(literal + "/.simple-package-stage-fixture")
expect(read_file_text_result(active.payload_root + "/metadata/package.sdn").unwrap()).to_equal("fixture descriptor")
expect(read_active_package_generation(separate, "fixture", "example").is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/simple_registry_package_distribution.md`


</details>
