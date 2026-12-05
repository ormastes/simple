# Simple Distributed Textual Databases Acceptance Specification

> Exercises real SCV textual database stores (`app.scv.db.*`, `std.scv.*`) with isolated temporary directories, Ed25519 signatures, paged storage, CI durable manifests, and typed protocol/file capture evidence verified against closed `oracle_spec` expectations.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 156 | 156 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Simple Distributed Textual Databases Acceptance Specification

Exercises real SCV textual database stores (`app.scv.db.*`, `std.scv.*`) with isolated temporary directories, Ed25519 signatures, paged storage, CI durable manifests, and typed protocol/file capture evidence verified against closed `oracle_spec` expectations.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | `REQ-001` .. `REQ-069` |
| Plan | `doc/03_plan/sys_test/simple_distributed_textual_databases.md` |
| Design | `doc/05_design/simple_distributed_textual_databases.md` |
| Research | `doc/01_research/local/simple_distributed_textual_databases.md` |
| Source | `test/03_system/app/scv/feature/simple_distributed_textual_databases_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Exercises real SCV textual database stores (`app.scv.db.*`, `std.scv.*`) with
isolated temporary directories, Ed25519 signatures, paged storage, CI durable
manifests, and typed protocol/file capture evidence verified against closed
`oracle_spec` expectations.

## Examples

```simple
val root = setup_item2_apply_root()
val opened = db_apply_local(root, "", patch, setup_item2_apply_merge(), setup_item2_apply_policy(), 100u64)
```

**Requirements:** `REQ-001` .. `REQ-069`
**Plan:** `doc/03_plan/sys_test/simple_distributed_textual_databases.md`
**Design:** `doc/05_design/simple_distributed_textual_databases.md`
**Research:** `doc/01_research/local/simple_distributed_textual_databases.md`

## Scenarios

### Item 2 pure identity-map prerequisites (not durable acceptance)

#### keeps reverse identity and advances past a tombstoned sequence

- Create offline semantic changes
   - Expected: allocated.code equals `allocated`
   - Expected: allocated.sequence equals `1`
   - Expected: next.code equals `allocated`
   - Expected: next.sequence equals `2`
   - Expected: next.state.high_water[0].sequence equals `2`
   - Expected: next.state.bindings[0].tombstoned is true
   - Expected: identity_map_reverse(next.state, "bug", 1) equals `entity_ref_canonical(entity_ref_provisional(first))`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
val first = setup_item2_uid(1)
val second = setup_item2_uid(2)
val allocated = identity_map_allocate(identity_map_empty(first.database_namespace, 1), first)
expect(allocated.code).to_equal("allocated")
expect(allocated.sequence).to_equal(1)
val deleted = identity_map_tombstone(allocated.state, first)
val next = identity_map_allocate(deleted.state, second)
expect(next.code).to_equal("allocated")
expect(next.sequence).to_equal(2)
expect(next.state.high_water[0].sequence).to_equal(2)
expect(next.state.bindings[0].tombstoned).to_equal(true)
expect(identity_map_reverse(next.state, "bug", 1)).to_equal(entity_ref_canonical(entity_ref_provisional(first)))
```

</details>

#### replays a tombstoned identity without resurrecting it or advancing the allocator

- Create offline semantic changes
   - Expected: replay.code equals `tombstoned`
   - Expected: replay.sequence equals `1`
   - Expected: replay.state.bindings.len() equals `1`
   - Expected: replay.state.bindings[0].tombstoned is true
   - Expected: replay.state.high_water[0].sequence equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
val first = setup_item2_uid(1)
val allocated = identity_map_allocate(identity_map_empty(first.database_namespace, 1), first)
val deleted = identity_map_tombstone(allocated.state, first)
val replay = identity_map_allocate(deleted.state, first)
expect(replay.code).to_equal("tombstoned")
expect(replay.sequence).to_equal(1)
expect(replay.state.bindings.len()).to_equal(1)
expect(replay.state.bindings[0].tombstoned).to_equal(true)
expect(replay.state.high_water[0].sequence).to_equal(1)
```

</details>

#### rejects a foreign namespace without changing candidate bindings or high-water

- Create offline semantic changes
   - Expected: rejected.code equals `SCVDB_NAMESPACE_MISMATCH`
   - Expected: rejected.sequence equals `0`
   - Expected: rejected.state.bindings.len() equals `1`
   - Expected: rejected.state.high_water[0].sequence equals `1`
   - Expected: identity_map_reverse(rejected.state, "bug", 1) equals `entity_ref_canonical(entity_ref_provisional(first))`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
val first = setup_item2_uid(1)
val allocated = identity_map_allocate(identity_map_empty(first.database_namespace, 1), first)
val foreign = EntityUid(database_namespace: "22222222222222222222222222222222", entity_kind: first.entity_kind, actor: first.actor, counter: 2)
val rejected = identity_map_allocate(allocated.state, foreign)
expect(rejected.code).to_equal("SCVDB_NAMESPACE_MISMATCH")
expect(rejected.sequence).to_equal(0)
expect(rejected.state.bindings.len()).to_equal(1)
expect(rejected.state.high_water[0].sequence).to_equal(1)
expect(identity_map_reverse(rejected.state, "bug", 1)).to_equal(entity_ref_canonical(entity_ref_provisional(first)))
```

</details>

### Simple distributed textual databases: SCV + jj + GitHub

### REQ-001: Offline identity

#### should prove that it creates distinct durable IDs on disconnected replicas

- Create offline semantic changes
- Drive accepted state and inspect its receipt
   - Expected: left.uid.counter equals `1u64`
   - Expected: right.uid.counter equals `1u64`
   - Expected: file_read("{saved.root}/.scv/local/actors/{saved.actor.hex}.counter") equals `scv-db/actor/v1\n{namespace}\n{saved.actor.hex}\n1\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
val left_root = setup_item2_apply_root()
val right_root = setup_item2_apply_root()
val namespace = "00112233445566778899aabbccddeeff"
val left = db_actor_reserve(db_actor_open(left_root, namespace).unwrap(), "bug").unwrap()
val right = db_actor_reserve(db_actor_open(right_root, namespace).unwrap(), "bug").unwrap()
step("Drive accepted state and inspect its receipt")
expect(entity_ref_canonical(entity_ref_provisional(left.uid)) == entity_ref_canonical(entity_ref_provisional(right.uid))).to_be(false)
expect(left.uid.counter).to_equal(1u64)
expect(right.uid.counter).to_equal(1u64)
for reservation in [left, right]:
    val saved = reservation.session
    expect(file_read("{saved.root}/.scv/local/actors/{saved.actor.hex}.counter")).to_equal("scv-db/actor/v1\n{namespace}\n{saved.actor.hex}\n1\n")
```

</details>

#### should prove that it rotates incarnation after cloned counter rollback

- Create offline semantic changes
- Drive the boundary state and inspect preserved invariants
   - Expected: first.uid.counter equals `restored.uid.counter`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
val root = setup_item2_apply_root()
val original = db_actor_open(root, "00112233445566778899aabbccddeeff").unwrap()
val path = "{root}/.scv/local/actors/{original.actor.hex}.counter"
val saved = file_read(path)
val first = db_actor_reserve(original, "bug").unwrap()
expect(file_write(path, saved)).to_be(true)
val restored = db_actor_reserve(original, "bug").unwrap()
step("Drive the boundary state and inspect preserved invariants")
expect(first.uid.counter).to_equal(restored.uid.counter)
expect(first.uid.actor == restored.uid.actor).to_be(false)
expect(file_exists("{root}/.scv/local/actors/{first.session.actor.hex}.counter")).to_be(true)
expect(file_exists("{root}/.scv/local/actors/{restored.session.actor.hex}.counter")).to_be(true)
expect(file_read(path).starts_with("scv-db/actor-retired/v1\n")).to_be(true)
```

</details>

#### should prove that it rejects reused actor-counter identity with different bytes

- Create offline semantic changes
- Inject the failure and inspect fail-closed state
   - Expected: db_apply_local(root, accepted.head, collision, setup_item2_apply_merge(), setup_item2_apply_policy([collision]), 10) equals `Err("SCVDB_ACTOR_COUNTER_COLLISION")`
   - Expected: after.head equals `before.head`
   - Expected: after.state equals `before.state`
   - Expected: db_read_local_view(root, setup_item2_apply_policy()).unwrap().image.state.accepted.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
val root = setup_item2_apply_root()
val first_patch = setup_item2_apply_patch(1, "")
val accepted = db_apply_local(root, "", first_patch, setup_item2_apply_merge(), setup_item2_apply_policy(), 10).unwrap()
val before = db_store_read(root)
var collision = first_patch
collision.provenance = "different signed bytes for the same actor and counter"
collision = setup_item2_apply_resign(collision)
step("Inject the failure and inspect fail-closed state")
expect(collision.payload_digest == first_patch.payload_digest).to_be(false)
expect(db_apply_local(root, accepted.head, collision, setup_item2_apply_merge(), setup_item2_apply_policy([collision]), 10)).to_equal(Err("SCVDB_ACTOR_COUNTER_COLLISION"))
val after = db_store_read(root)
expect(after.head).to_equal(before.head)
expect(after.state).to_equal(before.state)
expect(db_read_local_view(root, setup_item2_apply_policy()).unwrap().image.state.accepted.len()).to_equal(1)
```

</details>

### REQ-002: Compact alias

#### should prove that it resolves a settled u64 under namespace epoch and kind

- Create offline semantic changes
- Drive accepted state and inspect its receipt
   - Expected: row.entity equals `entity_ref_canonical(setup_item2_paged_ref(1))`
   - Expected: db_paged_current_row(root, policy, setup_item2_paged_ref(1)).unwrap().unwrap() equals `row`
   - Expected: db_paged_open(root, policy).unwrap().head equals `head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
val (root, head, header, alias, context) = setup_item2_compact_alias()
step("Drive accepted state and inspect its receipt")
val policy = setup_item2_paged_policy()
val row = db_paged_current_row(root, policy, entity_ref_settled(alias)).unwrap().unwrap()
expect(row.entity).to_equal(entity_ref_canonical(setup_item2_paged_ref(1)))
expect(db_paged_current_row(root, policy, setup_item2_paged_ref(1)).unwrap().unwrap()).to_equal(row)
for foreign in [SettledAlias(database_namespace: "ffffffffffffffffffffffffffffffff", authority_epoch: alias.authority_epoch, entity_kind: "bug", sequence: 1u64), SettledAlias(database_namespace: alias.database_namespace, authority_epoch: 2u64, entity_kind: "bug", sequence: 1u64)]:
    expect(db_paged_current_row(root, policy, entity_ref_settled(foreign)).is_err()).to_be(true)
val wrong_kind = SettledAlias(database_namespace: alias.database_namespace, authority_epoch: alias.authority_epoch, entity_kind: "test", sequence: 1u64)
expect(db_paged_current_row(root, policy, entity_ref_settled(wrong_kind)).unwrap()).to_be_nil()
expect(db_paged_open(root, policy).unwrap().head).to_equal(head)
```

</details>

#### should prove that it round-trips a context-elided integer through its versioned header

- Create offline semantic changes
- Drive the boundary state and inspect preserved invariants
   - Expected: file_read("{root}/alias-cell.txt") equals `1`
   - Expected: decoded equals `alias`
   - Expected: db_paged_current_row(root, setup_item2_paged_policy(), entity_ref_settled(decoded)).unwrap().unwrap().entity equals `entity_ref_canonical(setup_item2_paged_ref(1))`
   - Expected: db_paged_open(root, setup_item2_paged_policy()).unwrap().head equals `head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
val (root, head, header, alias, context) = setup_item2_compact_alias()
expect(file_write("{root}/alias-header.txt", header)).to_be(true)
expect(file_write("{root}/alias-cell.txt", db_alias_cell_encode(header, alias).unwrap())).to_be(true)
step("Drive the boundary state and inspect preserved invariants")
val decoded = db_alias_cell_decode(file_read("{root}/alias-header.txt"), file_read("{root}/alias-cell.txt"), context).unwrap()
expect(file_read("{root}/alias-cell.txt")).to_equal("1")
expect(decoded).to_equal(alias)
expect(db_paged_current_row(root, setup_item2_paged_policy(), entity_ref_settled(decoded)).unwrap().unwrap().entity).to_equal(entity_ref_canonical(setup_item2_paged_ref(1)))
expect(db_paged_open(root, setup_item2_paged_policy()).unwrap().head).to_equal(head)
```

</details>

#### should prove that it rejects a bare integer copied without identity context

- Create offline semantic changes
- Inject the failure and inspect fail-closed state
   - Expected: db_alias_cell_decode("", cell, context) equals `Err("SCVDB_ALIAS_HEADER")`
   - Expected: db_alias_cell_decode(header, cell, foreign) equals `Err("SCVDB_ALIAS_CONTEXT")`
   - Expected: db_paged_open(root, setup_item2_paged_policy()).unwrap().head equals `head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
val (root, head, header, alias, context) = setup_item2_compact_alias()
expect(file_write("{root}/copied-cell.txt", "1")).to_be(true)
step("Inject the failure and inspect fail-closed state")
val cell = file_read("{root}/copied-cell.txt")
expect(db_alias_cell_decode("", cell, context)).to_equal(Err("SCVDB_ALIAS_HEADER"))
val foreign = DbAliasContext(namespace: context.namespace, epoch: context.epoch + 1u64, kind: context.kind)
expect(db_alias_cell_decode(header, cell, foreign)).to_equal(Err("SCVDB_ALIAS_CONTEXT"))
expect(db_paged_open(root, setup_item2_paged_policy()).unwrap().head).to_equal(head)
```

</details>

### REQ-003: Canonical identity preservation

#### should prove that it adds aliases without changing ChangeIdentity or RevisionIdentity

- Create offline semantic changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Drive accepted state and inspect its receipt")
check_replica_contract("REQ-003", "drive accepted canonical identity preservation state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it keeps canonical identities stable across compaction and replay

- Create offline semantic changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Drive the boundary state and inspect preserved invariants")
check_replica_contract("REQ-003", "drive boundary canonical identity preservation state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects alias-driven renumbering of canonical SCV identities

- Create offline semantic changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Inject the failure and inspect fail-closed state")
check_replica_contract("REQ-003", "inject unsafe canonical identity preservation state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-004: Identity map

#### should prove that it commits bidirectional aliases allocator receipt and tombstone atomically

- Create offline semantic changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Drive accepted state and inspect its receipt")
check_replica_contract("REQ-004", "drive accepted identity map state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it leaves gaps while preserving high-water marks after deletion

- Create offline semantic changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Drive the boundary state and inspect preserved invariants")
check_replica_contract("REQ-004", "drive boundary identity map state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects reuse or allocation derived from live row count

- Create offline semantic changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Inject the failure and inspect fail-closed state")
check_replica_contract("REQ-004", "inject unsafe identity map state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-005: Fixed authority

#### should prove that it allocates only through the configured protected settled ref

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("REQ-005", "drive accepted fixed authority state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it allows a mirror to verify but not allocate identifiers

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("REQ-005", "drive boundary fixed authority state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it requires a new namespace when old-authority fencing is unproven

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("REQ-005", "inject unsafe fixed authority state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-006: Settlement admission

#### should prove that it authorizes signature ACL versions dependencies and closure before allocation

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("REQ-006", "drive accepted settlement admission state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it admits an empty conflict-free batch without advancing unrelated allocators

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("REQ-006", "drive boundary settlement admission state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects unauthorized or incompatible patches before candidate creation

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("REQ-006", "inject unsafe settlement admission state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-007: Atomic candidate

#### should prove that it writes allocation aliases rewritten references and registry in one tree

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("REQ-007", "drive accepted atomic candidate state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it builds a candidate with fetched head as its sole parent

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("REQ-007", "drive boundary atomic candidate state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects partially published identity state

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("REQ-007", "inject unsafe atomic candidate state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-008: Publication and uncertainty

#### should prove that it publishes by expected-old-head update then verifies accepted batch

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("REQ-008", "drive accepted publication and uncertainty state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it replans a losing integrator from the newly fetched head

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("REQ-008", "drive boundary publication and uncertainty state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it checks canonical history after lost acknowledgement before allocating again

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("REQ-008", "inject unsafe publication and uncertainty state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-009: Rollback detection

#### should prove that it verifies the signed chained receipt before next allocation

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("REQ-009", "drive accepted rollback detection state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it restores from a current receipt with unchanged high-water marks

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("REQ-009", "drive boundary rollback detection state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it blocks ancestry epoch or allocator regression

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("REQ-009", "inject unsafe rollback detection state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-010: Typed patches

#### should prove that it round-trips every required patch identity dependency and operation field

- Transport signed typed patches
- Read back every signed transport field
   - Expected: decoded equals `patch`
   - Expected: decoded.operations.len() equals `8`
   - Expected: decoded.actor_counter equals `18446744073709551615u64`
   - Expected: decoded.causal_dependencies equals `["dependency"]`
   - Expected: db_patch_encode(decoded).unwrap() equals `wire`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Transport signed typed patches")
val root = setup_item2_apply_root()
val patch = setup_item2_wire_patch()
val wire = db_patch_encode(patch).unwrap()
expect(file_write("{root}/signed-patch", wire)).to_be(true)
val decoded = db_patch_decode(file_read("{root}/signed-patch")).unwrap()
step("Read back every signed transport field")
# Transport receipt only; this deliberately mixed operation vector
# is not claimed to be one semantically admissible transaction.
expect(decoded).to_equal(patch)
expect(decoded.operations.len()).to_equal(8)
expect(decoded.actor_counter).to_equal(18446744073709551615u64)
expect(decoded.causal_dependencies).to_equal(["dependency"])
expect(db_patch_encode(decoded).unwrap()).to_equal(wire)
val (seed, public_key) = pure_ed25519_keypair_from_seed([43u8;32])
expect(pure_ed25519_verify(public_key, db_patch_signing_bytes(decoded).unwrap(), decoded.signature)).to_be(true)
```

</details>

#### should prove that it preserves ordered operations and explicit preconditions

- Transport signed typed patches
- Apply ordered updates and reject stale preconditions
   - Expected: decoded.operations equals `ordered.operations`
   - Expected: applied.code equals `ok`
   - Expected: db_field_value(before.image.state.rows[0].fields, "title") equals `DbValue.Text("final")`
   - Expected: before.image.state.accepted.len() equals `2`
   - Expected: rejected.code equals `conflict`
   - Expected: after.image.state equals `before.image.state`
   - Expected: after.head equals `before.head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Transport signed typed patches")
val root = setup_item2_apply_root()
val first_patch = setup_item2_apply_patch(1, "")
val first = db_apply_local(root, "", first_patch, setup_item2_apply_merge(), setup_item2_apply_policy(), 10).unwrap()
val entity = db_operation_ref(first_patch.operations[0])
var ordered = setup_item2_apply_patch(2, first.revision)
ordered.causal_dependencies = [first_patch.batch_id]
ordered.operations = [
    DbOperation.UpdateFields(entity, [FieldEdit(field: "title", before: DbValue.Text("bug-1"), after: DbValue.Text("intermediate"))], RowPrecondition(base_row: first_patch.batch_id, expected_revision: first_patch.batch_id, expected_fields: [DbField(name: "title", value: DbValue.Text("bug-1"))])),
    DbOperation.UpdateFields(entity, [FieldEdit(field: "title", before: DbValue.Text("intermediate"), after: DbValue.Text("final"))], RowPrecondition(base_row: "", expected_revision: "", expected_fields: [DbField(name: "title", value: DbValue.Text("intermediate"))]))
]
ordered = setup_item2_apply_resign(ordered)
expect(file_write("{root}/ordered-patch", db_patch_encode(ordered).unwrap())).to_be(true)
val decoded = db_patch_decode(file_read("{root}/ordered-patch")).unwrap()
step("Apply ordered updates and reject stale preconditions")
expect(decoded.operations).to_equal(ordered.operations)
val policy = setup_item2_apply_policy([ordered])
val applied = db_apply_local(root, first.head, decoded, setup_item2_apply_merge(), policy, 10).unwrap()
expect(applied.code).to_equal("ok")
val before = db_read_local_view(root, policy).unwrap()
expect(db_field_value(before.image.state.rows[0].fields, "title")).to_equal(DbValue.Text("final"))
expect(before.image.state.accepted.len()).to_equal(2)
var stale = setup_item2_apply_edit(3, applied.revision, "forbidden")
stale.operations = [DbOperation.UpdateFields(entity, [FieldEdit(field: "title", before: DbValue.Text("final"), after: DbValue.Text("forbidden"))], RowPrecondition(base_row: first_patch.batch_id, expected_revision: first_patch.batch_id, expected_fields: [DbField(name: "title", value: DbValue.Text("bug-1"))]))]
stale = setup_item2_apply_resign(stale)
val stale_policy = setup_item2_apply_policy([ordered, stale])
val rejected = db_apply_local(root, applied.head, db_patch_decode(db_patch_encode(stale).unwrap()).unwrap(), setup_item2_apply_merge(), stale_policy, 10).unwrap()
expect(rejected.code).to_equal("conflict")
val after = db_read_local_view(root, stale_policy).unwrap()
expect(after.image.state).to_equal(before.image.state)
expect(after.head).to_equal(before.head)
```

</details>

#### should prove that it rejects a patch missing signature provenance or version identity

- Transport signed typed patches
   - Expected: db_patch_seal(no_version) equals `Err("SCVDB_VERSION")`
- Reject incomplete envelopes without publication
   - Expected: db_apply_local(root, applied.head, unsigned, setup_item2_apply_merge(), policy, 10) equals `Err("SCVDB_SIGNATURE_INVALID")`
   - Expected: db_apply_local(root, applied.head, no_provenance, setup_item2_apply_merge(), policy, 10) equals `Err("SCVDB_SIGNED_PROVENANCE_REQUIRED")`
   - Expected: db_apply_local(root, applied.head, no_version, setup_item2_apply_merge(), policy, 10) equals `Err("SCVDB_VERSION")`
   - Expected: db_apply_local(root, applied.head, no_reducer, setup_item2_apply_merge(), policy, 10) equals `Err("SCVDB_VERSION")`
   - Expected: db_apply_local(root, applied.head, no_signer, setup_item2_apply_merge(), policy, 10) equals `Err("SCVDB_SIGNED_PROVENANCE_REQUIRED")`
   - Expected: db_apply_local(root, applied.head, no_digest_version, setup_item2_apply_merge(), policy, 10) equals `Err("SCVDB_DIGEST_ALGORITHM")`
   - Expected: db_apply_local(root, applied.head, no_signature_version, setup_item2_apply_merge(), policy, 10) equals `Err("SCVDB_SIGNATURE_ALGORITHM")`
   - Expected: db_store_read(root).head equals `before.head`
   - Expected: db_store_read(root).state equals `before.state`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Transport signed typed patches")
val root = setup_item2_apply_root()
val initial = setup_item2_apply_patch(1, "")
val applied = db_apply_local(root, "", initial, setup_item2_apply_merge(), setup_item2_apply_policy(), 10).unwrap()
val before = db_store_read(root)
val valid = setup_item2_apply_patch(2, applied.revision)
var unsigned = valid
unsigned.signature = []
var no_provenance = valid
no_provenance.provenance = ""
no_provenance = db_patch_seal(no_provenance).unwrap()
var no_version = valid
no_version.schema_revision = ""
expect(db_patch_seal(no_version)).to_equal(Err("SCVDB_VERSION"))
var no_reducer = valid
no_reducer.reducer_revision = ""
var no_signer = valid
no_signer.signer = ""
no_signer = db_patch_seal(no_signer).unwrap()
var no_digest_version = valid
no_digest_version.digest_version = 0
var no_signature_version = valid
no_signature_version.signature_version = 0
no_signature_version = db_patch_seal(no_signature_version).unwrap()
step("Reject incomplete envelopes without publication")
val policy = setup_item2_apply_policy([valid])
expect(db_apply_local(root, applied.head, unsigned, setup_item2_apply_merge(), policy, 10)).to_equal(Err("SCVDB_SIGNATURE_INVALID"))
expect(db_apply_local(root, applied.head, no_provenance, setup_item2_apply_merge(), policy, 10)).to_equal(Err("SCVDB_SIGNED_PROVENANCE_REQUIRED"))
expect(db_apply_local(root, applied.head, no_version, setup_item2_apply_merge(), policy, 10)).to_equal(Err("SCVDB_VERSION"))
expect(db_apply_local(root, applied.head, no_reducer, setup_item2_apply_merge(), policy, 10)).to_equal(Err("SCVDB_VERSION"))
expect(db_apply_local(root, applied.head, no_signer, setup_item2_apply_merge(), policy, 10)).to_equal(Err("SCVDB_SIGNED_PROVENANCE_REQUIRED"))
expect(db_apply_local(root, applied.head, no_digest_version, setup_item2_apply_merge(), policy, 10)).to_equal(Err("SCVDB_DIGEST_ALGORITHM"))
expect(db_apply_local(root, applied.head, no_signature_version, setup_item2_apply_merge(), policy, 10)).to_equal(Err("SCVDB_SIGNATURE_ALGORITHM"))
expect(db_store_read(root).head).to_equal(before.head)
expect(db_store_read(root).state).to_equal(before.state)
```

</details>

### REQ-011: Canonical encoding

#### should prove that it produces identical domain-separated bytes for equivalent typed values

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("REQ-011", "drive accepted canonical encoding state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it keeps delimiter-like Unicode data unambiguous through length framing

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("REQ-011", "drive boundary canonical encoding state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it quarantines one batch ID reused with different canonical bytes

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("REQ-011", "inject unsafe canonical encoding state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-012: Pure reducer

#### should prove that it reduces an authorized patch without adapter or credential access

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("REQ-012", "drive accepted pure reducer state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it returns the same plan under provider-free fixture implementations

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("REQ-012", "drive boundary pure reducer state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects merge planning attempted before authorization

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("REQ-012", "inject unsafe pure reducer state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-013: Merge semantics

#### should prove that it merges concurrent edits to different schema-declared fields

- Settle compact identifiers
- Apply two signed edits with the same original semantic base
   - Expected: title.base_revision equals `note.base_revision`
   - Expected: title.causal_dependencies equals `[]`
   - Expected: note.causal_dependencies equals `[]`
   - Expected: combined.code equals `ok`
- Reopen actual accepted state and verify both independent fields
   - Expected: reopened.head equals `combined.head`
   - Expected: reopened.image.state.accepted.len() equals `3`
   - Expected: reopened.image.catalog.records.len() equals `0`
   - Expected: db_field_value(reopened.image.state.rows[0].fields, "title") equals `DbValue.Text("changed title")`
   - Expected: db_field_value(reopened.image.state.rows[0].fields, "note") equals `DbValue.Text("independent note")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
val root = setup_item2_apply_root()
val create = setup_item2_apply_patch(1, "")
val merge = setup_item2_merge_rules()
val first = db_apply_local(root, "", create, merge, setup_item2_merge_admission([create]), 10).unwrap()
val title = setup_item2_apply_edit(2, first.revision, "changed title")
var note = setup_item2_apply_patch(3, first.revision)
note.operations = [DbOperation.UpdateFields(db_operation_ref(create.operations[0]), [FieldEdit(field: "note", before: DbValue.Absent, after: DbValue.Text("independent note"))], RowPrecondition(base_row: "", expected_revision: "", expected_fields: []))]
note = setup_item2_apply_resign(note)
val admission = setup_item2_merge_admission([create, title, note])
step("Apply two signed edits with the same original semantic base")
expect(title.base_revision).to_equal(note.base_revision)
expect(title.causal_dependencies).to_equal([])
expect(note.causal_dependencies).to_equal([])
val left = db_apply_local(root, first.head, title, merge, admission, 10).unwrap()
val combined = db_apply_local(root, left.head, note, merge, admission, 10).unwrap()
expect(combined.code).to_equal("ok")
step("Reopen actual accepted state and verify both independent fields")
val reopened = db_read_local_view(root, admission).unwrap()
expect(reopened.head).to_equal(combined.head)
expect(reopened.image.state.accepted.len()).to_equal(3)
expect(reopened.image.catalog.records.len()).to_equal(0)
expect(db_field_value(reopened.image.state.rows[0].fields, "title")).to_equal(DbValue.Text("changed title"))
expect(db_field_value(reopened.image.state.rows[0].fields, "note")).to_equal(DbValue.Text("independent note"))
```

</details>

#### should prove that it retains delete-update and same-scalar races as explicit conflicts

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("REQ-013", "drive boundary merge semantics state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects undeclared list or set merge guesses

- Settle compact identifiers
- Admit original signatures and reviewed metadata but reject absent merge rules
   - Expected: db_apply_local(root, first.head, patch, merge, admission, 10) equals `Err("SCVDB_UNKNOWN_FIELD")`
   - Expected: db_store_read(root).head equals `before.head`
   - Expected: db_store_read(root).state equals `before.state`
   - Expected: reopened.image.state.accepted.len() equals `1`
   - Expected: reopened.image.catalog.records.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
val root = setup_item2_apply_root()
val create = setup_item2_apply_patch(1, "")
val merge = setup_item2_merge_rules()
val first = db_apply_local(root, "", create, merge, setup_item2_merge_admission([create]), 10).unwrap()
var list_edit = setup_item2_apply_patch(2, first.revision)
list_edit.operations = [DbOperation.UpdateFields(db_operation_ref(create.operations[0]), [FieldEdit(field: "items", before: DbValue.Absent, after: DbValue.List([DbValue.Text("one")]))], RowPrecondition(base_row: "", expected_revision: "", expected_fields: []))]
list_edit = setup_item2_apply_resign(list_edit)
var set_edit = setup_item2_apply_patch(3, first.revision)
set_edit.operations = [DbOperation.UpdateFields(db_operation_ref(create.operations[0]), [FieldEdit(field: "tags", before: DbValue.Absent, after: DbValue.Set([DbValue.Text("one")]))], RowPrecondition(base_row: "", expected_revision: "", expected_fields: []))]
set_edit = setup_item2_apply_resign(set_edit)
val admission = setup_item2_merge_admission([create, list_edit, set_edit])
val before = db_store_read(root)
step("Admit original signatures and reviewed metadata but reject absent merge rules")
for patch in [list_edit, set_edit]:
    expect(db_apply_local(root, first.head, patch, merge, admission, 10)).to_equal(Err("SCVDB_UNKNOWN_FIELD"))
    expect(db_store_read(root).head).to_equal(before.head)
    expect(db_store_read(root).state).to_equal(before.state)
val reopened = db_read_local_view(root, admission).unwrap()
expect(reopened.image.state.accepted.len()).to_equal(1)
expect(reopened.image.catalog.records.len()).to_equal(0)
```

</details>

### REQ-014: Causality

#### should prove that it orders causal dependencies before deterministic batch-ID ties

- Create offline semantic changes
- Settle child-first arrivals and reopen every transition in a fresh process
- Inspect actual receipt ancestry and allocator-backed deterministic order
   - Expected: order equals `setup_item2_causal_order(fixture)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-014
item2_causal_runtime = setup_item2_causal_runtime()
step("Create offline semantic changes")
val initial = setup_item2_queue_fixture(3u64)
val fixture = setup_item2_queue_dependencies(initial, 1, [initial.patches[0].batch_id])
step("Settle child-first arrivals and reopen every transition in a fresh process")
val order = check_item2_causal_drain(item2_causal_runtime, fixture, [1, 2, 0])
step("Inspect actual receipt ancestry and allocator-backed deterministic order")
expect(order).to_equal(setup_item2_causal_order(fixture))
check_item2_causal_cleanup(fixture)
```

</details>

#### should prove that it preserves concurrency when remote settlement order differs

- Create the same dependency graph at two isolated disposable authorities
- Settle child-first and predecessor-first arrival orders
   - Expected: left_order equals `setup_item2_causal_order(left)`
   - Expected: right_order equals `setup_item2_causal_order(right)`
   - Expected: left_order equals `right_order`
- Verify settlement order added no causal edges to concurrent signed work
   - Expected: work.patch.causal_dependencies equals `[fixture.patches[0].batch_id]`
   - Expected: work.patch.causal_dependencies.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-014
item2_causal_runtime = setup_item2_causal_runtime()
step("Create the same dependency graph at two isolated disposable authorities")
val first = setup_item2_queue_fixture(3u64)
val left = setup_item2_queue_dependencies(first, 1, [first.patches[0].batch_id])
val second = setup_item2_queue_fixture(3u64)
val right = setup_item2_queue_dependencies(second, 1, [second.patches[0].batch_id])
step("Settle child-first and predecessor-first arrival orders")
val left_order = check_item2_causal_drain(item2_causal_runtime, left, [1, 2, 0])
val right_order = check_item2_causal_drain(item2_causal_runtime, right, [0, 1, 2])
expect(left_order).to_equal(setup_item2_causal_order(left))
expect(right_order).to_equal(setup_item2_causal_order(right))
expect(left_order).to_equal(right_order)
step("Verify settlement order added no causal edges to concurrent signed work")
for fixture in [left, right]:
    val reopened = db_settlement_queue_open(fixture.source, fixture.config.policy.admission).unwrap()
    for work in reopened.queue.items:
        if work.patch.batch_id == fixture.patches[1].batch_id:
            expect(work.patch.causal_dependencies).to_equal([fixture.patches[0].batch_id])
        else:
            expect(work.patch.causal_dependencies.len()).to_equal(0)
    check_item2_causal_cleanup(fixture)
```

</details>

#### should prove that it rejects missing causal bases instead of inventing order

- Persist signed work whose external predecessor has not arrived
- Refuse invented dependency order and inspect unchanged durable authority
   - Expected: reopened equals `queued`
   - Expected: reopened.queue.items[0].phase equals `queued`
   - Expected: reopened.queue.items[0].attempts equals `0u64`
   - Expected: check_item2_queue_git(remote, ["show-ref"]) equals `before_refs`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-014
item2_causal_runtime = setup_item2_causal_runtime()
step("Persist signed work whose external predecessor has not arrived")
val fixture = setup_item2_queue_dependencies(setup_item2_queue_fixture(), 1,
    [sha256_text("unreceived external predecessor")])
val queued = db_settlement_enqueue(fixture.source, "", fixture.patches[1], fixture.config.policy.admission).unwrap()
check_item2_causal_reopen(item2_causal_runtime, fixture, queued)
val remote = fixture.config.authority.remote
val before_refs = check_item2_queue_git(remote, ["show-ref"])
step("Refuse invented dependency order and inspect unchanged durable authority")
expect(db_settlement_resume_local(fixture.source, queued.head, fixture.config,
    setup_item2_queue_sign)).to_equal(Err("SCVDB_QUEUE_DEPENDENCY_BLOCKED"))
val reopened = db_settlement_queue_open(fixture.source, fixture.config.policy.admission).unwrap()
expect(reopened).to_equal(queued)
expect(reopened.queue.items[0].phase).to_equal("queued")
expect(reopened.queue.items[0].attempts).to_equal(0u64)
expect(reopened.queue.items[0].journal).to_be_nil()
expect(check_item2_queue_git(remote, ["show-ref"])).to_equal(before_refs)
check_item2_causal_reopen(item2_causal_runtime, fixture, reopened)
check_item2_causal_cleanup(fixture)
```

</details>

### REQ-015: Replay and compatibility

#### should prove that it replays an accepted batch as an idempotent no-op

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("REQ-015", "drive accepted replay and compatibility state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it matches full and incremental materialization during migration

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("REQ-015", "drive boundary replay and compatibility state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects unknown versions and reducer downgrades

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("REQ-015", "inject unsafe replay and compatibility state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-016: Immutable evidence entities

#### should prove that it persists all ten immutable evidence entity kinds with revision links

- Classify configuration-bound evidence
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive accepted state and inspect its receipt")
check_test_evidence_contract("REQ-016", "drive accepted immutable evidence entities state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it shares one run manifest across compact observation references

- Classify configuration-bound evidence
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive the boundary state and inspect preserved invariants")
check_test_evidence_contract("REQ-016", "drive boundary immutable evidence entities state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects mutation of an admitted evidence revision

- Classify configuration-bound evidence
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Inject the failure and inspect fail-closed state")
check_test_evidence_contract("REQ-016", "inject unsafe immutable evidence entities state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-017: Observation identity

#### should prove that it deduplicates identical provider identity and payload digest

- Classify configuration-bound evidence
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive accepted state and inspect its receipt")
check_test_evidence_contract("REQ-017", "drive accepted observation identity state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it retains a genuine rerun under a distinct attempt identity

- Classify configuration-bound evidence
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive the boundary state and inspect preserved invariants")
check_test_evidence_contract("REQ-017", "drive boundary observation identity state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it quarantines identical observation identity with changed bytes

- Classify configuration-bound evidence
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Inject the failure and inspect fail-closed state")
check_test_evidence_contract("REQ-017", "inject unsafe observation identity state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-018: Outcome separation

#### should prove that it classifies immutable actual outcome against a pinned expectation

- Classify configuration-bound evidence
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive accepted state and inspect its receipt")
check_test_evidence_contract("REQ-018", "drive accepted outcome separation state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it records XPASS signature mismatch infrastructure and incomplete distinctly

- Classify configuration-bound evidence
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive the boundary state and inspect preserved invariants")
check_test_evidence_contract("REQ-018", "drive boundary outcome separation state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it prevents observation ingestion from rewriting expectation policy

- Classify configuration-bound evidence
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Inject the failure and inspect fail-closed state")
check_test_evidence_contract("REQ-018", "inject unsafe outcome separation state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-019: Configuration and reproduction

#### should prove that it binds a custom failure to exact config and reproduction revisions

- Classify configuration-bound evidence
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive accepted state and inspect its receipt")
check_test_evidence_contract("REQ-019", "drive accepted configuration and reproduction state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it records restricted expired and missing dependency availability honestly

- Classify configuration-bound evidence
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive the boundary state and inspect preserved invariants")
check_test_evidence_contract("REQ-019", "drive boundary configuration and reproduction state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects moving names private paths or mutable jj IDs as reproducibility

- Classify configuration-bound evidence
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Inject the failure and inspect fail-closed state")
check_test_evidence_contract("REQ-019", "inject unsafe configuration and reproduction state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-020: Coverage finality

#### should prove that it closes a run only after all declared chunks and digests reconcile

- Classify configuration-bound evidence
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive accepted state and inspect its receipt")
check_test_evidence_contract("REQ-020", "drive accepted coverage finality state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it records skipped missing retried and superseded shards explicitly

- Classify configuration-bound evidence
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive the boundary state and inspect preserved invariants")
check_test_evidence_contract("REQ-020", "drive boundary coverage finality state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it keeps absent observations NOT_RUN or INCOMPLETE rather than PASS

- Classify configuration-bound evidence
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Inject the failure and inspect fail-closed state")
check_test_evidence_contract("REQ-020", "inject unsafe coverage finality state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-021: CI authority

#### should prove that it accepts CI observations and evidence under append-only authority

- Classify configuration-bound evidence
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive accepted state and inspect its receipt")
check_test_evidence_contract("REQ-021", "drive accepted ci authority state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it records untrusted fork evidence without release qualification

- Classify configuration-bound evidence
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Drive the boundary state and inspect preserved invariants")
check_test_evidence_contract("REQ-021", "drive boundary ci authority state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects CI attempts to approve expectations close bugs or promote configs

- Classify configuration-bound evidence
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Classify configuration-bound evidence")
step("Inject the failure and inspect fail-closed state")
check_test_evidence_contract("REQ-021", "inject unsafe ci authority state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-022: Git capability contract

#### should prove that it settles through exact-head CAS protection and read-back capabilities

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("REQ-022", "drive accepted git capability contract state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it classifies a stale-head race separately from transport failure

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("REQ-022", "drive boundary git capability contract state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it disables allocator mode without admitted protection or read-back

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("REQ-022", "inject unsafe git capability contract state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-023: GitHub-first delivery

#### should prove that it round-trips GitHub settlement and Actions ingestion

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("REQ-023", "drive accepted github-first delivery state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it passes equivalent non-GitHub Git GitLab-CI and Jenkins-class fixtures

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("REQ-023", "drive boundary github-first delivery state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects provider-specific semantics leaking into the common contract

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("REQ-023", "inject unsafe github-first delivery state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-024: Provider-neutral CI

#### should prove that it normalizes declared run attempt artifact and attestation identity

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("REQ-024", "drive accepted provider-neutral ci state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it handles event poll bundle and paginated sources without double count

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("REQ-024", "drive boundary provider-neutral ci state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects sources whose uniqueness dimensions cannot be proven

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("REQ-024", "inject unsafe provider-neutral ci state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-025: Durable discovery

#### should prove that it persists a discoverable manifest before acknowledging a producer

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("REQ-025", "drive accepted durable discovery state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it reconciles missed events with overlapping persisted polling windows

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("REQ-025", "drive boundary durable discovery state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it does not advance a cursor before durable canonical acceptance

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("REQ-025", "inject unsafe durable discovery state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-026: Bounded ingestion

#### should prove that it streams a valid quarantined bundle within every declared quota

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("REQ-026", "drive accepted bounded ingestion state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it handles boundary-sized paths nesting and decompression safely

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("REQ-026", "drive boundary bounded ingestion state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects traversal links devices Unicode ambiguity bombs and executable content

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("REQ-026", "inject unsafe bounded ingestion state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-027: Bridge delivery

#### should prove that it moves committed intent from pending through acknowledged with read-back

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("REQ-027", "drive accepted bridge delivery state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it recovers sent-unconfirmed delivery without duplicating remote effects

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("REQ-027", "drive boundary bridge delivery state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it quarantines mismatched replay and preserves uncertain effects

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("REQ-027", "inject unsafe bridge delivery state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-028: Provider conflict semantics

#### should prove that it three-way merges one-sided provider changes from last-common state

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("REQ-028", "drive accepted provider conflict semantics state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it distinguishes inaccessible remote state from confirmed deletion

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("REQ-028", "drive boundary provider conflict semantics state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

<details>
<summary>Advanced: should prove that it surfaces concurrent scalar conflict and prevents causation loops</summary>

#### should prove that it surfaces concurrent scalar conflict and prevents causation loops

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("REQ-028", "inject unsafe provider conflict semantics state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>


</details>

### REQ-029: Writer ownership

#### should prove that it commits every mutation through the SJ lease capsule

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("REQ-029", "drive accepted writer ownership state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it persists intent and releases the lease during provider waits

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("REQ-029", "drive boundary writer ownership state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects independent Git jj or adapter mutation of one checkout

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("REQ-029", "inject unsafe writer ownership state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-030: Semantic and evidence placement

#### should prove that it stores durable semantics in Git and raw evidence in controlled CAS

- Retain exact or aggregated history
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive accepted state and inspect its receipt")
check_retention_contract("REQ-030", "drive accepted semantic and evidence placement state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it hydrates raw bytes through a digest-verified manifest

- Retain exact or aggregated history
- Read the actual external envelope and verify a 100 MiB hydration
   - Expected: manifest.digest equals `digest`
   - Expected: manifest.content_bytes equals `104857600u64`
   - Expected: manifest.dependencies equals `[]`
   - Expected: hydrated.digest equals `digest`
- Reject an insufficient byte allowance without semantic mutation
   - Expected: db_evidence_hydrate_file(root, parent, digest, target, small).unwrap_err() equals `SCVDB_EVIDENCE_QUOTA`
   - Expected: db_store_read(root, "semantic").head equals `before.head`
   - Expected: db_store_read(root, "semantic").state equals `before.state`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
val (root, parent, target) = setup_item2_hydration_paths()
val digest = setup_item2_hydration_big(parent)
val before = db_store_read(root, "semantic")
step("Read the actual external envelope and verify a 100 MiB hydration")
val quota = setup_item2_hydration_quota()
val manifest = db_evidence_inspect_file(root, parent, digest, quota).unwrap()
expect(manifest.digest).to_equal(digest)
expect(manifest.content_bytes).to_equal(104857600u64)
expect(manifest.dependencies).to_equal([])
val hydrated = db_evidence_hydrate_file(root, parent, digest, target, quota).unwrap()
expect(hydrated.digest).to_equal(digest)
expect(hydrated.content_path.starts_with(target + "/")).to_be(true)
check_item2_hydration_big(hydrated.content_path)
step("Reject an insufficient byte allowance without semantic mutation")
var small = quota
small.max_content_bytes = 104857599
expect(db_evidence_hydrate_file(root, parent, digest, target, small).unwrap_err()).to_equal("SCVDB_EVIDENCE_QUOTA")
expect(db_store_read(root, "semantic").head).to_equal(before.head)
expect(db_store_read(root, "semantic").state).to_equal(before.state)
# This proves actual hydration, not canonical Git placement or NFR timing.
```

</details>

#### should prove that it rejects high-volume raw evidence from canonical Git ancestry

- Retain exact or aggregated history
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Inject the failure and inspect fail-closed state")
check_retention_contract("REQ-030", "inject unsafe semantic and evidence placement state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-031: Retention classes

#### should prove that it keeps 28-day exact telemetry and versioned daily rollups afterward

- Retain exact or aggregated history
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive accepted state and inspect its receipt")
check_retention_contract("REQ-031", "drive accepted retention classes state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it pins complete unresolved release pending and reproduction closure

- Retain exact or aggregated history
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive the boundary state and inspect preserved invariants")
check_retention_contract("REQ-031", "drive boundary retention classes state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it refuses age-based pruning of unsynchronized work

- Retain exact or aggregated history
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Inject the failure and inspect fail-closed state")
check_retention_contract("REQ-031", "inject unsafe retention classes state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-032: Honest resolution

#### should prove that it returns exact aggregated restricted or unavailable explicitly

- Retain exact or aggregated history
- Persist restricted ciphertext through the owned key and encryption boundary
- Reopen the catalog and distinguish all four actual resolution outcomes
   - Expected: db_retention_open(root).unwrap().head equals `complete.head`
   - Expected: db_evidence_store_get(root, parent, recent.digest, 27, db_retention_store_quota()).unwrap().content equals `recent.content`
   - Expected: db_retention_resolve(root, parent, recent.digest) equals `Ok("exact")`
   - Expected: db_retention_resolve(root, parent, old.digest) equals `Ok("aggregated")`
   - Expected: db_retention_resolve(root, parent, restricted.digest) equals `Ok("restricted")`
   - Expected: db_restricted_store_get(root, parent, restricted, [], setup_item2_restricted_quota()) equals `Err("SCVDB_EVIDENCE_RESTRICTED")`
   - Expected: db_retention_resolve(root, parent, missing.digest) equals `Ok("unavailable")`
   - Expected: db_store_read(root, "retention").head equals `before.head`
   - Expected: db_store_read(root, "retention").state equals `before.state`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
val (root, parent) = setup_item2_retention_paths()
val old = setup_item2_retention_node(root, parent, "old", 10, 0)
val registered = db_retention_register(root, parent, "", old.digest, 0, "public").unwrap()
val expired = db_retention_run(root, parent, registered.head, 28, 0, "linux").unwrap()
val recent = setup_item2_retention_node(root, parent, "recent", 20, 27)
val added = db_retention_register(root, parent, expired.head, recent.digest, 27, "public").unwrap()
step("Persist restricted ciphertext through the owned key and encryption boundary")
val context = setup_item2_restricted_store_context()
val key_owner = db_restricted_key_create(root, parent, context).unwrap()
val key = db_restricted_key_load(root, parent, key_owner).unwrap()
val restricted = db_restricted_store_put(root, parent, context, key, [1u8,2u8,3u8], [], 0, setup_item2_restricted_quota()).unwrap()
val protected = db_retention_register(root, parent, added.head, restricted.digest, 0, "restricted").unwrap()
val missing = setup_item2_retention_node(root, parent, "missing", 30, 27)
val complete = db_retention_register(root, parent, protected.head, missing.digest, 27, "public").unwrap()
expect(file_delete(setup_item2_retention_raw(parent, missing.digest))).to_be(true)
val before = db_store_read(root, "retention")
step("Reopen the catalog and distinguish all four actual resolution outcomes")
expect(db_retention_open(root).unwrap().head).to_equal(complete.head)
expect(db_evidence_store_get(root, parent, recent.digest, 27, db_retention_store_quota()).unwrap().content).to_equal(recent.content)
expect(db_retention_resolve(root, parent, recent.digest)).to_equal(Ok("exact"))
expect(file_exists(setup_item2_retention_raw(parent, old.digest))).to_be(false)
expect(db_retention_resolve(root, parent, old.digest)).to_equal(Ok("aggregated"))
expect(db_retention_resolve(root, parent, restricted.digest)).to_equal(Ok("restricted"))
expect(db_restricted_store_get(root, parent, restricted, [], setup_item2_restricted_quota())).to_equal(Err("SCVDB_EVIDENCE_RESTRICTED"))
expect(db_retention_resolve(root, parent, missing.digest)).to_equal(Ok("unavailable"))
expect(db_store_read(root, "retention").head).to_equal(before.head)
expect(db_store_read(root, "retention").state).to_equal(before.state)
# Local digest resolution only: no requested historical revision or
# canonical-remote retention authority is supplied by this API.
```

</details>

#### should prove that it reports a day-end aggregate without claiming an exact revision

- Retain exact or aggregated history
- Read the actual rollup bytes and its two original payload identities
   - Expected: rollup.rollup.day equals `0u64`
   - Expected: rollup.rollup.count equals `2u64`
   - Expected: rollup.rollup.duration_sum equals `40u64`
   - Expected: rollup.inputs.len() equals `2`
- Keep aggregate identity distinct from missing exact raw bytes
   - Expected: db_retention_resolve(root, parent, node.digest) equals `Ok("aggregated")`
   - Expected: db_store_read(root, "retention").head equals `before.head`
   - Expected: db_store_read(root, "retention").state equals `before.state`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
val (root, parent) = setup_item2_retention_paths()
val first = setup_item2_retention_node(root, parent, "first", 10, 0)
val second = setup_item2_retention_node(root, parent, "second", 30, 0)
val registered = db_retention_register(root, parent, "", first.digest, 0, "public").unwrap()
val both = db_retention_register(root, parent, registered.head, second.digest, 0, "public").unwrap()
val expired = db_retention_run(root, parent, both.head, 28, 0, "linux").unwrap()
val before = db_store_read(root, "retention")
step("Read the actual rollup bytes and its two original payload identities")
val rollup_digest = expired.catalog.entries[0].rollup_digest
val retained = db_evidence_store_get(root, parent, rollup_digest, 0, db_retention_store_quota()).unwrap()
val rollup = db_retained_rollup_decode(retained.content).unwrap()
expect(rollup.rollup.day).to_equal(0u64)
expect(rollup.rollup.count).to_equal(2u64)
expect(rollup.rollup.duration_sum).to_equal(40u64)
expect(rollup.inputs.len()).to_equal(2)
var inputs: [text] = []
for input in rollup.inputs: inputs.push(input.payload_digest)
expect(inputs.contains(first.digest)).to_be(true)
expect(inputs.contains(second.digest)).to_be(true)
step("Keep aggregate identity distinct from missing exact raw bytes")
for node in [first, second]:
    expect(rollup_digest == node.digest).to_be(false)
    expect(file_exists(setup_item2_retention_raw(parent, node.digest))).to_be(false)
    expect(db_evidence_store_get(root, parent, node.digest, 0, db_retention_store_quota()).is_err()).to_be(true)
    expect(db_retention_resolve(root, parent, node.digest)).to_equal(Ok("aggregated"))
expect(db_store_read(root, "retention").head).to_equal(before.head)
expect(db_store_read(root, "retention").state).to_equal(before.state)
# This distinguishes local aggregate/raw identity; the historical
# semantic-revision query parameter and remote proof remain absent.
```

</details>

#### should prove that it rejects a manifest-only claim that missing bytes remain available

- Retain exact or aggregated history
   - Expected: db_retention_resolve(root, parent, node.digest) equals `Ok("exact")`
- Remove actual raw bytes while retaining the active catalog entry
   - Expected: db_retention_open(root).unwrap().catalog.entries[0].state equals `active`
   - Expected: db_retention_resolve(root, parent, node.digest) equals `Ok("unavailable")`
   - Expected: db_store_read(root, "retention").head equals `before.head`
   - Expected: db_store_read(root, "retention").state equals `before.state`
- Corrupt actual rollup bytes while retaining its catalog reference
   - Expected: db_retention_resolve(other, external, old.digest) equals `Ok("aggregated")`
   - Expected: db_retention_open(other).unwrap().catalog.entries[0].rollup_digest equals `rollup_digest`
   - Expected: db_retention_resolve(other, external, old.digest) equals `Ok("unavailable")`
   - Expected: db_store_read(other, "retention").head equals `aggregate_before.head`
   - Expected: db_store_read(other, "retention").state equals `aggregate_before.state`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
val (root, parent) = setup_item2_retention_paths()
val node = setup_item2_retention_node(root, parent, "lost-raw", 10, 0)
val registered = db_retention_register(root, parent, "", node.digest, 0, "public").unwrap()
val before = db_store_read(root, "retention")
expect(db_retention_resolve(root, parent, node.digest)).to_equal(Ok("exact"))
step("Remove actual raw bytes while retaining the active catalog entry")
expect(file_delete(setup_item2_retention_raw(parent, node.digest))).to_be(true)
expect(db_retention_open(root).unwrap().catalog.entries[0].state).to_equal("active")
expect(db_retention_resolve(root, parent, node.digest)).to_equal(Ok("unavailable"))
expect(db_store_read(root, "retention").head).to_equal(before.head)
expect(db_store_read(root, "retention").state).to_equal(before.state)
step("Corrupt actual rollup bytes while retaining its catalog reference")
val (other, external) = setup_item2_retention_paths()
val old = setup_item2_retention_node(other, external, "lost-rollup", 20, 0)
val active = db_retention_register(other, external, "", old.digest, 0, "public").unwrap()
val expired = db_retention_run(other, external, active.head, 28, 0, "linux").unwrap()
expect(db_retention_resolve(other, external, old.digest)).to_equal(Ok("aggregated"))
val aggregate_before = db_store_read(other, "retention")
val rollup_digest = expired.catalog.entries[0].rollup_digest
expect(file_write_bytes(setup_item2_retention_raw(external, rollup_digest), [1u8,2u8])).to_be(true)
expect(db_retention_open(other).unwrap().catalog.entries[0].rollup_digest).to_equal(rollup_digest)
expect(db_retention_resolve(other, external, old.digest)).to_equal(Ok("unavailable"))
expect(db_store_read(other, "retention").head).to_equal(aggregate_before.head)
expect(db_store_read(other, "retention").state).to_equal(aggregate_before.state)
```

</details>

### REQ-033: Rollup correctness

#### should prove that it deduplicates counts and merges declared timing sketches

- Retain exact or aggregated history
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive accepted state and inspect its receipt")
check_retention_contract("REQ-033", "drive accepted rollup correctness state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it revises provenance when late input changes a daily rollup

- Retain exact or aggregated history
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive the boundary state and inspect preserved invariants")
check_retention_contract("REQ-033", "drive boundary rollup correctness state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects averaging daily percentiles as a global percentile

- Retain exact or aggregated history
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Inject the failure and inspect fail-closed state")
check_retention_contract("REQ-033", "inject unsafe rollup correctness state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-034: Resnapshot

#### should prove that it rebases pending semantic work onto a complete resnapshot

- Retain exact or aggregated history
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive accepted state and inspect its receipt")
check_retention_contract("REQ-034", "drive accepted resnapshot state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it retains alias allocator tombstone merge batch and history knowledge

- Retain exact or aggregated history
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive the boundary state and inspect preserved invariants")
check_retention_contract("REQ-034", "drive boundary resnapshot state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it returns ResnapshotRequired rather than resurrecting stale entities

- Retain exact or aggregated history
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Inject the failure and inspect fail-closed state")
check_retention_contract("REQ-034", "inject unsafe resnapshot state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### REQ-035: Confidentiality and deletion

#### should prove that it filters secrets and unnecessary PII before Git ingestion

- Publish reviewed metadata to an actual local Git authority
   - Expected: prepared.code equals `prepared`
   - Expected: published.code equals `awaiting-index`
   - Expected: indexed.code equals `local-index-observed`
   - Expected: snapshot.rows.len() equals `1`
   - Expected: db_field_value(snapshot.rows[0].fields, "code") equals `DbValue.Text("queue-1")`
- Reject unreviewed synthetic secret and PII samples before another Git candidate
   - Expected: db_settlement_enqueue(fixture.source, indexed.view.head, rejected, fixture.config.policy.admission) equals `Err("SCVDB_METADATA_VALUE_UNREVIEWED")`
   - Expected: check_item2_queue_git(fixture.config.authority.remote, ["rev-parse", "refs/heads/settled"]) equals `before`
   - Expected: db_settlement_queue_open(fixture.source, fixture.config.policy.admission).unwrap().head equals `indexed.view.head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Publish reviewed metadata to an actual local Git authority")
val fixture = setup_item2_queue_fixture(1u64)
val queued = db_settlement_enqueue(fixture.source, "", fixture.patches[0], fixture.config.policy.admission).unwrap()
val prepared = db_settlement_resume_local(fixture.source, queued.head, fixture.config, setup_item2_queue_sign).unwrap()
expect(prepared.code).to_equal("prepared")
val published = db_settlement_resume_local(fixture.source, prepared.view.head, fixture.config, setup_item2_queue_sign).unwrap()
expect(published.code).to_equal("awaiting-index")
val indexed = db_settlement_resume_local(fixture.source, published.view.head, fixture.config, setup_item2_queue_sign).unwrap()
expect(indexed.code).to_equal("local-index-observed")
val before = check_item2_queue_git(fixture.config.authority.remote, ["rev-parse", "refs/heads/settled"])
val snapshot = db_snapshot_decode(check_item2_queue_git(fixture.config.authority.remote, ["show", "refs/heads/settled:scv/semantic.snapshot"]) + "\n").unwrap()
expect(snapshot.rows.len()).to_equal(1)
expect(db_field_value(snapshot.rows[0].fields, "code")).to_equal(DbValue.Text("queue-1"))
step("Reject unreviewed synthetic secret and PII samples before another Git candidate")
for value in ["synthetic-secret-do-not-publish", "person@example.invalid"]:
    val rejected = setup_item2_unreviewed_metadata(fixture.patches[0], value)
    expect(db_settlement_enqueue(fixture.source, indexed.view.head, rejected, fixture.config.policy.admission)).to_equal(Err("SCVDB_METADATA_VALUE_UNREVIEWED"))
    expect(check_item2_queue_git(fixture.config.authority.remote, ["rev-parse", "refs/heads/settled"])).to_equal(before)
    expect(db_settlement_queue_open(fixture.source, fixture.config.policy.admission).unwrap().head).to_equal(indexed.view.head)
```

</details>

#### should prove that it erases restricted CAS keys while reporting immutable-copy limits

- Encrypt actual external evidence with an owned active key
   - Expected: db_restricted_store_get(source, external, evidence, loaded_copy, quota) equals `Ok(plaintext)`
- Erase only the owned key and report what copies remain
   - Expected: report.owned_key_status equals `active_file_deleted_and_directory_synced`
   - Expected: report.git_and_clone_erasure equals `not_guaranteed`
   - Expected: report.external_ciphertext_status equals `retained`
   - Expected: db_restricted_key_load(source, external, owner) equals `Err("SCVDB_RESTRICTED_KEY_UNAVAILABLE")`
   - Expected: db_restricted_store_get(source, external, evidence, [], quota) equals `Err("SCVDB_EVIDENCE_RESTRICTED")`
   - Expected: db_restricted_store_get(source, external, evidence, loaded_copy, quota) equals `Ok(plaintext)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Encrypt actual external evidence with an owned active key")
val (source, external) = setup_item2_restricted_paths()
val context = setup_item2_restricted_store_context()
val quota = setup_item2_restricted_quota()
val owner = db_restricted_key_create(source, external, context).unwrap()
val loaded_copy = db_restricted_key_load(source, external, owner).unwrap()
val plaintext: [u8] = [1u8, 2u8, 3u8]
val evidence = db_restricted_store_put(source, external, context, loaded_copy, plaintext, [], 10, quota).unwrap()
expect(db_restricted_store_get(source, external, evidence, loaded_copy, quota)).to_equal(Ok(plaintext))
step("Erase only the owned key and report what copies remain")
val report = db_restricted_key_delete(source, external, owner).unwrap()
expect(report.owned_key_status).to_equal("active_file_deleted_and_directory_synced")
expect(report.git_and_clone_erasure).to_equal("not_guaranteed")
expect(report.external_ciphertext_status).to_equal("retained")
expect(file_exists("{owner.directory}/active.key")).to_be(false)
expect(db_restricted_key_load(source, external, owner)).to_equal(Err("SCVDB_RESTRICTED_KEY_UNAVAILABLE"))
expect(db_restricted_store_get(source, external, evidence, [], quota)).to_equal(Err("SCVDB_EVIDENCE_RESTRICTED"))
expect(db_restricted_store_get(source, external, evidence, loaded_copy, quota)).to_equal(Ok(plaintext))
```

</details>

#### should prove that it rejects secret-bearing metadata under default-deny policy

- Keep classified and unreviewed metadata out of the durable queue
   - Expected: db_settlement_enqueue(fixture.source, "", fixture.patches[0], admission) equals `Err(error)`
   - Expected: db_store_read(fixture.source, "settlement-work").code equals `empty`
   - Expected: check_item2_queue_git(fixture.config.authority.remote, ["rev-parse", "refs/heads/settled"]) equals `before`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Keep classified and unreviewed metadata out of the durable queue")
val fixture = setup_item2_queue_fixture(1u64)
val before = check_item2_queue_git(fixture.config.authority.remote, ["rev-parse", "refs/heads/settled"])
for classification in ["secret", "pii", "restricted", "unreviewed"]:
    var admission = fixture.config.policy.admission
    for index in 0..admission.metadata.rules.len():
        if admission.metadata.rules[index].kind == "bug" and admission.metadata.rules[index].field == "code":
            var rule = admission.metadata.rules[index]
            if classification != "unreviewed": rule.classification = classification
            else: rule.allowed_value_digests = []
            admission.metadata.rules[index] = rule
    admission.metadata.revision = db_metadata_policy_digest(admission.metadata).unwrap()
    admission.revision = db_admission_policy_digest(admission).unwrap()
    val error = if classification == "unreviewed": "SCVDB_METADATA_VALUE_UNREVIEWED" else: "SCVDB_METADATA_FORBIDDEN"
    expect(db_settlement_enqueue(fixture.source, "", fixture.patches[0], admission)).to_equal(Err(error))
    expect(db_store_read(fixture.source, "settlement-work").code).to_equal("empty")
    expect(check_item2_queue_git(fixture.config.authority.remote, ["rev-parse", "refs/heads/settled"])).to_equal(before)
```

</details>

### REQ-036: One app path

#### should prove that it runs the same orchestration through capability-selected adapters

- Retain exact or aggregated history
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive accepted state and inspect its receipt")
check_retention_contract("REQ-036", "drive accepted one app path state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it uses platform differences only behind existing HAL interfaces

- Retain exact or aggregated history
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive the boundary state and inspect preserved invariants")
check_retention_contract("REQ-036", "drive boundary one app path state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects per-OS sibling or raw-runtime fallback implementations

- Retain exact or aggregated history
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Inject the failure and inspect fail-closed state")
check_retention_contract("REQ-036", "inject unsafe one app path state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-001: Fixture receipt

#### should prove that it records a complete reproducible performance receipt

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("NFR-001", "drive accepted fixture receipt state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it distinguishes cold warm percentile and timeout methods

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("NFR-001", "drive boundary fixture receipt state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects a threshold claim with missing fixture or raw evidence fields

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("NFR-001", "inject unsafe fixture receipt state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-002: Scale

#### should prove that it builds the one-million-alias and observation Operating-B corpus

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("NFR-002", "drive accepted scale state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it imports exactly ten thousand representative observations

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("NFR-002", "drive boundary scale state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects a reduced corpus presented as Operating-B evidence

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("NFR-002", "inject unsafe scale state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-003: Query latency

#### should prove that it measures warm alias and current-status p95 within 100 ms

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("NFR-003", "drive accepted query latency state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it reports p50 p95 p99 and dedup p95 within 250 ms

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("NFR-003", "drive boundary query latency state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it fails admission when any measured percentile exceeds its limit

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("NFR-003", "inject unsafe query latency state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-004: Import resources

#### should prove that it validates ten thousand observations within 5 s and 256 MiB

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("NFR-004", "drive accepted import resources state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it includes decode auth closure dedup and patch construction costs

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("NFR-004", "drive boundary import resources state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it fails admission when elapsed time or max RSS exceeds budget

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("NFR-004", "inject unsafe import resources state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-005: Maintenance resources

#### should prove that it compacts one million rows within 10 s and 512 MiB

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("NFR-005", "drive accepted maintenance resources state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it rebases ten thousand operations within 60 s

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("NFR-005", "drive boundary maintenance resources state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it fails admission when either maintenance threshold is exceeded

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("NFR-005", "inject unsafe maintenance resources state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-006: Recovery

#### should prove that it recovers settlement within ten minutes after dependencies return

- Settle compact identifiers
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive accepted state and inspect its receipt")
check_settlement_contract("NFR-006", "drive accepted recovery state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it applies bounded backpressure while preserving oldest pending work

- Settle compact identifiers
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Drive the boundary state and inspect preserved invariants")
check_settlement_contract("NFR-006", "drive boundary recovery state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects overflow behavior that discards pending semantic work

- Settle compact identifiers
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Settle compact identifiers")
step("Inject the failure and inspect fail-closed state")
check_settlement_contract("NFR-006", "inject unsafe recovery state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-007: Exact window

#### should prove that it retrieves routine raw observations exactly through day 28

- Retain exact or aggregated history
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive accepted state and inspect its receipt")
check_retention_contract("NFR-007", "drive accepted exact window state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it labels older daily summaries with reducer version and provenance

- Retain exact or aggregated history
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive the boundary state and inspect preserved invariants")
check_retention_contract("NFR-007", "drive boundary exact window state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects early loss or an unversioned aggregate

- Retain exact or aggregated history
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Inject the failure and inspect fail-closed state")
check_retention_contract("NFR-007", "inject unsafe exact window state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-008: Archive closure

#### should prove that it verifies complete pinned evidence closure before provider expiry

- Retain exact or aggregated history
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive accepted state and inspect its receipt")
check_retention_contract("NFR-008", "drive accepted archive closure state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it hydrates a retained 100 MiB local bundle within 5 s

- Retain exact or aggregated history
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive the boundary state and inspect preserved invariants")
check_retention_contract("NFR-008", "drive boundary archive closure state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it fails a pin with missing digest closure or expired-only location

- Retain exact or aggregated history
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Inject the failure and inspect fail-closed state")
check_retention_contract("NFR-008", "inject unsafe archive closure state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-009: Semantic repository growth

#### should prove that it measures ten-year packed objects and clone transfer within 2 GiB

- Retain exact or aggregated history
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive accepted state and inspect its receipt")
check_retention_contract("NFR-009", "drive accepted semantic repository growth state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it reports external CAS bytes separately from semantic Git

- Retain exact or aggregated history
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive the boundary state and inspect preserved invariants")
check_retention_contract("NFR-009", "drive boundary semantic repository growth state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it fails admission when either canonical Git measure exceeds 2 GiB

- Retain exact or aggregated history
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Inject the failure and inspect fail-closed state")
check_retention_contract("NFR-009", "inject unsafe semantic repository growth state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-010: Integrity

#### should prove that it proves zero reuse resurrection inflation loss escalation and secret fields

- Retain exact or aggregated history
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive accepted state and inspect its receipt")
check_retention_contract("NFR-010", "drive accepted integrity state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it verifies every accepted reference receipt and archive digest

- Retain exact or aggregated history
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Drive the boundary state and inspect preserved invariants")
check_retention_contract("NFR-010", "drive boundary integrity state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it fails on the first integrity violation or incomplete closure

- Retain exact or aggregated history
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain exact or aggregated history")
step("Inject the failure and inspect fail-closed state")
check_retention_contract("NFR-010", "inject unsafe integrity state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-011: Cryptography agility

#### should prove that it verifies algorithm-tagged domain-separated signatures and digests

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("NFR-011", "drive accepted cryptography agility state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it rotates and revokes keys without changing schema identity

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("NFR-011", "drive boundary cryptography agility state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects cross-repository namespace epoch or provider replay

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("NFR-011", "inject unsafe cryptography agility state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-012: Least privilege

#### should prove that it settles and publishes with scoped credentials outside untrusted steps

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("NFR-012", "drive accepted least privilege state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it separates authenticated transport identity from operation authority

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("NFR-012", "drive boundary least privilege state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects credential access or privilege escalation from test payloads

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("NFR-012", "inject unsafe least privilege state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-013: Fail closed

#### should prove that it returns typed errors for unsupported unsafe or ambiguous state

- Reconcile provider changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive accepted state and inspect its receipt")
check_bridge_contract("NFR-013", "drive accepted fail closed state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it leaves settled identity unpublished after every rejection

- Reconcile provider changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Drive the boundary state and inspect preserved invariants")
check_bridge_contract("NFR-013", "drive boundary fail closed state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects fallback publication on malformed encoding quota or regression

- Reconcile provider changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reconcile provider changes")
step("Inject the failure and inspect fail-closed state")
check_bridge_contract("NFR-013", "inject unsafe fail closed state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-014: Determinism

#### should prove that it matches canonical full and incremental tree digests across hosts

- Create offline semantic changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Drive accepted state and inspect its receipt")
check_replica_contract("NFR-014", "drive accepted determinism state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it repeats equivalent accepted logs with stable ordering

- Create offline semantic changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Drive the boundary state and inspect preserved invariants")
check_replica_contract("NFR-014", "drive boundary determinism state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it fails when host order or execution path changes canonical output

- Create offline semantic changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Inject the failure and inspect fail-closed state")
check_replica_contract("NFR-014", "inject unsafe determinism state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

### NFR-015: Portability

#### should prove that it runs one pure semantic core through all capability fixtures

- Create offline semantic changes
- Drive accepted state and inspect its receipt


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Drive accepted state and inspect its receipt")
check_replica_contract("NFR-015", "drive accepted portability state; inspect canonical state and durable receipt", "fixture -> production owner -> committed/read-back receipt -> oracle")
```

</details>

#### should prove that it keeps subprocess network OS and runtime code in adapters

- Create offline semantic changes
- Drive the boundary state and inspect preserved invariants


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Drive the boundary state and inspect preserved invariants")
check_replica_contract("NFR-015", "drive boundary portability state; inspect identity, provenance, and unchanged invariants", "fixture -> boundary transition -> durable receipt -> boundary oracle")
```

</details>

#### should prove that it rejects forbidden provider SDK or raw runtime dependency in the core

- Create offline semantic changes
- Inject the failure and inspect fail-closed state


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create offline semantic changes")
step("Inject the failure and inspect fail-closed state")
check_replica_contract("NFR-015", "inject unsafe portability state; prove typed rejection and no forbidden mutation", "fixture -> fault injection -> typed error -> unchanged canonical state")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 156 |
| Active scenarios | 156 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** ``REQ-001` .. `REQ-069``
- **Plan:** ``doc/03_plan/sys_test/simple_distributed_textual_databases.md``
- **Design:** ``doc/05_design/simple_distributed_textual_databases.md``
- **Research:** ``doc/01_research/local/simple_distributed_textual_databases.md``


</details>
