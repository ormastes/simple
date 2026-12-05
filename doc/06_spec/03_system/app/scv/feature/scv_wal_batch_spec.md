# SCV Metadata WAL Batch Persistence Acceptance

> The SCV metadata store (`metadata_db.spl`) persists relational SCV metadata in textual SDN snapshots backed by a CRC32-checked version-2 Write-Ahead Log (`.scv/meta/metadata.sdn.wal`). Batch insertion (`insert_batch`) preflights every row before writing a single WAL suffix, enforces exclusive owner lock leases, refuses corrupt prefixes or torn suffixes on reopen, enforces monotonic sequence counters against `.scv/meta/metadata.header.sdn`, and checkpoints snapshot + WAL + header atomically.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Metadata WAL Batch Persistence Acceptance

The SCV metadata store (`metadata_db.spl`) persists relational SCV metadata in textual SDN snapshots backed by a CRC32-checked version-2 Write-Ahead Log (`.scv/meta/metadata.sdn.wal`). Batch insertion (`insert_batch`) preflights every row before writing a single WAL suffix, enforces exclusive owner lock leases, refuses corrupt prefixes or torn suffixes on reopen, enforces monotonic sequence counters against `.scv/meta/metadata.header.sdn`, and checkpoints snapshot + WAL + header atomically.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/language/tools/scv.md |
| Plan | doc/03_plan/sys_test/scv_wal_batch.md |
| Design | doc/05_design/scv_wal_batch.md |
| Research | doc/01_research/local/scv_wal_batch_2026-10-11.md |
| Source | `test/03_system/app/scv/feature/scv_wal_batch_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The SCV metadata store (`metadata_db.spl`) persists relational SCV metadata in
textual SDN snapshots backed by a CRC32-checked version-2 Write-Ahead Log
(`.scv/meta/metadata.sdn.wal`). Batch insertion (`insert_batch`) preflights
every row before writing a single WAL suffix, enforces exclusive owner lock
leases, refuses corrupt prefixes or torn suffixes on reopen, enforces monotonic
sequence counters against `.scv/meta/metadata.header.sdn`, and checkpoints
snapshot + WAL + header atomically.

**Requirements:** doc/02_requirements/language/tools/scv.md
**Plan:** doc/03_plan/sys_test/scv_wal_batch.md
**Design:** doc/05_design/scv_wal_batch.md
**Research:** doc/01_research/local/scv_wal_batch_2026-10-11.md

## Syntax

Open and operate on the SCV metadata database through the checked owner API:

```simple
var meta = scv_metadb_open(root)
val locked = meta.acquire_lock("owner-1")
val ok = meta.insert_batch([ScvMetaInsert(table: "logical_change", values: [...])])
val (cp, cp_ok) = scv_metadb_checkpoint(meta)
val reopened = scv_metadb_open_checked(root)
```

## Examples

```simple
val entries = [ScvMetaInsert(table: "logical_change", values: ["c1", "title", "open", "1"])]
expect(meta.insert_batch(entries)).to_equal(true)
```

## Verification and Troubleshooting

Every scenario executes against an isolated repository created with
`secure_temp_dir(get_temp_dir(), ...)` and checks WAL/header artifacts via
`capture_file` and closed `oracle_spec` comparisons.

- If `scv_metadb_open_checked` fails with `corrupt WAL prefix`, inspect the first
  line of `.scv/meta/metadata.sdn.wal` for `#wal-version:2`.
- If writes return `false` while another handle owns the lock, check
  `.scv/meta/metadata.owner.lock` for active PID ownership.

## Scenarios

### SCV metadata WAL batch persistence acceptance

#### inserts batches atomically, replays exact values on reopen, and checkpoints header state

_Requirements: `REQ-SCV-WAL-01`_

- Save baseline schema, acquire lock, and insert two quoted/piped rows in one batch
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: meta.acquire_lock("owner-primary") is true
   - Expected: meta.save() is true
   - Expected: meta.seq equals `3`
- Reopen without checkpointing and confirm both rows replay with exact payloads
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: meta.release_lock() is true
- Checkpoint atomically and verify metadata.header.sdn and WAL state via closed oracle
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: reopened_mut.acquire_lock("owner-ckpt") is true
   - Expected: cp_ok is true
   - Expected: cp_mut.release_lock() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Save baseline schema, acquire lock, and insert two quoted/piped rows in one batch")
val root = _wal_sys_repo("batch-ok")
var meta = scv_metadb_open(root)
expect(meta.acquire_lock("owner-primary")).to_equal(true)
expect(meta.save()).to_equal(true)
expect(meta.insert_batch([
    _wal_change("chg_1", "alpha, quoted"),
    _wal_change("chg_2", "beta|piped")
])).to_equal(true)
expect(meta.seq).to_equal(3)

step("Reopen without checkpointing and confirm both rows replay with exact payloads")
expect(meta.release_lock()).to_equal(true)
val reopened = scv_metadb_open_checked(root).unwrap()
val r1 = reopened.row("logical_change", "chg_1").unwrap()
val r2 = reopened.row("logical_change", "chg_2").unwrap()

step("Checkpoint atomically and verify metadata.header.sdn and WAL state via closed oracle")
var reopened_mut = reopened
expect(reopened_mut.acquire_lock("owner-ckpt")).to_equal(true)
val (cp_db, cp_ok) = scv_metadb_checkpoint(reopened_mut)
expect(cp_ok).to_equal(true)
var cp_mut = cp_db
expect(cp_mut.release_lock()).to_equal(true)
val header_cap = capture_file(scv_metadb_header_path(root))
val expected_header = "schema_version: scv-metadb-1\nlast_seq: 4\ncheckpoint_seq: 4\n"
expect(compare_evidence(file_capture_to_evidence(header_cap, "wal.header"), oracle_spec("wal.header", [
    check_exact("wal.header.path", scv_metadb_header_path(root)),
    check_exact("wal.header.exists", "true"),
    check_exact("wal.header.size_bytes", "{expected_header.len()}"),
    check_exact("wal.header.sha256", sha256_text(expected_header))
])).status).to_equal(EvidenceStatus.passed)
val ev = canonical_evidence("scv_wal_batch", "wal.replay", [
    evidence_node_at("wal.replay.count", "{cp_db.count(\"logical_change\")}", 0),
    evidence_node_at("wal.replay.title1", r1.get("title") ?? "", 1),
    evidence_node_at("wal.replay.title2", r2.get("title") ?? "", 2),
    evidence_node_at("wal.replay.seq", "{cp_db.seq}", 3)
])
expect(compare_evidence(ev, oracle_spec("wal.replay", [
    check_exact("wal.replay.count", "2"),
    check_exact("wal.replay.title1", "alpha, quoted"),
    check_exact("wal.replay.title2", "beta|piped"),
    check_exact("wal.replay.seq", "4")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### enforces exclusive lock ownership and rejects preflighted invalid batches without WAL writes

_Requirements: `REQ-SCV-WAL-02`_

- Acquire exclusive lock on primary handle and confirm contending handle is refused
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: primary.acquire_lock("writer-a") is true
   - Expected: primary.verify_lock() is true
   - Expected: contender.acquire_lock("writer-b") is false
   - Expected: contender.insert_batch([_wal_change("c0", "contender")]) is false
   - Expected: contender.count("logical_change") equals `0`
- Submit a batch with an invalid final row and multiline/piped keys and confirm zero WAL trace
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: primary.insert_batch([_wal_change("c_ok", "valid"), bad_arity]) is false
   - Expected: primary.insert_batch([_wal_change("c_nl", "line1\nline2")]) is false
   - Expected: primary.insert_batch([_wal_change("c|pipe", "bad key")]) is false
   - Expected: primary.count("logical_change") equals `0`
   - Expected: file_exists(scv_metadb_path(root) + ".wal") is false
   - Expected: primary.release_lock() is true
   - Expected: file_exists(scv_metadb_lock_path(root)) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Acquire exclusive lock on primary handle and confirm contending handle is refused")
val root = _wal_sys_repo("lock-preflight")
var primary = scv_metadb_open(root)
expect(primary.acquire_lock("writer-a")).to_equal(true)
expect(primary.verify_lock()).to_equal(true)

var contender = scv_metadb_open(root)
expect(contender.acquire_lock("writer-b")).to_equal(false)
expect(contender.insert_batch([_wal_change("c0", "contender")])).to_equal(false)
expect(contender.count("logical_change")).to_equal(0)

step("Submit a batch with an invalid final row and multiline/piped keys and confirm zero WAL trace")
val bad_arity = ScvMetaInsert(table: "logical_change", values: ["c_bad", "short"])
expect(primary.insert_batch([_wal_change("c_ok", "valid"), bad_arity])).to_equal(false)
expect(primary.insert_batch([_wal_change("c_nl", "line1\nline2")])).to_equal(false)
expect(primary.insert_batch([_wal_change("c|pipe", "bad key")])).to_equal(false)
expect(primary.count("logical_change")).to_equal(0)
expect(file_exists(scv_metadb_path(root) + ".wal")).to_equal(false)
expect(primary.release_lock()).to_equal(true)
expect(file_exists(scv_metadb_lock_path(root))).to_equal(false)
dir_remove_all(root)
```

</details>

#### refuses corrupt WAL prefixes, torn suffixes, and non-monotonic reopen sequences

_Requirements: `REQ-SCV-WAL-03`_

- Write a corrupt prefix without #wal-version:2 and verify strict validation fails closed
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write(wal_path, "NOT_A_WAL_HEADER\n") is true
- Write a torn suffix without trailing newline and verify strict validation rejects it
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write(wal_path, "#wal-version:2\n1|Insert|logical_change|a|torn") is true
- Persist a valid checkpoint at sequence 3 then replace WAL with regressed sequence 1
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: file_delete(wal_path) is true
   - Expected: cp_ok is true
   - Expected: cp_meta.seq equals `3`
   - Expected: file_write(wal_path, "#wal-version:2\n") is true
   - Expected: fail_handle.is_valid() is false
   - Expected: fail_handle.insert_batch([_wal_change("c3", "blocked")]) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write a corrupt prefix without #wal-version:2 and verify strict validation fails closed")
val root = _wal_sys_repo("corrupt-prefix")
val wal_path = scv_metadb_path(root) + ".wal"
expect(file_write(wal_path, "NOT_A_WAL_HEADER\n")).to_equal(true)
val prefix_res = scv_metadb_open_checked(root)
val prefix_err = match prefix_res:
    Ok(_): "unexpected-ok"
    Err(e): e
expect(prefix_err).to_contain("corrupt WAL prefix")

step("Write a torn suffix without trailing newline and verify strict validation rejects it")
expect(file_write(wal_path, "#wal-version:2\n1|Insert|logical_change|a|torn")).to_equal(true)
val torn_err = match scv_metadb_validate_wal_strict(wal_path, 0):
    Ok(_): "unexpected-ok"
    Err(e): e
expect(torn_err).to_contain("corrupt WAL suffix")

step("Persist a valid checkpoint at sequence 3 then replace WAL with regressed sequence 1")
expect(file_delete(wal_path)).to_equal(true)
var meta = scv_metadb_open(root)
expect(meta.insert_batch([
    _wal_change("c1", "one"),
    _wal_change("c2", "two")
])).to_equal(true)
val (cp_meta, cp_ok) = scv_metadb_checkpoint(meta)
expect(cp_ok).to_equal(true)
expect(cp_meta.seq).to_equal(3)
expect(file_write(wal_path, "#wal-version:2\n")).to_equal(true)
val regressed_err = match scv_metadb_open_checked(root):
    Ok(_): "unexpected-ok"
    Err(e): e
expect(regressed_err).to_contain("non-monotonic WAL sequence on reopen")
val fail_handle = scv_metadb_open(root)
expect(fail_handle.is_valid()).to_equal(false)
expect(fail_handle.insert_batch([_wal_change("c3", "blocked")])).to_equal(false)
dir_remove_all(root)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/language/tools/scv.md`
- **Plan:** `doc/03_plan/sys_test/scv_wal_batch.md`
- **Design:** `doc/05_design/scv_wal_batch.md`
- **Research:** `doc/01_research/local/scv_wal_batch_2026-10-11.md`


</details>
