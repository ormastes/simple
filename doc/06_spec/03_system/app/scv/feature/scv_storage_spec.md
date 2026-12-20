# SCV Structural Storage, Pack Sync, and Git Interop Specification

> SCV retains byte-exact raw payloads alongside structural syntax roots, packages and verifies pack archives for private backup synchronization, and exports or imports manifests and Git fast-import streams losslessly.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Structural Storage, Pack Sync, and Git Interop Specification

SCV retains byte-exact raw payloads alongside structural syntax roots, packages and verifies pack archives for private backup synchronization, and exports or imports manifests and Git fast-import streams losslessly.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/language/tools/scv.md |
| Plan | doc/03_plan/app/misc/scv.md |
| Design | doc/05_design/app/tools/scv.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_storage_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

SCV retains byte-exact raw payloads alongside structural syntax roots, packages
and verifies pack archives for private backup synchronization, and exports or
imports manifests and Git fast-import streams losslessly.

**Requirements:** doc/02_requirements/language/tools/scv.md
**Plan:** doc/03_plan/app/misc/scv.md
**Design:** doc/05_design/app/tools/scv.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val pack_res = scv_pack_write(root)
val sync_res = scv_private_sync(root, backup)
val fi_res = scv_export_git_fast_import(root, stream, "main", "")
```

## Verification and Troubleshooting

- All scenarios isolate temporary repositories under `get_temp_dir()` via
  `secure_temp_dir` and check on-disk pack/export files via `capture_file` and
  closed `oracle_spec` comparisons.
- If `scv_private_sync` fails verification, confirm `test_ok` commit state was
  marked before syncing.

## Scenarios

### Structural storage

#### records structural roots for large files while retaining raw bytes

_Requirements: `REQ-SCV-STORAGE-01`_

- Write a 2300-byte file, snapshot it, and inspect its file object and fsck result
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write("{root}/big.txt", "A".repeat(2300)) is true
- Verify structural root presence and clean fsck through closed oracle
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write a 2300-byte file, snapshot it, and inspect its file object and fsck result")
val root = _storage_repo("cdc")
expect(file_write("{root}/big.txt", "A".repeat(2300))).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val index_row = file_read(scv_status_index_path(root)).trim()
val file_id = index_row.split("|")[1]
val obj_body = file_read(scv_object_path(root, "files", file_id))
val fsck_out = scv_fsck(root)

step("Verify structural root presence and clean fsck through closed oracle")
val ev = canonical_evidence("scv_structural", "scv.storage.cdc", [
    evidence_node_at("scv.storage.cdc.has_syntax", if obj_body.contains("structure: syntax_node_"): "true" else: "false", 0),
    evidence_node_at("scv.storage.cdc.has_chunks_list", if obj_body.contains("chunks:"): "true" else: "false", 1),
    evidence_node_at("scv.storage.cdc.fsck_ok", if fsck_out.contains("OK checked=1"): "true" else: "false", 2)
])
expect(compare_evidence(ev, oracle_spec("scv.storage.cdc", [
    check_exact("scv.storage.cdc.has_syntax", "true"),
    check_exact("scv.storage.cdc.has_chunks_list", "false"),
    check_exact("scv.storage.cdc.fsck_ok", "true")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

### Pack and private sync

#### writes, verifies, and privately syncs pack artifacts

_Requirements: `REQ-SCV-STORAGE-02`_

- Write and verify pack, mark commit test_ok, and run private sync to backup directory
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write("{root}/a.txt", "payload\n") is true
- Verify pack count and private-sync marker receipts via closed oracle
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write and verify pack, mark commit test_ok, and run private sync to backup directory")
val root = _storage_repo("sync-src")
val backup = secure_temp_dir(get_temp_dir(), "scv-storage-backup-").unwrap()
expect(file_write("{root}/a.txt", "payload\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
expect(scv_pack_write(root)).to_start_with("pack pack_")
val pstat = scv_pack_status(root)
expect(scv_mark_current_state(root, scv_state_test_ok())).to_start_with("state test_ok ")
val ps = scv_private_sync(root, backup)
val sync_cap = capture_file("{backup}/sync.sdn")
val sync_txt = file_read("{backup}/sync.sdn")
var pack_files = 0
for p in dir_walk("{backup}/packs"):
    if not is_dir(p):
        pack_files = pack_files + 1

step("Verify pack count and private-sync marker receipts via closed oracle")
val ev = canonical_evidence("scv_pack_sync", "scv.storage.sync", [
    evidence_node_at("scv.storage.sync.pack_status", if pstat.contains("pack_files=2"): "true" else: "false", 0),
    evidence_node_at("scv.storage.sync.synced", if ps.contains("private-sync {backup}"): "true" else: "false", 1),
    evidence_node_at("scv.storage.sync.marker_fmt", if sync_txt.starts_with("format: scv-private-sync-v1\n") and sync_cap.exists: "true" else: "false", 2),
    evidence_node_at("scv.storage.sync.backup_packs", "{pack_files}", 3)
])
expect(compare_evidence(ev, oracle_spec("scv.storage.sync", [
    check_exact("scv.storage.sync.pack_status", "true"),
    check_exact("scv.storage.sync.synced", "true"),
    check_exact("scv.storage.sync.marker_fmt", "true"),
    check_exact("scv.storage.sync.backup_packs", "2")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
dir_remove_all(backup)
```

</details>

### Git interoperability planning

#### exports and imports manifests and fast-import streams

_Requirements: `REQ-SCV-STORAGE-03`_

- Export manifest and fast-import stream from source repo and import into destination repo
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: file_write("{src}/a.txt", "payload\n") is true
   - Expected: dir_create(out_dir, true) is true
- Verify exported tree file bytes via capture_file and closed oracle
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Export manifest and fast-import stream from source repo and import into destination repo")
val src = _storage_repo("interop-src")
val dst = _storage_repo("interop-dst")
expect(file_write("{src}/a.txt", "payload\n")).to_equal(true)
expect(scv_snapshot(src)).to_start_with("snapshot commit_")
expect(scv_export_manifest(src, "{src}/export.sdn")).to_contain("export-manifest ")
expect(scv_export_git_fast_import(src, "{src}/export.fi", "main", "")).to_contain("export-git-fast-import ")

val imp_m = scv_import_manifest(dst, "{src}/export.sdn", src)
val imp_fi = scv_import_git_fast_import(dst, "{src}/export.fi")
val out_dir = "{dst}/out"
expect(dir_create(out_dir, true)).to_equal(true)
expect(scv_export_tree(dst, out_dir)).to_contain("exported 1")

step("Verify exported tree file bytes via capture_file and closed oracle")
val cap = capture_file("{out_dir}/a.txt")
expect(compare_evidence(file_capture_to_evidence(cap, "scv.storage.interop"), oracle_spec("scv.storage.interop", [
    check_exact("scv.storage.interop.path", "{out_dir}/a.txt"),
    check_exact("scv.storage.interop.exists", "true"),
    check_exact("scv.storage.interop.size_bytes", "8"),
    check_exact("scv.storage.interop.sha256", sha256_text("payload\n"))
])).status).to_equal(EvidenceStatus.passed)
expect(imp_m).to_contain("import-manifest files=1")
expect(imp_fi).to_contain("import-git-fast-import files=1")
dir_remove_all(src)
dir_remove_all(dst)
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
- **Plan:** `doc/03_plan/app/misc/scv.md`
- **Design:** `doc/05_design/app/tools/scv.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
