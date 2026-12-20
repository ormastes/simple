# Zero-Overhead Read-Through On-Demand File Snapshot Specification

> Validates on-demand, zero-upfront-scan read-through file snapshots (`RTS-V1`) across `read_through_snapshot_v1`, `read_through_source_loader_v1`, and `read_through_runner_snapshot_v1`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / Build Performance |
| Status | Active |
| Design | `doc/05_design/read_through_file_snapshot.md` |
| Source | `test/03_system/compiler/build_perf/read_through_file_snapshot_spec.spl` |
| Updated | 2026-12-08 |

## Overview

`read_through_snapshot_v1` replaces `O(N)` upfront repository scans (`N = 50,834`) with `O(K)` on-demand single-read file pinning:

- **Zero Upfront Overhead:** `read_through_snapshot_open_v1` performs `0` upfront file reads, `0` directory walks, and `0` Git subprocess executions.
- **Single-Read Pin & Mid-Run Isolation:** First access reads a path once via component-wise `NOFOLLOW` (`file_read_under_root_bytes`), validates UTF-8 fail-closed on `.spl`/`.shs`/`.sdn`, computes SHA-256 once, and pins bytes in memory so subsequent reads return pinned bytes (`pin_hits > 0`, `disk_reads == K`).
- **Negative Lookup Pinning & Security Bounds:** Absent paths are pinned as negative observations; path traversal, protected VCS directories, symlink escapes, and invalid UTF-8 fail closed.
- **SDN Read-Set Manifest & `O(K)` Revalidation:** Sealed read-sets serialize canonically to SDN (`simple.read-through-manifest/v1`) and revalidate strictly over the `K` recorded paths (`clean hit`, `1-file edit`, `deleted file`, `absent file appeared`).

## Scenarios

### REQ-RTS-001 — Zero Upfront Reads and Zero Git Execs on Open

- Opens both compiler (`compiler_read_through_session_open_v1`) and BuildRunner (`runner_read_through_session_open_v1`) sessions over a multi-file workspace.
- Verifies `upfront_reads == 0`, `git_execs == 0`, and `disk_reads == 0` before the first file access.

### REQ-RTS-002 — Single-Read Pin and Mid-Run Edit Isolation

- Loads `K = 2` files (`src/entry.spl`, `src/helper.spl`) via `compiler_read_through_load_source_v1`, then overwrites `src/entry.spl` on disk mid-run.
- Verifies repeat read returns the pinned original bytes, `disk_reads == 2`, `pin_hits > 0`, and `git_execs == 0`.

### REQ-RTS-003 — Negative Lookup Pinning and `ScvSourceWitnessV1` Projection

- Queries one present and one absent path via `compiler_read_through_witnesses_v1`.
- Verifies `ScvSourceWitnessV1` records (`coverage == "observed"` vs `"complete"`), negative pinning (`negative_pins == 1`), and consistent observation digests across repeat lookups.

### REQ-RTS-004 — Path Traversal Rejection and Fail-Closed UTF-8

- Rejects `../outside.spl` with `path-invalid:` and rejects invalid UTF-8 bytes in `src/corrupt.spl` with `invalid-utf8:`.

### REQ-RTS-005 — `BuildInputV1` Emission and Canonical SDN Manifest Roundtrip

- Loads files through `runner_read_through_load_file_v1`, projects deterministic sorted `BuildInputV1` records (`runner_read_through_build_inputs_v1`), seals the manifest, and verifies canonical SDN roundtrip (`read_through_manifest_to_sdn_v1` / `read_through_manifest_from_sdn_v1`).

### REQ-RTS-006 — `O(K)` Warm Revalidation Across Clean Hit, 1-File Edit, and Deletion

- Edits an untouched file outside the `K = 2` read-set and verifies warm reuse (`runner_read_through_can_reuse_v1 == true`, `checked_count == 2`, `disk_reads == 2`, `git_execs == 0`).
- Modifies one pinned file and deletes the second; verifies warm revalidation detects both `file-changed` and deletion in `O(K)`.
