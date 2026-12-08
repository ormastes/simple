# Detail Design — Zero-Overhead Read-Through On-Demand File Snapshot

**Date:** 2026-12-08
**Architecture:** [read_through_file_snapshot.md](../04_architecture/read_through_file_snapshot.md)

---

## 1. Data Structures (`src/lib/scv/read_through_snapshot_v1.spl`)

- `ReadThroughTelemetryV1`: scalar counters (`upfront_reads`, `git_execs`, `disk_reads`, `pin_hits`, `negative_pins`, `negative_hits`, `revalidated_entries`).
- `ReadThroughFileEntryV1`:
  - `path: text` (canonical `/`-separated relative path)
  - `present: bool`
  - `content_id: text` (`"sha256_<64hex>"` when present; `""` when absent)
  - `byte_len: i64`
  - `observation_digest: text` (`"sha256_<64hex>"`)
  - `mtime_s: i64`
  - `utf8_checked: bool`
  - `bytes: [u8]` (retained in active session; cleared to `[]` in sealed manifest)
- `ReadThroughReadSetManifestV1`:
  - `schema: i64` (`1`)
  - `snapshot_id: text` (`"scv-rts-v1-sha256-<64hex>"`)
  - `root: text`
  - `namespace: text` (`"read-through-on-demand-v1"`)
  - `path_policy: text` (`"logical-exact-case-sensitive-v1"`)
  - `max_file_bytes: i64`
  - `entry_count: i64`
  - `entries: [ReadThroughFileEntryV1]` (sorted ascending by `compile_source_inventory_identity_cmp_v1`)
  - `manifest_digest: text` (64-hex SHA-256 of canonical header + entry rows)
- `ReadThroughRevalidationV1`:
  - `valid: bool`, `reason: text`, `changed_paths: [text]`, `checked_count: i64`, `disk_reads: i64`, `git_execs: i64`
- `ReadThroughSnapshotSessionV1` (`class` with in-place state):
  - `root`, `namespace`, `path_policy`, `max_file_bytes`, `session_id`, `sealed`, `entries`, `path_to_index: Dict<text, i64>`, `telemetry: ReadThroughTelemetryV1`.

---

## 2. Single-Read `load -> validate UTF-8 -> hash -> pin` Flow

```mermaid
sequenceDiagram
    participant Caller
    participant Session as ReadThroughSnapshotSessionV1
    participant FS as file_read_under_root_bytes
    Caller->>Session: load_bytes(rel_path)
    Session->>Session: validate rel_path (no .., \, :, NUL, VCS)
    alt path already in path_to_index
        Session-->>Caller: pinned bytes copy (pin_hits += 1) or Err(file-absent)
    else unpinned first access
        Session->>FS: read_under_root(root, rel_path, max_file_bytes)
        Note over Session,FS: disk_reads += 1
        alt under-root-link / reparse / oversize / non-regular
            Session-->>Caller: Err(symlink-escape / file-too-large / not-regular-file)
        else open failed and not file_exists
            Session->>Session: pin negative entry (present=false, negative_pins += 1)
            Session-->>Caller: Err(file-absent)
        else Ok(bytes)
            Session->>Session: if .spl/.shs/.sdn -> fail-closed UTF-8 check
            Session->>Session: content_id = sha256_u8_fast_hex(bytes)
            Session->>Session: pin ReadThroughFileEntryV1 in entries + path_to_index
            Session-->>Caller: Ok(bytes)
        end
    end
```

---

## 3. `O(K)` Warm Revalidation Algorithm (`read_through_snapshot_revalidate_v1`)

1. Verify `manifest.schema == 1`, `manifest.entry_count == manifest.entries.len()`, and `_rts_manifest_digest_compute_v1(manifest) == manifest.manifest_digest`. Fail closed if tampered.
2. Verify `dir_is_real_no_follow(manifest.root)`.
3. Loop **only** over `entry` in `manifest.entries` (`K` iterations, `O(K)`):
   - Validate `read_through_path_valid_v1(entry.path)`.
   - If `entry.present`:
     - Call `file_read_under_root_bytes(manifest.root, entry.path, manifest.max_file_bytes)` (`disk_reads += 1`).
     - Reject symlink escapes immediately (`Err("symlink-escape:" + entry.path)`).
     - If missing (`open failed` and `not file_exists`), record `entry.path` in `changed_paths` (first reason `"file-deleted:" + entry.path`).
     - If present, validate UTF-8 (if `.spl`/`.shs`/`.sdn`), compute `"sha256_" + sha256_u8_fast_hex(bytes)`, and compare both `bytes.len() == entry.byte_len` and `content_id == entry.content_id`. Any mismatch (including same-length edits with preserved mtime) records `entry.path` in `changed_paths` (`"file-changed:" + entry.path`).
   - If `not entry.present` (negative pin):
     - Check `file_exists(full_path) or dir_is_real_no_follow(full_path)` (`0` file reads). If true, record `entry.path` in `changed_paths` (`"absent-file-appeared:" + entry.path`).
4. Return `ReadThroughRevalidationV1(valid: changed_paths.len() == 0, ..., git_execs: 0)`.

---

## 4. SDN Manifest Schema (SDN Default)

`read_through_manifest_to_sdn_v1` encodes the manifest using `std.common.sdn.encode.sdn_encode_canonical` over `SdnValue.Dict`:
- `schema`: `"simple.read-through-manifest/v1"`
- `schema_version`: `1`
- `snapshot_id`: `"scv-rts-v1-sha256-<hex>"`
- `root`: canonical root path
- `namespace`: `"read-through-on-demand-v1"`
- `path_policy`: `"logical-exact-case-sensitive-v1"`
- `max_file_bytes`: integer bound
- `entry_count`: integer `K`
- `manifest_digest`: 64-char hex digest
- `entries`: `SdnValue.Array` of `SdnValue.Dict` records `{byte_len, content_id, mtime_s, observation_digest, path, present, utf8_checked}`.

`read_through_manifest_from_sdn_v1` decodes with `std.common.sdn.parser.parse`, validates every field type and invariant, recomputes `manifest_digest`, and rejects any structural mismatch or tampering.

---

## 5. Error Handling

- Public functions return `Result<T, text>` with stable machine-readable error prefixes (`root-invalid`, `path-invalid`, `symlink-escape`, `file-too-large`, `not-regular-file`, `file-absent`, `invalid-utf8`, `session-sealed`, `manifest-corrupt`, `sdn-parse-error`).
- No `nil` values appear outside unsafe FFI boundaries.
