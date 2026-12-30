# Wave 3 Lane 27 Evidence — `file_explorer_preview_reads_vfs_by_path_2026-12-22`

- **Date:** 2026-12-23
- **Bug:** `file_explorer_preview_reads_vfs_by_path_2026-12-22` (P2, `common` / `simpleos` / `reviewed`)
- **Base `origin/release/1.0.0` SHA:** `14c0f2e826ef1d36541616fd27be4ae50a816b88`
- **Host:** Linux `aarch64`
- **Closure Policy:** `allowed_common_global`

## Verification Summary

1. **In-tree fix confirmed (`src/os/apps/file_explorer/_FileExplorer/app.spl`):**
   - `FinderApp._read_preview_bytes(path)` opens a read handle via `self.vfs.open`, reads at most `FINDER_PREVIEW_MAX_BYTES` (4096) via `self.vfs.read(handle, FINDER_PREVIEW_MAX_BYTES)`, closes the handle unconditionally via `self.vfs.close(handle)`, and returns `data`.
   - `FinderApp._update_preview` delegates to `self._read_preview_bytes(full_path)` with no remaining `self.vfs.read(<path>)` call sites.
2. **Forward-port to `ormastes/simple-os` verified MERGED:**
   - PR `ormastes/simple-os#83` merged into `ormastes/simple-os` `main` at commit `5e91aabb8cb8dd5a163a77b1ca4f81149d166176`.
   - Confirmed `apps/file_explorer/_FileExplorer/app.spl` on `ormastes/simple-os` `main` defines the identical `_read_preview_bytes` handle-based read/close flow and calls `self._read_preview_bytes(full_path)`.
3. **Specs executed (tip seed `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`):**
   - `test/01_unit/os/apps/file_explorer/finder_preview_read_spec.spl --mode=interpreter`: **3/3 PASS** (`outcome=OK`).
   - `test/01_unit/os/apps/file_explorer/finder_preview_handle_contract_spec.spl --mode=interpreter`: **2/2 PASS** (`outcome=OK`).

## Close Evidence Mapping

- `reproducer=test/01_unit/os/apps/file_explorer/finder_preview_read_spec.spl`
- `prevention=test/01_unit/os/apps/file_explorer/finder_preview_handle_contract_spec.spl`

## Note

- Interactive clicking of a file preview inside a live booted QEMU desktop session was not run in this lane; the VFS handle contract and read/close behavior are verified by both unit specs and both repositories carry the fix.
