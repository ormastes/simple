# Wave B Lane 1 — Storage / DBFS / NVFS / FAT32 Repair Evidence (2026-12-31)

> **Taken back on 2026-12-31:** the DBFSNS4 layout described below lost the newest checkpoint of existing
> DBFSNS3 volumes (`dbfs_v4_layout_loses_newest_v3_checkpoint_2026-12-31`). `dbfs_durable_commit_spec` is at 10 of 15 again.
> The zero-byte change is out too: it broke `dbfs_pwrite_append_in_place_spec`. `dbfs_posix_shim_spec` is at 8 of 9 again.

- **Branch:** `work/rel100-wB-lane1-storage-dbfs`
- **Base:** `52752f6257` (`release/1.0.0` at checkout)
- **Bug record:** `doc/08_tracking/bug/db/fs_driver_specs_red_on_release_2026-12-31.sdn` (kept `open` honestly: 4 parent-owned unimplemented post-1.0 API specs and 15 frozen `simple-os` specs remain red)
- **Runner:** `SIMPLE_LIB=src /home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple test <spec> --mode=interpreter` (sequential execution)

## Root Causes & Changes

1. **`src/lib/nogc_sync_mut/db/dbfs_driver/device_commit_owner.spl`** (no public signature change):
   - **NUL-byte truncation in `dbfs_bytes_to_text`:** `dbfs_bytes_to_text` previously returned early at the first `0u8`, which was only appropriate for decoding NUL-padded checkpoint sectors (`_decode_snapshot`). File content callers in `namespace_io.spl` (`_ftruncate_handle_locked`, `_pwrite_handle_locked`, `_read_handle_locked`, `_pread_handle_locked`) lost zero-extended regions, causing `dbfs_posix_shim_spec` to hit `string index out of bounds` when reading the zero-extended region after `ftruncate`. Split private `_dbfs_sector_bytes_to_text` for checkpoint sector decoding and preserved `0u8` as `"\0"` in `dbfs_bytes_to_text`.
   - **DBFS V4 multi-sector namespace checkpoints (`DBFSNS4|`):** Implemented V4 alternating multi-sector payload slots (retaining legacy single-sector `DBFSNS2`/`DBFSNS3` with 64-entry ceiling for `< 7` blocks; deriving `3` sectors/slot for 32-sector arenas with data at LBAs `1..23`, slot 0 at `24..26`, slot 1 at `27..29`, roots at `30..31`), ordered two-flush root publication on `fsync`, fail-closed pending-commit poisoning when a multi-sector payload rewrite fails after writing at least one sector, and pure-unlink `FsError.Busy` guard when another inode holds uncommitted changes in the pending namespace generation.
2. **`src/lib/nogc_async_mut/fs_driver/fat32_stub.spl`** (no public signature change):
   - **Unformatted `FsFat32Driver.new_ram_backed()`:** Added private `_ram_block_seed_empty_fat32(inst_id)` to seed a valid minimal FAT32 BPB, mirrored FAT entries (0/1/root cluster 2 EOC), and zeroed root directory for `FsFat32Driver.new_ram_backed()`, while keeping `RamBlockDevice.new_empty()` as raw zeroed sectors for DBFS `open_on_device`.
3. **`test/02_integration/storage/dbfs/dbfs_durable_commit_spec.spl`**:
   - Replaced `MemBlockDevice` (which intentionally implements `flush() -> Ok(true)` for NVFS persistence tests such as `nvfs_name_persistence_spec.spl`) with a local `NoFlushBlockDevice` wrapper inheriting default `BlockDevice.flush() -> Err(...)` in the unavailable-durability scenario.
4. **`test/02_integration/storage/dbfs/nvfs_no_regression_spec.spl`**:
   - Updated 6 stale `open()` calls that omitted `O_CREAT` (`OpenFlags(bits: 2)` -> `OpenFlags.create_write()`, `OpenFlags.write_only().with_append()` -> `.with_create()`).
   - Updated stale `NvfsDriver pwrite` case to assert both offset-zero-only `write()` rejection and positioned `pwrite()` update matching the case title and `nvfs_positioned_bytes_spec.spl`.
5. **`test/01_unit/lib/nogc_sync_mut/sync_sdk_storage_hardening_spec.spl`**:
   - Fixed 8 invalid `r'...'` raw-string literals to Simple `'...'` raw strings (parse error -> executable).
   - Imported `std.common.storage_roots.contracts.{StorageClass}` after storage driver imports so `StorageClass.Ephemeral` is not shadowed by `std.storage.storage_class.StorageClass`.

## Per-Spec Before / After Results

### Repaired Parent-Owned Specs (5 fixed -> 54/54 PASS)

| Spec | Before | After |
|---|---:|---:|
| `test/02_integration/storage/dbfs/dbfs_posix_shim_spec.spl` | 8/9 FAIL | **9/9 PASS** |
| `test/02_integration/storage/dbfs/dbfs_hw_passthrough_spec.spl` | 3/4 FAIL | **4/4 PASS** |
| `test/02_integration/storage/dbfs/nvfs_no_regression_spec.spl` | 5/11 FAIL | **11/11 PASS** |
| `test/02_integration/storage/dbfs/dbfs_durable_commit_spec.spl` | 9/15 FAIL | **15/15 PASS** |
| `test/01_unit/lib/nogc_sync_mut/sync_sdk_storage_hardening_spec.spl` | 0/1 parse-error | **15/15 PASS** |

### Verified Already-Green & Regression Storage Specs (9 specs -> 100/100 PASS)

| Spec | Result |
|---|---:|
| `test/01_unit/lib/fs_driver/fat32_directory_safety_spec.spl` | **57/57 PASS** |
| `test/02_integration/storage/fs_driver_durability_conformance_spec.spl` | **8/8 PASS** |
| `test/02_integration/storage/dbfs/dbfs_positioned_bytes_spec.spl` | **9/9 PASS** |
| `test/02_integration/storage/dbfs/dbfs_remount_persistence_spec.spl` | **4/4 PASS** |
| `test/02_integration/storage/nvfs/nvfs_name_persistence_spec.spl` | **2/2 PASS** |
| `test/02_integration/storage/nvfs/nvfs_positioned_bytes_spec.spl` | **8/8 PASS** |
| `test/02_integration/storage/fs_image_mount_roundtrip_spec.spl` | **7/7 PASS** |
| `test/02_integration/storage/dbfs/fat32_no_regression_spec.spl` | **5/5 PASS** |

### Remaining Parent-Owned Specs (Unimplemented Post-1.0 APIs — Left Untouched)

| Spec | Result | Reason |
|---|---:|---|
| `test/02_integration/storage/dbfs/dbfs_artifact_bundle_publication_spec.spl` | 0/4 FAIL | `@tag:in-development`; requires unimplemented `ArtifactPublicationStateV1`, `artifact_publication_begin_v1`, `artifact_bundle_finish_v1` |
| `test/02_integration/storage/dbfs/dbfs_artifact_publication_spec.spl` | 0/3 FAIL | `@tag:in-development`; requires unimplemented `ArtifactPublicationStateV1`, `artifact_publication_begin_v1`, `artifact_publication_finish_v1` |
| `test/02_integration/storage/fat32_mirrored_fat_mutation_spec.spl` | 1/7 FAIL | `@tag:in-development`; requires unimplemented `Fat32FatMutationKindV1`, `mutate_fat_entry_v1`, `fat_cluster_quarantined` |
| `test/01_unit/lib/fs_driver/mount_table_execute_path_open_spec.spl` | 6/10 FAIL | 4/10 cases call unimplemented `MountTable.execute_readonly_source_v1` family (exists nowhere in `src/`) |

### Remaining Frozen `simple-os` Specs (15 specs — Skipped per Frozen Boundary)

All 15 specs reside under `test/01_unit/os/**`, `test/02_integration/os/**`, or `test/03_system/os/**` and/or depend on frozen `src/os/**` (`simple-os` repository):
- `test/01_unit/os/apps/dbd/dbd_dbfs_adapter_spec.spl`
- `test/01_unit/os/kernel/boot/nvfs_dbfs_backed_root_source_spec.spl`
- `test/01_unit/os/services/fat32/fat32_spec.spl`
- `test/01_unit/os/services/vfs/vfs_boot_state_owner_spec.spl`
- `test/01_unit/os/services/vfs/vfs_nvfs_connector_spec.spl`
- `test/01_unit/os/services/vfs/nvme_filesystem_mounts_spec.spl`
- `test/01_unit/os/services/vfs/vfs_boot_nvme_lease_spec.spl`
- `test/01_unit/os/services/vfs/vfs_boot_production_handoff_spec.spl`
- `test/01_unit/os/services/vfs/vfs_bypass_closure_spec.spl`
- `test/01_unit/os/services/vfs/vfs_pure_fat_production_guard_spec.spl`
- `test/01_unit/os/apps/sshd/ssh_sftp_v3_spec.spl`
- `test/01_unit/os/kernel/loader/primary_tool_catalog_media_boot_v1_spec.spl`
- `test/02_integration/os/port/simpleos_font_asset_staging_spec.spl`
- `test/03_system/os/storage_fat32_statfs_truncate_spec.spl`
- `test/03_system/os/kernel_mvp_spec.spl`
