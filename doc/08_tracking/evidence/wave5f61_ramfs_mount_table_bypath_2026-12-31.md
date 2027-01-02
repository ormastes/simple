# Wave 5F-61 Evidence: RamFS Storage Hardening and Complete MountTable By-Path Dispatch

- Date: 2026-12-31
- Platform: `linux-x86_64`
- Base commit (`origin/release/1.0.0`): `c82e6f03ce` (post PR 22703 `54a8df263d`)
- Code commit SHA: `230aa1949ae2517c5cf84913bae68ddda5f096be`
- Runtime binary digest (`/home/yoon/dev/bootstrap-stage2-tip-v3/stage3/x86_64-unknown-linux-gnu/stage2-runtime-authority/simple`): `sha256:680f5c6581778a343c94b565108e0346a7124881eba0ec2efbe545ebbedc3b75`

## Scope (Post PR 22703 Hardening)

PR 22703 (`54a8df263d`) closed `ramfs_mkdir_through_mount_table_creates_nothing_2026-12-31` by wiring the six stubbed `RamFsDriver` by-path/handle adapters (`stat_path`, `open_path`, `opendir_path`, `readdir_handle`, `read_handle`, `mkdir_path`) and basic `_driver_closedir_handle`. The bug DB record `doc/08_tracking/bug/db/ramfs_mkdir_through_mount_table_creates_nothing_2026-12-31.sdn` is already `closed` on `origin/release/1.0.0` and is intentionally left untouched.

This follow-up hardening change layers the remaining RamFS memory/storage safety fixes and complete `MountTable` dispatch wiring on top of PR 22703:

### Gaps Addressed
1. **Empty-directory `unlink` inode leak (`src/lib/nogc_async_mut/fs_driver/ramfs.spl`)**:
   - `mkdir` initializes directories with `nlink: 2` (for `.` and parent), whereas `unlink` previously decremented `nlink` from `2` to `1` and only removed inodes when `cur_nlink <= 1`, leaking every unlinked empty directory inode in `self.inodes` and shrinking `statfs().files_free`.
   - `unlink` also lacked path validation, root-inode (`Busy`) protection, and non-empty directory (`Busy`) rejection.
2. **Unsafe `rename` data loss, directory cycles, and overwritten-inode leak (`src/lib/nogc_async_mut/fs_driver/ramfs.spl`)**:
   - `rename` previously removed the source directory entry before verifying target parent kind, root protection, directory self/descendant cycles, or target type/non-empty directory compatibility, causing silent data loss on failed moves or broken directory cycles.
   - `rename` also left overwritten target inodes orphaned in `self.inodes` without reclaiming them.
3. **Orphan inode leak in `mkdir`, missing `readdir` file sizes, and root/path guards (`src/lib/nogc_async_mut/fs_driver/ramfs.spl`)**:
   - `mkdir` pushed `new_ino` into `self.inodes` and returned `Err(FsError.InvalidArg)` on failed `add_dir_entry` (e.g. parent is a regular file) without removing the orphan inode.
   - `readdir` always populated `size: 0` instead of the child file inode size.
   - `opendir`, `rmdir`, and `stat_path` lacked `_ramfs_path_valid` checks, and `rmdir` lacked an explicit root-inode `FsError.Busy` guard.
4. **Incomplete `MountTable` dispatch and unsafe `closedir` for RamFS (`src/lib/nogc_async_mut/fs_driver/mount_driver_dispatch.spl`)**:
   - `_driver_closedir_handle` closed `FileHandle(id: handle.id)` without checking `fd_idx >= 0 and m.fd_table[fd_idx].is_dir`, risking closing a regular file handle when passed a non-dir id.
   - `_driver_pread_text_handle`, `_driver_unlink_path_text`, `_driver_rename_path_text`, and `_driver_ftruncate_handle` omitted `DriverInstance.RamFs`, returning `Err(FsError.Unsupported)` despite `RamFsDriver` implementing those operations.

### Fix Summary
- `src/lib/nogc_async_mut/fs_driver/ramfs.spl`:
  - `unlink`: validates path, rejects root and non-empty directories with `FsError.Busy`, removes parent entry, and reclaims directory inodes unconditionally (`is_dir or cur_nlink <= 1`).
  - `rename`: validates paths, source existence, non-root source/target (`FsError.Busy`), target parent is `Dir` (`FsError.InvalidArg`), handles no-op self/same-inode renames, walks target ancestry to reject moving a directory into itself or any descendant (`FsError.InvalidArg`), rejects file-over-dir / dir-over-file (`FsError.InvalidArg`) and dir-over-nonempty-dir (`FsError.Busy`), rolls back target removal if `add_dir_entry` fails without dropping the source entry, and reclaims overwritten target inodes (`dst_is_dir or cur_nlink <= 1`).
  - `mkdir`: removes newly allocated `new_ino` from `self.inodes` when `add_dir_entry` returns `false`.
  - `readdir`: populates `child_inode.size as i64` for non-directory entries.
  - `opendir`, `rmdir`, `stat_path`: add `_ramfs_path_valid` checks; `rmdir` rejects root with `FsError.Busy`.
  - Preserves all existing public signatures (`version_bump_required: 0`).
- `src/lib/nogc_async_mut/fs_driver/mount_driver_dispatch.spl`:
  - Guards `_driver_closedir_handle` for `DriverInstance.RamFs` with `fd_idx < 0 or not m.fd_table[fd_idx].is_dir` returning `Err(FsError.InvalidArg)`.
  - Wires `_driver_pread_text_handle`, `_driver_unlink_path_text`, `_driver_rename_path_text`, and `_driver_ftruncate_handle` for `DriverInstance.RamFs`.
- `test/01_unit/lib/fs_driver/ramfs_mount_table_bypath_prevention_spec.spl`:
  - Adds 8 prevention examples covering `mkdir` orphan-inode cleanup, `stat` metadata, `readdir` real file sizes and `closedir` non-dir safety, `rmdir` root/error/cleanup handling, full `open`/`write`/`read`/`pread`/`ftruncate`/`rename`/`unlink` MountTable round-trip, sub-mount and read-only enforcement, empty-dir `unlink` inode and `statfs().files_free` reclamation, and `rename` pre-mutation validation, cycle rejection, and overwritten-inode reclamation.

### Verification (GREEN)
Executed sequentially under `systemd-run --user --scope -p MemoryMax=5G -- env MALLOC_ARENA_MAX=2 MALLOC_TRIM_THRESHOLD_=0` on `linux-x86_64` at `source_sha=230aa1949ae2517c5cf84913bae68ddda5f096be`:
- `test/01_unit/lib/fs_driver/ramfs_mount_table_bypath_prevention_spec.spl`: 8/8 PASS
- `test/01_unit/lib/fs_driver/ramfs_mount_table_mkdir_repro_spec.spl`: 2/2 PASS
- `test/01_unit/lib/fs_driver/ramfs_mount_table_mkdir_prevention_spec.spl`: 3/3 PASS
- `test/01_unit/lib/fs_driver/mount_table_closedir_rmdir_spec.spl`: 11/11 PASS
- `test/01_unit/lib/fs_driver/mount_table_driver_writeback_spec.spl`: 4/4 PASS
- `test/01_unit/lib/fs_driver/mount_table_read_only_spec.spl`: 4/4 PASS
- `test/01_unit/lib/fs_driver/read_only_driver_spec.spl`: 4/4 PASS
- `test/01_unit/lib/fs_driver/fs_hardening_spec.spl`: 15/15 PASS
- `test/01_unit/fs_driver/ramfs_test.spl`: 37/37 PASS
- `test/01_unit/fs_driver/mount_table_test.spl`: 27/27 PASS
- `test/01_unit/lib/nogc_async_mut/async_fs_pkg_db_hardening_spec.spl`: 15/15 PASS

Total: 11/11 spec files, 130/130 examples PASS, 0 failures.
