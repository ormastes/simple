# `nvfs_posix_driver`: missing `dbfs_driver` `namespace_io` extension and `_with_owned_operation` closure capture in Stage 2 MIR lowering (P1, verification_pending)

## Facts
- Pin: `805680411c3506d0107796cd9d5185575e179f26` (`release/1.0.0`, `run-8056804` Stage 2 admit matrix `compiler_cli_build`).
- Log: `compiler_cli_build.log:2461066,2461177`:
  `[ERROR] [mir-module-failure] module=lib.nogc_sync_mut.fs_driver.nvfs_posix_driver ... fatal_count=53 first=unresolved method call: stat_path route=runtime-fallback key=lib.nogc_sync_mut.db.dbfs_driver.dbfs_driver.DbFsDriver::stat_path` (`struct_method_syms=no lookup_method_in_type=no`), plus `cannot materialize lambda for its declared function slot` (17 occurrences) and `for-in over non-array iterables ... (collection mir type: I64)` on `readdir_handle`.
- Root cause:
  1. Commit `d9b3e150ef0` unintentionally dropped `use nogc_sync_mut.db.dbfs_driver.namespace_io.*` from `src/lib/nogc_async_mut/db/dbfs_driver/{__init__,dbfs_driver}.spl` (originally added by `f0888cbaab4`), and `nvfs_posix_driver.spl` did not import `namespace_io.*` directly, so all `DbFsDriver` namespace methods (`stat_path`, `open_path`, `open_path_bounded_v1`, `opendir_path`, `readdir_handle`, `close_dir_handle`, `read_handle`, `write_handle`, `pwrite_handle`, `pwrite_bytes_handle`, `pread_handle`, `pread_bytes_handle`, `pread_bounded_bytes_handle`, `close_handle`, `mkdir_path`, `unlink_path`, `rename_path`, `ftruncate_handle`, `file_generation_v1`) were absent from Stage 2 MIR closure.
  2. `NvfsPosixDriver._with_owned_operation<T>(action: fn() -> Result<T, FsError>)` accepted 23 capturing lambdas `\: ... self ...`, which fail Stage 2 native MIR lowering with `cannot materialize lambda for its declared function slot`.
  3. `readdir_handle` used `for entry in read.unwrap():`, compounding native MIR failure when `read`'s inner type was unresolved.

## Fix
- Restored `use nogc_sync_mut.db.dbfs_driver.namespace_io.*` in `src/lib/nogc_async_mut/db/dbfs_driver/__init__.spl` and `src/lib/nogc_async_mut/db/dbfs_driver/dbfs_driver.spl`, and added `use nogc_sync_mut.db.dbfs_driver.namespace_io.*` to `src/lib/nogc_sync_mut/fs_driver/nvfs_posix_driver.spl`.
- Replaced `_with_owned_operation` and its 23 capturing lambdas in `src/lib/nogc_sync_mut/fs_driver/nvfs_posix_driver.spl` with direct `_begin_owned_operation()` + non-early-return `Result` evaluation + `_finish_owned_operation(lease, result)`.
- Replaced `for entry in read.unwrap():` in `readdir_handle` with a typed indexed `while` loop over `[DirEntry]`.
- Reproducer: `test/01_unit/lib/nogc_sync_mut/fs_driver/nvfs_posix_driver_mir_repro_spec.spl`
- Prevention: `test/01_unit/lib/nogc_sync_mut/fs_driver/nvfs_posix_driver_mir_prevention_spec.spl`

## Status
Status: verification_pending (verified via pre/post T1 Stage 2 native-build LLVM probes and seed specs; awaiting full Stage 2 admit matrix + Stage 4 qualification on `release/1.0.0`).


## Verification Sweep (`carb2-L1`, 2026-12-18)
- **Status:** `verification_pending` (base `03f158655a4`, fix `10fdd3169bd`)
- `test/01_unit/lib/nogc_sync_mut/fs_driver/nvfs_posix_driver_mir_repro_spec.spl` (SEED): **2/2 PASS** (`rcpt_carb2_l1_nvfs_repro`)
- `test/01_unit/lib/nogc_sync_mut/fs_driver/nvfs_posix_driver_mir_prevention_spec.spl` (SEED): **2/2 PASS** (`rcpt_carb2_l1_nvfs_prev`)
- `STAGE2 native-build` (`519d0a7279b1594d9d414a51528d97c924e265640529cd81d64221b44690dea7`) 112-module `probe4_nvfs` lowered HIR 112/112 (0 errors) and partial MIR (`fork-m0` 14/14, `fork-m1` 14/14, 0 MIR errors) before 180s timeout (`exit 124`); `STAGE2 run` hit `unbound extern function: spl_mutex_create` in slim-core interpreter (`exit 1`).
- **Blocker (`blk_stage2_nvfs_112mod_timeout`):** Full Stage 2 native link+run of the 112-module `nvfs_posix_driver` closure exceeds 180s on this loaded host and remains pending.

## Stage 2 native check (2026-12-23)
- The admitted Stage 2 `12300caf1aed` (source `eefba6a212f`) builds `test/fixtures/repro/bugclose_c1/nvfs_posix_driver_probe.spl` with LLVM (113 modules). The program runs and its 13 lines match the seed.
- Still open: the full Stage 2 matrix and Stage 4. See `doc/08_tracking/evidence/bugclose_c1b_2026-12-23.md`.
