# Wave A Coordinator Pass 2 Evidence (2026-12-31)

- **Branch / Base:** `release/1.0.0`
- **Host:** `linux_x86_64`
- **Bootstrap Seed:** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (`sha256=c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)

## 1. P3 `fs_specs_expect_old_state_2026-12-31` (`open -> closed`)
- **`test/02_integration/storage/fs_driver_durability_conformance_spec.spl`:** Replaced unformatted `FsFat32Driver.new_ram_backed()` (whose mount silently returned `Err(FsError.Corrupt)`) with formatted `FsFat32Driver.new_ram_backed_with_file("SEED.TXT", "ok")`, asserted `mounted.is_ok()`, and opened an 8.3 path `"/VOL.TXT"` so `fsync`/`fdatasync` actually execute and fail closed with `FsError.Unsupported` on the non-durable RAM block device. Verified **8/8 PASS**.
- **`test/01_unit/os/services/vfs/nvme_filesystem_mounts_spec.spl`:** Updated stale source-text match at line 232 from `dbfs_slice_bytes(content, content.len() as i64)` to `bytes`, matching current `src/lib/nogc_sync_mut/db/dbfs_driver/namespace_io.spl:408`. Verified **19/19 PASS**.
- **Status:** Closed via `allowed_common_global`.

## 2. P1 `native_imported_function_value_then_call_reads_f64_as_int_2026-12-31` (`open -> verification_pending`)
- Verified PR `#22727` (`fc4b1b1cdf`) natively via `native_modules_output`:
  - `test/01_unit/compiler/50.mir/imported_function_value_spec.spl`: **3/3 PASS** (`1.5 3.5 2.5 4.5`, `3.5 4.5 1.5`, `1.5 3.5 a b 1 2`).
  - Added and verified `test/01_unit/compiler/50.mir/imported_function_value_prevention_spec.spl`: **2/2 PASS** (default-parameter `f64` and multi-arg `f32` functions named as value before direct call).
- **Status:** Advanced `open -> verification_pending` awaiting Phase 2 admitted Stage-2 LLVM binary verification.
