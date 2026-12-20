# Phase 1 progress — file/stat/directory pilot unit

**Date:** 2026-12-06 · **Branch:** `work/nogc-async-phase1-file-pilot-20261206`
**Governing docs:** `doc/04_architecture/nogc_async_unified_backend.md` §7 Phase 1, `doc/03_plan/nogc_async_backend/baseline_2026-12-06.md`

## Transferred owners (implementation moved, sync facade re-exports)

| Operation set | Canonical owner (new) | Facade (re-exports) | Notes |
|---|---|---|---|
| Platform name / host evidence ABI | `src/lib/sffi/platform.spl` (neutral) | `nogc_sync_mut/sffi/platform.spl` | `std.sffi.platform` import path now resolves to a real neutral leaf for every family instead of falling into the sync family |
| Host path canonicalisation | `src/lib/common/fs/host_path.spl` (neutral) | `nogc_sync_mut/fs/host_path.spl` | Pure algorithm; env reads via direct `rt_env_get` ABI leaf; bodies byte-identical |
| Directory entry stream/create/remove | `nogc_async_mut/io/dir_entry_ops.spl` | `nogc_sync_mut/io/dir_entry_ops.spl` | `dir_create_private_exclusive_v1` stays sync-local (linux_helper_root policy dep) |
| File metadata (exists/size/mtime) | `nogc_async_mut/io/file_meta.spl` | via `nogc_async_mut/io/file_ops.spl` carve | Bodies identical to sync originals incl. `host_path_native` boundary |
| Clock reads + `sleep_ms` | `nogc_async_mut/io/time_ops.spl` | `nogc_sync_mut/io/time_ops.spl` | `sleep_ms` stays documented-blocking over neutral `thread_sleep` |
| Env ABI core | `src/lib/sffi/system_env_core.spl` (neutral) | `nogc_sync_mut/sffi/system_env_core.spl` | Verbatim; `std.sffi.system_env_core` now a real neutral path |
| Env type/extern aliases | `src/lib/env/types.spl` (neutral) | `nogc_sync_mut/env/types.spl` + `nogc_async_mut/env/types.spl` | `std.env.types` now resolves literally for every family |
| Environment operations | `nogc_async_mut/io/env_ops.spl` | `nogc_sync_mut/io/env_ops.spl` | `env_get_nullable` carved in from sync `io_runtime`; async `io_runtime` repointed |
| File metadata (sync side) | `nogc_async_mut/io/file_meta.spl` | `nogc_sync_mut/io/file_ops.spl` (4-symbol carve) | Single defining body; internal callers bind the re-export |

## Rewired consumers (reverse edges removed)

- `nogc_async_mut/io/file.spl` — metadata + dir entries now from async owners; **zero sync-family imports** (pinned by the ownership receipt in `async_file_spec.spl`).
- `nogc_async_mut/io/driver.spl` — `file_exists` from `file_meta` (was neutral blocking `std.io_runtime`).
- `nogc_async_mut/async/future.spl` — `current_time_ms` from async `time_ops` (was explicit sync). Closure now clean (6 modules, 0 forbidden).
- `compiler/80.driver/driver_build/file_fiber_v1.spl` — `file_size` from `file_meta` (was sync `io_runtime`). The proposal's named compiler seam.

## Verification

- New SPipe specs: `file_meta_spec.spl`, `dir_entry_ops_spec.spl` (async owners, behavioral),
  `dir_entry_ops_facade_spec.spl` (sync facade parity), reactor out-of-order routing +
  completion-before-park scenarios in `io_reactor_spec.spl`, ownership receipt in `async_file_spec.spl`.
- Census (`scripts/census/nogc_family_edge_census.py`, resolver fixed to driver probe order —
  stripped probes no longer bind package `__init__` and common is probed before deeper strips):
  `file_meta` / `dir_entry_ops` / `common.fs.host_path` / `sffi.platform` / `time_ops` / `async.future`
  closures all have **zero** forbidden-family modules.
- `io/file.spl` closure: 77 modules, remaining sync edges enumerated — all route through
  `io/file_ops.spl` (content ops) and `io/io_runtime.spl` hubs = Phase 2 transfer units.

## Deferred (tracked)

1. ~~**Sync `file_ops` 4-symbol carve**~~ **DONE** (same branch): `export use` scope semantics
   confirmed against in-tree precedent (`sffi/system.spl` re-exports and locally calls
   `env_vars_nilable`); the four metadata symbols now re-export from `file_meta`, internal
   callers unchanged, unused `rt_file_exists` extern removed. Compile-level confirmation
   rides on the bootstrapped spec run below.
2. **Content ops transfer** (`file_read_text/write/fsync` family): pulls text sessions, external
   file, encoding — the Phase 2 file/process unit.
3. **`file_fiber_v1.spl` remaining sync edge** (`env_get_nullable`) and the compiler cache-reader
   subtree: Phase 2 env/process units.
4. **Spec execution**: pending the self-hosted binary (cold bootstrap restarted after freeing
   ~70 GB of stale bootstrap workspaces from inactive lanes).
