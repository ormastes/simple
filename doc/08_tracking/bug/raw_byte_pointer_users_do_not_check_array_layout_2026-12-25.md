# Code that passes the data pointer of a [u8] on does not check whether the array is packed

**Status:** OPEN (P2)
**Date:** 2026-12-25

Split from `native_u8_range_slice_loses_packed_backing_2026-12-24`. With an unpacked `[u8]` these places read tagged words, or write raw bytes into them:

- `src/lib/nogc_sync_mut/io/hal_buffer_dispatch.spl:509-583` — **FIXED** (commit `c1b8bd44f9`, verified by `test/01_unit/lib/nogc_sync_mut/io/hal_buffer_packed_layout_guard_spec.spl`)
- `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:2217` (now line 2798; compiler-inserted for two cache host calls) — **FIXED** (commit `c1b8bd44f9`, verified by `test/01_unit/compiler/mir/byte_array_extern_basis_ptr_lowering_spec.spl`)
- `src/os` (`phase1_frozen` in `config/check/frozen_migrated_sources.sdn`, migrated to `https://github.com/ormastes/simple-os`): `services/theme/theme_service.spl:322`, `services/vfs/vfs_service.spl:185`,
  `userlib/ipc_endpoint.spl:58,80,102,124`, `userlib/fs.spl:232,533,540`, `userlib/process.spl:79`, `user_copy.spl:40,59,78` — **REMAINS OPEN (frozen external repo)**

The worst are `ipc_endpoint.spl:102,124`, which write raw bytes into tagged slots when they get an unpacked buffer.
The list comes from the older row and was not checked again; nothing was run. `rt_array_bytes_basis_len` answers -1 for an
unpacked array, so a check at the place, or one shared accessor that packs first, is possible.
On hosted targets a bound copy is packed now; on freestanding and wasm targets it is not (`bound_u8_copy_unpacked_on_freestanding_and_wasm_2026-12-25`).
