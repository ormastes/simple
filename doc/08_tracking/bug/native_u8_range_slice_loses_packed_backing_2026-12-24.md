# Native: a [u8] slice written x[a..b] returns 8-byte slots

**Status:** VERIFICATION PENDING (P2)
**Date:** 2026-12-24

```
extern fn rt_array_bytes_basis_len(data: [u8]) -> i64
val f = file_read_bytes(path)             # basis 6
rt_array_bytes_basis_len(f[0..6])         # native: -1 (8-byte slots)
rt_array_bytes_basis_len(f[0:6])          # native: 6 (packed)
```

Measured with Stage 2 efde393263a (not admitted). `holder.data[0..6]` on a struct field stayed packed in the same probe.
Not separated yet: a `Result<[u8], text>` payload and a `[[u8]]` element, which the probe only fed with an already unpacked slice.

The values are right element by element. What breaks is code that hands the data pointer to memcpy, a write or a hash without
asking for the layout. `src/compiler/99.loader/smf_segment_load.spl:75` produced the loader's code bytes this way
(`smf_loader_exec_write_copies_tagged_slots_2026-12-24`, fixed at the consumer). Raw users without a layout check:

- `src/os/services/theme/theme_service.spl:322`
- `src/lib/nogc_sync_mut/io/hal_buffer_dispatch.spl:509-583`
- `src/os/userlib/ipc_endpoint.spl:58,80,102,124`, `src/os/userlib/fs.spl:232,533,540`, `src/os/services/vfs/vfs_service.spl:185`
- `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:2217` (compiler-inserted for two cache host calls)

## Cause and repair

The range slice itself was packed. The private copy that a binding makes (`val s = x[a..b]`) pushed one word per byte.
9b3de1aad36 replaces that loop by one `rt_array_copy` on hosted targets. Freestanding and wasm targets keep the loop, so a
bound `[u8]` is still unpacked there, and the raw users above still need their own layout check on those targets.

Spec: `test/01_unit/compiler/mir/u8_slice_packed_native_repro_spec.spl`. Open: a measurement with a compiler binary whose
`mir_lowering_stmts.spl` equals the release text.
