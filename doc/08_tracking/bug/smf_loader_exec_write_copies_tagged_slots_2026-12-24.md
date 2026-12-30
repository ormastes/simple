# SMF loader copies a [u8] with 8-byte slots as machine code

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-24

`native_write_exec_memory` (`src/compiler/99.loader/smf_mmap_native.spl`) took `rt_array_data_ptr(code)` and copied `code.len()`
bytes from it. `rt_array_data_ptr` answers for every layout. In native code a `[u8]` can hold 8-byte tagged slots
(see `native_u8_range_slice_loses_packed_backing_2026-12-24`), and then the mapping received the slots, not the bytes:
`b8 03 00 00 00 c3` arrived as `c0 05 00 00 00 00`. Every module loaded by `simple_smf_run` and `simple run x.smf` crashed.

Fix: the write asks `rt_array_bytes_basis_ptr`, which is 0 unless the storage is one byte per element, and otherwise uses the
byte loop that was already there. All callers go through this function (compat loader, lazy loader, group batch loader).

Measured with a native probe built by Stage 2 efde393263a (not admitted), same array, both writes:

```
slice_dotdot len=6 basis=-1
old_write bytes=192,5,0,0,0,0
new_write bytes=184,3,0,0,0,195
written=6 exec=true call=3
```

Owed: a `simple_smf_run` built from this source. A spec on the seed cannot fail before the fix: the interpreter's bridge
returns 0 for an unpacked array, so it always took the byte loop.
