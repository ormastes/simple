# The first CPU glass surface aborts a compiled program

**Bug ID:** `engine2d_glass_tail_negative_raw_offset_abort_2026-12-23`
**Status:** verification-pending (P1)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/engine2d/helpers/glass_tail_slots.spl`
**Reproducible by:** draw_ir_glass_native_path_spec.spl in a compiled program before e625158d5dad7
**Shard:** `doc/08_tracking/bug/db/engine2d_glass_tail_negative_raw_offset_abort_2026-12-23.sdn`

## Description

The per-pixel glass tail over array slots addressed table entries below the table's zero entry with a negative byte
offset. `rt_ptr_read_i64` and `rt_ptr_write_i64` abort at any negative offset. The program ended with exit
-1073740791, printed nothing and lost its buffered output. It hit every CPU glass surface of a compiled program built
from the branch between the slot tail's commit and the fix, translucent backdrops included: the table is filled before
the backdrop's opacity is known. The interpreter uses the indexed tail and does not show it.

Root cause found with a debugger: the caller of the aborting write is the fill loop of the painted-byte table, at its
first step with offset -510 * 8.

## Fix

Commit e625158d5dad7: the entry's own address is computed first and the offset is always 0.

Prevention: `test/01_unit/lib/gc_async_mut/gpu/engine2d/draw_ir_glass_native_path_spec.spl` paints surfaces through
the shipped path and compares them with the indexed path. It protects compiled runs only. On the old file each of its
1,764 cases aborts in a process of its own; with the fix all pass, and a runtime that checks every raw access against
the arrays handed out reports none outside.

## Open

The branch is not merged, and no full renderer program has run with the fix yet.
