# rc.71 native: an indexed [i64] read is four runtime calls

- Status: open
- Severity: P2
- Observed: 2026-12-22 on rc.71 `simple.exe native-build` (llvm, x86_64-pc-windows-gnu, entry closure), sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older, see option_narrow_trait_field_assign_empty_owner_2026-11-29

## Symptom

Reported by the renderer lane from the disassembly of its own program. Every indexed
`[i64]` read is four out-of-line calls: `rt_array_len`, `__simple_intrinsic_bounds_check`,
`rt_array_get`, `rt_value_as_int_wide`. A write calls `rt_array_len`, the bounds check,
`rt_value_int_wide` and `rt_array_set`.

Sliding box sum over 1024 pixels, window 53, 2000 repeats, time per pixel:

| Element access | ns per pixel |
|---|---|
| `[i64]` indexed | 103 |
| `[u64]` indexed | 100 |
| raw `rt_ptr_read_i64` / write | 9 |

The numbers are that lane's; they were not repeated for this record.

## Current source: read, not measured

`src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl` defines inline
`simple.dense.u32_at`, `u64_at`, `f64_at`, `u8_at` and `array_len`. From reading, they
are used only with debug info and XRay off, `[i64]` reads still go through
`rt_array_get` plus an unbox, and writes still call `rt_array_set`. The u64 path needs
the array's packed flag, which `rt_array_repeat` does not appear to set.

## Related

`jit_module_val_array_indexing_15x_slow_2026-08-18`

## Workaround

Use the existing row kernels for per-pixel loops. Raw pointer access is about eleven
times faster but has no bounds check.
