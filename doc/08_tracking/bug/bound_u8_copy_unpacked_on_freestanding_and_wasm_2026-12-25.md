# A bound [u8] is unpacked on freestanding and wasm targets

**Status:** OPEN (P2)
**Date:** 2026-12-25

`packed_f64_lane_target_v1` is false for `baremetal`, `simpleos`, `none` and `wasm*`. There `val s = x[a..b]`, or any other
private copy of a `[u8]` made by a binding, still pushes one word per byte (`maybe_copy_array_value` in
`src/compiler/50.mir/mir_lowering_stmts.spl`). Hosted targets call `rt_array_copy` (`native_u8_range_slice_loses_packed_backing_2026-12-24`).

The comment in the source gives the reason that those runtimes do not all define `rt_array_copy`. Found by a search:

- defined: the SimpleOS runtimes of aarch64, arm64, riscv64 and x86_64 below `examples/09_embedded/simple_os/arch`, and arm32
  (`src/os/kernel/arch/arm32/runtime_array_shims.spl`)
- not found: wasm, and `src/os/kernel/arch/riscv64/boot/freestanding_runtime.c`

By reading only; no program was run on such a target. Not checked: whether the definitions above keep packed bytes packed
(see also `simpleos_x86_64_packed_byte_arrays_read_as_words_2026-12-24`).
Next: give the `[u8]` copy its own target condition instead of the one for `[f64]`.
