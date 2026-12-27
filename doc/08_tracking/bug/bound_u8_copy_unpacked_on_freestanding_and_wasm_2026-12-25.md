# A bound [u8] is unpacked on freestanding and wasm targets

**Status:** FIXED (2026-12-27, P1) — packed-byte-preserving `rt_array_clone` and growable `rt_byte_array_new_len` implemented across freestanding (`x86_64`, `arm64`/`aarch64`, `riscv64`, `arm32`, `riscv32`, `x86_32`) and WebAssembly (`wasm32`, `wasm64`) runtimes and enabled in `freestanding_byte_copy_fn_v1` (`typed_u8_array_copy_lowering_spec.spl` 7/7 PASS, `freestanding_wasm_u8_packed_clone_regression_spec.spl` 4/4 PASS)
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

## 2026-12-26: x86_64 kernel target

P1, because a kernel copies whole disk clusters as `[u8]` (32 KiB up to 256 KiB each time, eight times that without packing).

`freestanding_byte_copy_fn_v1` (`method_calls_literals.spl`) now names the copy function per target, and lists what a runtime
must provide before its target is added. Only x86_64 `baremetal`/`none` has one: `rt_array_clone`. It is not `rt_array_copy`,
because that one hands back the source above 2^20 elements there, so a write to the copy would reach the source. A source of
length 0, also one that is nil at run time, gives a new empty packed list instead, never nil.

The choice rests on this: on release `4c7b648b53d` the only x86_64 freestanding runtime with list functions is
`examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c`, and it defines `rt_array_clone` and `rt_byte_array_new_len`.
A runtime without them would get stubs that answer 0 where stubs are allowed
(`freestanding_missing_runtime_function_becomes_stub_2026-12-26`).

No other target may be enabled before its runtime has a real `rt_array_clone`.
Read in `examples/09_embedded/simple_os/arch/*/boot/baremetal_stubs.c`:
arm32 and 32-bit x86 have only a stub that stops the kernel, riscv64 and
riscv32 no definition, and arm64 copies slot by slot.

By reading: arm64, aarch64, riscv64 and arm32 copy whole words only and would read past the end of a packed list; riscv32, 32-bit
x86 and wasm have no copy function; `src/runtime` has no list functions for wasm. `x86_64-unknown-simpleos` programs link another
runtime than the kernel, which was not read. All of these keep the loop.

Checked: the lowering for each target (`test/01_unit/compiler/mir/typed_u8_array_copy_lowering_spec.spl`), and `rt_array_clone` in a
booted x86_64 kernel without an OS (`test/fixtures/compiler/u8_copy/u8_clone_kernel.spl`, output `u8_clone_kernel.txt`): a write to
the copy does not reach the source nor the reverse, for 5 and for 1,048,584 bytes; a nil list has length 0; packed stays packed, unpacked is copied too, an
empty copy can grow. The large copy takes 1,048,656 bytes of heap, the loop 9,437,360.
Not checked: a kernel built by a compiler that has this change. The probe was built with the Rust seed and calls the function directly.

To run the probe: copy it next to the `boot` folder of the x86_64 kernel (`native-build` takes the boot sources from there), build it
for `x86_64-unknown-none` with that folder's `linker.ld`, and boot it in QEMU with 2 GiB of memory.
