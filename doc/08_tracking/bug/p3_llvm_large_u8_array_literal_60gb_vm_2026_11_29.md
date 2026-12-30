# Bug: `p3-v21/simple native-build --backend llvm` ~60 GB VM Blowup on Large `[u8]` Array Literals

- **Date**: 2026-11-29
- **Component**: LLVM native codegen (`native_cache` / `llc` lowering of large `[u8]` / `[u32]` array literals)
- **Severity**: P1 (OOM / swap exhaustion under macOS `aarch64-apple-darwin` `native-build`)
- **Affected Files**:
  - `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan_glass_material_spirv.spl` (20,688-element `[u8]` SPIR-V array literal)
  - Sibling SPIR-V blob modules statically pulled by `engine.spl` -> `vulkan_session.spl` (`backend_vulkan_font_spirv.spl`, `backend_vulkan_gradient_layer_spirv.spl`, `backend_vulkan_affine_coverage_spirv.spl`, `backend_vulkan_spirv_raster_blobs.spl`, etc.)

## Symptom

During `p3-v21/simple native-build --target aarch64-apple-darwin --backend llvm` on a target importing `Engine2D` (`build/probe_2d_gui.spl`), staged codegen progressed cleanly through normal modules (`~2.3-3.7 GB` RSS) until reaching `lib.gc_async_mut.gpu.engine2d.backend_vulkan_glass_material_spirv` (and multi-module batching with `backend_vulkan_*_spirv`). At that module, compiler VM/compressed memory spiked to **~60 GB CMPRS (`64.1G / 64.5G` swap exhausted)**, stalling the process in `UN` state and triggering signal `137` kill.

## Root Cause

1. Large static `[u8]` / `[u32]` SPIR-V bytecode array literals (`>20 KB` elements) are lowered into individual MIR array-element pushes/stores and emitted as giant per-element LLVM IR instruction sequences rather than constant packed byte arrays (`global private unnamed_addr constant [N x i8]`).
2. When `SIMPLE_NATIVE_STAGED_CODEGEN_BATCH > 1` packs multiple SPIR-V blob modules into the same `native_cache` / LLVM pass, memory compounds across modules and exhausts host swap.
3. On macOS (`aarch64-apple-darwin`), `engine.spl` imports `vulkan_session` statically even when the runtime only executes `Metal` or `Software` backends, forcing every macOS Metal/GUI/Web native-build closure to compile unused Vulkan SPIR-V blobs.

## Workaround / Mitigation

- Keep `SIMPLE_NATIVE_STAGED_CODEGEN_BATCH="1"` and `SIMPLE_SHARD_MEM_CLAMP="1"` for staged `native-build` runs.
- For local macOS Apple Silicon verification builds (`scratch/metal_backend_verify/build_and_run.shs`), shadow unused Vulkan SPIR-V byte-array modules via `--source build/macos_no_vulkan_overlay` before `--source src/compositions/cuda_disabled` so macOS Metal/GUI/Web binaries link without compiling 20KB+ SPIR-V literals.

## Proper Long-Term Fix (Upstream Compiler / Backend)

1. Lower constant primitive `[u8]` / `[u32]` array literals directly to static LLVM constant data (`ConstantDataArray` + bulk `memcpy` / static slice header) instead of per-element instruction streams.
2. Separate or feature-gate Vulkan SPIR-V blob modules behind target/backend feature composition so macOS builds only pull Metal/Software backends.

## Fix in source, 2026-12-30 (memory not yet measured natively)

A `[u8]` literal in a declared slot took three MIR instructions and three locals
for each byte (`lower_packed_u8_array_lit_v1`: constant, cast, push call); an
`[i64]` literal took six instructions for each element. LLVM translation of that
one block grows about with the square of its length. A literal of 64 or more
plain integer constants is now one value: `[u8]` is one hex text and one call of
the existing `rt_byte_array_from_hex` (as in the seed), other integers are
constant operands of the array aggregate, which the LLVM backend already puts in
one `[N x i64]` global.

Measured with the compiler source interpreted by the seed:

| literal | MIR instructions | LLVM text | LLVM step |
|---|---|---|---|
| `[u8]` 2,000, before | 6,003 | 301 KB | 310 s |
| `[u8]` 20,000, after | 2 | 64 KB | 0.7 s |
| `[i64]` 1,000, before | 6,002 | 337 KB | 155 s |
| `[i64]` 2,000, after | 7 | 43 KB | 5 s |
| `[i64]` 20,000, after | 7 | 213 KB | 626 s, now 7 s |

The 626 s came from the table writer (`emit_const_array_with_loop`): it passed the
whole operand list to a function once for each element, and the interpreter copies
a list argument at each call. It now passes the one element; the LLVM text is
byte-identical. A native compiler was not measured. `[u8]` does not use this writer.

A number that does not fit a narrow element (`[i8]`, `[i32]`, `[u8]`) is refused
with E1003 at every length, so no such table is built.

These runs show nothing about the memory of a native compiler: their peak is the
interpreter's own 2.26 GB. This record stays open until a compiler built with the
change compiles `backend_vulkan_glass_material_spirv.spl` alone within a cap.
The parser still makes one node for each element.

Not covered, still one push for each element: `[u64]`, `[f64]`, negative and
suffixed numbers, values from 2^60, wasm and baremetal.

Spec: `test/01_unit/compiler/50.mir/constant_table_literal_spec.spl`.
