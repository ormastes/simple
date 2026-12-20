# Wave 7 (`W7-COMP`): Zero-Compile-Overhead `@simd` Tag Plumbing & Cross-Target LLVM Hint Emission

**Date:** 2026-12-07
**Branch:** `work/perf-w7-simd-compiler-tags-20261207`
**Base Commit:** `079dd545636` (`origin/release/1.0.0`; non-regression benchmark measured at branch point `77a28fa43d5`)

## Summary

Plumbed `@simd` / `@simd(enable)` / `@simd(enable, prefer_scalable)` / `@simd(disable)` flags from HIR through MIR and portable MIR serialization into LLVM IR generation with a strict O(1) zero-overhead early return on ordinary non-`@simd` functions, plus an O(1) pure cross-target planning-level resolver in `auto_vectorize_target.spl`.

## Changes by Layer

1. **MIR Representation & HIR -> MIR Lowering**
   - [`src/compiler/50.mir/mir_instruction_graph.spl`](../../../src/compiler/50.mir/mir_instruction_graph.spl): Added trailing defaulted `simd_enable: bool = false` and `simd_prefer_scalable: bool = false` to `MirFunction` (preserving seed positional offsets for partial `MirFunction(...)` constructions) and propagated both in `MirFunction.with_blocks`.
   - [`src/compiler/50.mir/_MirLowering/function_lowering.spl`](../../../src/compiler/50.mir/_MirLowering/function_lowering.spl): Lowered `fa.simd_enable` and `fa.simd_prefer_scalable` alongside `fa.simd_disable` in `apply_function_attr_to_mir`.
   - [`src/compiler/50.mir/portable_mir_function_codec_v1.spl`](../../../src/compiler/50.mir/portable_mir_function_codec_v1.spl): Appended `simd_enable` (field 39) and `simd_prefer_scalable` (field 40) to `portable_mir_function_encode_v1`, while `portable_mir_function_decode_v1` accepts legacy 39-field records (defaulting both to `false`) as well as 40/41-field records.

2. **Cross-Target Auto-Vectorize Level Resolution**
   - [`src/compiler/60.mir_opt/mir_opt/auto_vectorize_target.spl`](../../../src/compiler/60.mir_opt/mir_opt/auto_vectorize_target.spl): Added pure O(1) `auto_vectorize_level_for_target(target_triple: text, features: SimdFeatureSet, output_target_is_host: bool) -> text` covering `riscv64*` (`"riscv64-rvv"` / `"riscv64-base"`), `x86_64*` (`"x86_64-v1"` / `"x86_64-v2"` / `"x86_64-v3"` / `"x86_64-v4"` across Linux/Windows/FreeBSD with cross-target widening refusal), and `aarch64*` (`"aarch64-neon"` / `"aarch64-sve"` with Apple M guard), leaving `auto_vectorize_target_level()` untouched.

3. **Zero-Overhead LLVM Function & Loop Metadata Emission**
   - [`src/compiler/70.backend/backend/_MirToLlvm/class_def.spl`](../../../src/compiler/70.backend/backend/_MirToLlvm/class_def.spl) & [`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`](../../../src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl):
     - Ordinary functions (`not simd_enable and not simd_prefer_scalable and not simd_disabled`) hit an O(1) early return in `llvm_apply_simd_function_hints` (`if not self.has_simd_tag_funcs: return ""`) with zero dict lookups, zero block tracking, zero allocations, and zero CPUID/feature probes.
     - Tagged functions emit:
       - `@simd` / `@simd(enable)`: `"target-features"="+v"` (`riscv64`), `"target-features"="+avx2"` or `"+avx512f,+avx512vl,+avx512bw,+avx2"` per admitted level (`x86_64`), and `!llvm.loop` (`!"llvm.loop.vectorize.enable", i1 true`) on backedges.
       - `@simd(enable, prefer_scalable)`: same target features plus `!"llvm.loop.vectorize.scalable.enable", i1 true` (and `"+sve"` on non-Darwin `aarch64`).
       - `@simd(disable)`: `"no-implicit-float"` and `!"llvm.loop.vectorize.enable", i1 false`.

## Compile-Time Non-Regression Measurement (Non-`@simd` Functions)

Workload: 100 plain loop functions (`while i < n`) compiled through HIR -> MIR -> `MirToLlvm.translate_module` (1 warmup + 5 timed iterations via `time_now_unix_micros()` under `/home/yoon/dev/simple/bin/simple run` on `aarch64-unknown-linux-gnu`):

| Metric | Baseline (`77a28fa43d5`) | Patched (`work/perf-w7-simd-compiler-tags-20261207`) | Delta |
|---|---:|---:|---:|
| Emitted LLVM IR length (bytes) | 100,393 | 100,393 | 0 bytes (identical) |
| HIR + MIR lowering avg (100 fns) | 6,870 ms (`6870741 us`) | 6,976 ms (`6976960 us`) | +1.54% (interpreter jitter) |
| `MirToLlvm.translate_module` avg (100 fns) | 2,221 ms (`2221556 us`) | 2,257 ms (`2257046 us`) | +1.60% (interpreter jitter) |

No new loops, allocations, or CPUID/capability probes run on non-`@simd` functions.

## Verification

- **Unit & Integration Specs:**
  - `test/01_unit/compiler/frontend/standalone_simd_decorator_modes_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/mir_opt/simd_recipe_infra_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/mir_opt/auto_vectorize_avx512_target_spec.spl`: 15/15 PASS
  - `test/01_unit/compiler/70.backend/inline_attribute_spec.spl`: 5/5 PASS
  - `test/01_unit/compiler/mir_opt/simd_cross_target_plumbing_spec.spl`: 5/5 PASS
  - `test/02_integration/compiler/simd_tag_llvm_metadata_spec.spl`: 4/4 PASS
- **External LLVM Toolchain Validation (inside `simd_tag_llvm_metadata_spec.spl`):**
  - `/home/yoon/dev/llvm/install/bin/opt -S -passes=verify` (LLVM 23.1.0): exit 0 on all `@simd(enable)`, `@simd(enable, prefer_scalable)`, and `@simd(disable)` IR outputs.
  - `/home/yoon/dev/llvm/install/bin/llc -mtriple=x86_64-unknown-linux-gnu -mattr=+avx2`: exit 0.
  - `/home/yoon/dev/llvm/install/bin/llc -mtriple=x86_64-pc-windows-msvc -mattr=+avx2`: exit 0.
  - `/usr/lib/llvm-18/bin/llc -mtriple=riscv64-linux-gnu -mattr=+v`: exit 0 (`/home/yoon/dev/llvm/install/bin/llc` lacks the `riscv64` registered target; system LLVM 18 `llc` validated RISC-V codegen).
