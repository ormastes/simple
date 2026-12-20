# JIT compile is quadratic on a long single-predecessor block chain (Cranelift verifier dominance walk)

- **Date:** 2026-12-02
- **Area:** seed JIT codegen (`src/compiler_rust/compiler/src/codegen/common_backend.rs`, `codegen_translated`)
- **Found by:** PR #13407 review (B2), JIR v1 phase A
- **Status:** open; bounded for JIR by the lowered-block cap

## Symptom

One JIR function with *n* × `div_s r1, r0, r0` (each lowers to three MIR
blocks in a chain) compiles in, on aarch64 release:

| *n* | MIR blocks | before | after the cold-outline fix |
|---|---|---|---|
| 1,000 | 3,004 | 0.21 s | — |
| 4,000 | 12,004 | 3.2 s | 0.59 s |
| 16,000 | 48,004 | 54 s | 8.3 s |

## Causes

1. **Fixed in #13407:** `cold_outline::plan_block_outlines` ran
   `block_is_in_cycle` (a DFS over every block reachable from the candidate)
   for every single-predecessor block before its O(1) filters (call count,
   `return` shape). A block that passes those filters ends in `return`, so the
   walk is now reached only for real candidates.
2. **Open:** `cranelift_codegen::verify_function`, called once per function by
   `codegen_translated` (fail closed), checks every cross-block value use with
   `DominatorTree::dominates`, whose `block_dominates` walks the idom chain
   (`vendor/cranelift-codegen/src/dominator_tree.rs:161`). A parameter that is
   never reassigned resolves, through single-predecessor blocks, to its entry
   value, so every block of the chain pays a walk proportional to its depth.
   Measured: three of four stack samples at *n* = 16,000 were in
   `Verifier::run` (gdb, no frame below it resolved). The idom-walk mechanism
   above is from reading the vendored source, not confirmed by a profile.

## Bound today

JIR charges lowered MIR blocks against `max_blocks` (hard cap 4096 per
module), so an admitted module compiles in about 0.4 s
(`modules_at_the_hard_caps_compile_in_bounded_time`). Source-fed code has no
such cap.

## Fix option

Answer dominance with the pre-order interval (`DominatorTreePreorder`, O(1),
already in the same file) in the verifier. That is a change to vendored
Cranelift, so it needs an owner decision. Do not skip verification instead.
