# Checked Native Pilot, Masked u32 SIMD Legalization, and GPU Odd+1 Kernel Specification

- **Source Spec:** [checked_native_simd_and_gpu_kernel_spec.spl](../../../../test/02_integration/compiler/backend/checked_native_simd_and_gpu_kernel_spec.spl)
- **Source Hash (SHA-256):** `5c1473cd363ab18a2523042c3e21d493148f428c7f988a89361c85ddfcd17d36`
- **Status:** Active

## Purpose & Audience

This manual documents Track 3 lowering contracts (`CG17` parallel edge-move cycles, `CG18` x86-64 SysV ABI with hidden `sret` and 8 arguments), post-regalloc machine IR verification (`CG04`), two-stage origin-to-PC range maps (`CG07`, `CG08`, `CG19`, `CG20`), masked `u32` SIMD legalization across 4 ISAs (`CG10`, `CG11`, `CG21`), and the worked `u32` odd+1 GPU kernel and staged lease lifecycle (`CG12`, `CG13`, `CG22`, `CG23`).

## Scope & Preconditions

- Modules covered: `src/compiler/70.backend/backend/native/checked_native_pilot_v1.spl`, `src/lib/common/rt_base/codegen_contracts_v1.spl`.
- Preconditions: `encode_module` unprepared path remains byte-identical; no new synchronous file I/O in `src/compiler/**`.

## Primary Workflow

1. Break parallel edge-move cycles into acyclic sequences using `resolve_parallel_edge_moves_v1` and verify equivalence against simultaneous assignment with `simulate_parallel_moves_v1`.
2. Classify SysV x86-64 call arguments via `classify_x86_64_sysv_args_v1` (placing hidden `sret` in `rdi` when `return_bytes > 16` and aligning outgoing stack arguments to 16 bytes).
3. Validate post-regalloc x86-64 `MachFunction`s with `verify_mach_function_post_regalloc_v1`, encode with `encode_x86_64_with_origin_map_v1`, and resolve runtime PCs through `resolve_native_pc_v1`.
4. Legalize masked `u32` SIMD operations with `execute_masked_u32_simd_oracle_v1` and evaluate the `u32` odd+1 GPU kernel and staged lease pin with `execute_gpu_odd_inc_u32_kernel_v1` and `gpu_submit_cancel_and_complete_v1`.

## Scenarios

- Step 1: Resolve and simulate a 2-register swap and 3-register cycle across `0..8` iterations, and classify 8-argument SysV calls with `return_bytes=32` (`hidden_sret_ptr` in `rdi`, args shifted across `rsi..r9`, 3 stack slots = 32 aligned bytes) vs `return_bytes=8`.
- Step 2: Run `verify_mach_function_post_regalloc_v1` on a valid function, a virtual-register leak, a `CMP`..`ADD`..`JE` flag clobber, and an unspilled `RCX` live across `CALL`; verify `encode_x86_64_with_origin_map_v1` is byte-identical to `encode_module` and resolve two ASLR instances, two inlined call sites, exact exclusive end (`unmapped_end_exclusive`), retired mappings, and unknown modules.
- Step 3: Run `execute_masked_u32_simd_oracle_v1` across lengths `0, 1, V-1, V, V+1, 2V+3` for `X86Avx2`, `ArmNeon`, `ArmSve`, and `RiscvV`, verifying protected-page avoidance on inactive tail lanes, earliest active invalid lane reporting, visible prefix store preservation, and RVV `vl`/`vtype` restoration.
- Step 4: Execute the 5-element wraparound fixture `[0, 1, 4294967295, 4, 5]` -> `[99, 2, 0, 99, 6]` and 131,073-element kernel (`513` groups @ 256, `h2d_bytes=1048584`, `d2h_bytes=524292` cold vs `0` resident), reject divergent barriers / unsupported address spaces / mismatched lengths pre-enqueue, and verify `gpu_submit_cancel_and_complete_v1` prevents stale publication after cancel/reuse and resolves duplicate completions once.

## Verification & Expected Outcomes

Cycle resolution preserves simultaneous-assignment semantics across all iteration counts; post-regalloc verification accepts valid functions and rejects virtual-reg, flag-clobber, and caller-saved-across-call defects; two-stage PC resolution respects half-open `[start, end)` bounds and ASLR/retirement state; SIMD masked tails never touch protected pages; GPU odd+1 and lease pinning preserve wraparound, transfer accounting, and generation safety.

## Evidence & Provenance

```text
sysv_sret=hidden_sret_ptr:rdi|arg0=rsi|stk=32
unprepared_trace_off_byte_identical=true
gpu_131073: wg=513|h2d=1048584|d2h=524292|resident_xfer=0
lease_cancel_pub=false|dup_completion_count=1
```

## Requirements Traceability

- `REQ-CG-004` · `REQ-CG-007` · `REQ-CG-008` · `REQ-CG-010` · `REQ-CG-011` · `REQ-CG-012` · `REQ-CG-013` · `REQ-CG-017` · `REQ-CG-018` · `REQ-CG-019` · `REQ-CG-020` · `REQ-CG-021` · `REQ-CG-022` · `REQ-CG-023`

## Unsupported Modes & Limitations

- Oracles validate lowering, ABI classification, post-regalloc machine IR, PC range maps, SIMD masking semantics, and GPU transfer/lease state deterministically in-process; physical GPU hardware launches require an admitted device driver plugin.

## Troubleshooting & Recovery

- On `flag-clobbering instruction between CMP/TEST and conditional jump`, ensure ALU instructions do not separate `CMP`/`TEST` and `Jcc`.
- On `unspilled caller-saved register live across CALL`, move the live value into a callee-saved register (`RBX`, `R12`..`R15`) or spill to stack around the call.

## Generation History

- Generated and verified against SHA-256 `5c1473cd363ab18a2523042c3e21d493148f428c7f988a89361c85ddfcd17d36` on 2026-12-11.
