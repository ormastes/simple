# Accepted JIT/loader optimization program

On 2026-12-01 the user supplied and selected the complete combined design and
requested implementation with Astra and SPipe, landing on `release/1.0.0`.
The [saved original and Astra appendix](../../04_architecture/compiler/optimization/simple_jit_loader_shared_linker_optimization_2026-12-01.md)
retain REQ-01 through REQ-14 and the complete CPU/OS qualification scope.
Those targets remain requirements, not a declaration of current support.

This first slice addresses REQ-04 and REQ-05 through JIT fact construction and
loader relocation lookup, preserving REQ-09/REQ-14 admission and behavior.
Acceptance requires exact fact order/reasons, ownership, bucket order,
width/overflow errors and fallback behavior. No provider, native tier,
ABI or OS qualification is introduced by these pure helper changes.

Performance acceptance requires identical producer/workload identities,
p50/p95 and peak/steady RSS. Complexity and allocation-path inspection are
separate from measured runtime gains. Missing measurements are not PASS.
