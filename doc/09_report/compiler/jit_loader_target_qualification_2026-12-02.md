# JIT/loader target qualification inventory

Source baseline: `12c4576dea8a47c3d1675e5d2bc4f9764d57f4ad` on
`release/1.0.0`. Scope: REQ-06/REQ-07 and sections 14–15 of the
[combined architecture](../../04_architecture/compiler/optimization/simple_jit_loader_shared_linker_optimization_2026-12-01.md).

Status: **TEST_BLOCKED**; draft structural checks and inventory, not native
qualification. No build, CI dispatch, installation, benchmark, commit or push
was performed by this lane. Root's bounded RC71 source diagnostic of the
earlier draft reached `describe` after HIR at 36.4 seconds, produced no
assertion receipt and reported a failed snippet. The supervisor stopped it at
2,478,964,736 RSS bytes, exceeding its 2 GiB guard. This establishes no passing
scenario. Raw evidence remains under the main lane's
`build/jit-loader-evidence/parallel-validation/execution-qualification-1.*`.
The corrected draft below has not been rerun. The native-build cap remains.

## Changes

`src/compiler/00.common/execution_qualification_v1.spl` consumes the existing
`MirTargetContext` and backend V2 attestation owner without modifying either.
Each observation names its stage, state, provenance, exact output artifact
digest, input artifact digest for linking, receipt reference, program-output
digest and actual-entry count. Its enclosing scope
retains provider identity/version/build, MIR ABI, source revision, product
profile, workload scope, runtime ABI, CPU/features and explicit data layout.

The checker separates declaration, emission, linking, ABI execution, Fast,
Optimized, OSR and performance. The artifact-chain-only diagnostic relates an
emitted object O to a linked output image I through the link's explicit input
digest. Execution references I, not O; the two digests normally differ.
ABI and tier observations refer to the same linked image, while different
tier artifacts may have different complete chains.
ABI and tier observations must have matching native, remote-native or
emulated provenance; emulated execution cannot carry native entries or
qualify the native-performance category. Provider target/CPU/features must
match the existing attestation. Explicit passed targets must agree with the
existing target-context parser; unsupported target representations remain
unqualified. Object format, address width and endianness are caller labels,
never derived from the running host. No authoritative data-layout adapter is
installed in this slice. The full-row diagnostic therefore returns
`qualification_layout_validation_unavailable` for every otherwise consistent
passed nondeclaration observation. Inconsistent x86-64 Linux width/endian/
format labels cannot yield an empty full-row diagnostic. A caller-provided
layout-reference string or Boolean cannot override that refusal.

An empty diagnostic means consistency only. The checker does not read or
authenticate referenced receipts, witness a code address, prove a checksum,
measure a benchmark, or admit executable code. A caller-supplied digest,
counter or provider descriptor is not transformed into trusted evidence.
There is no production dispatch or default-selection cutover in this slice.

`config/compiler/jit_loader_qualification_matrix_v1.sdn` inventories 11 CPU
families, 18 OS/profile combinations and 26 initial requested tuples.
Every scope row is Unknown. It includes additional CPU variants as requested
work, not as claims of registered target support. Runner observations are
explicitly Not Qualified; prior interpreter, object-only, observer and
QEMU-functional evidence does not qualify native JIT performance.

The bounded inventory lint uses the canonical SDN parser, verifies the
inventory-only schema/stage vocabulary and refuses support/done states or
admitted-receipt entries. It does not parse an external execution receipt
into a trusted observation or add a second target admission authority.

## Authored verification and remaining gates

`test/01_unit/compiler/backend/execution_qualification_v1_spec.spl` contains
seven authored scenarios and 29 assertions. Synthetic observations test
distinct object/image digests, input/output substitution, missing evidence,
V2 Unknown, provider/CPU/feature mismatch,
emulated/native separation, tier/OSR prerequisites, comparison identity and
layout rejection. The final scenario reads the real SDN inventory, then
forges state/receipt claims to exercise refusal. These corrected scenarios
have not been executed; the earlier diagnostic completed no assertions.

Whitespace checks of the original implementation/config/spec files reported
no whitespace errors. This is not syntax checking or test evidence. A generated
SSpec manual, source-aligned runtime tests, affected core/MCP checks,
independent review, authenticated receipts and real target execution remain
required before a qualification or merge-ready claim. No Bun/HotSpot timing
or universal CPU/OS support claim is made.
