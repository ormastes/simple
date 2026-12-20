# Runtime relocation facade: first implementation slice

Status: source-authored, unexecuted. Owner: runtime-link lane 7; integration
and merge owner: root. Final reviewer: Astra. Sidecars: N/A.

`std.common.linker.runtime_image_v1` defines a transient, explicitly placed and
resolved byte image. Its neutral target projection preserves the MIR context's
architecture, OS, ABI, subarchitecture and CPU tier plus explicitly supplied
object format, endianness and address width. It imports no compiler module.
It does not assign new meanings to the frozen `LinkTargetV1` numeric fields.

`compiler.backend.linker.runtime_link.runtime_link_target_from_mir_v1` projects
the existing compiler target owner. Shape/encoder checks are not backend,
ABI, memory-service or execution qualification. The existing capability
attestation remains authoritative for those facts.

`runtime_link_relocate_v1` requires exact target identity, validates each edge
before allocating a separate byte copy, and delegates value calculation and
encoding to `reloc_engine`. It rejects invalid bytes, target-width truncation,
out-of-image or overlapping/unordered patches, absent provenance, unsafe i64
arithmetic and encoder failures. All address values are target addresses; no
host pointer is formed. The shared evaluator's signed-i64 address domain means
the unsigned upper half of the 64-bit address space is explicitly unsupported.
Absolute relocation values represent nonnegative target addresses in this
projection. Static-encoder-valid negative ABS data constants, such as
`R_X86_64_32S` with `S=0,A=-1`, are deliberately rejected. This narrower runtime
contract does not change the static encoder's signed-data semantics.

After complete validation, the facade streams unchanged gaps/tail once and
passes only each field's bounded byte window to the existing patch encoder.
The window uses local offset zero and the original absolute place `P`. Each
admitted field is at most eight bytes, so source-level output construction
copies O(image bytes + relocation count), rather than rebuilding the whole
image for every edge. This is an algorithmic bound, not measured performance.

The admitted subset is context-free little-endian ELF relocation encoding:
x86-64 direct absolute/PC-relative data, ARM32 direct data, AArch64 direct
data/branches, and RV32/RV64 direct absolute data. Context-dependent GOT/TLS,
PLT resolution, paired RISC-V edges, relaxation and veneers remain with the
existing graph/link owners and are rejected by this slice. No file parser,
relocation formula or executable-memory mapper is duplicated.

This is a relocation transaction, not a complete runtime linker. A producer
must resolve imports and layout through existing owners before constructing
the transient projection. A successful result is only private relocated bytes.
It does not seal executable pages, publish entries, retain generations or
qualify a CPU/OS. Publication contracts should be introduced with a real loader
consumer rather than an unused second lifetime interface.

The eight scenarios in
`test/01_unit/compiler/backend/linker/runtime_link_spec.spl` cover exact target
projection, file/runtime encoder parity with known output, input preservation,
transaction rejection, unsupported context-dependent encodings, 32-bit bounds,
AArch64 branch alignment and arithmetic/malformed-byte controls. Multi-offset
parity checks preserve original place arithmetic, gaps and caller bytes. They have not
run. Native builds remain at the prior six-attempt cap. No performance gain,
native linking/execution, generated-manual acceptance or release PASS is claimed.
