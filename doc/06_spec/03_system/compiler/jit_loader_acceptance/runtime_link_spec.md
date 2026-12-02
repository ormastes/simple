# Shared runtime-link private-image acceptance

**Status:** AUTHORED_UNRUN. **Document kind:** AUTHORED_MANUAL, not generated output.

**Requirements:** REQ-05, REQ-06. **Authored scenarios:** 20; source declarations, not executed/native cases.

**Source:** [runtime_link_spec.spl](../../../../../test/03_system/compiler/jit_loader_acceptance/runtime_link_spec.spl).

**Source SHA-256:** `c3dadda16f58b591fdcb23e91b06d3fa73aa1d2f854820dc0a38ac24dd14ff31`.

All expected bytes below are independent literal oracles for `runtime_link_relocate_v1`, not output obtained by calling a second copy of the implementation. No observed byte result is asserted. Canonical docgen is BLOCKED: one RC71 smoke requested 180 seconds, loaded 2,110 files and reached parsing 10 before supervisor termination (196.295 seconds observed including termination). No manual was produced; stub status is UNKNOWN. Local-only receipt: `build/jit-loader-evidence/manual-docgen-smoke-20261202/receipt.sdn` (ignored artifact; not a GitHub link).

The [retained diagnostic receipt](../../../../../doc/09_report/compiler/evidence/jit_loader_acceptance_docgen_2026-12-02.sdn) preserves the actual supervisor result without reclassifying it as generator success.

## Scenarios

### should encode an x86-64 PC-relative binding into independent expected bytes

1. Provide an already resolved target binding and private code bytes.
2. Relocate through the public facade and shared ELF encoder.
3. Read the expected FC 0F 00 00 displacement and preserved source.
   - Expected: base `4096`, symbol `8192`, addend `-4` produce `FC 0F 00 00`; original first byte stays zero.

### should encode an AArch64 call while preserving its opcode

1. Place BL at 4096 and bind its destination at 4104.
2. Inspect the independently expected BL immediate of two instructions.
   - Expected: `02 00 00 94`; caller image remains unchanged.

### should encode ARM32 absolute data using target byte order

1. Bind a 32-bit ARM absolute field to address 0x12345678.
2. Read little-endian 78 56 34 12 from the returned private image.
   - Expected: exactly `78 56 34 12`.

### should accept an empty private image without fabricating code

1. Submit an explicit target with zero bytes and zero relocations.
2. Observe an empty successful result rather than native-entry evidence.
   - Expected: successful image with zero bytes.

### should preserve all bytes when an ELF NONE marker is at image end

1. Place a zero-width NONE relocation after the last byte.
2. Verify neither the marker nor streaming changes the image length.
   - Expected: original bytes `07 08 09` and length three.

### should retain original place addresses across separate nonzero patch offsets

1. Prepare PC32 at offset four and ABS32 at offset ten with gaps.
2. Read independent displacements, untouched gaps and untouched tail.
   - Expected complete image: `07 08 09 0A F8 0F 00 00 63 58 78 56 34 12 4D 42`; original fields at offsets four and ten remain zero.

### should reject an unknown later relocation without partially changing caller bytes

1. Place a valid first field before a deliberately unknown relocation.
2. Require whole-transaction refusal and inspect the original fields.
   - Expected: error containing `unsupported context-free`; caller fields stay zero, including the earlier otherwise-valid patch.

### should reject overlapping patch ranges before output construction

1. Request two four-byte patches whose extents overlap.
2. Require an overlap diagnostic and preserve the source image.
   - Expected: error containing `overlap`; caller bytes unchanged.

### should reject a field that extends beyond the private image

1. Place a four-byte patch at offset two in a four-byte image.
2. Require a range diagnostic instead of a truncated write.
   - Expected: error containing `outside image`; original byte at offset two remains `3`.

### should reject context-dependent GOT bindings without a graph contract

1. Submit GOTPCREL as if a raw symbol address were sufficient.
2. Require explicit unsupported semantics instead of guessing a GOT entry.
   - Expected: `unsupported context-free` refusal.

### should preserve the largest unsigned RV32 address in a four-byte field

1. Bind an RV32 absolute field to 0xFFFFFFFF.
2. Observe all four address bytes without sign loss or truncation.
   - Expected: `FF FF FF FF`.

### should preserve an RV64 address beyond the 32-bit range

1. Bind an eight-byte RV64 field to 0x100000000.
2. Observe the fifth byte rather than a wrapped zero address.
   - Expected: `00 00 00 00 01 00 00 00`.

### should preserve the largest address in the facade signed-i64 domain

1. Bind an x86-64 absolute field to 0x7FFFFFFFFFFFFFFF.
2. Read the complete eight-byte value in the supported address domain.
   - Expected: `FF FF FF FF FF FF FF 7F`.

### should admit a 32-bit image ending exactly at the address-space boundary

1. Place four ARM bytes at addresses 0xFFFFFFFC through 0xFFFFFFFF.
2. Require the final valid extent and independently expected 34 12 bytes.
   - Expected: successful `34 12 00 00` image for value `4660`.

### should encode the exact negative PC32 displacement boundary

1. Place the field at 0x80000000 and bind its destination to zero.
2. Observe two-complement 00 00 00 80 at the signed lower bound.
   - Expected: `00 00 00 80`.

### should encode the exact positive PC32 displacement boundary

1. Bind a destination exactly 0x7FFFFFFF bytes after the field.
2. Observe FF FF FF 7F without rejecting the inclusive boundary.
   - Expected: `FF FF FF 7F`.

### should reject 32-bit address and field overflow across both data models

1. Submit a 33-bit target address to an RV32 image.
   - Expected: error containing `target address range`.
2. Submit the same value to a 32-bit field in an otherwise RV64 image.
   - Expected: error containing `unsigned 32-bit field`.

### should reject a mismatched target width and a changed ABI identity

1. Declare an RV32 image with a 64-bit address-width projection.
   - Expected: error containing `architecture/address-width`.
2. Request a different ABI for an otherwise matching x86-64 image.
   - Expected: error containing `differs from requested target` when GNU is replaced by musl.

### should reject 64-bit evaluator overflow before changing any input

1. Request an absolute address one above the signed-i64 maximum.
2. Require refusal and inspect the caller's unchanged field.
   - Expected: error containing `symbol/addend overflow`; original first/last bytes remain zero.

### should reject a 32-bit image whose final byte exceeds target address space

1. Place a four-byte image one byte beyond the last valid starting point.
2. Require extent refusal without interpreting the host pointer width.
   - Expected: error containing `extent exceeds target address range` and original last byte `4`; no partially relocated image is admitted.

<details>
<summary>Fixture mechanics and qualification boundary</summary>

Targets explicitly carry Linux/GNU/ELF/little-endian identity and independent 32/64-bit widths. Relocation provenance identifies the fixture section. Byte-check helpers require success, exact image length and each literal expected byte; error-check helpers require an error and the specified diagnostic. Neither helper treats an unexpected result variant as success.

These are private-image relocation transactions. They do not parse arbitrary real object files, resolve complete module closure, allocate/seal executable memory, execute any CPU/OS ABI, publish code, validate stack/unwind metadata or measure performance. RV32/ARM32 bytes are not native target-support evidence. Full JIT/loader shared-link integration and file/runtime parity remain separate gates.

</details>
