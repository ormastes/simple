# SimpleOS image SPM payload admission

**Requirement** `REQ-SIMPLEOS-SPM-001`

The disk image builder accepts an optional `SIMPLEOS_SPM_BINARY` for the
x86-64 filesystem-execution profile. Supply a guest-native ELF and its adjacent
`.build_stamp`. The stamp binds the binary digest, target
`x86_64-unknown-simpleos`, the `src/app/spm/main.spl` entry closure, backend
and admitted compiler. The image exposes the binary at `/usr/bin/spm`.

1. Run the [SPipe specification](../../../../test/03_system/os/simpleos_image_spm_admission_spec.spl).
2. Require the disk assembler self-test to reject both a compiler entry
   presented as SPM and an SPM fixture presented for a different architecture.
   The first refusal must identify the entry in its diagnostic.
3. Build the native FAT32 writer on the host. Write two x86-64 fixtures with
   and without SPM. Read the FAT32 directory and cluster chain independently,
   compare `/usr/bin/spm` byte for byte, and reject a directory supplied in
   place of a regular SPM file. The fixture needs Python 3 and a host C compiler.

The fixtures verify host-side admission. Boot the exact final x86-64 image to
qualify shell launch, offline package installation, network acquisition and
post-reboot availability with the real SPM payload.
