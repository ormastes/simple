# SMF wire relocation 4 (`GotRel32`) is applied with S = symbol address in both live loaders

**Date:** 2026-09-18
**Found by:** Fable, while writing the linker design
(`doc/05_design/compiler/linker/mold_mdsocpp_linker_design.md` §4).
**Status** Fixed and verified on 2026-12-13. See the Stage 2 results below.

## Symptom (static analysis)

- **Where wire 4 comes from:** `80.driver/smf_elf_parser.spl:246` maps LLVM
  `R_X86_64_GOTPCREL` to SMF wire type 4 (`GotRel32`).
- **What that relocation means:** a GOTPCREL site holds the PC-relative offset of a
  GOT slot that contains the symbol's address. The instruction then **loads** through
  that slot (`mov sym@GOTPCREL(%rip), %reg`).
- **What the loaders do:** both live loaders (`99.loader/module_loader_compat.spl`,
  relocation types 1–5 at `:1324-1370`, and `os/smf/smf_dynlib.spl:759`) compute S as
  the symbol address itself.
- **Consequence:** without a GOT slot, the instruction loads the first 8 bytes of the
  symbol instead of its address.
- **Formula comment:** the header comment in `gpu_smf/smf_reloc_formulas.spl` claims
  the caller passes the GOT-entry address. No caller does.

## Fix direction

Either:
- make the SMF emitter relax GOTPCREL to PCREL for local definitions, rewriting
  `mov` into `lea` as lld does; or
- make the loader synthesize a per-module GOT.

Pin whichever rule is chosen with a golden in the relocation-oracle spec (linker plan,
lane A4a).


---

## Lane disposition 2026-11-13 (p3-misc-b)

latent defect, no reproducer run; rule choice needs the linker-plan owner with a golden. Left as recorded.
---

## Disposition 2026-12-11 (lane sub4-smf-bugs, branch work/sub4-smf-bugs-20261211)

**Status: fix-implemented-verification-pending** — the named defect (wire 4
applied with S = the symbol's own address) is no longer present in any live
loader; this lane adds the missing dynlib pin.

Re-read at release/1.0.0 tip `9a02d81c797`:

- `99.loader/module_loader_compat.spl` and `99.loader/loader/object_mapper.spl`
  synthesize a per-module GOT (one 8-byte RW slot per distinct wire-4 target)
  and pass the slot address as S (lane A4b). Pinned by
  `test/01_unit/compiler/loader/loader_reloc_wire4_spec.spl`: 5/5 pass.
- `os/smf/smf_dynlib.spl` `smf_dynlib_apply_relocation` refuses wire 4
  (`"GotRel32 requires GOT synthesis ..."`) before any write. This had no spec.
  New pin: `test/01_unit/os/smf/smf_dynlib_gotrel32_pin_spec.spl`.
  Red by mutation (reject removed, wire 4 routed through the 32-bit write path,
  reproducing the old behaviour): `✗ refuses GotRel32 ... called unwrap_err on Ok`,
  1/2. Restored source: 2/2 pass.
- Stale "both live loaders currently pass the symbol's own address" comments
  in `gpu_smf/smf_reloc_formulas.spl` and `smf_reloc_formulas_spec.spl` updated.

**Named residual (not a wrong-value defect):** smf_dynlib cannot *load* a
module with a GOTPCREL site at all. Adding a GOT there would need a new RW
mapping that rides `DYNSMF_MAPPER` rollback, receipts (`mapped_count`) and
close, and stays within rel32 range of the code segment. Not done here; it
fails closed today.

Evidence binary /home/yoon/dev/simple/bin/local/simple (55214880 bytes, mtime 2026-12-07 14:41:41, --version: Rust bootstrap seed warning banner).

## Stage 2 verification on 2026-12-13

On Linux aarch64 the self-hosted Stage 2 compiler built from the private
integration commit `950aebdc22d` ran both specs with runner `8ae6fa5f8144`.
The compiler SHA-256 was `e8b12e9455a38bbddb253427d74bf60e52e0ea1ede0751ee555c47a0a63ddd65`.

- Both dynlib cases passed. Wire 4 left the site unchanged and the Rel32
  control wrote the expected bytes.
- Two of five wire-4 cases passed before the cleanup fix. All five passed
  on `99e3165dbd3` (PR #16610), including unmap, replacement and reload.
  The ledger and mailbox now receive their capacities during construction.

This closes the incorrect relocation value defect. Dynlib still rejects
GOTPCREL images. The full compiler matrix was deferred for this build.
