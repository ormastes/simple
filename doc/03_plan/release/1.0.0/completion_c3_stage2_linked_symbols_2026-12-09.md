# C3 — Stage 2 linked-symbol and runtime object evidence

**Scope:** actual x86_64 Linux ELF from the sixth bounded bootstrap attempt,
frozen source `d6e1edd777d2dba6f9c88d1170b7b8fcaa72ab3e`. The producer
linked 1,748 modules, zero failures; compiler/runtime sanity passed. It is
an admitted Phase 2 compiler, not an installed SDK or a completed release
qualification. Binary SHA-256
`11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`.

The [retained SDN census](completion_c3_stage2_linked_symbols_2026-12-09.sdn)
joins the actual ELF symbol table, the pinned historical runtime API
registry, owned runtime C source paths, and candidate members of the
retained runtime-authority archive
`libsimple_native_all.a` (SHA-256
`0c7bb011ebab2f90b921e85786baec7edad8ebdf970a565dd37fd569f7d31c19`).
This archive is the retained runtime capsule, not a complete record of
the Phase 2 linker's inputs.

| Population | Observed |
|---|---:|
| Defined ELF symbol rows | 209,754 |
| Code-symbol rows (T/t/W/w) | 164,916 |
| Distinct defined `rt_` names | 2,415 |
| Code / non-code among those names | 2,330 / 85 |
| `rt_` names present / absent in pinned registry | 1,862 / 553 |
| Actual `rt` symbol rows in the registry | 4,203 |
| Owned runtime C source files (excludes vendor and test trees) | 159 |
| ELF global code ↔ candidate archive-member symbol joins | 290 |
| Candidate source paths | 28 |
| Candidate joins with equal symbol extent | 288 |

The registry's generated header says 4,189, but the pinned symbol table
contains 4,203 distinct `rt` rows. Use the actual rows, not the comment.
A historical group, lane, backing or class is a lookup, not proof of
current provider or call ownership. Defined symbols can be unused; a
name absent in this ELF can still be used on another profile/host.

## Object-content discrimination

For each global code-name join, match the ELF symbol address/size to a
unique archive member and its symbol extent. Compare actual bytes in the
executable code sections. When bytes differ, exclude only known-width
x86_64 relocation fields located within the archive function extent, and
compare every remaining byte. Keep both original and unmasked SHA-256
digests, counts, and the actual object/source-name candidate. A differing
unmasked byte is not admitted as a match. Relocation targets and addends
are not compared: 23 positive candidates have four or fewer unmasked bytes,
so a masked-byte match alone can be weak evidence. Neither matching nor
differing bytes proves semantic equivalence or a unique link origin without
the link input/relocation record.

| Comparison outcome | All 290 candidates | Non-`rt_` candidates |
|---|---:|---:|
| Exact original code bytes | 33 | 19 |
| Equal outside relocation fields | 216 | 46 |
| Different outside relocation fields | 39 | 2 |
| Size/identity not eligible for comparison | 2 | 0 |
| Total | 290 | 67 |

This finds 65 non-`rt_` candidates with exact bytes or equality outside relocation fields for C migration review
that an `rt_` name-only inventory would miss. The two differing non-`rt_`
candidates remain unresolved, not excluded as dead or foreign. Archive
member basenames are joined to unique tracked C basenames at the pinned
source revision; that association is a candidate, not an object-source
build manifest. An archive member can be unused, duplicate or replaced
by another definition with identical bytes.

GNU `addr2line` returns 65 named file **hints** among the 2,330 `rt_` code
rows in both the rt-only and full-code scans, but no source line. LLVM
`llvm-addr2line` returns no resolved `rt_` source line. The GNU full-code
scan also reports malformed DWARF line-table warnings. No source origin
is admitted on this evidence, including for `runtime_native.c`, which
is present in the owned C source census. Do not count these hints as C
bodies eligible for removal.

## Reproduction and next C3 acceptance

Host audit producers: GNU nm, GNU/LLVM addr2line, ar, a one-time Python
ELF64 little-endian section/symbol/relocation reader (host evidence
collection, not a release runtime dependency). The [host-only replay source](../../../08_tracking/evidence/completion_c3_stage2_symbol_audit_replay_2026-12-09.md) regenerates the retained SDN byte-for-byte. The raw command products
are retained locally under
`/home/yoon/dev/simple-completion-c3-stage2-symbol-map/` with their
SHA-256s in the SDN. The direct inputs were the admitted Phase 2 ELF and
the immutable runtime-authority archive. Commands:
`nm --defined-only -P <ELF>`,
`addr2line -e <ELF>` with the exact hex addresses from the nm rows,
`llvm-addr2line -e <ELF>` with the rt-only addresses,
`nm -A -P --defined-only <archive>`, and
`ar p <archive> <unique-member>` for code-byte comparison.

Next: make the existing resolved-HIR SFFI inventory
(`src/compiler/90.tools/sffi_audit/hir_inventory.spl`) emit caller,
resolved owner and canonical foreign symbol for the exact installed
profile. Preserve the actual linker object/section/relocation map and
source-to-object build manifest, then join those to this census.
Classify each runtime body as pure Simple replacement, true platform
boundary, retained compatibility implementation or unresolved ownership.
A matched ABI/semantic test and a controlled C-vs-Simple benchmark are
still required before removing any C implementation. No runtime body
is removed or qualified by this census.
