# Provisional classic AMD64 COFF capsule writer

Status: source implementation and checker fixtures only; qualified execution,
native MSVC/GNU final-link execution, and production admission are UNRUN.
This does not complete Phase 4 Windows acceptance.

The selected Phase 4 contract requires real relocatable objects, true private
STATIC definitions, retained public manifest externals, and unchanged strict
public/private/startup gates. `CoffCapsuleObjectV1(origin, bytes)` and
`coff_capsule_merge_v1(objects, public_symbols)` are the isolated boundary.
The existing parser supplies bounded semantic validation; frozen logical input
bytes preserve raw symbol slots, auxiliary records and string-table bytes.
No process, pointer, archive selection or PE image emission lives here.

The writer appends sections without combining their contributions, assigns
section and all-symbol-slot bases, concatenates raw string-table payloads and
adjusts both forms of long-name offsets. It resolves external references across
objects before privatization, rewrites relocation indices to definitions,
remaps symbol section numbers and function-auxiliary primary indices, and emits
a fresh classic COFF header and tables. Raw relocation addends remain untouched.
Resolved declarations are omitted and their original slots map to definitions,
so they cannot leak private externals. Duplicate strong definitions fail; object-local duplicate names do
not participate in external resolution. Public names must have definitions.

COMDAT selection handles NODUPLICATES, ANY, SAME_SIZE, EXACT_MATCH, ASSOCIATIVE,
LARGEST and NEWEST using source timestamps. Object-local COMDAT leaders remain
independent. Complete associative-parent chain traversal rejects invalid
parents and cycles and handles child-before-parent order. Losing contributions
and their symbol groups are omitted; external references map to retained
definitions. Live references into discarded object-local symbols fail closed.
The output clears COMDAT flags and obsolete section-auxiliary association and
selection bytes because selection is complete. EXACT_MATCH compares bytes and
relocation target semantics; local-relocation equivalence remains unsupported
and fails explicitly. Strong definitions override weak names before fallback;
available fallback definitions resolve weak references. Unresolved weak records
preserve their policy and receive remapped fallback indices. Archive closure
must already have honored library-search policies before calling this writer.

Unsupported semantics fail explicitly: bigobj, common allocation, chained or
cyclic weak aliases, EXACT_MATCH local relocations, relocation overflow, linker
unknown directives/removal sections, legacy line tables, and unknown auxiliary layouts.
`.llvm_addrsig` is retained with decoded/re-encoded ULEB primary-symbol indices;
removed contribution identities disappear and external aliases follow their
surviving definitions. Its raw section length and section auxiliary length are
updated. Truncated/overflowing ULEB or auxiliary-slot targets fail. Other unknown
`.llvm*` sections, `.sxdata`, `.gfids$*`, `.giats$*`, `.gljmp$*`, `.gehcont$*`
remain rejected; copying stale indices or dropping identity is incorrect.

The actual emitted runtime archive has 252 `.llvmbc`/`.llvmcmd` pairs with flags
`0xc0100800`, and 31 `.llvm_addrsig` sections with flags `0x100800`. LLVM bitcode
and command sidecars are removed only as non-COMDAT `LNK_REMOVE` sections without
relocations or external definitions. Native COFF remains authoritative, and no
embedded alternate IR definitions survive privatization. Live native references
to removed local symbols still fail. Known `.drectve` `EXCLUDE-SYMBOLS` controls
are discharged only after proving every excluded name has an input definition
and conflicts with no public manifest name: retained definitions become actual
STATIC symbols. Unknown directives fail rather than being silently ignored.
Metadata support must be tested using normal Clang output; `-fno-addrsig` cannot
establish the normal producer's acceptance.
The real runtime archive remains unqualified; source support is not native
acceptance. File auxiliaries remain opaque; function auxiliaries reject line
pointers and remap tag/next indices only to primary records. Unsupported AMD64
relocation types and auxiliary-slot relocation targets fail.

Unit specs use synthetic bytes solely as checker fixtures. Native C fixtures
must be compiled with the qualified producer, merged with only
`capsule_public_entry` public, inspected for exact external/STATIC inventory,
then linked and executed separately with GNU and MSVC consumers; expected exit
is zero and computed value is 26. Synthetic specs additionally cover ANY COMDAT
with associative children, conflicting EXACT_MATCH, association cycles,
weak/strong override, unresolved weak aux remapping, long names and malformed
inputs. Native COMDAT/weak and aux-index execution remains required before
claiming full acceptance. No dispatch integration or admission-gate changes are permitted
until those assertions pass against the real selected archive closure.

Architecture is a backend-local transform, not a new sibling dependency.
Sidecars: N/A. Merge owner and final reviewer: root Phase 4 agent. Required
qualification includes bounded native build, actual runtime execution, public
inventory, both final linkers, startup restrictions and producer provenance.
The diagnostic entrypoint `scripts/check/fixtures/coff_capsule_native_probe.spl`
accepts repeated `--input`/`--public` and a fresh `--output` path. It writes a
real object and a bounded SDN observation marked `admitted: false`; it does not
weaken or participate in production dispatch.
