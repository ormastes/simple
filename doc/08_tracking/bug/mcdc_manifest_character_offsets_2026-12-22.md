# MC/DC manifest used character offsets while probes used byte offsets

Status: fixed in source; not yet proven with a rebuilt compiler.

## Symptom

`fat32_chain_walk_spec` passes 11 of 11 natively but reports 0 of 812
conditions covered. Its evaluations carried IDs that the manifest does not list.

## Cause

A decision ID is a hash of the source path and the decision's start offset. The
manifest (`ast_coverage_inventory.spl`) hashed the raw span-pool offset, which
counts characters. The bridge converts spans to UTF-8 bytes before MIR derives
the probe ID. The two agree only until the first non-ASCII character in a file.
Every later decision gets a probe ID that the manifest does not list, so its
evaluations are lost and the condition is reported as uncovered.

448 of the 611 FAT32 decisions were affected. In the kept allocation spec
binary, 15 of the 77 `allocation_and_write.spl` manifest IDs were present as
constants, against 76 when the IDs were recomputed from byte offsets.

## Fix

The manifest converts the offset to bytes before hashing. An offset beyond the
live source is kept as it is, because an AST built without source would
otherwise give separate decisions the same ID.

## Evidence

- `flat_ast_child_ownership_spec.spl`: the new non-ASCII case fails before the
  fix and passes after it (9 of 9), on the seed interpreter.
- `coverage_inventory_global_defaults.spl` passes on the seed interpreter.
- Same spec binaries, with the manifest IDs rewritten to byte offsets by a local
  script and a larger recorder: `fat32_chain_walk_spec` goes from 0 to 5 of 812,
  `fat32_alloc_spec` from 16 to 49 and `fat32_atomic_replace_recovery_spec` from
  42 to 46. This is diagnostic; it is
  not output of the fixed compiler.

## Remaining

Rebuild the compiler and repeat a native MC/DC run on a file with non-ASCII
text. MC/DC figures recorded before this fix are too low for such files.

Related gaps found in review, all older than this fix:

- A frontend cache hit does not record the manifest (`module_assembly.spl`), so
  an MC/DC build with a warm cache may omit unchanged files. Found by reading;
  not reproduced.
- A match guard gets a manifest row but no probe, so it can never be covered.
- A `loop:` condition has no source position. It emits a probe that has no
  manifest row.
