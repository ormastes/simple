# A surface rebuilt from a TLDR summary lists its functions in a different order than the source surface

**Status:** CLOSED (P3) — fixed 2026-12-25 via Option 1 (`decls|` source-order section row in `tldr_summary_v1.spl` + `module_tldr_sections_v1.spl` and ordered stub reconstruction in `module_surface_from_tldr_v1.spl`).
**Date:** 2026-12-24 (closed 2026-12-25)

## What fails

`test/01_unit/compiler/driver/module_surface_from_tldr_spec.spl`, example "treats cfg-attributed
declarations exactly like the source surface" (line 201):

```
expected [helper, scale] to equal [scale, helper]
SPEC FILE VERDICT: ... outcome=ERROR declared>=21 executed=21 passed=20 failed=1
```

The left list is `callable_names` of the surface built from the TLDR summary, the right one that of
the surface built from the source. The source declares `scale` before `helper`.

Ran on release/1.0.0 (26d994b71cc) with the seed built from 03346e3afad, and with the seed of
2026-12-11: same failure on both.

## Cause

The two routes order the functions of a module differently, and each does so on purpose.

| route | where | order |
|---|---|---|
| source | `module_surface_declarations.spl:827`, `for name in module_local.functions.keys()` | the parser's function Dict, which keeps insertion order: source order |
| TLDR | `tldr_summary_v1.spl:427`, `out.sorted()`; the stub builder in `module_surface_from_tldr_v1.spl` emits the `decl|` rows in row order | rows sorted as text, so functions come out by name |

So the order does come from walking a Dict on the source side, but that walk is deterministic
(insertion order), not hash order. The TLDR side sorts.

## Which side changed

None in the visible history. The spec example, the `out.sorted()` of the producer, the stub builder's
row walk and the `functions.keys()` walk are all already present in `7a26d97c111` ("squash: history
before 2026-12-18"), and none of the later commits on these files (`bce5d6ca2e7`, `55722e6d874`,
`7b81a580660`, `9819da3af8f`, `05be26c22c9`) touches the order. By reading, the example has been red
since the squash at the latest; the commit that made it red lies before the squash and cannot be
named from this repository. Not run at `7a26d97c111`.

An earlier change did restore source order for impl blocks only (the `impls|` row and
`_tldr_impls_source_order_v1`); functions, types, traits and constants were left sorted.

## Does a digest depend on it

Not the surface digest. `module_surface_canonical_digest_v1` is the equality rule between a surface
from a summary and one from the source, and its semantic projection sorts the names first
(`module_surface_semantic_projection.spl:717`, `_surface_sorted(module.functions.keys())`, likewise
classes, structs, enums, traits). The neighbouring example that compares the two digests passes. So
the same module does not get two surface digests from this, and no needless rebuild or cache miss was
found. That is why this is P3.

What does follow the order: `callable_values` and the positions into it, the declaration authority
index, and the order in which an importer registers the imported functions, hence the symbol ids it
hands out. A unit lowered with `SIMPLE_TLDR_IMPORTS=1` can therefore number imported symbols
differently from one lowered from source. Whether any cache key or emitted artifact hashes those ids
was not checked.

One walk in the projection is not sorted: impl methods, `for method_name in impl_.methods.keys()`
(`module_surface_semantic_projection.spl:661`). Not examined further.

## Options, none applied

1. Give the summary a source-order row for functions (as `impls|` does for impl blocks) and emit the
   stub in that order. A format change: producer, stub builder and the TLDRP1 pack.
2. Sort `callable_names` on the source route. It lies in `20.hir` and changes the registration order
   of every source-built surface.
3. Compare the name lists as sets in the example, since the design's equality rule is the digest.
   That changes a test expectation and needs the owner's word.
