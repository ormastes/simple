# Direct projection costs about 2.8x on pages with misnested formatting tags

- **Status:** open
- **Found:** 2026-12-20 (lane work/browser-dcl-projection-adoption-20261220)
- **Area:** `src/lib/gc_async_mut/gpu/browser_engine/html_tree_builder.spl`
  (`html_tree_builder_direct_projection`, `_direct_projection_from_canonical`)

## What changed

The fix for `html_direct_projection_lacks_adoption_agency_2026-12-19.md`
keeps `_DirectHtmlArena` for well-nested markup and rebuilds the projection
from the canonical builder (`_build_from_tokens`, which owns the adoption
agency algorithm) once a token needs the list of active formatting elements.
The tokens are reused; the arena's partial tree is discarded.

## Measurement

Seed `simple-local-20261205-lazyjit-beta.exe`, 400 repeated rows (6008 nodes),
6 runs per path, machine shared with other spec runs:

| fixture | direct projection |
|---|---|
| well-nested | 282-341 ms (base 289-359 ms) |
| same + trailing `<b><i></b></i>` | 831-919 ms |
| canonical build alone, same input | 620-639 ms |

The trailing misnest is the worst case: the arena does the whole page before
it falls back. Before the fix the misnested page cost the same as the
well-nested one, but built the wrong tree.

## Options

1. Make the canonical builder (`_TreeStack`, BeDomNode allocation) cheaper,
   so the fallback costs about the arena's time.
2. Build the canonical tree directly into the flat arena form (no BeDomNode),
   which would let the arena go away and leave one tree builder.
3. Detect the fallback condition in a cheap token pre-scan so no arena work is
   discarded (saves about a third of the fallback time at most).

Option 2 also removes the remaining duplicate token loop; it is the
campaign-aligned end state and needs an owner decision.
