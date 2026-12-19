# Direct projection costs about 2.8x on pages with misnested formatting tags

- **Status:** CLOSED (fixed 2026-12-20, lane work/browser-misnested-fallback-perf-20261220)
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

## Fix (2026-12-20)

Profiling showed the misnested page paid for three things: the arena's work
was thrown away, the canonical builder re-ran from token 0, and tag
classification was a chain of string compares (about 90 ns each on the lazy
JIT, about 13 us per call on the interpreter).

1. **Resume, not rebuild.** The arena records, per open element, the
   formatting entry or marker the canonical builder would have listed
   (`st_afe`). At the first token that needs the list, `_build_from_tokens_at`
   starts from the arena's open elements and that token. Their completed
   children are one `#arena-children` placeholder each, so a hand-off costs
   O(open elements). The list is rebuilt through `_TreeStack.afe_push` /
   `afe_push_marker`, and the adoption agency algorithm stays in `_TreeStack`
   only.
2. **Hand back.** The canonical run stops at the first later token where its
   list is empty, and the arena adopts the open elements. Subtrees the run
   completed stay BeDomNode and are referenced from `dom_refs`.
3. **Tag flags.** `_tag_flags` buckets tag names by length and returns every
   tree-construction class as a bitmask. The class predicates are bit tests,
   checked equal to the old chains over 127 tags. The arena reads the flags
   once per start tag and skips the hand-off checks on its common path.

The full canonical rebuild is still there as a safety net, for a state that
does not map, such as a parent that is not open.

## Timings

Seed `C:/dev/keep/seeds/simple-local-20261205-lazyjit-beta.exe`
(sha256 prefix `6a41f4bbd2b67f60`). Base `92054de6dc2`, fix `a9d2730c8f8`.
Runs alternate base and fix on the same seed; the machine is shared, so each
cell is a range.

`run` mode (lazy JIT), 400 rows (5204 nodes), ms, 9 samples per side:

| page | base | fix | fix / well |
|---|---|---|---|
| well-nested | 35-48 | 33-39 | 1.0 |
| trailing `<b><i></b></i>` | 99-136 | 28-39 | 0.9-1.1 |
| leading `<b><i></b></i>` | 85-107 | 28-39 | 0.9-1.1 |
| rows, well-nested | 45-51 | 32-43 | |
| rows, one misnest per row | 89-110 | 64-84 | 1.9 of rows-ok |

`test` mode (interpreter), `html_direct_projection_misnest_perf_spec`
(150 rows), best of 3, two alternated runs:

| page | base | fix |
|---|---|---|
| well-nested | 1329-1354 | 1330-1334 |
| trailing misnest | 2547-2558 (1.9x) | 1342-1389 (1.0x) |
| leading misnest | 2023-2099 (1.5x) | 1391-1440 (1.1x) |
| one misnest per row | 1875-1878 (1.5x of rows-ok) | 1906-1994 (1.5x of rows-ok) |

A misnest in every row still costs about 1.9x on the JIT (1.5x on the
interpreter). Each row hands off and back once, converting about six open
elements each way, and runs the adoption agency on BeDomNodes. That is
already below base, and the spec bounds it at 2x.

## Attribute order

Nodes the arena completes before a hand-off now keep token attribute order,
as on a well-nested page. Before, the full rebuild emitted BeDomNode slot
order (`id`, `class`, ...) for every node. Nodes the canonical builder
completes still use slot order. Renderer consumers read `attrs` by name.

## Owner decision: one token loop

Retiring `_DirectHtmlArena`'s token loop (option 2) would need these steps:

- Port `_TreeStack` from BeDomNode to arena indices. Children become
  first/last/next links, so the adoption agency's wholesale move of
  `furthest.children` is an O(1) relink. Attributes become `[HtmlAttr]`.
- Have `html_tree_builder_build_with_parse_limits` materialise BeDomNode from
  the arena. The session DOM path already pays one BeDomNode per node.
- Delete the arena loop together with `st_afe`, the hand-off and hand-back,
  `dom_refs` and `_DirectHtmlArena.close_pops_afe` / `start_needs_canonical`.
- Gate it on parity: the html5lib adoption and tree specs, plus
  `html_direct_projection_resume_spec`, which compares against
  `html_tree_builder_flat_projection`.

The open question is whether the session DOM path accepts an arena build plus
a materialise pass in place of building BeDomNode directly.

## Evidence

- Reproducer: `html_direct_projection_misnest_perf_spec` fails on base
  (trailing 1.9x) and passes on the fix.
- Prevention: `html_direct_projection_resume_spec`, 14/14 on base and on the
  fix. It checks the hand-off and hand-back trees against the canonical flat
  projection, and its Noah's Ark and marker fixtures kill mutants of those
  checks.
- Also green on the fix:
  - `html_direct_projection_adoption_agency_spec` 7/7
  - `html_layout_renderer_misnested_formatting_spec` 2/2
  - `html5lib_adoption_agency_spec` 15/15
  - `html_tree_builder_hardening_spec` 13/13
  - `html_tree_builder_flat_projection_spec` 6/6
  - `html_tokenizer_spec` 55/55
- `html_tree_builder_spec` is 8/37 on the fix, the same count PR #18663
  recorded on base.

`close_evidence reproducer=test/01_unit/browser_engine/html_direct_projection_misnest_perf_spec.spl prevention=test/01_unit/browser_engine/html_direct_projection_resume_spec.spl`
