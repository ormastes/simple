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
   completed stay BeDomNode and are referenced from `dom_refs`. An open
   element the run left in place keeps its arena node, and its BeDomNode is
   cached per stack slot (`st_dom`), so repeated hand-offs inside deep
   nesting do not rebuild every ancestor.
3. **Tag flags.** `_tag_flags` buckets tag names by length and returns every
   tree-construction class as a bitmask. The class predicates are bit tests,
   checked equal to the old chains over 127 tags. The arena reads the flags
   once per start tag and skips the hand-off checks on its common path.

The full canonical rebuild is still there as a safety net, for a state that
does not map, such as a parent that is not open.

## Timings

Seed `C:/dev/keep/seeds/simple-local-20261205-lazyjit-beta.exe`
(sha256 prefix `6a41f4bbd2b67f60`). Base `92054de6dc2`, fix `2e74cb3c12a` (the per-row and deep rows; the first
three rows were measured on `a9d2730c8f8`, which has the same path for them).
Runs alternate base and fix on the same seed; the machine is shared, so each
cell is a range.

`run` mode (lazy JIT), 400 rows (5204 nodes), ms, 9 samples per side:

| page | base | fix | fix / well |
|---|---|---|---|
| well-nested | 35-48 | 33-39 | 1.0 |
| trailing `<b><i></b></i>` | 99-136 | 28-39 | 0.9-1.1 |
| leading `<b><i></b></i>` | 85-107 | 28-39 | 0.9-1.1 |
| rows, well-nested | 45-51 | 32-43 | |
| rows, one misnest per row | 89-110 | 64-72 | 1.7-1.9 of rows-ok |
| rows inside 30 `<div>`s, well-nested | 45-55 | 39-43 | |
| rows inside 30 `<div>`s, one misnest per row | 161-181 | 83-90 | 2.1 of its well-nested |
| rows inside 300 `<div>`s, well-nested | 56-64 | 49-54 | |
| rows inside 300 `<div>`s, one misnest per row | 717-727 | 194-208 | 3.9 of its well-nested |

`test` mode (interpreter), `html_direct_projection_misnest_perf_spec`
(150 rows), best of 3, two alternated runs:

| page | base | fix |
|---|---|---|
| well-nested | 1329-1354 | 1330-1334 |
| trailing misnest | 2547-2558 (1.9x) | 1342-1389 (1.0x) |
| leading misnest | 2023-2099 (1.5x) | 1391-1440 (1.1x) |
| one misnest per row | 1668-1878 (1.5x of rows-ok) | 1626-1994 (1.4-1.5x of rows-ok) |
| one misnest per row, 30 deep | 1977 (1.7x) | 2279 (1.9x) |

**Not met for a misnest in every row.** The 1.3x target holds for one
misnest per page, leading or trailing. A misnest in every row still costs
about 1.8x on the JIT, 2.1x inside 30 open elements and 3.9x inside 300
(1.4-1.9x on the interpreter): each row hands off and back once and runs the
adoption agency on BeDomNodes, and the hand-off still walks the open
elements. The JIT is below base in every row (2-3.6x faster when deep). The
interpreter is about 15% slower than base on the 30-deep page, because the
per-slot hand-off walk costs more calls there than one linear canonical
pass. The follow-up below closes that gap.

The bug report's 300 ms / 850 ms figures were not reproduced: this harness
(5204 nodes) parses in about 40 ms on the JIT.

## Follow-up (2026-12-22): the interpreter gap is closed

Lane work/interp-perf-18847-followup-20261222. The page with a misnest in
every row, 30 elements deep, had become slower on the interpreter than the
full canonical rebuild. Two walks over all open elements caused it:

- Every hand-off rebuilt the canonical stack from the arena, and every
  hand-back compared the whole stack again. The arena and `_TreeStack` now
  each keep `dirty_from`, the lowest slot whose element, parent or children
  changed. Slots below it are kept, so a hand-off costs the open elements
  that changed, not all of them. A foster-parented child links to a slot
  well below its own, so `foster_from` caps `dirty_from` while one is open.
- `_TreeStack.in_foreign_content` classified every open tag at every
  formatting token. It now returns at once unless svg or math was opened.

The arena's per-text and per-element path also lost a few calls.

`test` mode (interpreter), `html_direct_projection_misnest_perf_spec`, same
seed as above (sha256 prefix `6a41f4bbd2b67f60`), ms. Base is `2491a793187`,
the parent of the #18847 merge. Base and fix: 4 alternated runs. The #18847
column is 3 runs of its builder in the base tree, taken in an earlier round.

| page | base | #18847 | follow-up |
|---|---|---|---|
| well-nested | 1101-1158 | 1225-1268 | 1112-1159 |
| trailing misnest | 2170-2261 | 1221-1291 | 1116-1198 |
| leading misnest | 1776-1836 | 1243-1282 | 1105-1196 |
| one misnest per row | 1568-1637 | 1601-1695 | 1375-1488 |
| one misnest per row, 30 deep | 1816-1905 | 2257-2324 | 1438-1480 |

In that earlier round base measured 1918-1964 on the last page. The spec now
bounds both per-row pages at 1.7x of their well-nested page (measured 1.3x).
`run` mode (lazy JIT) was not measured again.

The resume spec has two new examples for slots kept across hand-offs. Each
`dirty_from`, `foster_from` and foreign-content update was removed in turn;
the spec fails for all of them except the one in `_remove_open_at`, which is
redundant because every caller attaches the element first.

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
- `html_tree_builder_spec` is 8/37 on base and fix, and the 29 failing
  example names are identical (diffed).

`close_evidence reproducer=test/01_unit/browser_engine/html_direct_projection_misnest_perf_spec.spl prevention=test/01_unit/browser_engine/html_direct_projection_resume_spec.spl`
