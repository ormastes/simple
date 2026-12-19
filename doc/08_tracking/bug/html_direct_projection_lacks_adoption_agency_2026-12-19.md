# Direct HTML projection lacks the adoption agency algorithm

- **Status:** CLOSED (fixed 2026-12-20)
- **Found:** 2026-12-19 (lane work/browser-load-events-adoption-20261219)
- **Area:** `src/lib/gc_async_mut/gpu/browser_engine/html_tree_builder.spl`, `html_tree_builder_direct_projection` (`_DirectHtmlArena`)

The BeDomNode builder (`html_tree_builder_build_with_parse_limits`, which the
session DOM uses) now keeps the list of active formatting elements and runs
the WHATWG adoption agency algorithm (`html5lib_adoption_agency_spec.spl`).
The direct arena projection, which `simple_web_html_layout_renderer_foundation.spl`
calls for raw HTML, still closes misnested formatting tags with a plain
`close_through`. For `<a>1<p>2</a>3</p>` it therefore builds a different tree
from the session DOM.

**Unblock condition:** port `afe_*`, `reconstruct_afe` and `adoption_agency` to
`_DirectHtmlArena`, or build the projection from the BeDomNode tree. Then run
the `html5lib_adoption_agency_spec.spl` cases against the projection too.

## Resolution (2026-12-20)

No second adoption agency implementation was written. `_DirectHtmlArena` stays
the fast path for well-nested markup only. It sets `needs_canonical` on the
first token that needs the list of active formatting elements:

- a formatting element closed implicitly (`close_through` for another tag, or
  stack-depth overflow);
- a formatting end tag that is open but not the current node;
- an `<a>` start tag while an `<a>` is open.

`html_tree_builder_direct_projection` then returns
`_direct_projection_from_canonical(req)`, a pre-order flatten of
`html_tree_builder_build_with_parse_limits` (the builder that owns
`afe_*`, `reconstruct_afe` and `adoption_agency`). The checks are
conservative: they may send some markup to the canonical builder that the
arena would have handled correctly, but never the other way round.

Perf (seed `simple-local-20261205-lazyjit-beta.exe`, 6008-node well-nested
fixture, 6 runs): the direct path is unchanged within noise (base 289-359 ms,
fixed 337-366 ms, measured while other specs ran). The canonical build alone
takes 618-686 ms for the same input, so a misnested page costs about 2x the
arena on this path.

Remaining difference, not in this bug's scope: attributes on the canonical
fallback come from `BeDomNode.attr_names()` (fixed hot-slot order), not source
order. Renderer consumers look attributes up by name (`attr_value`).

Evidence: reproducer 6/6 (base 1/6), prevention 2/2 (base 0/2);
`html5lib_adoption_agency_spec` 15/15, `html_tree_builder_flat_projection_spec`
6/6, `html_tree_builder_hardening_spec` 13/13; renderer specs with failures
fail the same examples on base.

`close_evidence reproducer=test/01_unit/browser_engine/html_direct_projection_adoption_agency_spec.spl prevention=test/01_unit/browser_engine/html_layout_renderer_misnested_formatting_spec.spl`
