# Direct HTML projection lacks the adoption agency algorithm

- **Status:** open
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
