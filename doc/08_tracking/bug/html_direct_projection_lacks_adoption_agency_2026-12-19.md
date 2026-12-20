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

The fallback reuses the arena's token list (`_build_from_tokens`), so the page
is tokenized once.

Perf (seed `simple-local-20261205-lazyjit-beta.exe`, 6008-node fixture, 6
runs, shared machine): well-nested pages are unchanged within noise (base
289-359 ms, fixed 282-341 ms). With a trailing `<b><i></b></i>` (worst case)
the projection takes 831-919 ms, about 2.8x. Filed as
`doc/08_tracking/bug/html_direct_projection_misnested_fallback_cost_2026-12-20.md`.

Attributes: on the canonical path they come from `BeDomNode.attr_names()`, in
fixed hot-slot order rather than source order. The name/value sets match the
arena's, including boolean (`hidden`, `checked`, `disabled`), empty `value`,
`data-*`, `colspan` and a duplicate `id` (pinned by the reproducer spec).
Renderer consumers read `attrs_raw` by name (`attr_value`, `attr_present`,
`contains`), so order does not matter to them.

Evidence: reproducer 7/7 (base 1/6 before the attribute case), prevention 2/2 (base 0/2);
`html5lib_adoption_agency_spec` 15/15, `html_tree_builder_flat_projection_spec`
6/6, `html_tree_builder_hardening_spec` 13/13; renderer specs with failures
fail the same examples on base.

`close_evidence reproducer=test/01_unit/browser_engine/html_direct_projection_adoption_agency_spec.spl prevention=test/01_unit/browser_engine/html_layout_renderer_misnested_formatting_spec.spl`
