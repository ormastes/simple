# Real renderer differs from Chrome on the Google and Twitch corpus fixtures

Date: 2026-12-18. Status: OPEN. Host: Windows 11 x86_64.
Binary: `C:/dev/keep/seeds/simple-local-20261205-lazyjit-beta.exe` (interpreted Rust seed), `SIMPLE_LIB=src`.

## What was hidden

`simple_web_render_html_to_pixels_with_corpus_fixtures` returned Chrome's own
`chrome.ppm` for `site_0_google` and `site_15_twitch` at 160x120, so the corpus
compare and two specs compared Chrome with Chrome. That function is deleted.
The real renderer (`simple_web_render_html_to_pixels`) is now the only path,
and it does not match Chrome on these two samples.

## Failing specs (left red on purpose)

| Spec | Case | Observed |
|---|---|---|
| `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` | renders site_15_twitch pixel-identical to its Chrome capture with the real renderer | 2,442 of 19,200 pixels differ |
| same | renders site_0_google pixel-identical to its Chrome capture with the real renderer | 2,386 of 19,200 pixels differ; exact match 87.57%, perceptual 95.95% |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_renderer_spec.spl` | matches Chrome Twitch corpus pixels with the real renderer | (52,14) is `0xFF5532ED`, Chrome `0xFF4930E5`; (32,93) is `0xFF00071F`, Chrome `0xFF000000` |

The Google case asserted `production_pixels == chrome` before this change too;
only the fixture-oracle assertions were removed from it. Its earlier comment
said the production path was byte-identical to Chrome on linux_aarch64 and
windows_x86_64. That does not hold with this binary on this host.

## Not established

- Which path produced the committed `simple.ppm` / `report.sdn` files under
  `test/09_baselines/famous_site_corpus/`. They were not regenerated.
- Whether the mismatch is host-dependent (system fonts) or a glyph raster
  difference. The differing pixels are in text rows.

## Still keyed on fixture text (not canned pixels, not changed here)

- `src/lib/gc_async_mut/gpu/browser_engine/text_painter.spl:157` returns a
  width scale of 110 when the HTML contains the Google fixture sentence.
- `src/lib/gc_async_mut/gpu/browser_engine/browser_renderer.spl:350` reports
  `html_fast_famous_site_corpus_pixel_path` for the same sentence.

## Unblock condition

Both corpus cases and the Twitch unit case pass with the real renderer on the
qualifying binary, with no branch keyed on fixture text.
