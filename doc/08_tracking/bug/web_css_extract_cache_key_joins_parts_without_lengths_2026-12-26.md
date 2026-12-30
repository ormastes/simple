# CSS extraction cache key joins parts without byte lengths

Status: FIXED.

`_css_extract_style_key` in
`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_css_rules.spl`
previously joined `root_attrs` and `<style>` block contents with a single
separator byte (`\x01`) without recording each part's length, so two distinct
part lists could produce the same cache key.

It now prefixes every part with its byte length (`"{part.byte_len()}:{part}"`)
and joins with `""`, making the encoding unambiguous.

Regression spec: `test/01_unit/browser_engine/css_extract_cache_key_spec.spl`
(1/2 passed before the fix, 2/2 passed after).
