# UTF-8 Forward Cursor `rt_string_char_code_at` (Prevention)

**Source Spec:** [string_char_code_at_utf8_cursor_prevention_spec.spl](../../../../../test/01_unit/runtime/string_char_code_at_utf8_cursor_prevention_spec.spl)
**Covers:** `src/runtime/runtime_native.c`, `src/compiler_rust/runtime/src/value/collections.rs`
**Tracks:** `string_char_code_at_o_index_fallback_on_non_ascii_text_2026-08-28`

## Overview

Guards backward random access, 4-slot ring eviction across 5 strings, ASCII prefix fast-path, and negative/out-of-bounds indices so the forward cursor cache never returns stale offsets or wrong codepoints.

## Scenarios

1. **Backward Jump Reset:** Advances past multi-byte codepoints and jumps backward to earlier codepoints and ASCII prefix characters.
2. **5-String Eviction & Bounds Guards:** Rotates 5 distinct non-ASCII texts through the 4-slot cache, checks plain ASCII strings, and verifies `-1` and past-end indices return `0`.