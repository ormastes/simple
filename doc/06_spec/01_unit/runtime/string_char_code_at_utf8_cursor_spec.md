# UTF-8 Forward Cursor `rt_string_char_code_at` (Reproducer)

**Source Spec:** [string_char_code_at_utf8_cursor_spec.spl](../../../../../test/01_unit/runtime/string_char_code_at_utf8_cursor_spec.spl)
**Covers:** `src/runtime/runtime_native.c` (`rt_string_char_code_at`), `src/compiler_rust/runtime/src/value/collections.rs` (`rt_string_char_code_at`)
**Tracks:** `string_char_code_at_o_index_fallback_on_non_ascii_text_2026-08-28`

## Overview

Verifies sequential and interleaved forward `char_code_at(i)` traversal across strings containing mixed ASCII prefixes and 2-byte (`é`), 3-byte (`한`), and 4-byte (`😀`) UTF-8 sequences using the 4-slot thread-local forward cursor cache.

## Scenarios

1. **Sequential Multi-Thousand Non-ASCII Codepoint Scan:** Walks 1202 codepoints sequentially without O(i) restart overhead and confirms zero codepoint mismatches.
2. **Interleaved Multi-String Cursor Coherence:** Interleaves forward reads on two distinct non-ASCII texts across all 241 indices.