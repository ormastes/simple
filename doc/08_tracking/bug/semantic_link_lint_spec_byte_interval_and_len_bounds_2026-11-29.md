# semantic_link_lint_spec: byte-interval mismatch (49:83 vs 50:84) and len() bounds in semantic_markdown

Status: verification-pending (fix landed; verified on the Rust seed interpreter only, not the pure-Simple native runner)
Date: 2026-11-29

## Interval mismatch (49:83 vs 50:84)

Spec example "should report the exact later invalid URI and its original Markdown byte
interval". The Markdown starts with `π` (2 UTF-8 bytes, 1 code point). The planner reports
BYTE offsets (50:84, correct, as the example title says). The spec computed the expected
interval with `text.len()`, which is code points since the 2026-11-07 owner decision
(`len()` = code points, `byte_len()` = bytes), giving 49:83. Root cause: stale spec
expectation, not an off-by-one and not CRLF. Fix: spec uses `byte_len()`; assertion strength
unchanged.

## Real product defect found while analysing it

`src/compiler/35.semantics/symbol_id/semantic_markdown.spl` bounded its byte-offset scanner
(`slice`, `index_of` are byte APIs) with `markdown.len()` (code points). On a document with
multibyte text the scan stops short, truncating a destination that ends the document.
Repro: `"π\n[r]: src/sample.spl#L2"` reported end 24, expected 25. Fix: bounds use
`byte_len()`. New spec example "should scan a trailing destination after multibyte text with
byte-offset bounds" failed before the fix and passes after.

## Private-function visibility failures (3 examples)

Not reproducible on current `release/1.0.0` (94af735ea66): all 14 pre-existing examples
except the interval one pass on a seed built from the tree; `GeneratedFile`, `generate_record`
and `secure_temp_dir` imports raise no visibility diagnostic. The earlier failures were from
the dirty shared checkout (see ft29_6 note). No product or spec change was needed.
