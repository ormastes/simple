# DBFS FTS tokenizer was ASCII-only: accents split words, CJK dropped (2026-12-08)

Status: FIXED (WP-07, plan `doc/03_plan/app/universal_platform/simple_universal_software_infrastructure_plan_2026-12-08.md` §4.2/§5 UAK-SEARCH)

## Defect
`src/lib/nogc_sync_mut/db/dbfs_engine/fts/tokenizer.spl` `_is_alnum` accepted only
`a-z0-9_`, so every non-ASCII code point was a separator:

- `"CAFE" + U+0301` tokenized to `["cafe"]` and hit the unaccented document
  (wrong provenance: doc 8 instead of 7); composed `café` tokenized to `["caf"]`.
- `"東京大学"` tokenized to `[]` — CJK documents were unsearchable.

## Fix
`fts_tokenize_raw` keeps the historical ASCII path byte-for-byte; input with any
code point >= 128 goes through `_tokenize_unicode`: NFC -> default lowercase ->
NFC using the shared UCD-17 tables (`std.common.search.generated.unicode_17_0_0`,
the same normalization as `std.common.search.analyzer`), Unicode token classes,
and overlapping bigrams for Han/Kana/Hangul runs (isolated ideograph = unigram).

## Specs
- Reproducing: `test/01_unit/lib/database/dbfs_fts_incremental_unicode_cjk_spec.spl`
  scenarios 2 and 3 (before: 2 failed, quoted above; after: 4/4).
- Generalization: same file scenario 4 (absent bigram rejected, ASCII punctuation /
  `fresh_12` stream unchanged) plus scenario 1 (re-index replaces postings, green
  before and after). Existing `fts_engine_spec` 28/28, `fts_canonical_facade_spec`
  12/12, `search_spec` 5/5, `textual_fts_lexical_spec` 6/6.

## Limits (not defects)
No dictionary segmentation, no NFKC compatibility folding; a one-character CJK
query does not match inside a longer run.
