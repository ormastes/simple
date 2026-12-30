# ui_build: a dyn page never gets its parts below 4096 bytes

- **Id:** ui_build_dyn_page_part_smf_never_below_4096_bytes_2026-12-30
- **Severity:** P2: `ui_build build --form=dyn` makes no page at all
- **Status:** open

`ui_build build page.html -o out --form=dyn` ends with
`ui_build: ERROR — could not split into parts < 4096 bytes after 8 attempts`.

## Cause as far as read

`src/app/ui_build/main.spl` (line 487 and following) halves the text per part until the compiled `.smf` is below
4096 bytes. The size hardly depends on the text: with the seed of 2026-12-30 (Linux aarch64) part 0 is 10663 bytes at
the first attempt and still 10423 bytes at the eighth. About 10.4 KB are fixed content of every `.smf`, so no chunk
size can pass. Not looked into: which sections hold these bytes, and since when.

## Reproduce

`bin/simple test test/02_integration/app/ui_build/ui_build_cli_spec.spl`: the case "dyn build produces an SMF artifact
and a sidecar listing artifacts" fails, the other cases pass. The result is the same with and without PR #22396.

## Open

Find what the fixed 10.4 KB are. Either they do not belong into a part, or the 4096-byte limit is measured on the wrong
number. Do not raise the limit without knowing what depends on it (the part is meant to be loaded page by page).
