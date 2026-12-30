# zip_text_file / zip_extract_text destroyed non-ASCII text (2026-12-28)

**Status:** fixed in the change that adds this file. Found while saving Korean
documents from Simple Office as DOCX and XLSX.

`_ascii_to_bytes` stored one byte per character, so every character above
U+00FF was cut to its low byte, and `_bytes_to_ascii` turned each byte back into
one character. A package written and read by this module lost all Korean text.
Both public helpers now use UTF-8 (`text.bytes()`, `bytes_to_text`). Entry
names still go through the ASCII helpers.

Check: the `korean=` line in `test/fixtures/jit_zip_extract_text/main.spl`,
asserted by `zip_extract_text_jit_spec.spl`.

## Related: `len()` and `slice()` use different units

`text.len()` counts characters, while `slice`, `substring` and `index_of` use
byte offsets. `s.slice(n, s.len())` therefore drops the end of any non-ASCII
text; the correct bound is `s.byte_len()`. Simple Office had about 60 such
sites. A lint for `x.slice(_, x.len())` would catch the class.
