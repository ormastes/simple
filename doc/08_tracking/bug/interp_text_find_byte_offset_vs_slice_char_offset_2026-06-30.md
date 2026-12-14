# Bug: `text.find` returns a BYTE offset but `text.slice`/`text.len` use CHAR offsets

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.

## Closed 2026-09-13 — `find` and `slice` agree on units in the reported case

- **Re-verified 2026-11-25** (release/1.0.0 @ a19165ae174, Windows, pinned
  `bin/simple.exe` Rust seed v1.0.0-rc.1): `find` and `slice` are both
  byte-indexed and agree — `s.slice(s.find("MARKER"), s.byte_len())` on
  `"ab—cdMARKERxyz"` prints `MARKERxyz`. `len()` is code-point based (14)
  per the owner decision 2026-11-07 / ADR-005 "Staging"
  (`doc/05_design/language/text/text_len_counts_characters_2026-11-07.md`),
  so the byte idiom is `slice(i, s.byte_len())`; the original find-vs-slice
  skew is gone.

- **measured** Binary: Rust seed `bin/simple` v1.0.0-rc.1 (16,347,136 bytes, 2026-09-02), Windows host.
- **measured** The entry's reproducer (`"ab—cdMARKERxyz"`, em-dash before the marker) prints `MARKERxyz` — the expected value; the reported `RKERxyz` skew does not occur.

**Date:** 2026-06-30
**Severity:** Medium — silent data corruption. Mixing `find` with `slice`/`len`
(the natural "find a marker then slice from it" idiom) corrupts substring
extraction whenever the text before the marker contains any multibyte UTF-8
(e.g. an em-dash `—`, 3 bytes). ASCII-only inputs are unaffected, so it hides
until a non-ASCII char appears upstream.
**Component:** Rust seed interpreter — text intrinsics (`find` vs `slice`/`len`
unit mismatch).

## Reproducer

```simple
val s = "ab—cdMARKERxyz"     # em-dash is 3 bytes, 1 char
val i = s.find("MARKER")     # => 7  (BYTE offset)
print(s.slice(i, s.len()))   # => "RKERxyz"  (slice treats 7 as a CHAR offset)
# expected "MARKERxyz"
```

## Impact observed

The torch readiness specs
(`torch/dyn_sffi_ops_readiness_spec`, `torch/torch_training_seed_status_spec`,
`torch/torch_device_placement_status_spec`) read a library `.spl` file and
extract a function body via `find(marker)` + `slice(start, …)`. Library comments
contain em-dashes before the markers, so the body came back missing its leading
chars (`ensor_cuda…` instead of `fn tensor_cuda…`), failing `to_contain` checks.

## Workaround (LANDED)

Those specs now use a char-based `char_find` helper (scans with `slice` so the
returned offset is in the same char units as `slice`/`len`). No assertions
weakened.

## Proper fix (not done)

Make the text intrinsics consistent: either `find` should return a CHAR offset
(matching `slice`/`len`/`substring`), or provide a clearly-named byte/char pair.
Audit other `find`+`slice` call sites for the same latent skew.
