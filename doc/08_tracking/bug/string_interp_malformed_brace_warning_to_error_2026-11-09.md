# Promote W-STR-BRACE-001 from warning to error (and migrate the corpus)
**Date:** 2026-11-09
**Severity:** P3
Status: OPEN (P3) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)
**Related:** `interp_brace_literal_collides_with_string_interpolation_2026-07-03`

Owner decision: a `{...}` in a double-quoted string that is not a valid
interpolation must be a compile/lex error suggesting `{{` / `}}`. It landed as
warning `W-STR-BRACE-001` (verbatim-literal value kept) because the corpus has
15,033 such sites (measured 2026-11-09 with the ignored seed test
`brace_corpus_scan`, `BRACE_SCAN_ROOTS=src,test`): about 4,535 unmatched/lone
`{`, about 10,500 non-expression groups (CSS, JSON, awk).

To do: codemod the sites to `{{`/`}}` (or raw strings), then flip `warn_brace`
(seed `lexer/strings.rs`, `literals.rs`) and `interpolation_note_malformed_region`
(self-hosted `string_interpolation_expand.spl`) to errors. A lone `}` stays
accepted unless the owner extends the rule.

## Addendum 2026-11-30 (lane p3-x1, work/p3-x1-20261129) — still live, blocked on corpus scale

- **Reproduced at tip.** `bin/simple.exe run` on a probe containing
  `print "a {x y} b"` and `print "lone { here"` prints two `W-STR-BRACE-001`
  warnings, exits 0, and prints both strings verbatim. Still a warning.
- **Fresh census** (`BRACE_SCAN_ROOTS=src,test cargo test -p simple-parser --lib
  brace_corpus_scan -- --ignored --nocapture`, 1561 s):
  `BRACE_TOTAL files=46645 offenders=18394`, spread over **2,763 files**, up
  from 15,033 on 2026-11-09. So the population is still growing. Partial
  breakdown from the warning text: 6,862 "`{` followed by an escape", 2,209
  "followed by a quote", 1,271 "empty `{}`", 512 "unmatched or malformed". The
  other ~7,540 are mostly "not a valid interpolation" groups, but the census
  cuts each line at 100 characters, so they were not classified exactly.
  The heaviest files are browser/CSS specs under `test/01_unit/lib/gc_async_mut/gpu/browser_engine/`.
- **Why not done in-lane:** flipping `warn_brace` (seed `lexer/strings.rs`) or
  `interpolation_note_malformed_region` (`10.frontend/_FlatAstBridge/convert_nodes.spl:961`)
  now would reject all 18k sites. The codemod has to come first. It would touch
  2.7k files on a shared release line, which needs a dedicated lane that can
  freeze those files. The fix rule already exists:
  `src/compiler/90.tools/fix/rules/impl_/lint_str_brace.spl`. Order:
  codemod (re-run the census to 0), then the flip, plus a spec that a
  malformed `{` is an error.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Live-reproduced on ARM64 Linux (`bin/local/simple run` probe): `"a {x y} b"` prints `warning: W-STR-BRACE-001` and exits `0`. Promoting to error remains blocked on corpus-wide codemod; stays `open`.
