# Bug: regex engines expose no importable `.spl` candidate-verify API
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Triage 2026-09-13 — LEFT OPEN as a feature request, not closed as a bug
- **measured** — `grep -rn "fn matches_at\|fn is_match\|fn compile" src/lib/common/regex_engine/*.spl`
  returns nothing: the `compile` / `matches_at` / `is_match` surface this entry asks for
  still does not exist.
- **inferred** — the entry's own 2026-08-09 triage line already reads
  `FEATURE-REQUEST-NOT-BUG, not a defect`. Three months on, a tracker entry describing a
  surface that was never built is a feature request filed in the wrong place. It is NOT a
  defect and cannot stop reproducing; left OPEN so the capability request stays tracked.

- id: regex_engine_no_spl_candidate_verify_api_2026-06-15
- date: 2026-06-15
- severity: P3 (lib friction / blocked integration)
- area: lib/common/regex_engine, lib/common/regex, lib/common/search
- status: CLOSED (fixed — verified on linux-aarch64 2026-12-17 via STAGE2-97F762A)
- triage (2026-08-09): FEATURE-REQUEST-NOT-BUG, not a defect. Re-read in
  full: the doc's own title and "Requested fix / feature" section describe a
  missing importable `.spl` surface (`compile`/`matches_at`/`is_match`) that
  was never built, not existing behavior that is broken. The regex engines
  under `src/lib/common/regex_engine/` and `src/lib/common/regex/` ship as
  compiled `.smf` only — there is no `.spl` source to regress, and
  `prefilter.spl`'s existing literal/trigram verify path
  (`Haystack.matches_at(cand, Pattern)`) is confirmed correct for the
  patterns it screens today (exact byte match at a candidate offset), so
  nothing is silently wrong in shipped behavior. Left OPEN as a feature
  request (new API surface, not a fix), scoped out of this bug-fix pass per
  mandate: a missing feature is not the same as a bug. No code change.

## Summary
The Phase-1 search prefilter (`src/lib/common/search/prefilter.spl`, AC-4) is
meant to feed its candidate window set to the existing regex engine for the
final verify step (`prefilter -> candidate -> verify -> result`). Neither
directory-level engine is cleanly callable from Simple source:

- `src/lib/common/regex_engine/` contains ONLY compiled `.smf` artifacts
  (`matcher.smf`, `dfa.smf`, `nfa.smf`, `parser.smf`, ...). There is no
  `*.spl` source in that directory to `use` and no documented stable entry
  point for "does this candidate substring match this compiled pattern".
- `src/lib/common/regex/` is likewise `.smf`-only (`match.smf`, `parse.smf`, ...).

There is no exported function with a signature like
`fn verify_at(pattern, haystack_bytes, start) -> bool` or
`fn is_match(pattern, candidate) -> bool` reachable from a `.spl` consumer in
`src/lib/common/search/`.

## Impact
The prefilter could not call the real regex engine for verification. For the
literal/trigram path this phase covers, the correct verify is an exact
byte-equality check at the candidate offset, so `prefilter.spl` verifies via
`Haystack.matches_at(cand, Pattern)` instead. This is correct for literal /
mandatory-literal-factor patterns (the only ones a literal/trigram prefilter
screens) but means a true *regex* factor cannot yet be re-verified through this
pipeline.

## Repro
1. From `src/lib/common/search/prefilter.spl`, attempt
   `use std.common.regex_engine.matcher.{...}`.
2. No `.spl` source exists for that module; the package ships `.smf` only.

## Requested fix / feature
Expose a small importable `.spl` candidate-verify surface from the regex engine,
e.g. `regex_engine/verify.spl` with:
- `fn compile(pattern_src: text) -> CompiledRegex` (or reuse existing)
- `fn matches_at(re: CompiledRegex, hay: [u8], start: i64) -> bool`
- `fn is_match(re: CompiledRegex, candidate: [u8]) -> bool`

so the search prefilter can hand candidate windows to the engine for the verify
step. Track as a feature request alongside this bug.

## Related
- AC-4 of `.spipe/search-custom-types/state.md`
- `doc/03_plan/lib/search/custom_type_alpha_search_team_plan_2026-06-15.md`



---

## Lane disposition 2026-11-13 (p3-misc-b)

open lib-friction gap (no importable .spl candidate-verify API); owner: regex lib lane.
---

## Lane disposition 2026-11-13 (live-p3-l4, work/live-p3-l4-20261113, base f790f7f266e)

Concurs with p3-misc-b: still a feature request, not a defect — `src/lib/common/regex_engine/` and `src/lib/common/regex/` remain `.smf`-only (no `.spl` source to `use`), and the literal/trigram verify path the prefilter actually uses (`Haystack.matches_at`) is confirmed correct for the patterns it screens. Building the requested `compile`/`matches_at`/`is_match` `.spl` surface would mean implementing (or decompiling) a regex engine API against the compiled artifacts — real feature work for the regex lib lane, not a bounded P3 fix. No in-lane change. Owner: regex lib lane.

---

## Lane p3c addendum 2026-12-06 — still a feature request; owner: regex lib lane

Re-checked on `origin/release/1.0.0` (`fe9d5e01b9c`): `src/lib/common/regex_engine/`
now holds only `char_utils.spl`, and `src/lib/common/regex/` no longer exists.
A pure-Simple regex DOES exist outside `common/`:
`src/lib/nogc_sync_mut/tooling/regex_match.spl` (`regex_is_match`, `regex_find`,
over `regex_nfa.spl`) and `src/lib/nogc_sync_mut/src/core/regex.spl`
(`compile`/`match`/`search`), with copies under the other `*_mut` families.
The gap is now narrower and is a placement/layering decision: `common/search/`
(pure layer) cannot depend on a `nogc_sync_mut` module, and none of these
expose the requested byte-offset `matches_at(re, hay: [u8], start)` shape.
Moving/duplicating an NFA engine into `common/` is feature work for the regex
lib owner, not a bounded P3 fix. No code change.

---

## Fixed 2026-12-11 (work/rel100-ss6-regex-verify-20261211)

Added the requested compile-once / verify-at-offset surface to the existing
pure-Simple Thompson-NFA engine (no new engine, no extern):

- `src/lib/nogc_sync_mut/tooling/regex_match.spl`: `struct CompiledRegex`,
  `regex_compile(pattern) -> CompiledRegex`,
  `regex_matches_at(re, hay: text, start) -> bool` (anchored at `start`;
  out-of-range `start` returns false), and
  `regex_is_match_compiled(re, candidate) -> bool`.
- Re-exported from `std.nogc_sync_mut.tooling.regex_utils`.

Spec: `test/01_unit/app/tooling/regex_utils_spec.spl`
`it "verifies a compiled pattern at a candidate offset"`. Before the change
`bin/simple.exe run` reported `function regex_compile not found` (6/7 passed);
after: `outcome=OK ... executed=7 passed=7 failed=0`.

Scope notes (not closed by this change, stated rather than implied):
- Offsets are text indices, not `[u8]` byte offsets; identical for ASCII.
- `common/search/prefilter.spl` is not rewired: the pure `common/` layer still
  cannot import a `nogc_sync_mut` module. A consumer in a `*_mut` layer can now
  verify candidates through the engine directly.

---

## 2026-12-17 Closure (Plan 12 P5A-W6)
- Replaced `text as i64` runtime casts in `src/lib/nogc_sync_mut/tooling/regex_nfa.spl` and `regex_utils.spl` with pure-Simple ASCII helpers (`_ord`, `_chr`, `_is_digit_char`, `_digit_value`).
- Reproducer: `test/01_unit/app/tooling/regex_utils_spec.spl` (`7 total, 7 passed, 0 failed` on `STAGE2-97F762A`).
- Prevention: `test/01_unit/app/tooling/regex_candidate_verify_range_prevention_spec.spl` (`4 total, 4 passed, 0 failed` on `STAGE2-97F762A`; manual `doc/06_spec/01_unit/app/tooling/regex_candidate_verify_range_prevention_spec.md`).
