# primitive_api lint: AC-D1 and AC-D2 assert opposite verdicts on the same signature shape
## Closed 2026-11-25 — body-aware extern pass-through discriminator landed (see dated verification at bottom)

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** ARCHITECTURAL-OPEN — confirmed genuine spec/rule-design
contradiction, not a code bug (re-verified 2026-08-09, final terminal-status
pass 2026-08-10: `_all_same_primitive` at
`src/compiler/90.tools/fix/rules/impl_/lint_primitive_api.spl:160` unchanged,
contradiction still reproduces exactly as described; resolving it requires an
owner to choose an AST/body-aware discriminator, a deliberate `deny`-level
lint-semantics change, not a drive-by fix)
**Found:** 2026-08-04

## Re-verification (2026-08-09)

Re-read `check_primitive_api` in
`src/compiler/90.tools/fix/rules/impl_/lint_primitive_api.spl` (current lines
94-140): it is still the same single-line text scan described below —
`_all_same_primitive(all_types)` is computed over `params + return_type`
combined, with no distinction between "single primitive param mirroring
return" (AC-D1, must NOT flag) and "single primitive param mirroring an
extern's primitive signature" (AC-D2, must flag). `test/system/code_quality/
primitive_api_lint_spec.spl` still has both `AC-D1` (line 72) and `AC-D2`
(line 116) examples asserting opposite verdicts on textually-identical
declaration shapes (`fn(x: i64) -> i64`), differing only in the function
body, which the text-scan rule structurally cannot see.

This is confirmed as a genuine specification contradiction, not an
implementation defect: no line-oriented predicate over the declaration line
alone can satisfy both examples, because their declaration lines are
identical modulo the function name. Making the rule AST/body-aware (checking
whether the body is a pass-through call to an `extern fn` with a matching
signature, as AC-D2's own comment implies) would resolve it, but that is a
`primitive_api` lint **semantics change** at `deny` level
(`src/compiler/90.tools/lint/_LintMain/config_and_model.spl:148`), which would
immediately alter fail/pass status tree-wide — a lint-design decision for an
owner to make deliberately, not a safe drive-by fix. Left OPEN and
unmodified; no code or spec change made in this pass, per the standing
guidance not to force a code change when the real issue is a spec/rule
inconsistency.

## Symptom

`test/system/code_quality/primitive_api_lint_spec.spl` has one permanently red
example:

```
✗ AC-D2: should STILL flag a regular pub fn that mirrors an extern signature
    expected 0 to be greater than 0
```

Repro (both examples are in the same file):

```
# AC-D1 (line 71) — passes today, expects 0
pub fn negate(x: i64) -> i64:
    return 0 - x
expect(count_primitive_api_fixes(source)).to_equal(0)

# AC-D2 (line 116) — fails today, expects > 0
pub fn wrap_alloc(size: i64) -> i64:
    return rt_alloc(size)
expect(count_primitive_api_fixes(source)).to_be_greater_than(0)
```

The two signatures are the **same shape**: one parameter whose type equals the
return type, both the same bare primitive. Only the function body differs.

## Root cause

`check_primitive_api` in
`src/compiler/90.tools/fix/rules/impl_/lint_primitive_api.spl:96` is a
**line-oriented text scan** — it only ever looks at the single line a `pub fn`
is declared on. The pure-math exemption it applies is

```
# lint_primitive_api.spl:145
fn _all_same_primitive(types: [text]) -> bool:
    if types.len() < 2:
        return false
    ...
```

where `types` is params + return type. For `wrap_alloc(size: i64) -> i64` that
list is `["i64", "i64"]` — length 2, all equal, all bare primitive — so
`is_pure_math` is true and the function is skipped, yielding 0 fixes. It is the
**D-1 pure-math exemption**, not the D-2 extern exemption, that suppresses
AC-D2.

Narrowing `_all_same_primitive` to require ≥2 *parameters* (rather than ≥2
total types) would make AC-D2 fire — but it would then also fire on `negate`,
turning AC-D1's "should NOT flag single-arg single-return same-primitive fn"
red. The two criteria cannot both hold under any predicate over the declaration
line alone, because the declaration lines are identical modulo the function
name.

Confirmed the rule sees only the declaration line: the loop at
`lint_primitive_api.spl:100-105` tests `trimmed.starts_with("pub fn ")` and
extracts params/return from that same `line`; the body line
(`return rt_alloc(size)`) is never inspected by this rule.

## Why not fixed now

Satisfying both criteria requires a signal the current rule does not have —
the most likely intended one being "the body is a pass-through to an `extern
fn`" (AC-D2's own comment says *"Same shape as extern, but declared pub fn"*).
That is a semantic/AST rule, and `primitive_api.spl`'s `check_call_site` is
named in this file's own comments as the AST-driven counterpart, so the right
home is probably there rather than in the text-scanning EasyFix rule. Choosing
the discriminator is a lint-design decision: it changes what `primitive_api`
means, and `primitive_api` is at `deny` level
(`src/compiler/90.tools/lint/_LintMain/config_and_model.spl:148`), so a
widened rule would immediately fail builds across the tree. Neither example was
weakened; the contradiction is recorded so an owner can pick which reading
wins.

## Triage 2026-09-13

Already marked ARCHITECTURAL-OPEN (a genuine spec/rule-design contradiction needing an owner to choose an AST/body-aware discriminator, not a code bug). No new evidence this pass. Leaving OPEN.


## Triage 2026-11-04 (c28-w4)

Triage 2026-11-04 (no change, lint rules owned by other lanes): still a spec/rule design contradiction (lint_primitive_api.spl:160 _all_same_primitive is a single-line text scan). Proposed resolution for owner: AC-D2 discriminator = body is a pass-through to an extern fn, implemented in the AST-driven primitive_api.spl check_call_site, leaving the EasyFix text rule to AC-D1 only. QUESTION: accept that split, or drop AC-D2?

## Status 2026-11-10 — FIXED (source + regressions, seed-smoke only)

Resolved on branch work/p2fix-compiler-batch-20261110 (commits 5c064c3b64ea
fix, b901f6baa044 spec). The D-1 `_all_same_primitive` exemption is now
refined by a body-aware extern pass-through discriminator in
`check_primitive_api_with_lines` (and `primitive_api_audit_source`): an
all-same-primitive `pub fn` whose entire body forwards its own params to an
extern fn (declared `extern fn` in the same source or `rt_`-prefixed) is
flagged (AC-D2), while math bodies, transformed args, and forwards to
non-extern locals keep the exemption (AC-D1). Positive + negative wrapper
regressions added to test/system/code_quality/primitive_api_lint_spec.spl.

Seed-smoke (Rust seed bin/simple.exe, --mode=interpreter, mirror spec carrying
identical examples): 13/13 green post-fix; pre-fix stash check: 10 passed /
3 failed (all three AC-D2 wrapper examples red). Canonical spec not directly
runnable under the seed: its module docstring trips a pre-existing seed lexer
limitation at base (unrelated to this fix). Native/self-hosted qualification
not claimed.

## Verification 2026-11-25 (work/p3-bao-20261125) — CLOSED

The 2026-11-10 fix is present on current release/1.0.0 source:
`src/compiler/90.tools/fix/rules/impl_/lint_primitive_api.spl` now applies the
body-aware discriminator `_extern_passthrough_body` (defined at line 414,
applied at lines 61 and 187) on top of the `_all_same_primitive` exemption, in
both `check_primitive_api_with_lines` and the audit path, exactly the split the
2026-11-04 triage proposed. Executed the canonical spec on this host:
`SIMPLE_LIB=src bin/simple.exe test test/system/code_quality/primitive_api_lint_spec.spl
--mode=interpreter` => 13 examples, 0 failures (AC-D1 rows green, AC-D2
extern-pass-through rows green). The "Open 2026-09-16" header is stale;
closed.

## Re-verification 2026-11-26 (`work/bf-1-compiler-hir-sem-20261126`)

Re-executed both primitive-API lint system specs on `origin/release/1.0.0`
(`SIMPLE_LIB=src`, `--mode=interpreter --timeout 60`):
- `test/system/code_quality/primitive_api_lint_spec.spl`: 13 examples, 0 failures
- `test/03_system/quality/code_quality/primitive_api_lint_spec.spl`: 9 examples, 0 failures
Disposition: `ALREADY-FIXED-VERIFIED`.

## Update 2026-11-29

- **Lane:** `lint-doctest` (`work/p3-app-lint-doctest-20261129`), verified under interim seed `f43f68c218e`.
- **Source check:** `src/compiler/90.tools/fix/rules/impl_/lint_primitive_api.spl` still implements `_extern_passthrough_body` (line 414, applied at lines 61 and 187).
- **Live test:** `SIMPLE_LIB=src bin/simple test test/03_system/quality/code_quality/primitive_api_lint_spec.spl --mode=interpreter --timeout 60` -> `13 total, 13 passed, 0 failed` (`test/system/code_quality/primitive_api_lint_spec.spl` no longer exists at that legacy path; the canonical spec is under `test/03_system/quality/code_quality/`).
- **Status:** `fixing` -> `closed` (shard `doc/08_tracking/bug/db/primitive_api_lint_ac_d1_and_ac_d2_are_contradictory_2026-08-04.sdn` updated and resealed).
