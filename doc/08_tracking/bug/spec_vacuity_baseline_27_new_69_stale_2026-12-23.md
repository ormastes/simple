# The baseline of `check-spec-vacuity.shs` does not describe the tree: 27 new, 69 stale

**Status:** closed (fixed 2026-12-31, Lane 9). All 19 `F2_PENDING_STUB` specs restored or dead stubs removed, all 7 `F1_EXPECT_TAIL` specs fixed with explicit matchers, `.expect(...)` / `fn expect(...)` false positives eliminated in `check-spec-vacuity.shs` with `LC_ALL=C`, and all 70 stale baseline entries dropped (`sh scripts/check/check-spec-vacuity.shs` PASS: 0 new vacuous findings, 0 stale entries).
**Date:** 2026-12-23

`sh scripts/check/check-spec-vacuity.shs` fails with 27 findings that are not in
`scripts/check/spec_vacuity_baseline.txt` and 69 entries that match nothing any more. The baseline was not regenerated:
that would hide the 19.

**Who added them:** not answerable here. All 27 files come from the squash commit 7a26d97c111 (2026-12-20, "history
before 2026-12-18"), as does the baseline.

## 19 real empty specs (F2)

Each file begins with one case `skipped` that holds `val pending_reason = "..."` and checks that this text is not empty.
It counts as passed. In 17 files this case is all there is; the former cases are commented out. In two
(`context_params`, `parser_option_coverage`) live cases follow, so only that first case is empty.

| specs | reason in the file |
|---|---|
| `app/desugar/`: context_params, forwarding, rewriter_constants, rewriter_static_calls, static_constants, static_methods_desugar, struct_defaults, trait_static_dispatch | functions/imports not available |
| `compiler/type_inference/`: bidirectional, expr_inference, module_check, stmt_check | the same |
| `compiler_core/`: lexer, parser_option_coverage | out of memory through the numbered directories |
| `app/mcp_unit/`: mcp_completions_intensive, prompts_compiled | other behaviour in the interpreter |
| `lib/common/`: error_core, error_format, error | a field, a variable and the extern `capture_backtraces` not found |

All paths are below `test/01_unit/`. The desugar modules exist (`src/app/desugar/*.spl`), so those 8 can probably come back
with their imports. The type inference specs import `compiler.type_system.*` and `compiler.inference.*`, which do not
exist under these names.

## 8 weak but not empty (F1)

`expect(x)` without a matcher on a bool: `mcdc_unavailable_degrade`, `tldr_fallback_note_stderr`, `required_comment_parse`,
`wa_src_lane4_workaround_audit`, `wm_scene`, `dock`, `math_autograd_runtime`. Such a check does fail: with the Rust seed
(21c05364c248) `expect(false)`, a false call, `not true` and nil are all red. By reading, the self-hosted `expect(bool)` fails too,
and `expect` of any other type without a matcher always fails. They only give a poor message.
`f64_option_inline_layout` has no such line: `c.expect("m")` there is the method of Option. That is a false finding of the check.

## 69 stale entries

50 name files that are gone; 19 name files that exist and no longer match. They hide nothing and can be dropped.

## Next

1. Bring back the commented cases, desugar first, or delete a file whose subject is gone.
2. Give the 7 specs a matcher; teach the check that `.expect("...")` is a method call.
3. Then drop the stale entries by hand. The check runs only in the extended CI job (`repo-hygiene.yml`), which is not required, so its red
state stopped nobody.
