# Full-rendering reports credit fixture syntax

Status: SUPERSEDED (migrated to https://github.com/ormastes/simple-browser/blob/7a21e312b8b945b5f2ba3b36e6df8e8c425f1ee7/doc/08_tracking/bug/db/html_css_full_goal_fixture_render_credit_2026-11-30.sdn)

The browser-engine Draw-IR oracle from the November 28 sweep compares each typed inventory row with a focused witness and a declaration-free control. Its closure evidence explicitly deferred wiring the shell aggregators. The shell manifest gate still accepted tags and CSS property tokens hidden in comments. The full-rendering report copied the resulting counts into its rendered-feature fields.

On protected commit `56f0bb513fa6fbdb2ff23977f7e6a423f455c3f2`, the manifest checker exited successfully for 55 comment-only scenes and credited 105 HTML tags. The portable contract runs the same checker against genuine fixtures, HTML comments, and text, attribute, and stylesheet-comment decoys. It checks that fixture coverage does not enter the full-rendering report as rendered-feature coverage.

The full-rendering report requires a persisted verdict for each admitted tag or CSS property and value family. The record must bind the typed inventory row, production and test owners, current source, focused witness and control, and observed Draw-IR or readback artifacts. The existing in-process oracle returns an observed, structural, absent, or declined decision. Structural HTML presence can support structural coverage. Rendered-feature credit requires observed production output, and device-specific claims require readback from that device path. The shell has no admitted persisted producer for these records.
## 2026-12-03 progress (PARTIAL)

Done / verified on `release/1.0.0` (lane `C:/dev/lanes/css2`, base `f2c2124c5b8`):
- Comment-hidden credit is no longer reachable. A decoy fixture that puts all
  105 tags and the CSS declarations inside HTML comments in every scene makes
  `check-html-css-rendering-manifest-traceability.shs` exit 1 with
  `html_tag_fixture_covered_count=0` and `css_property_covered_count=0`.
- `test/01_unit/scripts/html_css_fixture_evidence_contract_test.shs` (comments
  and inert text/attribute/style-comment decoys) passes, exit 0.
- Added the comment-decoy `it` to
  `test/03_system/check/html_css_rendering_manifest_traceability_spec.spl`.
- Gate evidence paths are now POSIX (`Path.as_posix()`), so the spec's
  path assertions hold on Windows.
- The same spec had stale oracles (131 implemented CSS properties; the gate's
  canonical `CSS_SUPPORTED` set is 284, and the real fixtures cover 284/284).
  Updated to 284, mutated-case 285, and the report wording.

Remaining (not fixed, feature work):
- The full-rendering report still has no persisted per-row verdict producer.
  Every `*_rendered_count` stays 0 by design. Rendered-feature credit needs
  the Draw-IR oracle to write bound verdict records (typed inventory row, owners,
  source revision, focused witness and control, observed artifacts), and the
  shell has no such producer.
- `html_css_full_rendering_goal_status_spec.spl` still asserts 131 implemented
  and 394/263 inventory counts. It was not touched here and may be stale too.
- Verdict, `test/03_system/check/html_css_rendering_manifest_traceability_spec.spl`:
  before = `outcome=ERROR ... passed=0 failed=3` (stale 131/132 oracles, report
  wording, and CRLF-tainted evidence values); after = `outcome=OK ... passed=4
  failed=0`. The `_value_of` helper now trims values, which fixes CRLF evidence
  files on Windows.

## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- **Fixed regression:** commit `c6511de8048` ("fix(check): restore +x on html-css manifest traceability gate") had accidentally reverted `scripts/check/check-html-css-rendering-manifest-traceability.shs` to a pre-`012f4283c5a` copy, dropping `FixtureStructure`, `evidence_scope=fixture-structure`, and `as_posix()`. Restored `461c11bc2ce` content with `+x` (`100755`).
- **Verified post-edit:**
  - `sh test/01_unit/scripts/html_css_fixture_evidence_contract_test.shs` -> `PASS` (exit 0; was exit 1).
  - `test/03_system/check/html_css_rendering_manifest_traceability_spec.spl --mode=interpreter` -> `4 total, 4 passed, 0 failed` (was 2 passed, 2 failed).
- **Remaining:** persisted per-row Draw-IR render-oracle verdict producer (`*_rendered_count=0` by design) and `check-html-css-sspec-traceability.shs` (`evidence-blocked`). Status stays `open`.
