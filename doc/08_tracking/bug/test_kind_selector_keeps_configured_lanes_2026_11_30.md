# Explicit test kind retains configured complementary lanes

- **Status:** OPEN (P2) — fixing

The runner advertises one category for `--kind`, but previously translated the kind to ordinary level/documentation flags and then initialized every lane from repository configuration. With all three lanes enabled, a unit-directory request could run documentation complements; a source-doctest directory request could run specs and Markdown too.

The canonical pure lane planner now selects exactly specs for unit/integration/system/perf, Markdown for sdoctest, and source examples for spl-doctest. Main uses the same plan for listing and execution. `--whole` independently preserves global inventory scope, so `test test --whole --kind=unit` selects repository-scoped unit specs without replaying documentation lanes. Without a kind, prior config/path/flag behavior is preserved. Source BDD inspection remains solely an input to legacy source-flag routing.

Focused verification covers every internal kind with whole/list combinations, all eight configured lane combinations, and legacy named-source/Markdown/BDD behavior. One real CLI directory probe reads and parses an actual payload in a unit spec beside deliberately failing Markdown and source examples. Configuration remains unchanged with all three lanes true. Only the selected real spec may execute; the red complements are retained fixtures, not production tests or fabricated passes.

This repair does not qualify the whole repository, runtime ABI, native providers, hardware, or MC/DC. Prior green source-documentation receipts remain valid and are not replayed.

The initial four-case run passed all three pure matrices. Its directory probe used the seed's built-in fastpath, so it was invalid as canonical-planner evidence and failed the missing-lane-diagnostic oracle. The selected canonical source-entry probe then exited zero, executed exactly one real fixture successfully, reported `spec=true markdown=false source=false`, and emitted no documentation-lane headings. Its outer harness failed only a redundant print-sentinel assertion: the canonical directory runner intentionally captures passing child stdout.

The final oracle uses the exact executed-one/passed-one spec-file verdict and summary instead. All five final output oracles passed against the retained actual canonical bytes; a contradictory-count negative control was rejected. Neither the fixture nor three green matrices were replayed. This is accepted matrix plus retained CLI evidence, not a claim that a final four-case suite rerun passed. Retained canonical logs are in `build/test-artifacts/kind-lane-probe--fScRRb/` within the fixes checkout.
