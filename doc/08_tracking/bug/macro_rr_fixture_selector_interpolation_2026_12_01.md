# Macro RR generated selector interpolation

Status: FIXED (P2) — verified all 6 generated selective-import fixture strings use `{{...}}`; `macro_rr_invalidation_edit_rebuild_spec.spl` (10/10 PASS) and `macro_rr_fixture_selector_prevention_spec.spl` (1/1 PASS, seed interpreter).

The original Frozen8c child31 reported 0 passed / 10 failed: ordinary fixture strings interpolated selective-import names in the outer test scope before reaching inventory. Exactly six generated selectors now use doubled literal braces. Original imports, APIs, tags, case bodies and assertions remain unchanged; production code is unchanged.

The repaired original full-file explicit-path P1 run reached its 300-second deadline (terminal elapsed 305.6 seconds, exit 1); this is a timeout, not a passing verdict. Two byte-exact diagnostic partitions subsequently executed five original cases each, reporting 1 passed / 4 failed each: combined 2 passed / 8 failed, all ten extracted case bodies executed. Partition proofs retain unchanged case bytes and no overlap or missing case. These diagnostics do not qualify the original full-file execution or native execution. The existing in-development tag remains unchanged. No green replay, claim retry or native qualification is inferred.

Retained evidence: build/verify/windows-whole-tests-20261130/macro-rr-selector-repair/{test-attempt-1,partition-attempt-1,partition-static-proof.sdn,metadata-final}. Fixture snapshots demonstrate setup progressed; they do not establish individual case passes.

Canonical manual generation and the final source-currentness scan completed with exit 0 against source SHA-256 994855613e0386183f2a81c74dd588371879a9a6452500917ccea994f8598e25. Exit 0 is not verification PASS: final scan reports score 49/100, six findings and one blocker SSDOC-TRC-003 (11 declared requirements without scenario bindings). The generated manual embeds its separate generation-time scorecard with eight findings and the same blocker; the two scorecards are not interchangeable. Original-file, native and release qualification remain pending.
