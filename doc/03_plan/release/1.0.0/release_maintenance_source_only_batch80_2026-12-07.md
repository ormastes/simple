# Phase 1 source-only index batch 80 — 2026-12-07

80 additional exact metadata-only notes preserve canonical identity, priority, lifecycle and historical source-line evidence. All referenced source files exist; 21 records have exact cited tests and 59 have no exact cited test, explicitly recorded as such. No test execution or bug resolution is implied. Ambiguous and security-sensitive records were excluded.

- Canonical evidence revalidated at merged #15213 (`af18190e0dabb4b15ce59e6beb802b899726afab`), remote snapshot `ee46d000a930cf17b579c049acccca314227ce6c`, and candidate worktree base `aa3759c3c31aedcc4993f38edb68d361e33fcd55`.
- Existing exact registration checker on the pinned `dcf9d3a9` overlay: 865 to 785 findings, exact 80 expected row identities removed, zero additions. Remaining 603 unregistered documents and 182 rows lacking exact documents; audit exit 1 is expected while those remain.
- Candidate checker log SHA256 `6bbacc9ad4bb8658706b453f3ba510a4e66783adb3952df45b156cce2d90f1de`.
- Evidence: `inputs_2026-12-07/phase1_source_only_index_batch80_safe_sol.sdn`, `inputs_2026-12-07/phase1_remaining_registration_queue_source_only_batch80_candidate_sol.sdn`.

## Phase 6 verified tooling repair

PR #15206 (`e26cbf83777b7ae3fc8cbf40b824f5943131dfac`) fixed markerless profiler clock origins outside the measured process lifetime. The added regression failed before the fix on both outside endpoints, then all 3 Python tests passed; independent review zero P0/P1 and 16 mandatory push gates passed. A separate worker-phase lifetime attribution defect remains open for focused remediation.
