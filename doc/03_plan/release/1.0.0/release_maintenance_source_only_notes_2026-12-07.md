# Phase 1 source-only registration notes — 2026-12-07

32 source-only records have unique canonical IDs, exact valid rows, existing source and test references, and no matching document. The candidate preserves each historical priority, status and line reference. No alias, bug closure, fix or runtime test claim is made. Sensitive, admission-related and ambiguous candidates were excluded.

- Revalidated at merged #15157 (`56a88a0a215d06edf8c32861370200d4347dd802`) and release `1395bba317e21b64b835c0c2826cf998a9376324`.
- Actual existing registration checker on the pinned `dcf9d3a9` overlay: 897 to 865 (32 exact expected IDs removed, zero additions). The remaining findings comprise 603 unregistered documents and 262 rows lacking exact documents. Exit 1 remains expected for outstanding findings; this is not a global audit pass.
- Checker candidate log SHA256: `b8b1eb10bfa065a6e2eb7f1e95c130b75658683ad8a4c2b9c7f0640ce1704b3e`.
- Evidence: `inputs_2026-12-07/phase1_source_only_index_safe_revalidated_sol.sdn` and `inputs_2026-12-07/phase1_remaining_registration_queue_source_only_candidate_sol.sdn`.

Phase 7: cross-platform workflow `47740905221` was cancelled before jobs started. Concurrent release workflow `47759277307` is pending; `47718443887` was in progress for macOS and SimpleOS at observation, with Linux host preparation cancelled. These observations do not qualify any environment or activate deferred TODOs.
