# Evidence: `scv_receipt_bridge_recovery_issuer_unavailable_2026-12-19`

- **Date:** 2026-12-21
- **Branch:** `work/rel100-fix-scv-receipt-bridge-20261221`
- **Base SHA (`origin/release/1.0.0`):** `970f788a735`
- **Fix Commit SHA (`source_sha`):** `6137cda225c5b38911e9fd464a3d3cbcc262c1af`
- **Environment:** `linux-aarch64`
- **Runtime:** `/home/yoon/dev/simple/bin/local/simple` (`execution_mode=interpreter`, `backend=rust_seed`, `stage=seed`, **not** stage4 / pure_simple)
- **Seed SHA-256:** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Root Causes Found & Fixed

The original `1/2` failure (`Err: ThreePayloadFallbackV1::CorruptPayload`) was a chain of fixture omissions and two real producer API/contract gaps (the host recovery receipt issuer `issue_verified_generation_recovery_receipt_v1` had already landed in `1c7dab3da5c`):

1. **Fixture omissions in `test/01_unit/app/buildrunner/scv_semantic_validation_receipt_bridge_v1_spec.spl`:**
   - `prepared` was sealed with `ThreePayloadParentGenerationV2(generation_digest: d("placeholder"), ...)` instead of the exact `base_m_digest` / `full_m_digest`, causing `writer_semantic_scope_preflight_v1` (`semantic_scope_authority_v1.spl:394`) to return `InvalidBinding` -> `ThreePayloadFallbackV1::CorruptPayload`.
   - `base_manifest` and `full_manifest` had empty `summary_refs: []` and `rr_shard_refs: []` while binding a summary referencing non-CAS `d("sum-rr")` without `profile_digest`; `full_objects` also omitted `forward_manifest`. Updated to put real CAS `public_summary` + `reverse_reference_shard` (and `forward_manifest` in `full_objects`) with matching `profile_digest`.
   - `base_durable` / `full_durable` used synthetic `host_receipt_digest: d("host")` instead of calling `issue_verified_generation_recovery_receipt_v1(...)` (now called for both closures and released via `release_verified_generation_recovery_receipt_v1`).
   - `init_path` was `tmp + "/init.tld"`, rejected by `_physical_paths_valid_v1` (`three_payload_physical_file_broker_v1.spl:76`) with `ThreePayloadFallbackV1::ExternalFacetRequired`; renamed to `tmp + "/__init__.tld"`.
   - `full_journal.prepare` passed `"forward_manifest"` which `action_root_journal_v1.spl:_kind_v1` rejects (see follow-up note below); updated the fixture journal entry to `"public_summary"` (matching `verified_generation_reachability_v1_spec.spl` and `semantic_live_execution_r100_v1_spec.spl`).
2. **Missing opaque handle projection in `src/compiler/80.driver/cache/gateway/semantic_scope_live_owner_v2.spl`:**
   - `scv_semantic_validation_receipt_bridge_v1_spec.spl` (lines 379, 496) and `ScvSemanticValidationAdapterV1` (`scv_semantic_validation_adapter_v1.spl:30,92,203`) require a `VerifiedThreePayloadWorkerResultV2` handle, which had a private constructor and no producer method anywhere in the repo.
   - Added fail-closed `pub me result_handle_for_grant_v2(grant: LiveSemanticCompletenessV2) -> Result<VerifiedThreePayloadWorkerResultV2, ThreePayloadFallbackV1>`, mirroring all checks of `three_payload_worker_result_projection_v2` (live grant lookup, retired grant -> `ScopeGenerationMismatch`, unknown/foreign -> `AuthorityUnavailable`, `_attempt_live_at_v2`, `_attempt_accounted_bytes_v2`, `Sealed`, `worker_state` in `{ResultReady, Publishing}`, `run_serial > 0u64`, `_issuer_rows_current_v2`, `worker_result.is_some()`, `three_payload_worker_result_valid_v1`).
   - Added negative assertions in `scv_semantic_validation_receipt_bridge_v1_spec.spl` for pre-compile (`ScopeGenerationMismatch`), foreign (`AuthorityUnavailable`), and retired/cancelled (`ScopeGenerationMismatch`) grants without weakening any existing assertions.
3. **Mutually exclusive `requested_snapshot_id` prefixes in `src/compiler/80.driver/cache/gateway/scv_build_validation_receipt_v1.spl`:**
   - `snapshot_v2.spl:119,216-223` and `scv_semantic_validation_v1.spl:123` require `ScvSnapshotV2.snapshot_id` to start with `"scv-snapshot-v2-sha256-"`, while `scv_build_validation_receipt_v1.spl:28-31` only accepted `"scv-build-snapshot-v1-sha256-"`. All three callers (`cli.spl:363`, `scv_admission_v1.spl:248`, `scv_managed_session_v1.spl:391`) pass `outcome.requested_snapshot_id`, making receipt sealing impossible for any `ScvSnapshotV2`.
   - Extracted `_receipt_snapshot_id_valid_v1(snapshot_id: text) -> bool` accepting strictly `"scv-build-snapshot-v1-sha256-"` or `"scv-snapshot-v2-sha256-"` followed by a valid 64-hex lowercase digest (`three_payload_contract_digest_valid_v1`).
   - Added unit assertions in `test/01_unit/compiler/cache/scv_build_validation_receipt_v1_spec.spl` confirming valid v2 IDs seal cleanly (distinct from v1 IDs with the same digest) and malformed digests or unknown prefixes fail closed with `Err("build-receipt-snapshot-invalid")`.

## Non-Blocking Follow-Up Observation

- `src/compiler/80.driver/cache/journal/action_root_journal_v1.spl:40-41` (`_kind_v1`) does not currently include `"forward_manifest"`, whereas `src/compiler/80.driver/cache/gateway/scv_semantic_validation_adapter_v1.spl:194` requires `action.object_kind == "forward_manifest"` in `CacheCatalogProjectionV1`. Out of scope for this bug fix; noted for follow-up alignment without modifying `action_root_journal_v1.spl`.

## Verification Results (`--mode=interpreter --no-db`, `MemoryMax=4G`, `timeout 180`)

| Spec | Result | Count |
| --- | --- | --- |
| `test/01_unit/app/buildrunner/scv_semantic_validation_receipt_bridge_v1_spec.spl` | PASS (`outcome=OK`) | `2/2` (baseline `1/2`) |
| `test/01_unit/compiler/cache/scv_build_validation_receipt_v1_spec.spl` | PASS (`outcome=OK`) | `5/5` |
| `test/01_unit/compiler/cache/verified_generation_reachability_v1_spec.spl` | PASS (`outcome=OK`) | `11/11` |
| `test/01_unit/compiler/cache/semantic_live_execution_r100_v1_spec.spl` | PASS (`outcome=OK`) | `3/3` |

## Red/Green Sabotage Proofs

1. **Snapshot prefix guard (`scv_build_validation_receipt_v1.spl`):** Temporarily removed `"scv-snapshot-v2-sha256-"` from `_receipt_snapshot_id_valid_v1`. `scv_build_validation_receipt_v1_spec.spl` failed **4/5** with `called unwrap on Err: build-receipt-snapshot-invalid`. Restored via `trap EXIT`; passes **5/5**.
2. **Pre-compile/state guard (`semantic_scope_live_owner_v2.spl`):** Temporarily removed `worker_state`, `run_serial`, `worker_result`, and `_issuer_rows_current_v2` checks from `result_handle_for_grant_v2`. `scv_semantic_validation_receipt_bridge_v1_spec.spl` failed **1/2** (`outcome=ERROR`). Restored via `trap EXIT`; passes **2/2**.
