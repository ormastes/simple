# CSO-05: Worker Routing, Receipt Verification, UID Idempotency & Quota Gates

Integration specification covering `REQ-CSO-05` (`src/app/orchestrator/caret_worker_dispatch_v1.spl`).

## Scenarios Verified

1. **Direct-Local Disable & Explicit Worker Routing**: Verifies `direct_local_disabled: true` rejects `"local"` targets (`direct-local-launch-disabled`), refuses empty target without opt-in `auto_place` (`worker-unknown`), routes explicit `"sim-a"` targets into `IntentRetained` with canonical SHA-256 `plan_digest` and reserved capacity, and skips `"local"` during opt-in `auto_place`.
2. **Mismatched Receipt Rejection**: Confirms receipts with mismatched `worker_id`, `plan_digest`, or `request_uid` return `Err("worker-receipt-mismatch")`, mark the allocation `Uncertain` via checked transition, and never promote to `Running`.
3. **UID Idempotency vs Changed-Content Pinning**: Verifies identical retries under an active `request_uid` return the existing `plan_digest` without double-reserving quota, while reusing the same `request_uid` with altered plan fields fails closed (`launch-uid-content-changed`).
4. **Quota, Concurrency & Freshness Gates**: Verifies `probe_host`, `list_hosts`, and `prepare_launch` reject `worker-stale`, `worker-placement-expired`, `worker-draining`, `worker-revoked`, and `worker-quota-exhausted` (CPU, memory, and concurrent launch caps).
5. **Canonical SDN Codecs & Bounded Framed TCP RPC**: Verifies launch-plan, worker-receipt, and inventory SDN encode/decode roundtrips plus bounded line-count framed TCP request/reply transmission and fail-closed connect errors.
