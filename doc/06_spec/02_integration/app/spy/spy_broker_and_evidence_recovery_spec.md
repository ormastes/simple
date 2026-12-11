# Spy Broker CAS Control, Commit Retry Recovery, Torn-Tail Evidence & 1,000-Session Soak

- **Source Spec:** [spy_broker_and_evidence_recovery_spec.spl](../../../test/02_integration/app/spy/spy_broker_and_evidence_recovery_spec.spl)
- **Source Hash (SHA-256):** `fdb8de460ea0a897d71469d5927958646625069b3a9a82ab42663ce96e98ab8b`
- **Status:** Active

## Purpose & Audience

Documents the 3-counter CAS control plane (`map_epoch`, `code_generation`, `activation_epoch`), idempotent commit retry recovery, `<= 4,032`-byte `*.spy.evd` prefix recovery on crash, and bounded resource steady state over 1,000 sequential sessions.

## Scope & Preconditions

- Modules covered: `spy_session_contract_v1`, `spy_evidence_codec_v1`, `spy_broker_endpoint_v1`, `nogc_async_mut.mem_tracker.lease_v1`.
- Preconditions: `SITE_PLAN_MAP_MAX_SITES_V1 = 4096`, `SPY_EVD_MAX_PAYLOAD_BYTES_V1 = 4000`.

## Primary Workflow

1. Arbitrate concurrent control writes via `expected_map_epoch` CAS, enforce the 4,096-site map limit, roll back failed preparations safely, and deduplicate retried `(request_id, request_digest)` responses.
2. Decode `*.spy.evd` streams with overflow-safe length checking before allocation, deduplicating retransmitted `(producer_incarnation, producer_seq)` records and halting cleanly at `IncompleteTail` on torn endings.
3. Open and release 1,000 sequential tracker leases verifying zero steady-state counter leakage.

## Scenarios

- Step 1: Race two writers on the same `expected_map_epoch`, force `PrepareFailedRolledBack` and 4,097-site `SiteCapacityExhausted`, replay a matching `(request_id, request_digest)`, reject a tampered digest with `ConflictDigestMismatch`, and surface `Indeterminate` on unrecovered restart state.
- Step 2: Exercise `TimedOut` followed by retry drain completion, decode a torn-tail `SPYE` binary capture with duplicate frame filtering and rejected symbol map mismatch (`BuildMismatch`).
- Step 3: Run 1,000 sequential lease acquire/release cycles and assert `mem_lease_count_v1() == 0`.

## Verification & Expected Outcomes

Only one CAS writer advances `activation_epoch`; retried identical commits return the cached receipt; truncated streams recover all valid prefix frames without promoting `IncompleteTail` to a clean pass.

## Evidence & Provenance

```text
cas_win_epoch=1; cas_lose=EpochMismatch; cap_4097=SiteCapacityExhausted; retry_recovered=true; tamper=ConflictDigestMismatch
stop_timeout=TimedOut(active=true); retry_drain=Completed; torn_tail=IncompleteTail(findings=1, dedup=1)
soak_sessions=1000; residual_leases=0
```

## Requirements Traceability

- `REQ-SPY-005` · `REQ-SPY-007` · `REQ-SPY-008` · `REQ-SPY-015` · `REQ-SPY-016` · `REQ-SAN-021`

## Unsupported Modes & Limitations

- A process crash occurring between activation commit and durable receipt flush yields `Indeterminate` coverage rather than re-issuing blind activation.

## Troubleshooting & Recovery

- If `IncompleteTail` appears when reading `*.spy.evd`, treat decoded prefix findings as confirmed defects and re-run to obtain a closed `TerminalSummary` before certifying a clean build.

## Generation History

- Generated and verified against SHA-256 `fdb8de460ea0a897d71469d5927958646625069b3a9a82ab42663ce96e98ab8b` on 2026-12-11.
