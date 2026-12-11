# Sanitizer Facade Consumer Leases, Generational Directory & Bounded Findings

- **Source Spec:** [sanitizer_facade_lease_spec.spl](../../../../test/01_unit/lib/sanitizer/sanitizer_facade_lease_spec.spl)
- **Source Hash (SHA-256):** `8ddf9e65756be8dde6e1fd0cd06dd42c492e16cff0ccb36f29a85fa1598b4d07`
- **Status:** Active

## Purpose & Audience

Specifies refcounted `TrackerConsumerLeaseV1` multi-consumer isolation, unified `san_enable_all` including LSan, generational `ObjectDirectoryV1` lifecycle transitions, and bounded finding saturation semantics for runtime engineers.

## Scope & Preconditions

- Modules covered: `nogc_async_mut/mem_tracker/lease_v1.spl`, `nogc_async_mut/sanitizer/{mod,core_engine_v1}.spl`.
- Preconditions: single authoritative mutable engine in `nogc_async_mut` with refcounted tracker leases.

## Primary Workflow

1. Acquire independent `TrackerConsumerLeaseV1` tokens for manual callers, LSan, and Spy sessions so disabling one never disables active tracking for another.
2. Track slot lifetimes (`Live -> Retired -> SlotRetired` on generation rollover), failed vs succeeded `realloc`, double-free detection, and reader pins blocking early reclamation.
3. Preserve `first_finding` outside the bounded ring buffer while incrementing saturating loss counters independently from shadow exhaustion.

## Scenarios

- Step 1: Acquire a manual lease alongside `san_enable_all()`, verify `lsan_is_enabled()` is true, disable via `san_disable_all()`, and confirm manual tracking remains active until final lease release.
- Step 2: Exercise failed `realloc` (old extent preserved), successful `realloc`, reader pin holding reclamation across `free`, double-free error detection, slot rollover past `max_generation`, and arena reset.
- Step 3: Inject 5 findings under `max_findings: 2` plus shadow budget exhaustion, preserving sticky `PROP-0` alongside exact drop and interval-loss counts.

## Verification & Expected Outcomes

Consumer leases return cleanly to `0` on final release; slot counter wrap retires old slots rather than aliasing stale handles; ring overflow retains the sticky first defect and marks shadow exhaustion visibly.

## Evidence & Provenance

```text
san_enable_all_lsan=true; count_after_san_disable=1; count_after_manual_release=0
realloc_fail=false; realloc_ok=true; double_free=freed_object; rollover_fresh_slot>5
first_finding=PROP-0; ring_len=2; dropped_reports=3; shadow_exhausted=true
```

## Requirements Traceability

- `REQ-SAN-001` · `REQ-SAN-004` · `REQ-SAN-008` · `REQ-SAN-009` · `REQ-SAN-025` · `REQ-SAN-030`

## Unsupported Modes & Limitations

- Raw external pointers lacking handle generation counters cannot detect address-reused ABA targets beyond quarantined slots.

## Troubleshooting & Recovery

- If `shadow_exhausted=true` appears in session verdicts, increase `shadow_bytes_limit` in the profile or narrow `function:` scope and rerun without partial history claims.

## Generation History

- Generated and verified against SHA-256 `8ddf9e65756be8dde6e1fd0cd06dd42c492e16cff0ccb36f29a85fa1598b4d07` on 2026-12-11.
