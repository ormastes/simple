# Array.contains rejects exact highword i64 values retained by typed equality

- **ID:** `array_contains_highword_i64_identity_2026_11_30`
- **Status:** OPEN (P2)
- **Severity:** P2
- **Filed:** 2026-11-30
- **Updated:** 2026-11-30
- **Location:** `src/lib/nogc_sync_mut/test_runner/process_tracker.spl:36`
- **Reproducer:** `src/lib/nogc_sync_mut/test_runner/process_tracker.spl`

## Symptom and Notes

- P1 lazy5 build156d68b cycle4 actual owned token4611686018427387904: stored element equals incoming scalar, typed loop matches1, Array.contains false immediately after registration. Literal and reparsed i64 arrays preserve2^62 and2^62+1 distinctly; scalar equality and typed loops succeed while contains rejects both. Real --version child tree_reapedtrue exit0; membershipfalse prevents canonical untrack and retains admission slot. Receipt development-policy/pool-owner-representation/receipt.sdn and body-markers.log;5.01s; exact temporary-source restoration; no reset.
- Tracker workaround uses shared explicit typed i64 identity lookup for dedup and lifecycle membership, exact scalar identity for removal. Generic Array.contains remains OPEN; no broad language fix or native qualification claimed.

## Difficulty

- Level 3: Inspect runtime generic equality representation without truncating opaque owner tokens
