# wine_process_tls_dispatch_spec pre-existing RED — missing VM write-readback evidence token
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Date: 2026-08-27
- Spec: `test/system/app/simpleos/feature/simpleos_wine_process_tls_dispatch_spec.spl`
- Status: OPEN (pre-existing at HEAD, proven below)

## Evidence
HEAD restore (`git show HEAD:<spec>`) run 2026-08-27:

    Results: 2 total, 1 passed, 1 failed

Failing scenario: "should require PEB/TEB VM byte-write readback before TLS
callback dispatch record" — the gate evidence string lacks the expected token
`VMWriteReadback:PEBTEBLayoutBytes...` (full expected/actual pair in the run
log; the actual evidence enumerates gate names but no VMWriteReadback marker).

## Context
Recorded during the sspec modernization batch. The only edit applied was
re-indenting a misplaced `# @req REQ-037` comment into the `it` body
(TRC-003) — comment-only; HEAD baseline above proves the red predates it.
Spec left RED per testing rules (score rose 49 -> 89 on the traceability fix;
the failing assertion was not weakened).

## Unblock condition
The PEB/TEB write-gate path must emit the documented
`VMWriteReadback:PEBTEBLayoutBytes*` evidence token (or the spec's expected
token must be reconciled with the gate's actual evidence vocabulary by the
feature owner).


## Triage 2026-11-13 (P3 tools lane)
No code change this lane; the record stands — pre-existing RED (HEAD baseline
1 failed of 2 before the only edit, which was comment-only). The unblock
condition is unchanged: the PEB/TEB write-gate path must emit the documented
`VMWriteReadback:PEBTEBLayoutBytes*` evidence token, or the feature owner
reconciles the spec's expected token with the gate's actual evidence
vocabulary. Owner-lane work.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Verified FIXED at tip. The gate now emits the documented token: the success
path of `wine_peb_teb_apply_layout_byte_writes`
(`src/lib/common/wine_peb_teb.spl:261`) appends
`VMWriteReadback:PEBTEBLayoutBytes` to the operations evidence, which flows
through `_wine_process_full_image_peb_teb_vm_write_evidence` into the dispatch
record. The spec runs green: `declared>=2 executed=2 passed=2 failed=0`, both
scenarios including "should require PEB/TEB VM byte-write readback before TLS
callback dispatch record". Unblock condition met; no in-lane change.



## Addendum 2026-11-28 — lane p3-we
Re-verified (seed simple-local-20261127l.exe): test/03_system/app/simpleos/feature/simpleos_wine_process_tls_dispatch_spec.spl executed=2 passed=2 failed=0. Closed.
