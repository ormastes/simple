# MSan Two-Plane Shadow, TSan FastTrack & LSan Reachability Engines

- **Source Spec:** [msan_tsan_lsan_engines_spec.spl](../../../../test/01_unit/lib/sanitizer/msan_tsan_lsan_engines_spec.spl)
- **Source Hash (SHA-256):** `e541ddbb34f878b63df6a2a18ddc85a46a24f6c2804f5bb22fa49122b7aea69c`
- **Status:** Active

## Purpose & Audience

Documents the three history-dependent sanitizer engines (`MsanTwoPlaneLeafV1`, `TsanFastTrackEngineV1`, `LsanReachabilityScannerV1`) and their degradation rules under partial history or resource exhaustion.

## Scope & Preconditions

- Modules covered: `nogc_async_mut/sanitizer/{msan_two_plane_v1,tsan_fasttrack_v1,lsan_reachability_v1}.spl`.
- Preconditions: bounded leaf/clock/mark-queue limits configured per Spy session.

## Primary Workflow

1. Track per-byte initialization across lazy 4 KiB `(defined_plane, uninit_plane)` bit planes, using snapshot-buffered `memmove` across page boundaries and signed FFI short-read summaries.
2. Track logical task vector clocks (`task_gen`) across worker migrations, upgrading `read_epoch` to `shared_readers` on concurrent reads and matching release/acquire tokens strictly.
3. Run bounded root reachability classifying `PreciselyReachable`, `ConservativelyReachable`, `UnmarkedUnreachable`, or `DowngradedIncomplete` on queue overflow.

## Scenarios

- Step 1: Perform overlapping cross-page `memmove` across offset 4096, reject negative FFI return (`-5 -> 0 bytes initialized`), verify short read (`4 bytes`), and prove zero bit-plane overlap `(defined & uninit) == 0`.
- Step 2: Exercise 3-task shared readers, mismatched synchronization tokens, relaxed atomics (emitting no ordering edge), and mid-run pre-attach `partial_history=true` flagging.
- Step 3: Execute reachability with `ConservativeInterior` pointers, then force mark-queue overflow (`limit=2`) verifying `downgraded_incomplete=true` with zero false unreachable IDs.

## Verification & Expected Outcomes

All 2-plane invariants hold without aliasing `(Defined, KnownUninitialized, UnknownHistory)`; FastTrack reports unordered races accurately while ignoring relaxed atomic noise; LSan never misreports queue overflow as leak evidence.

## Evidence & Provenance

```text
msan_disjoint_invariant=true; ffi_neg=-5 -> 0 bytes; ffi_short=4 bytes
tsan_shared_reader_race=true; tsan_disjoint_clean=true; pre_attach_partial=true
lsan_unreachable=1; lsan_conservative=1; overflow_downgraded=true; false_unreach=0
```

## Requirements Traceability

- `REQ-SAN-012` · `REQ-SAN-014` · `REQ-SAN-015` · `REQ-SAN-016` · `REQ-SAN-017` · `REQ-SAN-026` · `REQ-SAN-027` · `REQ-SAN-029` · `REQ-SPY-010`

## Unsupported Modes & Limitations

- Late attach or missing foreign thread root maps downgrade completeness to `DowngradedIncomplete` / `partial_history=true` rather than asserting full coverage.

## Troubleshooting & Recovery

- For downgraded reachability or partial TSan history, launch from session startup (`mode: launch`) with complete sync adapters and raise the mark-queue limit.

## Generation History

- Generated and verified against SHA-256 `e541ddbb34f878b63df6a2a18ddc85a46a24f6c2804f5bb22fa49122b7aea69c` on 2026-12-11.
