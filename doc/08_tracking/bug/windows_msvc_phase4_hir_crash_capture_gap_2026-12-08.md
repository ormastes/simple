# Windows MSVC Phase4 HIR worker crash diagnostics gap (2026-12-08)

Status: OPEN, exact producer crash cause unknown. Diagnostic-only capture hook
implemented; not yet exercised on a hosted runner.

## Observed failure

Hosted phase ladder run 47833123523, selected Windows MSVC job 146676930784,
attempted Phase4 using the published RC75 Phase3 compiler with one file worker.
At 14:55:54 UTC the worker exited -1073741819 (0xC0000005), attributed to
HIR lowering in lib.nogc_sync_mut.simd_crypto. The retained HIR ledger has
312 PASS and one CRASH; the failed receipt has hir_start_ms=4498575,
hir_done_ms=-1, deps_ready_ms=-1, mir_done_ms=-1, obj_done_ms=-1,
status=FAILED, no object. The MIR ledger has 311 PASS; BuildCache has 272
records. The coordinator continued closure requests until timeout 124,
quiescent=1, admission=none. No Phase4 handoff exists.

Diagnostic artifact 16095331653 retained the truncated log and committed
cache, but not the full 433517-byte worker stderr named at
native-build-stderr-6412-1.log, the realized producer bytes, or a native dump.
The exact crashing stack and expression are unavailable. The transient crash
and final deadline are separate observations, not a timeout-only failure.

## Diagnostic contract

Manual dispatch may opt in with windows_crash_capture=true (default false).
After compiler resolution, the authorized build arms the existing bounded
Windows WER helper for the actual producer and records its path, SHA256,
size and available symbols; it does not replay or guess a compiler. Historic
pinned source without a compatible hook emits explicit unavailable evidence.
The watchdog's original exit status and cache-save policy remain authoritative.

Collection is outside the supervised climb. It restores WER even when process
quiescence is unavailable; only confirmed quiescence admits dump inspection.
Raw dumps, private registry snapshots and producer sidecars remain in runner
temporary storage. The diagnostic artifact includes only bounded summaries and
the complete specifically named worker stderr if its original file and
advertised length are verified; otherwise it records unavailability.

The static fixture validates wiring and boundaries. The Windows collector
fixture uses an adjacent mocked restoration helper in an isolated temporary
scope (no WER state mutation). It exercises stale marker and output failure,
nonquiescent restoration, exact and oversized stderr, malicious path spellings,
and reparse sources. Neither fixture establishes native capture, a successful
build, a fixed crash, or Phase4 qualification.
