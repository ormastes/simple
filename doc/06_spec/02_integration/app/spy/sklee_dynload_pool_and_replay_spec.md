# SKLEE Lazy Dynload, Pool Generations, Atomic Witness & Replay Classification

- **Source Spec:** [sklee_dynload_pool_and_replay_spec.spl](../../../test/02_integration/app/spy/sklee_dynload_pool_and_replay_spec.spl)
- **Source Hash (SHA-256):** `a313b19a9051e8b42025a7595fc32a32dd0e733bd655de9ea6c358707ccb53c4`
- **Status:** Active

## Purpose & Audience

Documents on-demand dynloading of `simple_spy_analysis_plugin_v1` (zero eager loads and 1,000-cycle zero-leak lease/staging soak), symbolic pool-generation reuse across allocator relocation, byte/alignment/aliasing and FFI/SIMD/GPU capability gates, crash-safe atomic `SKLW` witness publication, Spy trace-loss correlation, and MIR/native witness replay classification.

## Scope & Preconditions

- Modules covered: `src/lib/nogc_sync_mut/trace/spy_sklee_dynloader_v1.spl`, `src/lib/common/trace/sklee_engine_v1.spl`, `src/lib/common/trace/spy_session_contract_v1.spl`.
- Preconditions: `SpySkleeDynRegistryV1` starts cold (`load_count == 0`); `z3` absence is surfaced explicitly as `SolverMissing` without breaking saved-witness replay.

## Primary Workflow

1. Initialize `spy_sklee_dyn_registry_new_v1()` (`load_count == 0`, `active_leases == 0`, `staged_dirs == 0`) and admit `simple_spy_analysis_plugin_v1` only on `spy sklee` demand via private-staged double-SHA-256 `DynLib.load_checked` or the lazy built-in provider, cleaning up staging dirs and handles on all close and error paths.
2. Execute `sklee_analyze_symbolic_pool_v1` to verify generation-tagged stale-handle detection across relocated base addresses, 2-byte unaligned OOB / partial-init / non-aliasing distinct objects, deterministic vs unknown/mismatched FFI models, and masked 4-lane gather / unmodeled GPU launch classification.
3. Publish `SKLW` witnesses via `sklee_write_witness_atomic_v1` (temp + `file_rename`), rejecting simulated crash leftovers, corrupted checksums, truncated envelopes, and mismatched `build_id` / `mir_digest` / `profile_digest` headers.
4. Replay saved witnesses via `sklee_replay_witness_v1` across checked MIR, qualified native, unavailable native, zero-return mismatch, unrelated same-line crash, and incompatible build metadata.

## Scenarios

- Step 1: Verify `load_count == 0` at init, on-demand admission (`load_count == 1`), invalid `.so` rejection with zero leftover staging dirs, `sklee_verify_dynload_zero_leak_soak_v1(1000) == true`, and `SolverMissing` when `z3` is absent.
- Step 2: Catch stale generation handles at `0x1000` and `0x900000`, verify `two_byte_oob_caught`, `partial_init_caught`, `distinct_objects_aliased == false`, unknown/version-mismatched FFI refusal, active vs inactive masked gather lanes, and unmodeled GPU launch reporting.
- Step 3: Abort `sklee_write_witness_atomic_v1` before rename (zero partial/temp files left), retry atomically, decode `SKLW` cleanly, reject tampered checksum/truncated/mismatched digests, and confirm `PartialTraceRingLoss` alongside `ConfirmedDefect`.
- Step 4: Classify `InterpreterReproduced`, `NativeReproduced`, `backend_unavailable`, `observed_return_mismatch` (zero-return injection), `unrelated_crash_same_line`, and `build_or_mir_incompatible`.

## Verification & Expected Outcomes

No symbolic engine or solver loads until explicitly requested; 1,000 open/error/close cycles finish with `active_leases == 0` and `staged_dirs == 0`; crashed witness writes leave zero partial artifacts; replay mismatches never promote false defects to reproduced status.

## Evidence & Provenance

```text
init=0|on_demand=1|closed=0|soak=true
stale=true/true|alias=false|ffi=true|gpu=true
abort_exists=false|retry=true|dec=true|ring_loss=true
mir=true|nat=true|unavail=backend_unavailable
```

## Requirements Traceability

- `REQ-SKL-001` · `REQ-SKL-004` · `REQ-SKL-005` · `REQ-SKL-006`

## Unsupported Modes & Limitations

- Unmodeled GPU launches and unknown FFI calls terminate their path as `IncompleteLimit` rather than invoking live host side effects or synthesizing concrete returns.

## Troubleshooting & Recovery

- If `sklee_witness_decode_v1` returns `build_id_mismatch`, `mir_digest_mismatch`, or `profile_digest_mismatch`, re-run `simple spy sklee run` against the current build artifact instead of replaying stale witnesses across builds.

## Generation History

- Generated and verified against SHA-256 `a313b19a9051e8b42025a7595fc32a32dd0e733bd655de9ea6c358707ccb53c4` on 2026-12-11.
