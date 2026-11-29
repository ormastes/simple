# Debug Spy Mode Performance Specification Manual

## Scope

Executable benchmark and regression specification for Simple's Debug Spy Mode:
- `trace_profile_fold_v1` (`src/lib/common/trace/observer_profile_v1.spl`)
- `XraySpyV1` (`src/lib/nogc_sync_mut/trace/xray_spy_v1.spl`)
- `BmSpyDrainV1` (`src/lib/nogc_sync_mut/trace/bm_spy_drain_v1.spl`)
- `DebugServiceV1` (`src/lib/common/debug/service_v1.spl`)

## Run Command

```bash
SIMPLE_LIB=src bin/simple test test/05_perf/app/debug/debug_spy_mode_perf_spec.spl --mode=interpreter
```

## Scenarios

1. **Deep multi-context profile folding (`trace_profile_fold_v1`):** Folds 2,000 nested `Entry`/`Exit` records across 4 contexts and depth 20, checking zero unmatched exits and emitting `[spy-bench] trace_profile_fold_v1_2000_d20`.
2. **Multi-batch spy ingestion & formatting (`XraySpyV1`):** Ingests 40 batches across 8 contexts with periodic `Loss` records, verifies `lost()`, `log_lines()`, and `profile()` invariants, and prints `[spy-bench]` timing lines.
3. **Bare-metal spy ring drain (`BmSpyDrainV1`):** Emits 240 edges through `bm_spy_emit`, drains to `TraceEventV1`, and folds into a profile.
4. **Windowed debug service authorization (`DebugServiceV1`):** Runs 4,500 `authorize_at` calls past the 4,096 receipt retention bound and verifies bounded receipt count and latency.
