# Game SDK Perf, Soak & Live Vulkan Timing Qualification

> Provides executable qualification evidence for TODO 1572 covering host restart

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Game SDK Perf, Soak & Live Vulkan Timing Qualification

Provides executable qualification evidence for TODO 1572 covering host restart

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-QUAL-PERF-024 |
| Category | Game SDK Qualification |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Source | `test/03_system/app/game/feature/game_sdk_perf_soak_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Provides executable qualification evidence for TODO 1572 covering host restart
soak (Q07), audio mixer limiter and device-loss soak (Q04), G8 dense picking
parity and bounded event-queue overflow/resync (A07/A18/A21), and live physical
Vulkan `Engine2D` vs software frame timing with strict readback verification.

## Scope, Assumptions and Preconditions
- **Scope:** `src/app/game_suite/qual_bench.spl`, `Game2D`, `Game3D`, `AudioBusMixer`, `SpatialPicker`, `BoundedEventQueue`, and `Engine2D` (`vulkan` and `software`).
- **Preconditions:** `SIMPLE_LIB=src` and a host with a physical Vulkan GPU (`NVIDIA GB10`) for the strict Vulkan timing probe.

## Overview
1. Run 25 create/step/close/recreate cycles on both Coin Garden (`Game2D`) and Sky Steps (`Game3D`), asserting closed state, zero residual claims/overlaps, and stale-handle rejection.
2. Run 10,000 audio soak frames across multi-bus cues, mute toggles, spatial attenuation, device loss, injected NaN values, and over-range amplitudes, asserting zero clipped, zero nonfinite, and zero underrun samples plus caption survival during loss.
3. Run 220 dense G8 swarm entities across 60 pick ticks verifying exact CPU vs SIMD vs GPU-fallback parity, stale receipt rejection, pointer-move coalescing, and non-coalescible edge overflow/resync recovery.
4. Run 20 strict `Engine2D` frames at 64x64 on both `vulkan` and `software`, printing measured p50/p95/p99/max/mean microseconds and verifying `device_readback`, positive `device_identity`, and zero pixel mismatches.

## Syntax
```simple
use app.game_suite.qual_bench.{
    run_host_restart_soak, run_audio_mixer_soak,
    run_g8_dense_pick_soak, run_vulkan_engine2d_timing_probe
}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple test test/03_system/app/game/feature/game_sdk_perf_soak_spec.spl
```

## Troubleshooting and Evidence
- All measured numbers are printed verbatim to stdout and archived in `doc/08_tracking/evidence/game_sdk_perf_vulkan_aot_2026-12-20.sdn`.
- RC.74 `linux-aarch64` `--aot` / `native-build` probe evidence is recorded in the same SDN file.

## Compatibility and limitations
Executed on the `linux-aarch64` host (`NVIDIA GB10`); 60-minute continuous soak and cross-OS lanes remain separate qualification runs.

## Scenarios

### Game SDK Perf, Soak & Live Vulkan Qualification

#### passes 25 restart soak cycles on Game2D and Game3D with stale handle rejection (Q07)

- Execute 25 create/step/close/recreate cycles on Coin Garden and Sky Steps
   - Expected: res.ok is true
   - Expected: res.cycles_completed equals `25`
   - Expected: res.game2d_closed_ok equals `25`
   - Expected: res.game3d_closed_ok equals `25`
   - Expected: res.stale_handles_rejected equals `50`
   - Expected: res.max_claimed_after_open equals `0`
   - Expected: res.max_overlaps_after_open equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Execute 25 create/step/close/recreate cycles on Coin Garden and Sky Steps")
val res = run_host_restart_soak(25)
print("PERF_RESTART_SOAK cycles=" + res.cycles_completed.to_text() + " g2d_closed=" + res.game2d_closed_ok.to_text() + " g3d_closed=" + res.game3d_closed_ok.to_text() + " stale_rejected=" + res.stale_handles_rejected.to_text() + " max_claimed=" + res.max_claimed_after_open.to_text() + " max_overlaps=" + res.max_overlaps_after_open.to_text() + " elapsed_us=" + res.elapsed_us.to_text() + " ok=" + res.ok.to_text() + " err=" + res.error_msg)
expect(res.ok).to_equal(true)
expect(res.cycles_completed).to_equal(25)
expect(res.game2d_closed_ok).to_equal(25)
expect(res.game3d_closed_ok).to_equal(25)
expect(res.stale_handles_rejected).to_equal(50)
expect(res.max_claimed_after_open).to_equal(0)
expect(res.max_overlaps_after_open).to_equal(0)
```

</details>

#### passes 10000 audio mixer soak frames with zero clipping, NaN, or underruns (Q04)

- Drive AudioBusMixer across mute, attenuation, device loss, NaN, and over-range inputs
   - Expected: res.ok is true
   - Expected: res.frames_processed equals `10000`
   - Expected: res.clipped_samples equals `0`
   - Expected: res.nonfinite_samples equals `0`
   - Expected: res.underrun_count equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Drive AudioBusMixer across mute, attenuation, device loss, NaN, and over-range inputs")
val res = run_audio_mixer_soak(10000)
print("PERF_AUDIO_SOAK frames=" + res.frames_processed.to_text() + " cues=" + res.cues_emitted.to_text() + " captions=" + res.captions_recorded.to_text() + " captions_during_loss=" + res.captions_during_loss.to_text() + " clipped=" + res.clipped_samples.to_text() + " nonfinite=" + res.nonfinite_samples.to_text() + " underruns=" + res.underrun_count.to_text() + " nan_sanitized=" + res.nan_inputs_sanitized.to_text() + " overrange_clamped=" + res.overrange_inputs_clamped.to_text() + " elapsed_us=" + res.elapsed_us.to_text() + " ok=" + res.ok.to_text())
expect(res.ok).to_equal(true)
expect(res.frames_processed).to_equal(10000)
expect(res.clipped_samples).to_equal(0)
expect(res.nonfinite_samples).to_equal(0)
expect(res.underrun_count).to_equal(0)
expect(res.nan_inputs_sanitized).to_be_greater_than(0)
expect(res.overrange_inputs_clamped).to_be_greater_than(0)
expect(res.captions_during_loss).to_be_greater_than(0)
```

</details>

#### verifies G8 dense swarm pick parity and bounded event queue overflow/resync (A07/A18/A21)

- Run 220 dense targets across 60 ticks checking CPU/SIMD/GPU-fallback parity and queue resync
   - Expected: res.ok is true
   - Expected: res.entities equals `220`
   - Expected: res.ticks equals `60`
   - Expected: res.parity_mismatches equals `0`
   - Expected: res.gpu_fallbacks equals `60`
   - Expected: res.stale_receipts_rejected equals `1`
   - Expected: res.resync_recovered is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run 220 dense targets across 60 ticks checking CPU/SIMD/GPU-fallback parity and queue resync")
val res = run_g8_dense_pick_soak(220, 60)
print("PERF_G8_PICK_SOAK entities=" + res.entities.to_text() + " ticks=" + res.ticks.to_text() + " total_picks=" + res.total_picks.to_text() + " parity_checks=" + res.parity_checks.to_text() + " mismatches=" + res.parity_mismatches.to_text() + " gpu_fallbacks=" + res.gpu_fallbacks.to_text() + " stale_rejected=" + res.stale_receipts_rejected.to_text() + " moves_sent=" + res.move_events_sent.to_text() + " moves_coalesced=" + res.move_events_coalesced.to_text() + " edge_overflows=" + res.edge_overflows.to_text() + " resync_recovered=" + res.resync_recovered.to_text() + " elapsed_us=" + res.elapsed_us.to_text() + " ok=" + res.ok.to_text())
expect(res.ok).to_equal(true)
expect(res.entities).to_equal(220)
expect(res.ticks).to_equal(60)
expect(res.parity_mismatches).to_equal(0)
expect(res.gpu_fallbacks).to_equal(60)
expect(res.stale_receipts_rejected).to_equal(1)
expect(res.move_events_coalesced).to_be_greater_than(0)
expect(res.edge_overflows).to_be_greater_than(0)
expect(res.resync_recovered).to_equal(true)
```

</details>

#### measures 20 strict Vulkan Engine2D frames vs software with device_readback parity

- Probe and benchmark 20 frames at 64x64 on physical Vulkan GPU vs software backend
   - Expected: res.vulkan_available is true
   - Expected: res.vulkan_readback_source equals `device_readback`
   - Expected: res.vulkan_mismatches equals `0`
   - Expected: res.software_mismatches equals `0`
   - Expected: res.ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Probe and benchmark 20 frames at 64x64 on physical Vulkan GPU vs software backend")
val res = run_vulkan_engine2d_timing_probe(20, 64, 64)
print("PERF_VULKAN_PROBE frames=" + res.frames.to_text() + " size=" + res.width.to_text() + "x" + res.height.to_text() + " vk_avail=" + res.vulkan_available.to_text() + " vk_status=" + res.vulkan_probe_status + " vk_backend=" + res.vulkan_backend_name + " vk_source=" + res.vulkan_readback_source + " vk_handle=" + res.vulkan_backend_handle.to_text() + " vk_dev_id=" + res.vulkan_device_identity.to_text() + " vk_mismatches=" + res.vulkan_mismatches.to_text() + " vk_p50_us=" + res.vulkan_p50_us.to_text() + " vk_p95_us=" + res.vulkan_p95_us.to_text() + " vk_p99_us=" + res.vulkan_p99_us.to_text() + " vk_max_us=" + res.vulkan_max_us.to_text() + " vk_mean_us=" + res.vulkan_mean_us.to_text() + " sw_backend=" + res.software_backend_name + " sw_source=" + res.software_readback_source + " sw_mismatches=" + res.software_mismatches.to_text() + " sw_p50_us=" + res.software_p50_us.to_text() + " sw_p95_us=" + res.software_p95_us.to_text() + " sw_p99_us=" + res.software_p99_us.to_text() + " sw_max_us=" + res.software_max_us.to_text() + " sw_mean_us=" + res.software_mean_us.to_text() + " ok=" + res.ok.to_text() + " err=" + res.error_msg)
expect(res.vulkan_available).to_equal(true)
expect(res.vulkan_readback_source).to_equal("device_readback")
expect(res.vulkan_backend_handle).to_be_greater_than(0)
expect(res.vulkan_device_identity).to_be_greater_than(0)
expect(res.vulkan_mismatches).to_equal(0)
expect(res.software_mismatches).to_equal(0)
expect(res.ok).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md`


</details>
