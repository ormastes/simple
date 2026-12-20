# IDE cuda lane: JIT frame outliers seen on the font-atlas holder tree (2026-12-01)

**Status:** open, unexplained. **Severity:** P3 (perf ratchet flake; 0 px in
every run).

## Observation

`SIMPLE_JIT_SPEC_ENTRY=1 simple run test/05_perf/gui/gpu_offload_ide_perf_spec.spl`,
seed sha256 `db800f2d82523104`, GPU perf lock, alternating order, host load
21-33 from other lanes. Steady-frame median of the `cuda` lane, ms:

| tree | runs |
|---|---|
| base (`f47ed73a8d1`, then `2f722158ef5`) | 93, 67, 91, 55, 53, 57, 52, 84, 63, 50, 82, 50 |
| font-atlas holder (PR #13303, `61af667ac61` and its pre-rebase twin) | 284, 82, 337, 53, 55, 62, 49, 111, 50, 51 (plus 2 runs where cuda was "not exercised (probe not initialized)") |

Three runs on the holder tree went over `ide_cuda_jit_permille` (3914): 11206,
13372, 4797. No base run went over it, though the highest base run reached 3718.
The medians match (about 52 ms on both trees). The `vulkan` and `cuda_vulkan`
lanes show no difference, and every run had 0 mismatches.

## What was checked

- Both trees show the same demotion line (`reason=hybrid-interp-splice`) in
  the slow runs and in the normal ones.
- `backend_cuda._upload_font_atlas_for` keys the device atlas on owner
  identity and `atlas_generation`, never on array identity, so a switch
  that keeps the same array does not change what it uploads.
- Load did not separate the slow runs from the normal ones (25-33 in both). Another
  process held the GPU in some runs, and the cuda probe failed to initialize
  twice, which points at device contention on this host.

## Next

Re-run on an idle host with a per-phase cuda timer (upload, launch, sync,
readback) on both trees before attributing it to the holder change.

## Addendum 2026-12-06 (lane p3-k2) — still blocked (needs idle GB10 CUDA host; unclaimed)

Still unexplained; no lane has claimed the re-run. Needed setup: an **idle
GB10 (aarch64) CUDA host** (the observations were taken at load 21-33 with
another process on the GPU), a per-phase cuda timer (upload, launch, sync,
readback), and alternating base (`f47ed73a8d1`) vs font-atlas holder
(`61af667ac61`) runs under the GPU perf lock before the outliers can be
attributed to the holder change or to device contention. Not reproducible from
this Windows lane.
