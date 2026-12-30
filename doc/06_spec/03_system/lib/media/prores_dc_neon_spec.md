# AArch64 ProRes ASIMD DC reconstruction

The Linux AArch64 scenario invokes `scripts/check/check-prores-dc-aarch64-neon.shs`. Set `SIMPLE_BIN` to the native Simple compiler if the worktree has no `bin/simple`. The launcher reads `AT_HWCAP` and requires ASIMD before entry. Its check belongs to the native hardware lane.

The first fixture compares four packed signed DC coefficients with scalar reconstruction. It visits every signed 16-bit value in each lane, permuting the neighboring values. The second fixture calls the checked batch provider with the six independent FFmpeg reference values from the scalar reconstruction specification. It checks an empty batch, a two-element tail and an invalid value after a full group.

The module accepts inverse-quantized DC coefficients for blocks already known to have zero AC. The kernel performs both rounding shifts, the level shift and clipping in AArch64 vector registers. The checked entry returns one repeated sample per block. Frame parsing, inverse quantization, AC reconstruction and presentation are outside this measurement.
