# Web text-heavy page at 3840x2160 on vulkan / cuda_vulkan exceeds 12 GB (2026-12-01)

**Status:** open. **Severity:** P2 (4K only; no wrong pixels observed, the
process is killed).

## Symptom

`simple_web_render_html_to_readback_with_engine2d_backend(html, 3840, 2160,
lane)` for a page of 120 list rows (about 60 characters each, alternating row
backgrounds, 12950 B of HTML) under the JIT:

| lane | result |
|---|---|
| software | 8 frames, 409-477 ms median, RSS +500 MB per frame |
| cuda | 8 frames, 387-938 ms median, RSS +240-250 MB per frame |
| vulkan | killed by `MemoryMax=12G` (exit 137) about 25 s after the software oracle frame, before the first lane result, 2 of 2 runs |
| cuda_vulkan | same, 2 of 2 runs |

The same page at 1920x1080 runs on every lane (vulkan 100-104 ms, +25-39 MB
per frame). A sparse page at 3840x2160 runs on every lane (vulkan 102 ms,
+65-74 MB per frame).

## Reproduce

One software frame, then one first frame and seven steady frames on the lane,
in one process: seed sha256 `966cc231b23a79b8` (`--features vulkan,cuda`),
`SIMPLE_JIT_SPEC_ENTRY=1 simple run <probe>`, NVIDIA ICD, tree
`origin/release/1.0.0` at `6e99d96f116`, inside
`systemd-run --user --scope -p MemoryMax=12G`. Setup and the full table:
`doc/10_metrics/ui/gpu_offload/web_jit_size_sweep_2026-12-01.md`.

## Not known

Which frame (first or steady) and which allocation. The run printed nothing
between the oracle frame and the kill. The lane-independent growth on this
path is frame-sized arrays the JIT does not release (seed S2 class,
`vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`); why the two
Vulkan-backed lanes need more than 10 GB where `cuda` needs about 2 GB was not
traced.
