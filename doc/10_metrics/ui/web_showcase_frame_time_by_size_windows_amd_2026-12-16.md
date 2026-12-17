# Web showcase overview frame time by size (Windows x86_64, AMD, Vulkan)

- Date: 2026-12-16; source `f676760a2fb` (release/1.0.0)
- Host: Windows 11 x86_64, AMD GPU, Vulkan (`vk_init=true cpu_fallback=false`); used as reference host
- Binary: local interpreter seed `simple-local-20261205-lazyjit-beta.exe` (sha256 prefix `6a41f4bbd2b67f60`), mode=interpreter
- Spec: `test/02_integration/ui/web_showcase/overview_frame_time_sizes_spec.spl` (3 renders per size per process, backend vulkan, page `overview`); run twice. 4K single-run spec `overview_4k_render_spec.spl`: 44,601 ms cold.

| size | cold (1st render in process) ms | warm renders ms | warm median ms |
|---|---|---|---|
| 160x90 | 12759, 13431 | 721, 877, 951, 844 | 860 |
| 320x180 | 4487, 4352 | 887, 925, 841, 627 | 864 |
| 3840x2160 | 32884 (44601 in the 4K spec) | 8205, 8454 | 8330 |

## Inversion (160x90 slower than 320x180)
First-call cost explains the Vulkan ordering only. This spec measured Vulkan only and always rendered 160x90 first;
whichever size renders first in a process pays one-time setup (about 12-13 s for the first size, about 4.4 s for the
first render of a new size slot). Warm, 160x90 and 320x180 cost the same (about 860 ms), so small-size cost is
fixed per-frame work, not pixels.

The inversion filed in the bug was on cpu_simd (60.5 s vs 23.2 s). That is unexplained: it was not re-measured here
and no reversed-order cpu_simd run was done.

Caveat: the 4K figures come from a single process (cold 32884 ms) with only 2 warm samples (8205, 8454 ms), so the
8330 ms median is two points. 4K warm is about 8.3 s (about 10x the small sizes).

## Budget
None pinned. The measurement is interpreter-mode on one host; whether 4K frame time is a gated property is an
owner decision (bug doc). A budget would have to separate cold and warm, and be set per host and execution mode.
