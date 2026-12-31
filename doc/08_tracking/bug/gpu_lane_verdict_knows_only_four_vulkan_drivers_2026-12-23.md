# The GPU lane verdict knows only four Vulkan drivers by file name

**Status:** CLOSED (FIXED, P3, 2026-12-31). Found in review69 (F3), 2026-12-23. Fixed in `src/app/gpu_lane/lane_probe_verdict.spl` (commit `78b0e08c83`).

`gpu_lane_host_has_vulkan_icd` in `src/app/gpu_lane/lane_probe_verdict.spl` looks for `nvidia_icd.json`, `radeon_icd.json`,
`intel_icd.json` and `nouveau_icd.json` in `/usr/share/vulkan/icd.d`, and for `nvidia_icd.json` in `/usr/local/share/vulkan/icd.d`.
A host whose only driver has another name (asahi, freedreno, panfrost, lvp, or a name with the architecture in it such as
`radeon_icd.x86_64.json`) counts as a host without a Vulkan device. A broken Vulkan lane is then skipped there instead of failing. Drivers in
`/etc/vulkan/icd.d` are not seen either.

Read in the source, not run on such a host.

## To do

More names alone do not help: Mesa installs all its files together. This host (NVIDIA GB10) has 11 of them, asahi, freedreno and
lvp among them. A file is no sign of the device it is for. The kernel driver behind the render node is
(`/sys/class/drm/renderD*/device/driver`). Decide whether a software driver (lvp) counts as a device. The function uses only
`file_exists` on fixed paths on purpose (text from externs was once corrupt under `run`), so keep to that or check that the other way is
right under `run` as well.
