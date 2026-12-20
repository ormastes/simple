# GPU Backend Identity (`H1` Host Offload & `V1` Guest Venus) Specification

- **Source spec:** `test/03_system/os/wm/gpu_backend_identity_spec.spl`
- **Status:** Executable SPipe manual (`0` stubs)

## Covered Scenarios
1. **H1 Bounded Slot Ring & Hardware Identity:** Rejects software `llvmpipe`/`lavapipe` drivers and mutual `V1` overlap; enforces `Free -> Encoding -> Submitted -> Completed -> Presented -> Retired` with consumer ref-counting and matched `(frame_id, submit_id, fence_id)`.
2. **H1 Stale Epoch & Strict Daemon Gate:** Bumps epoch on mid-drag daemon restart to reject stale completions, fails closed with `FAIL_H1_DAEMON_ABSENT` in strict mode when absent, and separates `RECOVERY_CPU_FALLBACK` accounting.
3. **V1 Thor Preflight, Engine2D Bindings & AA Oracle:** Classifies `thor` QEMU `8.2.2` (`no virtio-gpu-gl` / `vulkaninfo ERROR_INCOMPATIBLE_DRIVER`) honestly as `ENVIRONMENT_BLOCKED`, enforces H1 mutual exclusion, validates verified Venus Engine2D submission counts, and verifies bounded AA pixel comparison against `C0`.
