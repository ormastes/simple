# Desktop Idle Quiescence (W0) & Lifecycle Soak (W4) Specification

- **Source spec:** `test/03_system/os/wm/desktop_soak_spec.spl`
- **Status:** Executable SPipe manual (`0` stubs)

## Covered Scenarios
1. **W0 Stationary Idle Quiescence:** Confirms zero redundant presents and zero live-byte drift over 120 stationary ticks after the initial draw.
2. **W4 100 Fullscreen/Restore + 1,000 Open/Close Soak:** Executes 100 fullscreen/restore transitions and 1,000 open/close cycles with `0` leaked handles, `0` live-byte slope, and passing long-run acceptance.
