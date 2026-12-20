# Event Trace Replay, WM Disconnect Cleanup & Display Stride Specification

- **Source spec:** `test/03_system/os/wm/event_trace_replay_spec.spl`
- **Status:** Executable SPipe manual (`0` stubs)

## Covered Scenarios
1. **EVT-01 (Split PS/2 + Interleaved Extended Keyboard):** Validates that partial 3-byte PS/2 mouse packets preserve state cleanly when an interleaved `0xE0 0x1D` extended Right-Ctrl scancode arrives mid-packet.
2. **EVT-02 (Z-Order Hit Test & Capture Release):** Validates topmost Z-order selection, pointer drag routing outside window bounds via capture, and automatic capture release on window closure.
3. **EVT-03 (Keyboard, Focus Loss, and Hangul IME):** Validates `F11` fullscreen toggle, `Alt+Tab` focus switch, clearing held `Ctrl` on focus loss, and 2-beolsik Hangul syllable composition (`ㅎ+ㅏ+ㄴ` + `!` -> `한!`).
4. **EVT-04 (DPI Scaling `1x`–`3x`):** Confirms wheel and click screen pixel coordinates agree with logical client/DOM coordinates during live window resize at `150%` and `300%` scale factors.
5. **EVT-05 (1 kHz Coalescing & Overflow Resync):** Confirms compatible motion coalescing preserves all button-down/up edges and recovers cleanly on simulated ring overflow.
6. **EVT-06 (4K Font Cache & Stale Frame Rejection):** Confirms `1` cache miss / `99` cache hits across 100 4K release events and rejection of stale surface generation updates while retaining focus.
7. **OS-02 (Bounded IPC Queue & Disconnect Teardown):** Confirms deadline expiration, queue backpressure, and atomic removal of windows, SHM handles, GPU fences, capture, and IPC requests on client disconnect.
8. **OS-04 (Display Modes & Padded Stride):** Verifies `4K` mode switch, non-default stride offsets, and buffer-age invalidation on mode change and hotplug/reset.
