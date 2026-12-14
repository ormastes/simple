# Guest Frame Pacing & C0/C1/C2 CPU Modes Specification

- **Source spec:** `test/03_system/os/wm/guest_frame_pacing_spec.spl`
- **Status:** Executable SPipe manual (`0` stubs)

## Covered Scenarios
1. **Fractional 60 Hz Deadline Pacing:** Verifies exact rational remainder accumulation across 3 frames at 60 Hz equals `50,000 µs` (`1,016,666 -> 1,033,333 -> 1,050,000`) with zero `1000/60` truncation drift.
2. **Wake Reasons & Queue Bounds:** Confirms discrete input events are preserved when damage queue hits cap while superseded visual frames are counted separately.
3. **600-Frame C0/C1/C2 Parity (`W1`/`W2`):** Executes `60` warmup + `600` measured frames across `C0` (scalar oracle, 0 SIMD), `C1` (SIMD full redraw), and `C2` (SIMD retained damage) and verifies bit-exact oracle equality and full 200-frame sliding-window admission.
4. **W3 Typing Under Load:** Confirms exact character delivery (`simpleos-w3-ok`) across rapid focus swaps under active scrolling/redraw load.
5. **Damage Preservation & Resize Reset:** Confirms pending damage is retained across failed presents, glyph atlas cache hits on warm frames, and full repaint forced on resize.
6. **Extended Counters & W5 Glass:** Confirms `660`-sample capacity in `WmExtendedPerfCounters` and bit-exact glass composition parity against `C0`.
