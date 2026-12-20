# Chrome vs Simple Web: Event Handling & Animation Across GPU Lanes

> Verifies Chrome (Electron Blink/Skia) vs Simple Web parity, Web Animations seeking (`t = 0/150/300/500 ms`), click/scroll event handling (`ev01_click_mutation`), Chrome near-12 ratchet checking, and strict GPU device-readback / refusal validation at device scale 4.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

## At a Glance

| Field | Value |
|---|---|
| Category | Testing |
| Status | Active |
| Requirements | REQ-WEB-OFFLOAD-001, REQ-WEB-008 |
| Coverage | `src/app/html_layout_compare/main.spl`, `tools/electron-shell/html_layout_compare_app.js` |
| Source | `test/03_system/app/simple_web/feature/chrome_event_animation_gpu_compare_spec.spl` |
| Source SHA-256 | `1a7192e716ce4c01bef6681984c0940ee1720562980996f9d68a9fac1b09ede6` |
| Updated | 2026-12-01 |

## Operator Workflow & Limitations

- Resolves Electron from `ELECTRON_BINARY` or under `tools/electron-shell` (`node_modules/electron/dist/electron`, `node_modules/.bin/electron`, or macOS `Electron.app`). Without Electron or `DISPLAY`, the Chrome capture half reports `not exercised` and does not pass as compared.
- Probes each GPU lane (`vulkan`, `cuda`) out-of-process at 1x animation scale through `simple run` (`viable_backends()`); unviable lanes report `not exercised` only on a clean `rc == 1` initial device refusal (`VERDICT: FAIL`, `n == 0`, no timeout, Engine2D device refusal line, `FAIL lane <b> ... requested but not exercised: demoted_to=`). A probe crash, timeout, `rc == 0` with `VERDICT: FAIL`, `frames <= 0`, or zero exercised frames fails closed.
- During dpr4 comparison (`run_compare_app`), `[engine2d] backend <b> unavailable, using cpu: <reason>` only excuses an initial, total creation refusal for that lane (`exercised=true` count `0` for `b`, `source=cpu_mirror`, and `FAIL lane <b> ... requested but not exercised: demoted_to=...`); any `cpu_fallback`, `degraded_render`, `completion_unknown`, `backend_handle=0`, `device_identity=0`, partial refusal, or `gpu_vs_cpu_mismatches != 0` still fails.

## Scenarios

### Chrome vs Simple Web: event handling and animation across GPU lanes

1. **Ratchets Chrome near12 per frame and lane, and names every regression:**
   - Validates `compare_chrome_near12_key` and `compare_chrome_near12_ratchet_failures`: passing within 0.05 pt tolerance (`8995` vs `90.00`), failing at `8994` (`regressed`), failing missing baseline keys (`no baseline row`), and failing malformed rows (`unreadable`), and rejecting duplicate baseline keys (`duplicate`).
2. **Drops a GPU lane only when the device refused it, and fails on any other probe failure:**
   - Validates `compare_probe_lane_verdict`: returns `viable` when all 4 frames are exercised with `rc == 0`, returns `drop: ...` only when the probe exits `1` after an initial total Engine2D device refusal with zero exercised rows and no timeout, and fails closed (`fail: ...`) on GPU-vs-CPU mismatches, silent CPU fallbacks, mixed refusal + mismatch/exercised rows, crashes (`rc == 134`), timeouts (`rc == 124`), `rc == 0` with `VERDICT: FAIL`, or `frames == 0`.
3. **Animation — captures Chrome at fixed animation times and scores every lane per frame:**
   - Captures Chrome goldens (`anim01` at `t = 0/150/300/500 ms` via Electron Web Animations pause/seek) when Electron + `DISPLAY` are available.
   - Runs `html_layout_compare --suite animation --device-scale 4` across viable backends, asserting `gpu_vs_cpu_mismatches=0` across all `4 * backends.len()` rows, `exercised=true` on all non-refused lanes (`frames - 4 * refused.len()`), and Chrome near-12 ratchet adherence when Chrome is exercised and host baseline exists.
4. **Event handling — captures Chrome after a real click and scrolled, and scores every lane per frame:**
   - Captures Chrome goldens (`ev01_before`, `ev01_after`, `ev01_scroll120`) via real Electron `sendInputEvent` click and `window.scrollTo(0, 120)` when available.
   - Runs `html_layout_compare --suite events --device-scale 4` across viable backends, asserting `gpu_vs_cpu_mismatches=0`, `exercised=true` on all non-refused lanes, `ev01_after_click` never has `changed=0 `, and Chrome near-12 ratchet adherence across the 3 Chrome-captured cases per lane.
