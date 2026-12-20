# check-gui-vulkan-window: Vulkan initializes (compute+graphics) but window capture is blank — blank_wsi

- **Date:** 2026-08-19
Status: VERIFICATION_PENDING (P3) — 2026-12-20 wave-c4a: landed X11 RedrawRequested committed-frame re-present in spl_winit and winit_sffi_thread, dual C/Rust rt_winit_* lazy dlopen bridge, and check-gui-vulkan-window.shs Xvfb +bs + XWD->PPM fallback + main-shell trap cleanup; live Xvfb X11 Expose xwd->PPM reproducer (4 colors) + prevention specs pass; awaiting post-fix Stage-4 provenanced SIMPLE_BIN replay of full check-gui-vulkan-window.shs
- **Severity:** medium — presented-window evidence lane red; offscreen lanes unaffected
- **Host:** RTX A6000 + TITAN RTX, Vulkan 1.4, nvidia + lvp ICDs present

## Symptom
`sh scripts/check/check-gui-vulkan-window.shs` fails:

```
renderer_log_line=...status=Initialized;api=vulkan;gate=vulkan_runtime;shader=spirv;compute=true;graphics=true;present=false;reason=Vulkan initialized
window_capture_status=blank_wsi
assert_window_capture=blank_wsi
overall=fail
```

Device init is genuinely green (compute=true, graphics=true) but
`present=false` and the captured window is blank — the WSI/swapchain present
path never puts pixels on screen. Consistent with the offscreen results the
same day: `check-vulkan-8k-buffer-fill` PASSes but records
`vulkan_8k_swapchain_presented=false`, i.e. NO lane currently proves a real
present.

## Notes
- Not the E0252 vulkan-feature build bug (that blocks lanes which rebuild
  `simple-runtime --features vulkan`); this lane got a working Vulkan device
  and fails later, at present/capture.
- Suspects: headless/X capture path, swapchain creation on this host, or the
  capture reading before the first present.
- Evidence log: `build/gui-window-evidence/evidence.log` (worktree
  `/mnt/data/worktrees/render-harden`).

---

## 2026-11-11 addendum — lane ne11 (P3 traverse, batch ne11)

**Verdict: OPEN, BLOCKED on this host (Linux Xvfb evidence lane required).**

- `scripts/check/check-gui-vulkan-window.shs` is unchanged in shape and is
  Xvfb-only by design ("Launches the widget showcase as a REAL on-screen winit
  window under a PRIVATE Xvfb display ... There is deliberately NO escape hatch
  to a live $DISPLAY"). It cannot run on this Windows host, so the
  present/blank_wsi symptom is neither reproduced nor cleared here — "does not
  run on Windows" is not evidence of a fix.
- The script's own header still records the honest limitation that no lane
  proves a real present on the reference host (Vulkan raster offscreen ->
  winit blit; llvmpipe device under Xvfb).
- Grant: run `sh scripts/check/check-gui-vulkan-window.shs` on a Linux lane
  with Xvfb + a Vulkan ICD (lavapipe acceptable per script header) and attach
  `build/gui-window-evidence/evidence.log`.

## 2026-11-12 fix attempt — lane fix-runpath-gpu-20261112 (check-script hardening landed; present defect still OPEN)

In-scope change to `scripts/check/check-gui-vulkan-window.shs` (the only
lane-owned file for this record):

1. **Window-mapping wait before capture** (the record's "capture reading
   before the first present" suspect). Phase B previously started `xwd`
   ~2s after `OFFSCREEN_PPM` appeared, which the showcase writes BEFORE
   opening the winit window — so the capture could run before the window
   mapped and before its first present reached the Xvfb root pixmap. The
   script now polls `xwininfo -root -children` on the PRIVATE display (up
   to 30s, optional tool — without it the old timing is kept) and records
   `window_mapped_wait_secs` / `window_id`.
2. **Capture the mapped window by id** (`xwd -id`) with root-pixmap
   fallback, instead of only ever reading the root.
3. **Honest liveness + new status.** The loop records
   `app_alive_at_last_capture`, and a new `app_exited_no_window` status
   distinguishes "the app died before mapping any window, so the WSI
   present path never ran" from a mapped-but-blank surface (`blank_wsi`).

Verification done here (macOS host, no Xvfb — full lane still requires
Linux Xvfb + Vulkan ICD per the 2026-11-11 addendum):
- `sh -n` passes.
- End-to-end harness run with stubbed Xvfb/xwininfo/xwd/convert/timeout
  and a stub `simple` binary: mapped-window path classifies
  `window_capture_status=captured` with `window_id` set after
  `window_mapped_wait_secs=0`; no-window + app-exited path classifies
  `app_exited_no_window` with `app_alive_at_last_capture=0`. Gate logic
  (renderer/offscreen/oracle hard asserts, window capture soft) unchanged.

What this does NOT fix: `present=false` / blank WSI surface itself lives in
the runtime winit/Vulkan present path (`winit_present_rgba`, outside this
lane's touch scope), so the record stays OPEN, BLOCKED on a Linux Xvfb
evidence lane, with the capture-timing suspect now ruled out by
construction.

Status: fix-implemented-verification-pending (script); underlying
present-path defect OPEN.


---

## 2026-11-13 addendum — P3 gpu lane p3-gpu-20261113 (work/p3-gpu-20261113, base 6f4cb189867)

**Verdict: OPEN, BLOCKED on this host — unchanged.** `scripts/check/check-gui-vulkan-window.shs`
remains Xvfb-only by design with no `$DISPLAY` escape hatch, so it cannot run on
this Windows host; the blank_wsi symptom is neither reproduced nor cleared here
("does not run on Windows" is not evidence of a fix). Grant unchanged: run the
gate on a Linux lane with Xvfb + a Vulkan ICD and attach
`build/gui-window-evidence/evidence.log`.

## Triage 2026-11-13 (Linux aarch64, lane uia) — row stays OPEN

Blocked on this host: check-gui-vulkan-window.shs needs Xvfb and a gui-feature seed; this host has xwd but no Xvfb or xvfb-run, and the gate app examples/06_io/ui/widget_showcase_gui.spl is owned by another lane today. Source note: present=false in the renderer line is static metadata (BackendProbeResult.has_present is never set for Vulkan in backend_probe.spl), not a symptom.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-checked on ARM64 Linux (`thor`, HEAD `4892c7549c3`): `Xvfb` absent on PATH; still host-blocked and WSI-display-gated. Status stays `open`.

## Update 2026-12-19 (ARM64 Linux, lane G2)

- `sh scripts/check/check-gui-vulkan-window.shs --self-check` passed (`GUI Vulkan window provenance self-check: PASS`, rc=0).
- `Xvfb` is still absent on `PATH` and no provenanced Stage-4 `bin/release/aarch64-unknown-linux-gnu/simple` is deployed on `thor`.
- Transitioned shard `open` -> `blocked` with formal `bug_blockers` (`blk_linux_xvfb_display`, `blk_linux_aarch64_provenanced_simple_bin`).

## Update 2026-12-20 (ARM64 Linux, wave C4-A, base `e852d9375941d068046f4bfa7034b772bb9366d1`)

- Fixed X11 expose/redraw blank-window defect in both `src/runtime/spl_winit/src/lib.rs` and `src/compiler_rust/compiler/src/interpreter_extern/winit_sffi/winit_sffi_thread.rs`: `WindowEvent::RedrawRequested` now re-presents the last committed pixel frame instead of dropping expose events after initial map/present.
- Added lazy `dlopen` C bridge `src/runtime/runtime_winit_dlopen.h` (wired into `src/runtime/runtime_native.c` and `src/runtime/runtime.h`) and 1-to-1 Rust runtime parity module `src/compiler_rust/runtime/src/winit_dlopen.rs` so native core-C and Rust runtime links resolve `rt_winit_*` against `build/sffi/libspl_winit.{dylib,so,dll}` and fail closed with canonical disjoint sentinels when absent.
- Hardened `scripts/check/check-gui-vulkan-window.shs` to probe `$HOME/toolchains/xvfb-root/root/usr/bin`, launch private `Xvfb` with `+bs -nolisten tcp -extension MIT-SHM`, convert XWD v7 captures to P6 PPM (+ optional PNG + distinct color count) via Perl when ImageMagick `convert`/`import`/`scrot` are absent, and enforce main-shell `trap` cleanup (`kill` + `wait` on `app_pid` and `xvfb_pid`).
- Verified `cargo test` (`spl_winit` 9/9 PASS; `simple-runtime` `winit_dlopen` 1/1 PASS; `simple-compiler --features gui` `winit_sffi` 10/10 PASS), `build_spl_winit.shs`, `check-gui-vulkan-window.shs --self-check` (PASS), live Xvfb X11 Expose -> `xwd` -> PPM reproducer `test/01_unit/runtime/winit_x11_redraw_re_present_spec.spl` (1/1 PASS, `captured_colors=4`, zero orphan `Xvfb`), and prevention spec `test/01_unit/runtime/winit_dlopen_bridge_and_xwd_capture_prevention_spec.spl` (3/3 PASS).
- Transitioned `open` -> `verification_pending` awaiting a post-fix Stage-4 provenanced `SIMPLE_BIN` (`.provenance.env` bound to updated `src/runtime` `stage4_source_revision`) to replay the full `sh scripts/check/check-gui-vulkan-window.shs` Vulkan showcase gate. Evidence: `doc/08_tracking/evidence/wave_c4a_2026-12-20.md`.
