# Host WM & SimpleOS WM SOSIX Zero-Diff Unification Evidence (2026-12-27)

- **Plan:** `doc/03_plan/ui/host_and_simpleos_wm_sosix_zero_diff_unification_plan_2026-12-27.md`
- **Cross-Reference:** `doc/03_plan/ui/web_gui_theme_carbon_plan_2026-12-26.md`
- **Date:** 2026-12-27
- **Host:** Windows x86_64 (`DESKTOP-VMF96U6`)
- **Tracked Items:** `todo:1608` (closed — software unification complete), `todo:1609` (blocked — hardware-gated live GPU/QEMU lanes)

## Merged Pull Requests

### `ormastes/simple` (`release/1.0.0`)
| PR | Merge / Head SHA | Scope |
|---|---|---|
| `#21567` | `c189b933b55` | Waves A, B, C1, D (`ps2_port_provider`, `wm_platform_variation`, `wm_theme_bootstrap`, `wm_main`, `sosix_wm_session`, `wm-single-codebase-guard.shs`, deleted `simple_gui_hosted_wm.spl`) |
| `#21574` | `95c73710bc9` | Waves A2, D2 (`DesktopShell` decoupled via `shell_sosix_provider.spl`) |
| `#21605` | `8c2e33d49fe` | Waves B2, D2-2 (`os.sosix.{share,queue_notify}` decoupled via `share_notify_provider.spl`, `sosix_share_init` perf fix, fence deadline expiry) |
| `#21622` | `3c617b5f2f3` | Wave C2 (deleted `host_wm_theme_bootstrap.spl` & `simpleos_wm_theme_bootstrap.spl`, unified `wm_theme_bootstrap.spl`) |
| `#21626` | `ea70375f0cf` | Wave C3 (retired 2,774-LOC mock `WmState` core in `src/app/liquid_showcase/wm_desktop_live.spl`) |
| `#21631` | `e901d0fa025` | Wave C4A (`wm_display_transition.spl`, `wm_external_content_slot.spl`, `wm_host_simpleos_parity_spec.spl` 0-pixel diff) |
| `#21636` | `02d303fb905` | Wave C4B/D (deduped `HeadlessHostCompositorBackend` into `headless_host_backend.spl`, `--unified` in `gui-run.shs`) |
| `#21666` | `9763aa702f7` | Wave B3/C5 (SOSIX shared app launch, deleted `host_launcher_service.spl`, guard 29/29) |
| `#21667` | `1727048299f` (`a9b2072b858`) | Wave C5 (delegated `host_compositor_core.spl` display transitions & theme gate to unified core, freestanding overlay theme catalog helpers, guard 20/20 selftest & 30/30 repo) |

### `ormastes/simple-os` (`main`)
| PR | Merge / Head SHA | Scope |
|---|---|---|
| `#393` | `75260f27` | Forward-ported 8 new unified modules, 11 zero-conflict updates, `HeadlessHostCompositorBackend` dedup, `shell.spl` `wm_theme_install` |
| `#394` | `a12931e` | Full parity & guard: synced byte-identical `wm_theme_bootstrap.spl`/`wm_display_transition.spl`/`wm_external_content_slot.spl`, delegated `host_compositor_core.spl`, decoupled `compositor.spl` + `desktop/shell.spl` + `_DesktopShell/*`, migrated 8 source/example + 1 baseline + 10 test files, deleted `host_wm_theme_bootstrap.spl`/`simpleos_wm_theme_bootstrap.spl`/`simple_gui_hosted_wm.spl`, added `scripts/audit/wm-single-codebase-guard.shs` (13/13 selftest, 15/15 repo) |

## Verification Receipts (Windows x86_64)

- `simple.exe check` (seed interpreter): `wm_display_transition.spl`, `wm_external_content_slot.spl`, `wm_theme_bootstrap.spl` — **PASS**
- Unit specs (`--mode=interpreter`):
  - `test/01_unit/os/compositor/wm_host_simpleos_parity_spec.spl`: **6/6 PASS** (0 pixel diff, 320x240 Host WM vs SimpleOS WM)
  - `test/01_unit/os/compositor/wm_sosix_zero_diff_wave_ab_spec.spl`: **6/6 PASS**
  - `test/01_unit/os/wm_theme_bootstrap_contract_spec.spl`: **12/12 PASS**
  - `test/01_unit/os/compositor/wm_glass_theme_evidence_spec.spl`: **7/7 PASS**
  - `test/01_unit/os/desktop/kept_window_content_spec.spl`: **7/7 PASS**
  - `test/01_unit/os/compositor/host_compositor_entry_spec.spl`: **58/64** (exact pre-existing baseline; 0 regressions on display-transition/theme cases)
  - Note: `hosted_entry_fullscreen_contract_spec.spl` (tagged `in-development`) has 3 pre-existing missing-string failures in untouched `src/os/hosted/hosted_entry.spl`.
- Audits (`ormastes/simple`, PR `#21667`):
  - `scripts/audit/wm-single-codebase-guard.shs`: `sh -n` PASS, `--selftest` **20/20 PASS**, `--repo` **30/30 PASS** (0 violations)
  - `scripts/audit/hosted-winit-sffi-owner.shs`: **PASS**
  - `scripts/audit/simple-web-2d-layer-guard.shs --repo`: **267/267 PASS**
  - `scripts/audit/direct-env-runtime-guard.shs --working` / `--staged`: **PASS**
  - `doc/06_spec` `*_spec.spl` count: **0**
  - Range push checks (`origin/release/1.0.0..HEAD`): `check-primitive-api-added` (0 added), `check-nil-outside-unsafe-added` (0 added), `check-frozen-migrated-sources` (4 trailer-authorized, 0 violations), `check-private-import-baseline` (0 stale, 0 added), `check-text-encoding-push` (PASS)
- Audits (`ormastes/simple-os`, PR `#394`):
  - `scripts/audit/wm-single-codebase-guard.shs`: `sh -n` PASS, `--selftest` **13/13 PASS**, `--repo` **15/15 PASS** (0 violations)
  - Stale grep for `host_wm_theme_bootstrap|simpleos_wm_theme_bootstrap`: 0 code/import/test/baseline hits
  - `desktop/shell.spl` + `desktop/_DesktopShell/*.spl` leak scan: 0 remaining leaks

## Unexecuted Hardware-Gated Lanes (`todo:1609`)

The following lanes cannot run on this Windows host and remain explicitly open/blocked in `todo:1609`:
- Live **macOS Metal** (`@2x` Retina / `stage0 <= 160 ms` / `drag_p99 <= 4.0 ms` / `render_degraded == false`)
- Live **Linux RADV Vulkan** (and Wayland/XWayland visual + perf receipts)
- Live **SimpleOS QEMU** (`x86_64` OVMF, `arm64` AAVMF, `riscv64` OpenSBI) visual/perf/30-point Carbon rubric receipts
