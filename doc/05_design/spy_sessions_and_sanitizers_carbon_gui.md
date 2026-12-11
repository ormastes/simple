# GUI Design — Pure-Simple Spy Session & Sanitizer Inspector (Carbon)

**Date:** 2026-12-11 (KST)
**Audited & Synchronized Base:** `origin/release/1.0.0` at `b3e6a1b885d43faa73739e3d22269f8e115f39ee`
**Companion Detail Design:** [spy_sessions_and_sanitizers_carbon_design_2026-12-11.md](spy_sessions_and_sanitizers_carbon_design_2026-12-11.md)
**Mandatory UI Guide:** [gui_guide.md](../07_guide/ui/gui_guide.md) (`liquid` / `aqua`, Pure-Simple `Engine2D` + SFNT, zero Electron/Tauri, 20-Point Carbon Rubric)

---

## 1. Pure-Simple Material, Typography & Motion Contract

- **Rendering Stack:** 100% Pure Simple `Engine2D` + `GuiRenderer` + `studio_chrome_v2` using bundled SIL OFL fonts (`"Inter"` / `"Nunito"` UI body, `"JetBrains Mono"` / `"Noto Sans Mono"` with tabular numerals `tnum` for `map_epoch`, `code_generation`, `activation_epoch`, offsets, and latencies). Zero `5x7` bitmap fallback; zero Electron/Tauri backing.
- **Golden Material Layering Law:**
  - **Translucent Chrome (`max 1 blur pass`):** Window titlebar (`38–42px`, patent-clean geometric capsule controls `─`, `□`, `×` with `8px` gap — never red/yellow/green dots), left session/track navigation sidebar, and segmented filter strip (`liquid_dark` `28px` Gaussian + `6–7px` outer rim meniscus; `aqua_*` `20–22px` zero-distortion micro-satin).
  - **100% Opaque Content Wells (`0px` blur, `--app-content-well`):** Findings table, MIR/source provenance viewer, shadow-budget telemetry panel, and 4-track witness comparison matrix render exclusively inside opaque wells (`#0D1322` / `#FCFDFE` / `#1E1E20` / `#FFFFFF`) with `>= 7.0:1` WCAG AAA primary text contrast and `>= 4.5:1` secondary label contrast.
  - **Achromatic Elevation Only:** Two-layer ambient umbra + tight contact penumbra (`rgba(0,0,0,...)`); zero neon cyan/blue outer halos.
- **Analytical DHO Springs (`src/lib/common/animation/spring.spl`):**
  - Tab/panel selection pill: `liquid_morph` (`140–165 ms`, $\zeta \approx 0.90$, `0%` color overshoot).
  - Drawer / finding detail expand: `liquid_crisp` / `aqua_studio` (`85–175 ms`, `<= 1.0%` spatial overshoot).
  - `prefers-reduced-motion`: `<= 60 ms` critically damped settle.

---

## 2. Responsive Layout Architecture

1. **Top Inspector Titlebar & 3-Counter Status Strip:**
   - Displays session identity (`local/s-042`), active provider badge (`MIR Interp` | `Prepared x86_64` | `SKLEE Analysis`), three tabular counters (`map_epoch`, `code_gen`, `activation_epoch`), and the 3D Verdict Pill Group (`Finding`, `Execution`, `Coverage`) rendered in high-contrast accessible pills.
2. **Left Navigation Rail (Glass Surface):**
   - Session & Run Index Tree (`Root Index -> Interp Run -> SKLEE Analysis -> Replay Runs`), 8-Slot Fiber Pin Gauge (`HotSwapSlot` occupancy `0..8`), and Capability Scope Filter (`Host`, `FFI`, `Device`).
3. **Center Opaque Content Well (`Findings & Origin Provenance`):**
   - **Upper Pane — Paginated Findings List:** Cursor-paged rows showing sticky first finding banner, rule ID, expected vs observed generation/extent, `payload_exposed` badge, and explicit ring/shadow loss warning banner if non-zero.
   - **Lower Pane — Split Source & MIR Provenance Viewer:** Highlights the exact source line, inline parent call chain, MIR check descriptor (`MirCheckOpDescV1`), and physical vs folded site disposition (`Emitted` vs `InlinedInto` vs `ProvenantSafeFolded`).
4. **Right Inspector Drawer (`Shadow Budget & Cross-Track Diff`):**
   - Live bar meters for `shadow_bytes_limit` (e.g. `1.4 MiB / 8.0 MiB`), `max_findings`, and `trace_lost` vs `finding_lost` counters.
   - **4-Track Witness Replay Diff Card:** Side-by-side semantic comparison of `Track 1 Interp`, `Track 2 SKLEE Witness`, and `Track 3 Native` linking by `SemanticOriginV1` and `witness_id` while explicitly disclosing divergent outcomes or missing providers.
5. **Screenshot & Capture Plan (When Implemented):**
   - GUI captures saved to `doc/06_spec/image/03_system/app/spy/...` across `liquid_dark`, `liquid_light`, `aqua_dark`, and `aqua_light`.
   - TUI captures saved to `build/test-artifacts/03_system/app/spy/...` and audited via `read_file` against the 20-Point Carbon Rubric (`>= 9.0/10` on all 20 items).


---

## 3. Track 2 (SKLEE Witness) & Track 3 (Codegen Residency) Inspector Panels

- **SKLEE Frontier & Witness Card (`--app-content-well` opaque pane):** Renders dynload state (`DYNLOAD_ON_DEMAND`, `loads`, `solver_mode`), branch arm summary, `QF_BV` constraint digest, atomic `SKLW` witness payload (`0x09 -> 11`), and per-backend replay badges (`MIR`, `Prepared x86-64`, `BackendUnavailable`).
- **Codegen Residency & PC Provenance Matrix:** Displays static-resident host default binary emitter (`x86_64` ELF64) separately from dynamically admitted `simple_backend_plugin_v1` plugins (cross-ISA, GPU, source emitters, LLVM/Cranelift), along with post-regalloc `MachVerify` status and two-stage `[image_base + rel_start, image_base + rel_end)` origin resolution.
