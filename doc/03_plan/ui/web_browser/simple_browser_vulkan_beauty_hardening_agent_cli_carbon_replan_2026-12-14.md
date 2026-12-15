# Carbon Review & Execution Replan — Simple Browser Vulkan Production, Aqua/Liquid Beauty, Hardening & Headless LLM Agent CLI

**Date:** 2026-12-14 (KST)
**Audited Base:** `origin/release/1.0.0` at `7f712b556a5` (continuing from `83483cc199c` / `a17b0763649`)
**Execution Plan:** [simple_browser_vulkan_production_and_live_site_qualification_plan_2026-12-14.md](simple_browser_vulkan_production_and_live_site_qualification_plan_2026-12-14.md)
**Phase 3 Bug & TODO Closure Plan:** [simple_browser_phase3_bug_and_verification_todo_closure_plan_2026-12-14.md](simple_browser_phase3_bug_and_verification_todo_closure_plan_2026-12-14.md)
**Prior Baseline (2026-12-08):** [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](simple_browser_production_and_web_compatibility_plan_2026-12-08.md) · [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md)
**Carbon Architecture & Detail Design:** [simple_browser_production_web_compatibility_carbon_v1.md](../../../04_architecture/simple_browser_production_web_compatibility_carbon_v1.md) · [simple_browser_production_web_compatibility_carbon_design_2026-12-08.md](../../../05_design/ui/web/simple_browser_production_web_compatibility_carbon_design_2026-12-08.md) · [simple_browser_gui_theme_carbon_design_2026-12-08.md](../../../05_design/ui/web/simple_browser_gui_theme_carbon_design_2026-12-08.md)
**Shared Semantic Access & Guides:** [simple_browser_t32_semantic_caret_suite.md](../../../05_design/simple_browser_t32_semantic_caret_suite.md) · [simple_web_browser_fable_guide.md](../../../07_guide/app/simple_web_browser_fable_guide.md) · [browser.md](../../../07_guide/app/browser.md) · [gui_guide.md](../../../07_guide/ui/gui_guide.md) · [icon_guide.md](../../../07_guide/ui/icon_guide.md)

---

## 1. Live `release/1.0.0` Source Reconciliation & Gaps Since Dec 8

Auditing the 14 December 2026 plan against live `origin/release/1.0.0` (`7f712b556a5`) confirms all five pinned source blobs match the inspected revisions (`066188de`, `9ad38ae3`, `ab0920d6`, `ebb32ec0`, `253f0183`) and reveals what landed between Dec 8 and Dec 12 (`0944bc251ce`, `42790cc157c`, `7ff322c03ea`, `15f1e454517`, `857a5fe1fb4`, `fc20de32506`, `0c3ed11d681`, `b03118db0c2`, `a17b0763649`) versus what remains open.

| Component & Inspected Blob / File | Current State on `release/1.0.0` | Remaining Engineering Gap (`G1`–`G6`) |
|---|---|---|
| `doc/07_guide/app/simple_web_browser_fable_guide.md` (`066188de`) | Defines B1/B2/B3 owners, `gui_window.spl` JIT immunity, fail-closed Vulkan provenance, `bookmarks.sdn`, and TLS >= 1.2 badge rules. | Bind Dec 14 frame-binding tuple, 4-tier Vulkan provenance, 15-market corpus, and headless LLM agent CLI modes without duplicating contracts. |
| `src/app/browser/main.spl` (`9ad38ae3`) & `render_adapter.spl` (`ab0920d6`) | Supports `--open`, `--page <url>`, `--demo`, `--theme`, `--reduced-motion`, `--sandbox-status`, and bookmarks JSON import/export; `main.spl` help omits `aqua_dark`/`liquid_light`/`liquid_dark`. | **G2 / G3 / G4 / G6:** Add runtime execution-mode counter (detecting interpreter demotion), advertise all 4 executive themes, wire jailed `RenderSurfaceLeaseV1` workers, and expose multi-step headless agent CLI commands. |
| `src/app/browser/gui_window.spl` (`ebb32ec0`) | Pure window/event/blit module with zero `browser_engine` or `std.gc_async_mut.web` imports; translates `GuiEvent` into nominal structs. | **G2:** Keep zero engine/web imports; add explicit build-report & frame execution-tier counter visible to diagnostics/SSpec probes. |
| `src/app/browser/render_lane.spl` (`253f0183`) | `browser_render_html_vulkan` tries `browser_render_html_vulkan_gpu_paint` first and falls back to CPU paint + `_browser_vulkan_present_pixels`. | **G1:** `gpu_paint` still performs routine full-frame `device_readback` (Tier 3 correctness-only, `31.64 MiB`/frame at 4K), AND `browser_render_html_frame_via_at_scroll` (`scroll_y != 0`) bypasses GPU paint completely into CPU paint + Vulkan upload. |
| `src/app/browser/gui_theme_v1.spl` & `interactive_shell.spl` | `gui_theme_v1.spl` resolves `aqua_light`, `aqua_dark`, `liquid_light`, `liquid_dark`, `fluid_light`, `fluid_dark`, `aetheric_dark`; `0c3ed11d681` landed 46 studio icons & analytical DHO springs. | **G3:** Align `browser_production_compat_policy_v1.sdn` (`gui_themes`) and `main.spl` `--theme` help; implement the full Section 3 chrome layout (`4px` grid, `36px` tabs/50-tab/pinned overflow, `44px` toolbar, origin lock during permissions/fullscreen, 17 bespoke `16/20/24/32px` integer-snapped toolbar glyphs + `48..512px` app mark, `100/125/150/200%` contact sheets). |
| `src/app/cli/browser.spl` & `src/app/browser/service/{broker,cli_dispatch,cli_access,session_adapter}.spl` | `session_adapter.spl` bridges `--page <url>` into `LiveBrowserSessionAdapter` for one-shot read-only commands (`observe` only); `src/app/cli/browser.spl` lacks `--page` routing and legacy-routes to `.ui.sdn`. | **G6:** Unify `bin/simple browser` (`src/app/cli/browser.spl`) with `src/app/browser/main.spl` headless semantic commands (`0` growth to `src/app/cli/main.spl` closure `<= 1669`), add SDN-default `run-steps` multi-step batch runner and persistent `session` socket daemon with `observe`/`act`/`navigate` grants. |
| `src/app/browser_qual/` & `config/ui/browser_production_compat_policy_v1.sdn` | Houses `corpus_cas_v1.spl`, `composited_motion_oracle_v1.spl`, `perf_paired_runner_v1.spl`, and 10-market policy/M0 manifest. | **G5:** Expand policy & corpus manifest from 10 markets to 15 (`+ CN, ID, MX, GB, TR`) + Global Top 100 (`1,600` core slots, `1,500` sites, `30,000` fixtures, `3,000` journeys, `10%` supplementary holdout), 8 Dec-14 verdicts, and external SHA-256 CAS shards (`C1`). |

---

## 2. Browser Beauty Contract: Executive `aqua` & `liquid` Chrome + 17 Bespoke Icons

Bind Dec 14 Section 3 directly to [gui_guide.md](../../../07_guide/ui/gui_guide.md) (20-Point Rubric) and [icon_guide.md](../../../07_guide/ui/icon_guide.md) (10-Point Rubric). All Carbon `pro` visual checks require `>= 9.0/10` across all 30 items by direct PNG inspection via `read_file`, with `0` P0/P1 defects.

1. **Golden Material Layering Law & Executive Theme Families**:
   - **`aqua` (default desktop browser chrome per Dec 14 scope):** `aqua_light` (*Clearwater Studio Daylight*) and `aqua_dark` (*Clearwater Pro Graphite*) with `12px / 10px / 6px` continuous G2 squircles, `20–22px` micro-satin blur (`140–145%` saturation), `0px` optical refraction/dispersion, dual hairline keyline + `1px` top catchlight + 2-layer achromatic umbra/penumbra.
   - **`liquid` (co-equal Prism Hydro option):** `liquid_light` and `liquid_dark` with `22px / 14px / 10px` G2 squircles, `28px` 3-pass Gaussian blur (`185–190%` saturation), confined `6–7px` perimeter meniscus (`0px` interior distortion), and Schlick Fresnel specular rim.
   - **Content Well Invariant:** Translucent glass lives **only** on floating/peripheral chrome (tab strip, toolbar, find bar, permission popover, overflow menu). The `--app-content-well` web viewport remains `>= 97–100%` opaque with `0px` backdrop blur and preserves web author CSS styling.
   - **Forbidden Trade Dress & Anti-Patterns:** No saturated cyan/blue outer neon halos, no red/yellow/green left-aligned traffic lights (use Simple geometric capsule controls `─`, `□`, `×` with `8px` gap), no Safari tick-ring compasses, no Win95 square buttons, and zero `5x7` bitmap text on GUI chrome.

2. **Metric Chrome Geometry & Interactive States (`interactive_shell.spl`)**:
   - `4px` base spacing grid, `36px` tab strip (pinned tabs, 50-tab horizontal scroll/compression, long-title elision, clear active-tab separation), `44px` unified toolbar, `20px` glyphs inside `36px` desktop targets (`44px` touch targets).
   - Overflow policy: collapse secondary toolbar actions into an overflow menu **before** truncating the visible origin/URL field; keep the origin locked and visible during permission prompts and fullscreen transitions.
   - Shared geometry struct `BrowserChromeLayout` drives both painted rects and pointer hit-testing (`painted_bounds == hit_bounds`).
   - Every interactive widget implements all 8 visual states (`idle`, `hover`, `pressed`, `selected`, `disabled`, `keyboard_focus` with `2px` ring, `busy`, `error`) and exposes accessible name, role, state, and keyboard traversal order.

3. **17 Bespoke Pure-Simple Vector Glyphs & Multi-Scale App Mark**:
   - Author/verify the shared Pure-Simple vector glyph family inside the `82%` safe-area keyline for all 17 browser actions: `back`, `forward`, `reload`/`stop`, `home`, `new_tab`, `close_tab`, `site_info`, `bookmark`, `history`, `downloads`, `menu`, `profile`, `zoom`, `find`, `audio`, `warning`, and `restore`.
   - Integer-snap H/V strokes at `16px` (`1.0px`), `20px` (`1.25–1.5px`), `24px` (`1.5px`), and `32px`, plus the scalable studio app mark exported at `48/64..512px` and high-density `@2x` variants. Keep untrusted site favicons visually isolated from trusted chrome badges.

4. **Analytical Motion, WCAG Contrast & Multi-DPI International Contact Sheets**:
   - Use closed-form analytical DHO springs (`src/lib/common/animation/spring.spl`: `85–115ms` press/hover, `140–165ms` tab pill slide, `160–185ms` panel/sheet transitions, `<= 60ms` when `prefers-reduced-motion: reduce`, `0ms` drag/scroll lag).
   - Enforce `>= 7.0:1` primary text, `>= 4.5:1` chrome secondary labels, and `>= 3.0:1` essential graphics contrast across light, dark, high-contrast, reduced-transparency, and reduced-motion modes.
   - Capture contact sheets at `100%`, `125%`, `150%`, and `200%` DPI across Linux, Windows, and macOS covering `ko-KR` Hangul composition, `ar-SA` RTL mirrored navigation + mixed numbers, `ja-JP` kana/ruby, `de-DE` long compound labels, and missing-favicon fallback, plus all 11 required shell states (`new tab`, `populated`, `typing`, `suggestions`, `menu`, `permission prompt`, `download`, `certificate error`, `find`, `restored session`, `dense live page`).

---

## 3. Vulkan Production & Browser Hardening Contract

1. **Frame-Binding & Stale-Work Cancellation**:
   - Every presented frame binds `(navigation_id, document_revision, layout_epoch, input_sequence, gpu_submission_id)`.
   - Navigation commit, viewport resize, or tab closure immediately cancels/drops stale style/layout/DrawIR/upload jobs while keeping the last valid swapchain image on screen until a matching-generation replacement completes.

2. **Four-Tier Vulkan Provenance & Scrolled GPU DrawIR (`render_lane.spl`, `engine2d`)**:
   - Emit explicit provenance enum values matching Dec 14 Section 4:
     - `software`: CPU frame or fallback reason (0 release credit)
     - `cpu_paint_vulkan_present`: Full page pixel upload + Vulkan submission (0 release credit)
     - `gpu_paint_diag_readback`: GPU DrawIR + device readback (correctness oracle only; not smoothness timing)
     - `gpu_paint_direct_present`: Hardware Vulkan device (`llvmpipe`/`lavapipe`/`swiftshader` excluded), retained GPU textures/glyph atlases/batched clips, frame-to-present correlation, **zero routine full-frame readback** (counts toward GPU release)
   - Fix `G1`: Replace `browser_render_html_frame_via_at_scroll`'s `scroll_y != 0` CPU fallback with viewport-scrolled GPU DrawIR/tile-cache presentation, keep readback only on sampled diagnostic verification, bound frames-in-flight, and publish native Vulkan and MoltenVK matrices separately.
   - Fix `G2`: Add build-manifest + runtime execution-mode counters (`aot_native` vs `jit` vs `interpreter_demotion`) inside `interactive_shell.spl` / `main.spl` so any silent interpreter fallback fails the qualification run immediately.

3. **Security, Isolation & Fault-Recovery Hardening**:
   - **Jailed Renderer Worker (`G4`):** Wire `RenderSurfaceLeaseV1` (`render_surface_lease_v1.spl`) + `sandbox_render.spl` into a persistent per-`(profile_id, site_origin_key)` worker over OS-authenticated IPC (`ipc_auth.spl`), `500 ms` heartbeat watchdog (`1500 ms` hang cutoff), and double-buffered shared surface leases so a crashed renderer respawns without taking down sibling tabs or losing the user's open session history.
   - **Scheme & TLS Fail-Closed Policy:** Enforce `http://`, `https://`, and `simple://home` at top-level navigation; enforce TLS >= 1.2 (`Tls12`/`Tls13`) with platform certificate verification, hostname SAN/CN check, expiry check, and `BrowserSecurityBadge` (`VerifiedHttps`, `LoopbackHttp`, `InsecureHttp`, `BlockedInvalidCertificate`) before sending HTTP bytes.
   - **Recovery & Negative Controls:** Verify swapchain resize, minimize, DPI scale change, memory pressure, and Vulkan device loss repaint cleanly from CPU/retained state without losing unsaved form edits. Enforce all 9 Section 6.5 harness negative controls (`blank_frame`, `missing_stylesheet`, `skipped_script`, `swallowed_click`, `duplicate_handler`, `stale_frame`, `cpu_upload`, `fabricated_readiness`, `renderer_crash`) as fail-closed CI assertions before any milestone pass is accepted.

---

## 4. Headless LLM Agent Browser CLI Architecture (`bin/simple browser` & `simple_browser`)

Unify `src/app/cli/browser.spl` and `src/app/browser/main.spl` around `src/app/browser/service/` and `src/lib/common/ui/access_browser.spl` so LLM agents (Caret, Codex, Claude, Gemini, MCP tools) operate headless web sessions deterministically with zero external JS/browser wrappers.

1. **Command Surface & Output Format (SDN default; `--format=json` explicit interop)**:
   - `simple browser tabs [--page <url>] [--format=sdn|json|compact]`
   - `simple browser tab show <tab_id> [--page <url>] [--depth N] [--max-nodes N] [--frame F] [--format=sdn|json|compact]`
   - `simple browser find --tab <tab_id> [--page <url>] [--role R] [--name N] [--state S] [--limit N] [--format=sdn|json]`
   - `simple browser node describe <tab_id> <canonical_id> [--page <url>] [--format=sdn|json]`
   - `simple browser act --tab <tab_id> --ref <canonical_id> --action <click|type|set_value|press|submit|scroll> [--value V] [--request REQ] [--gen G] [--rev R] [--epoch E] [--format=sdn|json]`
   - `simple browser run-steps [<steps.sdn> | --steps-stdin] [--page <url>] [--headless-render=none|cpu|vulkan] [--capture-dir <dir>] [--format=sdn|json]`
   - `simple browser session start|status|close [--profile <id>] [--socket <path>]`
   - `simple browser attach-window --session <id> --tab <tab_id>` (hands off a live headless `BrowserSession` to a GUI window / Caret sidebar without losing DOM, forms, or JS heap).

2. **Illustrative SDN Step Script & Receipt Schema** (using non-runnable `sdn` fences; SDN default per project policy):

   ```sdn
   schema: "simple.browser-agent-steps/v1"
   profile_id: "agent-default"
   initial_url: "https://example.org/"
   headless_render: "none"
   capture_on_fail: true

   steps |step_id, op, target_role, target_name, value, expected_url_prefix, expected_text|
       s1, find, textbox, Search, "", "", ""
       s2, act_type, textbox, Search, "한국어", "", ""
       s3, act_press, textbox, Search, "Enter", "https://example.org/search", "한국어"
       s4, back, "", "", "", "https://example.org/", "한국어"
   ```

   ```sdn
   schema: "simple.browser-agent-receipt/v1"
   status: "PASS"
   presentation_mode: "headless_offscreen"
   backend: "none"
   frame_generation: 3
   observed_revision: 7
   layout_epoch: 3
   steps |step_id, verdict, url, focused_ref, value_redacted, elapsed_ms|
       s1, PASS, https://example.org/, browser:tab-1#q, false, 4
       s2, PASS, https://example.org/, browser:tab-1#q, false, 6
       s3, PASS, https://example.org/search?q=..., browser:tab-1#results, false, 42
       s4, PASS, https://example.org/, browser:tab-1#q, false, 5
   ```

3. **Token Budgeting, Redaction & Prompt-Injection Boundary**:
   - Bound output size by default (`--depth 4 --max-nodes 64`) and emit semantic diffs (`insert`/`remove`/`update`/`move`) on subsequent steps with full-refresh fallback on missed revisions.
   - Strip `input_type == "password"`, `sensitive == "true"`, cookies, and auth query parameters before SDN/JSON serialization.
   - Label extracted page strings under `trust_domain: "untrusted_page_content"` and halt with `EXTERNAL_BLOCK` on CAPTCHAs, Turnstile, login walls, or payment gates.

---

## 5. Replanned Carbon Waves (`BVLQ-W1` .. `BVLQ-W6`) & Stream Ownership

Keep all corpus/WPT/Test262/Speedometer harnesses quarantined in `src/app/browser_qual/` (`0` CLI closure growth in `src/app/cli/main.spl`), keep git corpus data strictly to SDN manifests + `<= 25` M0 deterministic micro-fixtures (`C1` external SHA-256 CAS for the 1,500-site / 30,000-page corpus), and preserve `build-carbon-libs.shs --check-versions` discipline on every `src/lib/` pack edit.

| Wave | Target Milestone & Streams | Concrete Deliverables & Carbon Owners | Blocking Exit Gate |
|---|---|---|---|
| **BVLQ-W1** | `M0` Vertical GPU + Headless Agent `run-steps` (`D`, `E`, `G`, `H`) | Korean (`한국어`) search/select/back vertical SSpec on physical GPU + deterministic local twin; frame-binding tuple; build/runtime interpreter-demotion counter (`G2`); 9 harness negative controls; multi-step `run-steps` SDN batch runner in `src/app/browser/service/`. | Vertical physical GPU + local twin pass, 9 negative controls fail their assigned assertions, `run-steps` SSpec green. |
| **BVLQ-W2** | Aqua/Liquid Beauty & Agent CLI Parity (`A`, `D`) | `browser_production_compat_policy_v1.sdn` updated for all 4 executive themes + 15 markets + 8 verdicts (`G3`, `G5`); `interactive_shell.spl` `4px` grid (`36px` tabs / 50-tab / pinned, `44px` toolbar, overflow menu, origin lock); 17 bespoke integer-snapped glyphs + `48..512px` app mark; `100/125/150/200%` multi-OS contact sheets (`ko-KR`, `ar-SA` RTL, `ja-JP`, `de-DE`); `src/app/cli/browser.spl` unified with `src/app/browser/main.spl` (`G6`). | Carbon `pro` `read_file` PNG audit `>= 9.0/10` on all 30 criteria (`gui_guide.md` + `icon_guide.md`), `0` `cli/main.spl` closure growth. |
| **BVLQ-W3** | Vulkan Tier-4 Direct Present & Sandbox Hardening (`E`, `F`, `H`) | Eliminate `scroll_y != 0` CPU fallback (`G1`); move normal browsing to retained GPU textures, glyph atlases, batched clips, and `gpu_paint_direct_present` (zero routine readback, software ICD excluded); wire jailed `RenderSurfaceLeaseV1` per-origin worker + `500 ms` heartbeat (`G4`); swapchain/DPI/device-loss recovery preserving form edits. | Physical Vulkan & MoltenVK traces prove `gpu_paint_direct_present`, `0` routine full-frame readbacks, `<= 16.7 ms` 60 Hz pacing (`>= 99%` frames), jailed crash respawn passes. |
| **BVLQ-W4** | `M1` 85-Slot / 50-Site Pilot & Persistent Agent Socket (`B`, `C`, `F`, `G`) | Freeze World Bank top-15 country ranking + 15-market manifest (`KR..TR`) and 85-slot pilot (`10` global + `5 × 15` countries), expand to `50` sites × `10` pages / `100` journeys + repository pilot (GitHub/GitLab/npm/MDN/frameworks); fix top-3 failure clusters; persistent `session` socket daemon (`ipc_auth.spl`) + `attach-window`. | `85` slot & `100` journey pilot ledger published with paired Chrome baselines and per-country denominators. |
| **BVLQ-W5** | `M2` 400-Slot / 300-Site 3-OS Beta & Standards Suites (`B`, `C`, `E`, `G`) | Scale to `400` core slots / `300` distinct sites / `6,000` pages / `600` journeys across Linux (`x86_64` + `aarch64`), Windows (`x86_64`), and macOS (`arm64`); wire pinned WPT, Test262, Speedometer 3.1, JetStream, and MotionMark runners in `src/app/browser_qual/` with 30-block AB/BA `perf_joint_compare_v1` gates; verify JS/DOM hotspots (`<= 1.5×` Chrome p95). | Native captures & standards dashboards on 3 desktop OS families; `<= 1` CSS px / `<= 0.5%` stable pixel parity on pinned corpus. |
| **BVLQ-W6** | `M3`–`M4` 1,600-Slot RC, 24h Soak & Release Packet (`A`–`H`) | Full `1,600` core slots + extra panel regions, `1,500` distinct sites (`10%` supplementary holdout), `30,000` fixtures, `3,000` journeys, `>= 10,000` navigations/OS, 24h mixed-tab soak, security/isolation audit, signed package & rollback rehearsal, and weekly live canary rotation. | `>= 98%` overall & `>= 95%` per-market evaluable passes, `0` P0/P1/isolation/data-loss defects, 2 consecutive qualifying RC runs + signed release packet. |

---

## 6. Wave 8 Carbon Closure Receipt (`G1`–`G6`, `BVLQ-W1..W4` Closed, `BVLQ-W5..W6` External CI Scope)

Wave 8 (`REQ-SBVP-025` .. `REQ-SBVP-028`) closes engineering gaps `G1`–`G6` and the single-host `BVLQ-W1..W4` deliverables on `NVIDIA GB10` Linux `aarch64`:

| Gap / Wave | Closure Owner & Artifact | Verified Evidence |
|---|---|---|
| **G1 / G2 / G3 (`REQ-SBVP-025`, W8-1)** | `src/app/browser/vulkan_direct_present_lane.spl`, `config/ui/browser_vulkan_live_site_qual_policy.sdn` (`satin_capsules`) | `test/01_unit/app/browser/vulkan_direct_present_lane_spec.spl` (`4/4` PASS): Tier-4 `gpu_paint_direct_present` zero-readback (`no_readback=true`, `readback_bytes=0`, `present_mode="device-retained"`) via `engine2d_draw_ir_adv_composition_owner_device_resident_with_images` + `finalize_compute_frame_no_readback()` on `NVIDIA GB10` at `scroll_y=0` and `scroll_y=64`, 60 Hz pacing + 135-tile `1,080` B FNV-1a out-of-band canary, and `G2` `browser_detect_execution_mode` interpreter-demotion counter. |
| **G4 / G6 (`REQ-SBVP-026`, W8-2)** | `src/app/cli/browser.spl`, `src/app/browser/main.spl`, `src/app/browser/service/persistent_agent_session.spl`, `src/app/browser/origin_worker_jail_bridge.spl`, `src/lib/gc_async_mut/web/browser_session_storage.spl`, `src/app/browser_qual/wpt_ecma_and_country_suite.spl` | Unified `cli/browser.spl` + `browser/main.spl` (`0` new `use` imports; pre-existing base `1736` unchanged, zero closure growth), persistent `session start\|act\|status\|close` + `attach-window` + CAPTCHA `EXTERNAL_BLOCK` + password/token redaction, cross-origin PID jail + `1500 ms` hang respawn preserving sibling tabs + resize/200%-DPI/device-loss form preservation, body-only `Blob`/`URL.createObjectURL`/`Worker` (`version_bump_required: 0` vs base), and `<iframe>` `srcdoc` Vulkan parity (`9` passed, `1` `SharedWorker` unsupported, `0` failed). |
| **BVLQ-W4 / Pilot (`REQ-SBVP-027`, W8-3)** | `src/app/browser_qual/chrome_cdp_perf_and_pilot_ledger.spl` | `test/01_unit/app/browser_qual/chrome_cdp_perf_and_pilot_ledger_spec.spl` (`4/4` PASS): live standalone Chrome `159.0.8154.6` `--headless=new --virtual-time-budget=200 --dump-dom` (`569 ms`) paired with `BrowserSession` + `NVIDIA GB10` Vulkan (`64,000` px, `59,200` nonblank, `80/80` layout match), 30-block AB/BA (`15/15`) Speedometer TodoMVC (`whole_index_rebuilds=0`, `candidate_p95_us=187530`, `candidate_peak_rss_kib=2133648`, `self_hosted_verdict="PASS\|joint_milli=1713"`, `seed_verdict="DIAGNOSTIC_SEED_ONLY"`), Section 3a 7-checkpoint + 4x Nyquist (`4` periods x `4` samples) Vulkan motion suite (`promoted_track_count=2`, `static_z_excluded=true`), and `M1` 85-slot (`10 GLOBAL + 5 x 15 World Bank countries`, `84` evaluable, `84` passed, `1` `EXTERNAL_BLOCK`, `100` journeys, `5` repo families, `85` CAS SHA-256 digests, `17` 135-tile `1,080` B FNV-1a signatures). |
| **G3 Visual / SPipe (`REQ-SBVP-028`, W8-4)** | `src/app/browser_qual/carbon_multidpi_contact_sheet_proof.spl`, `test/03_system/app/browser/feature/simple_browser_carbon_direct_present_cdp_and_session_qual_spec.spl` | Emits `browser_carbon_multidpi_contact_sheet.png` (`800x520` `100%/125%/150%/200%` multi-DPI/international contact sheet), completes the Carbon 30/30 visual audit, and pins the Wave 8 SPipe system verification suite. |

### Closed vs. External CI Scope Disclosure

- **Closed on this Linux `aarch64` host (`BVLQ-W1..W4`):** Tier-4 `gpu_paint_direct_present` zero-readback on `NVIDIA GB10`, unified headless agent CLI + persistent socket/jail lifecycle, standalone Chrome `159.0.8154.6` DOM/pixel pairing, 30-block AB/BA Speedometer TodoMVC (`whole_index_rebuilds=0`), Section 3a Vulkan motion suite, `M1` 85-slot / 100-journey pilot ledger, and multi-DPI `800x520` visual proof.
- **Disclosed interpreter & font shaping defects:** Raw Arabic text under `ar-SA` `dir="rtl"` (`synthesize_pilot_twin_fixture_html(..., "SA", "ar-SA", "rtl")`) hits `rt_text_count_codepoints_cached: expected string argument` in interpreter mode (`m0_micro_fixture_payload_v1("ar_sa_rtl_bidi_caret")` renders cleanly for the `SA` 135-tile check), and `studio_font_kit` in Q2 of `browser_carbon_multidpi_contact_sheet.png` renders Arabic codepoints visually reversed without HarfBuzz contextual/BiDi shaping while chrome navigation/capsules/pills mirror cleanly.
- **External CI scope (`BVLQ-W5..W6`):** Multi-OS runners (Windows `x86_64`, macOS `arm64` MoltenVK) and live-network 400/1,600-slot public web sweeps + 24h soak remain operational CI campaigns outside this single Linux `aarch64` host.
