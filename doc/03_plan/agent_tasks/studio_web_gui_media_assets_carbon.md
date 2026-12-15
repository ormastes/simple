# Agent Task Breakdown — Studio Web, GUI, Media & Assets (Carbon Edition)

**Baseline:** `origin/release/1.0.0` at `d76bcb30f138`  
**Sidecar Policy:** `N/A — single Carbon High owner with full 30-point visual review`  
**Merge Owner:** Carbon High Coordinator (`release/1.0.0` PR landing via `gh pr merge --admin --merge`)  
**Final Reviewer:** Carbon (`pro`) 30-Point GUI + Icon Visual Auditor (`gui_guide.md` §7 + `icon_guide.md` §7)

---

## Disjoint Workstream Ownership

| Task ID | Workstream | Owned Paths | Dependencies | Gate |
|---|---|---|---|---|
| `SWGM-T1` | Carbon Plan & SPipe Prerequisites | `doc/01_research/**`, `doc/02_requirements/**`, `doc/03_plan/**`, `doc/04_architecture/**`, `doc/05_design/**`, `simple_web_gui_media_assets_final_plan.md` | Live `release/1.0.0` (`d76bcb30f138`) | All SPipe prerequisite docs present; 0 edits outside doc paths. |
| `SWGM-T2` | Media Decoders & Request Lease (`common.image`, `config/media`) | `src/lib/common/image/{image_info,image_decode,gif_decode,jxl_*}.spl`, `config/media/format_policy.sdn` | `SWGM-T1` | `REQ-SWGM-001..003`, `NFR-SWGM-001`; `build-carbon-libs.shs --check-versions` PASS. |
| `SWGM-T3` | 60-App / 216-Action Registry, Rights-Holds & Renderer (`common.ui`, `nogc_sync_mut.ui`, `liquid_showcase`) | `src/lib/common/ui/app_icon_registry.spl`, `src/lib/nogc_sync_mut/ui/studio_icon_renderer.spl`, `src/app/liquid_showcase/theme_scale_matrix.spl` | `SWGM-T1` | `REQ-SWGM-004..005, 007, 009`; `Lo`/`Ld` collision resolved; 66 rights-holds enforced; 0 banned motifs. |
| `SWGM-T4` | Web `<picture>`, Studio CSS & TUI CSS Parity | `src/lib/common/ui/theme_html/*`, `src/lib/common/ui/wm_theme_css.spl`, `src/app/ui.tui/*` | `SWGM-T3` | `REQ-SWGM-008..009`; OFL fonts, `--app-content-well`, `prefers-reduced-motion`, 24-bit/256/16/mono TUI. |
| `SWGM-T5` | `BrowserSession` Dispatch, 4-Tier GPU Provenance & GPU JXL | `src/lib/gc_async_mut/web/browser_session_loading.spl`, `src/app/browser/{render_lane,vulkan_direct_present_lane,interactive_shell}.spl`, `src/lib/gc_async_mut/gpu/*` | `SWGM-T2` | `REQ-SWGM-010`, `NFR-SWGM-002`; `gpu_paint_direct_present` `readback_bytes == 0`; physical Vulkan/CUDA/Metal receipts. |
| `SWGM-T6` | Offline SPM Asset-Pack Pilot & Publisher Split | `src/app/pkg/*`, `src/app/spm/*`, external `@ormastes/studio-icons` & `@ormastes/ui-assets` | `SWGM-T1`, `SWGM-T3` | `REQ-SWGM-006`, `NFR-SWGM-005`; `simple-spk-archive/1` (`tar`+`gzip`) `--frozen` offline install + rollback; `check-tree-size-push.shs` PASS. |
| `SWGM-T7` | SPipe Executable Spec, Visual Contact Sheets & Final Verification | `test/01_unit/lib/common/image/browser_image_decode_dispatch_spec.spl`, `test/03_system/app/browser/feature/*`, `doc/06_spec/**` (generated) | `SWGM-T2..T6` | Carbon 30/30 visual rubric `>= 9.0/10` via direct `read_file` on PNGs; `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`; `/verify` `STATUS: PASS`. |
