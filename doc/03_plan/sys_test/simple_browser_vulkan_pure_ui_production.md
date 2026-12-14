# System Test Plan — Simple Browser Vulkan Production, Studio UI & Agent CLI

**Spec File:** `test/03_system/app/browser/feature/simple_browser_vulkan_pure_ui_production_spec.spl`
**Generated Manual:** `doc/06_spec/03_system/app/browser/feature/simple_browser_vulkan_pure_ui_production_spec.md`

## Coverage Matrix

| Group | Covered REQs | Verification Scope |
|---|---|---|
| Studio UI, Fonts & Search | `REQ-SBVP-001`, `REQ-SBVP-002` | All 7 Aqua/Liquid/Fluid/Aetheric themes, 45-tab overflow + active pin, BMH UTF-8 `Ctrl+F` (`한국어`), `.ttc` + CFF Hangul font metrics |
| Korean Pilot & History Restore | `REQ-SBVP-003`, `REQ-SBVP-004` | `한국` -> `한국어` single commit, Enter submit, tall results scroll (`240px`), forward link navigation, `Back` restoring scroll (`240px`) and form input (`"한국어"`), `Forward` restoring scroll (`240px`) |
| Agent CLI Security & Honesty | `REQ-SBVP-005` | SDN default + JSON export, `[REDACTED]` password/token scrubbing, `headless_offscreen` non-window flag, immediate `EXTERNAL_BLOCK` on `cf-turnstile` |
| Dec-14 Qualification Gates | `REQ-SBVP-006`, `REQ-SBVP-007`, `REQ-SBVP-008` | 15-market 1,600-slot ledger, 25-fixture SHA-256 CAS (`20 dev / 5 holdout`), hardware-only `gpu_paint_direct_present` release gate, all 9 Section 6.5 negative controls |
