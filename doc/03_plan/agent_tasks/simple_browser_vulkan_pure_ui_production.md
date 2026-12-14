# Agent Task Breakdown — Simple Browser Vulkan Production & Studio UI (Waves 1-3)

**Merge Owner:** Release-1.0.0 Browser Delivery Lane
**Final Reviewer:** High-capability verification pass (`$verify` + SSpec gate + repo audits)

| Stream / Wave | Sidecar Scope | Owned Files | Acceptance Proof |
|---|---|---|---|
| Wave 1 (Shared Font, Search & Vulkan DrawIR) | N/A | `sfnt.spl`, `text_search_bmh.spl`, `simple_web_renderer.spl`, `render_lane.spl` | `sfnt_ttc_and_bmh_search_spec.spl` |
| Wave 2 (Pure-Simple Studio UI & Sibling App) | N/A | `studio_chrome_primitives.spl`, `studio_icon_renderer.spl`, `studio_font_kit.spl`, `browser_tabs_and_find.spl`, `liquid_showcase/main.spl` | `browser_studio_ui_tabs_find_spec.spl`, PNG visual inspection |
| Wave 3 (History Restore, Agent CLI, Dec-14 Qual & SPipe) | N/A | `navigation_controller.spl`, `interactive_shell.spl`, `agent_steps_runner.spl`, `main.spl`, `cli/browser.spl`, `vulkan_live_qual_gate.spl`, `config/ui/browser_vulkan_*.sdn` | `browser_agent_steps_and_history_restore_spec.spl`, `browser_vulkan_live_qual_gate_spec.spl`, `simple_browser_vulkan_pure_ui_production_spec.spl`, `sspec-score-seed-lane.shs >= 95` |
