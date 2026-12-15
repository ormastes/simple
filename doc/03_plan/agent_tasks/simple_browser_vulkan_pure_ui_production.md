# Agent Task Breakdown — Simple Browser Vulkan Production & Studio UI (Waves 1-3)

**Merge Owner:** Release-1.0.0 Browser Delivery Lane
**Final Reviewer:** High-capability verification pass (`$verify` + SSpec gate + repo audits)

| Stream / Wave | Sidecar Scope | Owned Files | Acceptance Proof |
|---|---|---|---|
| Wave 1 (Shared Font, Search & Vulkan DrawIR) | N/A | `sfnt.spl`, `text_search_bmh.spl`, `simple_web_renderer.spl`, `render_lane.spl` | `sfnt_ttc_and_bmh_search_spec.spl` |
| Wave 2 (Pure-Simple Studio UI & Sibling App) | N/A | `studio_chrome_primitives.spl`, `studio_icon_renderer.spl`, `studio_font_kit.spl`, `browser_tabs_and_find.spl`, `liquid_showcase/main.spl` | `browser_studio_ui_tabs_find_spec.spl`, PNG visual inspection |
| Wave 3 (History Restore, Agent CLI, Dec-14 Qual & SPipe) | N/A | `navigation_controller.spl`, `interactive_shell.spl`, `agent_steps_runner.spl`, `main.spl`, `cli/browser.spl`, `vulkan_live_qual_gate.spl`, `config/ui/browser_vulkan_*.sdn` | `browser_agent_steps_and_history_restore_spec.spl`, `browser_vulkan_live_qual_gate_spec.spl`, `simple_browser_vulkan_pure_ui_production_spec.spl`, `sspec-score-seed-lane.shs >= 95` |
| Wave 8 Lane W8-1 (`REQ-SBVP-025` Tier-4 Direct Present & `G2`) | N/A | `vulkan_direct_present_lane.spl`, `config/ui/browser_vulkan_live_site_qual_policy.sdn` | `vulkan_direct_present_lane_spec.spl` (`4/4` PASS), `NVIDIA GB10` `gpu_paint_direct_present` (`no_readback=true`, `readback_bytes=0`) |
| Wave 8 Lane W8-2 (`REQ-SBVP-026` Unified CLI, Socket, Jail & `Blob`/`Worker`/`srcdoc`) | N/A | `cli/browser.spl`, `browser/main.spl`, `persistent_agent_session.spl`, `origin_worker_jail_bridge.spl`, `browser_session_storage.spl`, `wpt_ecma_and_country_suite.spl` | `wpt_ecma_and_country_suite_spec.spl` (`9` pass / `1` `SharedWorker` unsupported / `0` fail), `0` new `use` imports in `cli/browser.spl` |
| Wave 8 Lane W8-3 (`REQ-SBVP-027` Chrome 159 CDP/DOM Pair, 30-Block Speedometer, Motion & M1 85-Slot Ledger) | N/A | `chrome_cdp_perf_and_pilot_ledger.spl` | `chrome_cdp_perf_and_pilot_ledger_spec.spl` (`4/4` PASS), `browser_qual_carbon_waves_spec.spl` (`4/4` PASS), Chrome `159.0.8154.6` + `NVIDIA GB10` + `M1` 85-slot / 100-journey ledger |
| Wave 8 Lane W8-4 / W8-4b (`REQ-SBVP-028` Multi-DPI Sheet, Carbon 30/30, SPipe & Plan/Doc Closure) | N/A | `carbon_multidpi_contact_sheet_proof.spl`, `simple_browser_carbon_direct_present_cdp_and_session_qual_spec.spl`, replan & `doc/01..09` Markdown | `browser_carbon_multidpi_contact_sheet.png` (`800x520`), Carbon 30/30 visual audit, Wave 8 SPipe spec, `check-md-fence-wellformed.shs` |
