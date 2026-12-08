# vulkan_damage_plan_present_api_absent_orphaned_specs_2026-11-28

- Bug ID: `vulkan_damage_plan_present_api_absent_orphaned_specs_2026-11-28`
- Status: FIXED
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/vulkan_damage_plan_present_api_absent_orphaned_specs_2026-11-28.sdn](db/vulkan_damage_plan_present_api_absent_orphaned_specs_2026-11-28.sdn) (exact ID `vulkan_damage_plan_present_api_absent_orphaned_specs_2026-11-28`).
- Source: [test/02_integration/rendering/vulkan_damage_present_spec.spl](../../../test/02_integration/rendering/vulkan_damage_present_spec.spl); historical source line `1`.
- Existing cited test: [test/02_integration/rendering/vulkan_damage_present_spec.spl](../../../test/02_integration/rendering/vulkan_damage_present_spec.spl).

This is a registration index for the existing canonical record. Commits `ec6daa4866e` and `7e5c835db89` retargeted the orphaned specs to `stage_present_damage` + `present()` + `latest_frame_receipt()` / `build_damage_plan`. Verified 2026-12-08 on ARM64 Linux (NVIDIA Thor live Vulkan, `VulkanBackend.init(8, 4) == true`): `test/02_integration/rendering/vulkan_damage_present_spec.spl` 4/4 PASS, `test/01_unit/check/vulkan_damage_transfer_contract_spec.spl` 2/2 PASS, `test/01_unit/check/draw_ir_damage_present_route_contract_spec.spl` 3/3 PASS.
