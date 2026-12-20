# simpleos_p3_desktop_hw_spec

> SimpleOS P3 Desktop & Hardware Coverage Manual (D31–D35)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simpleos_p3_desktop_hw_spec

SimpleOS P3 Desktop & Hardware Coverage Manual (D31–D35)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `test/03_system/os/simpleos/feature/simpleos_p3_desktop_hw_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

SimpleOS P3 Desktop & Hardware Coverage Manual (D31–D35)

Demonstrates the five P3 desktop and hardware coverage services on
`release/1.0.0`: isolated Linux-personality application compatibility with
explicit unsupported-operation reporting, gaming input with force-feedback
unplug recovery and accessibility preservation, multi-function USB-C and
Thunderbolt dock disconnect cleanup without duplicate IDs, truthful per-feature
ARM64/RV64/x86-64 accelerator claims with flush/fence-safe thermal policy,
and high-bit-depth workstation media rendering with authorized remote asset
transfer and verified checkpoint resume.

## Scenarios

### SimpleOS P3 Desktop & Hardware Coverage

#### isolates compat apps with explicit Unsupported reports and preserves accessibility across gaming unplug

_Requirements: `REQ-SOS-031`_

_Section: Application Compatibility & Interactive Gaming_

- Execute full D31 compatibility lifecycle inside bounded limits and surface Unsupported operations
   - Expected: worker.launch("org.example.editor", 512u64, 4u64).label equals `Supported(linux-personality)`
   - Expected: worker.edit_document("org.example.editor", "edit-1").label equals `Supported(rev-1)`
   - Expected: worker.save_document("org.example.editor", 256u64).label equals `Supported(saved-rev-1)`
   - Expected: worker.print_or_export("org.example.editor", false, "/work/doc.pdf").label equals `Supported(/work/doc.pdf)`
   - Expected: worker.print_or_export("org.example.editor", true, "ipp://lab").label equals `Unsupported(no_linux_cups_bridge)`
   - Expected: worker.restart("org.example.editor").label equals `Supported(restarts-1)`
   - Expected: worker.uninstall("org.example.editor", 512u64, 6u64, 1280u64).label equals `Supported(uninstalled)`
- Unplug active gamepad under FF load and verify desktop focus, audio, and reduced-motion stay intact
   - Expected: gaming.enqueue_ff("pad-0", 70u32, 120u32).is_ok() is true
   - Expected: gaming.enter_relative_pointer("game-win").is_ok() is true
   - Expected: tp.present_mode equals `composited-vsync`
   - Expected: rep.dropped_ff_count equals `1u64`
   - Expected: rep.relative_pointer_released is true
   - Expected: rep.reduced_motion_preserved is true
   - Expected: rep.accessibility_preserved is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 54 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Execute full D31 compatibility lifecycle inside bounded limits and surface Unsupported operations")
var worker = AppCompatWorker.new("linux-compat-0", "2026.12", WorkerLimits(
    max_memory_bytes: 1024u64, max_fds: 16u64, max_fs_bytes: 4096u64,
    network_allowed: false, graphics_isolated: true, audio_isolated: true
))
expect(worker.register_matrix_entry(CompatMatrixEntry(
    app_id: "org.example.editor", app_name: "Example Editor", app_version: "2.4.1",
    matrix_version: "2026.12", tier: CompatTier.LinuxPersonality, package_id: "pkg.compat.editor",
    ops: [
        CompatOpSupport(op: CompatOpKind.Install, supported: true, reason: ""),
        CompatOpSupport(op: CompatOpKind.Launch, supported: true, reason: ""),
        CompatOpSupport(op: CompatOpKind.Open, supported: true, reason: ""),
        CompatOpSupport(op: CompatOpKind.Edit, supported: true, reason: ""),
        CompatOpSupport(op: CompatOpKind.Save, supported: true, reason: ""),
        CompatOpSupport(op: CompatOpKind.Export, supported: true, reason: ""),
        CompatOpSupport(op: CompatOpKind.Print, supported: false, reason: "no_linux_cups_bridge"),
        CompatOpSupport(op: CompatOpKind.Restart, supported: true, reason: ""),
        CompatOpSupport(op: CompatOpKind.Uninstall, supported: true, reason: "")
    ]
)).is_ok()).to_equal(true)
expect(worker.install("org.example.editor", 1024u64).label).to_start_with("Supported(")
expect(worker.launch("org.example.editor", 512u64, 4u64).label).to_equal("Supported(linux-personality)")
expect(worker.open_document("org.example.editor", "/work/doc.md", 2u64).label).to_start_with("Supported(")
expect(worker.edit_document("org.example.editor", "edit-1").label).to_equal("Supported(rev-1)")
expect(worker.save_document("org.example.editor", 256u64).label).to_equal("Supported(saved-rev-1)")
expect(worker.print_or_export("org.example.editor", false, "/work/doc.pdf").label).to_equal("Supported(/work/doc.pdf)")
expect(worker.print_or_export("org.example.editor", true, "ipp://lab").label).to_equal("Unsupported(no_linux_cups_bridge)")
expect(worker.restart("org.example.editor").label).to_equal("Supported(restarts-1)")
expect(worker.uninstall("org.example.editor", 512u64, 6u64, 1280u64).label).to_equal("Supported(uninstalled)")

step("Unplug active gamepad under FF load and verify desktop focus, audio, and reduced-motion stay intact")
val acc = AccessibilityPolicySnapshot(
    reduced_motion: true, screen_reader_enabled: true,
    high_contrast_active: true, keyboard_only_mode: true
)
var gaming = GamingInputService.new("gaming-seat0", acc, 16000u64)
expect(gaming.register_device(InputDeviceProfile(
    device_id: "pad-0", device_kind: "gamepad", generation_id: 1u64, connected: false,
    buttons: [ButtonBinding(raw_code: 304u32, logical_action: "jump")],
    axes: [AxisBinding(raw_axis: 0u32, logical_axis: "move_x", deadzone_pct: 10u32, inverted: false)],
    supports_ff: true, max_ff_queue: 2u64
)).is_ok()).to_equal(true)
expect(gaming.enqueue_ff("pad-0", 70u32, 120u32).is_ok()).to_equal(true)
expect(gaming.enter_relative_pointer("game-win").is_ok()).to_equal(true)
val tp = gaming.apply_timing_profile("game-win", TimingProfile(
    profile_id: "low-lat-120", fullscreen_active: true, target_refresh_hz: 120u32,
    low_latency_audio_us: 2000u32, present_mode: "animated-blur-fullscreen"
)).unwrap()
expect(tp.present_mode).to_equal("composited-vsync")
val rep = gaming.unplug_device_under_load("pad-0")
expect(rep.dropped_ff_count).to_equal(1u64)
expect(rep.relative_pointer_released).to_equal(true)
expect(rep.reduced_motion_preserved).to_equal(true)
expect(rep.accessibility_preserved).to_equal(true)
```

</details>

#### recovers cleanly from dock disconnect, rejects fake VM GPU claims, and resumes authorized remote renders

_Requirements: `REQ-SOS-032`_

_Section: Docks, Accelerators & Workstation Media_

- Disconnect multi-function dock during active file copy and reconnect without duplicate device IDs
   - Expected: docks.attach_device(dock).is_ok() is true
   - Expected: docks.attach_device(ssd).is_ok() is true
   - Expected: docks.attach_device(pen).is_ok() is true
   - Expected: docks.bind_display("DP-EXT-1", "dock-1", "dock-main").is_ok() is true
   - Expected: docks.submit_pen_sample(PenSample(device_id: "dock-pen", x: 100, y: 200, pressure: 4096u32, tilt_x: 0, tilt_y: 0)).is_ok() is true
   - Expected: docks.start_transfer("copy-1", "dock-ssd", "storage_copy", 10000u64).is_ok() is true
   - Expected: detach.aborted_transfers equals `1u64`
   - Expected: detach.stale_mappings_remaining equals `0u64`
   - Expected: detach.restored_focus_window equals `desktop`
   - Expected: docks.attach_device(dock).unwrap() equals `2u64`
   - Expected: docks.count_device_entries("dock-main") equals `1u64`
- Reject QEMU Venus bare-metal claim and defer thermal suspend until flush and media fence complete
   - Expected: validate_accelerator_claim(fake_venus).valid is false
   - Expected: mat.apply_thermal_and_power_event(96000, true).suspend_allowed is false
   - Expected: mat.apply_thermal_and_power_event(96000, true).suspend_allowed is true
- Transfer only authorized assets to remote render node, cancel, and resume from verified checkpoint
   - Expected: plan.transferred_asset_ids.len() equals `1`
   - Expected: plan.excluded_asset_ids[0] equals `talent-secret`
   - Expected: render.record_checkpoint(jid, 39u64, "sha256:cp39", 2u64, true).is_ok() is true
   - Expected: render.cancel_render(jid).is_ok() is true
   - Expected: render.get_render(resumed).unwrap().start_frame equals `40u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 75 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Disconnect multi-function dock during active file copy and reconnect without duplicate device IDs")
var docks = DockPeripheralService.new("dock-svc-0", ThunderboltAuthPolicy.AuthorizedOnly, 90000u32, "desktop")
val dock = PeripheralDescriptor(
    device_id: "dock-main", dock_id: "dock-1", kind: PeripheralKind.ThunderboltDock,
    bus_path: "tb:01.0", vendor_id: 0x8086u32, product_id: 0x15f0u32,
    generation_id: 1u64, requested_mw: 15000u32,
    isolation_group_verified: true, user_approved: true, connected: false
)
val ssd = PeripheralDescriptor(
    device_id: "dock-ssd", dock_id: "dock-1", kind: PeripheralKind.StorageReader,
    bus_path: "usb:1.2", vendor_id: 0x0bdau32, product_id: 0x9210u32,
    generation_id: 1u64, requested_mw: 4500u32,
    isolation_group_verified: true, user_approved: true, connected: false
)
val pen = PeripheralDescriptor(
    device_id: "dock-pen", dock_id: "dock-1", kind: PeripheralKind.TabletPen,
    bus_path: "usb:1.4", vendor_id: 0x056au32, product_id: 0x037au32,
    generation_id: 1u64, requested_mw: 2000u32,
    isolation_group_verified: true, user_approved: true, connected: false
)
expect(docks.attach_device(dock).is_ok()).to_equal(true)
expect(docks.attach_device(ssd).is_ok()).to_equal(true)
expect(docks.attach_device(pen).is_ok()).to_equal(true)
expect(docks.bind_display("DP-EXT-1", "dock-1", "dock-main").is_ok()).to_equal(true)
expect(docks.submit_pen_sample(PenSample(device_id: "dock-pen", x: 100, y: 200, pressure: 4096u32, tilt_x: 0, tilt_y: 0)).is_ok()).to_equal(true)
docks.set_focus_window("file-manager")
expect(docks.start_transfer("copy-1", "dock-ssd", "storage_copy", 10000u64).is_ok()).to_equal(true)
val detach = docks.disconnect_dock("dock-1", true, true)
expect(detach.aborted_transfers).to_equal(1u64)
expect(detach.stale_mappings_remaining).to_equal(0u64)
expect(detach.restored_focus_window).to_equal("desktop")
expect(docks.attach_device(dock).unwrap()).to_equal(2u64)
expect(docks.count_device_entries("dock-main")).to_equal(1u64)

step("Reject QEMU Venus bare-metal claim and defer thermal suspend until flush and media fence complete")
var mat = BoardAcceleratorMatrix.new(70000, 82000, 95000)
val fake_venus = BoardAccelEntry(
    board_id: "qemu-arm64", arch: ArchFamily.Arm64, soc: "virt", gpu: "virtio-venus",
    device_id: "virtio:1050", backend: AcceleratorBackend.QemuVirtioVenus,
    feature_enum: true, feature_submit: true, feature_readback: true, feature_recovery: true,
    feature_video_decode: false, feature_video_encode: false, feature_compute: true,
    claims_physical_gpu: true, fallback_reason: "", evidence_ref: "invalid"
)
expect(validate_accelerator_claim(fake_venus).valid).to_equal(false)
mat.begin_storage_flush()
mat.begin_media_fence()
expect(mat.apply_thermal_and_power_event(96000, true).suspend_allowed).to_equal(false)
mat.complete_storage_flush()
mat.complete_media_fence()
expect(mat.apply_thermal_and_power_event(96000, true).suspend_allowed).to_equal(true)

step("Transfer only authorized assets to remote render node, cancel, and resume from verified checkpoint")
var render = WorkstationRenderService.new("studio-render-0")
expect(render.register_capture_device(CaptureDeviceSlot(
    device_id: "cam-a", kind: "video", clock_domain: "ptp-0",
    sample_rate_hz: 48000u32, authorized: true, active: true
)).is_ok()).to_equal(true)
expect(render.register_asset(ProjectAsset(
    asset_id: "shot1-raw", digest: "sha256:r1", size_bytes: 50000u64,
    authorized_for_remote: true, is_proxy: false
)).is_ok()).to_equal(true)
expect(render.register_asset(ProjectAsset(
    asset_id: "talent-secret", digest: "sha256:s1", size_bytes: 20000u64,
    authorized_for_remote: false, is_proxy: false
)).is_ok()).to_equal(true)
val plan = render.build_remote_transfer_plan(1u64, "render-node-1", false).unwrap()
expect(plan.transferred_asset_ids.len()).to_equal(1)
expect(plan.excluded_asset_ids[0]).to_equal("talent-secret")
val jid = render.submit_render_job("proj-1", "render-node-1", "ren-1", 100u64, ColorPipelineConfig(
    bit_depth: 10u32, color_space: ColorSpace.Rec2020, transfer_fn: "pq", alpha_premultiplied: true
), false).unwrap()
expect(render.record_checkpoint(jid, 39u64, "sha256:cp39", 2u64, true).is_ok()).to_equal(true)
expect(render.cancel_render(jid).is_ok()).to_equal(true)
val resumed = render.resume_from_checkpoint(jid, "ren-2", "sha256:cp39").unwrap()
expect(render.get_render(resumed).unwrap().start_frame).to_equal(40u64)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
