# simpleos_p0_p1_desktop_services_spec

> SimpleOS P0–P1 Desktop Services Manual (§5.2, §6.2, D03, D11–D14)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simpleos_p0_p1_desktop_services_spec

SimpleOS P0–P1 Desktop Services Manual (§5.2, §6.2, D03, D11–D14)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `/home/yoon/dev/simple-wt-simpleos-p0p1/test/03_system/os/simpleos/feature/simpleos_p0_p1_desktop_services_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

SimpleOS P0–P1 Desktop Services Manual (§5.2, §6.2, D03, D11–D14)

Demonstrates Wave 4A consumer desktop services delivered on `release/1.0.0`:
transactional package installation projecting into the launcher and file
associations, display scale preview/countdown/commit/revert with hotplug
generation safety, per-seat private clipboard isolation, Korean 2-Beolsik
Hangul IME and accessibility bridge, honest absent-hardware Wi-Fi handling,
50-cycle suspend/resume grant renewal, audio output hot-switch, and capture
consent revocation.

## Scenarios

### SimpleOS P0-P1 Desktop Services

#### projects packages atomically into launcher and commits display scale with conflict safety

_Requirements: `REQ-SOS-015`_

_Section: Package Projection & Display Scaling_

- Stage an interrupted package install, resume it, and verify launcher association projection
   - Expected: pkg.install_or_upgrade_tx("tx-w1", "app.writer", "staged").is_ok() is true
   - Expected: pkg.is_installed("app.writer") is false
   - Expected: pkg.resume_tx("tx-w1").is_ok() is true
   - Expected: launcher_associated_app_projected_v1("/home/alice/plan.doc") equals `/sys/apps/writer`
- Preview display scale, commit with matching revision, and persist across SDN restore
   - Expected: disp.begin_scale_preview("DP-1", 150, 1u64, 1u64, "settings", 100, 10000).is_ok() is true
   - Expected: disp.commit_scale_preview("DP-1", "settings", 2000).unwrap().scale_pct equals `150`
   - Expected: restored.get_scale("DP-1", 3000).unwrap().scale_pct equals `150`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Stage an interrupted package install, resume it, and verify launcher association projection")
launcher_reset_composition_policy_v1()
var pkg = PkgCatalogService.new(10000u64)
pkg.register_offline_package(PkgCatalogEntry(
    pkg_id: "app.writer", name: "Writer", version: "1.0.0", digest: "sha256:w1",
    binary_path: "/sys/apps/writer", icon: "writer", category: "Office",
    description: "Document writer", file_extensions: [".doc"], disk_bytes: 1200u64,
    is_recovery: false, user_data_path: "/home/alice/.writer"
))
expect(pkg.install_or_upgrade_tx("tx-w1", "app.writer", "staged").is_ok()).to_equal(true)
expect(pkg.is_installed("app.writer")).to_equal(false)
expect(pkg.resume_tx("tx-w1").is_ok()).to_equal(true)
expect(launcher_associated_app_projected_v1("/home/alice/plan.doc")).to_equal("/sys/apps/writer")

step("Preview display scale, commit with matching revision, and persist across SDN restore")
var disp = DisplayConfigService.new()
disp.register_output(DisplayOutputConfig(
    output_id: "DP-1", name: "Main", connected: true, generation: 1u64,
    width: 1920u32, height: 1080u32, refresh_hz: 60u32, pos_x: 0, pos_y: 0,
    scale_pct: 100, revision: 1u64, owner: "display_service", primary: true,
    backend_name: "cpu-framebuffer"
))
expect(disp.begin_scale_preview("DP-1", 150, 1u64, 1u64, "settings", 100, 10000).is_ok()).to_equal(true)
expect(disp.commit_scale_preview("DP-1", "settings", 2000).unwrap().scale_pct).to_equal(150)
val restored = DisplayConfigService.restore_sdn(disp.export_sdn())
expect(restored.get_scale("DP-1", 3000).unwrap().scale_pct).to_equal(150)
```

</details>

#### isolates per-seat clipboard secrets and composes Hangul text with accessibility settings

_Requirements: `REQ-SOS-016`_

_Section: Privacy, Korean Input & Accessibility_

- Keep sensitive clipboard entries out of history and isolate across user switches
   - Expected: clip.copy("seat0", "alice", "text/plain", "public", false, 100, 0).is_ok() is true
   - Expected: clip.copy("seat0", "alice", "text/plain", "otp-9999", true, 120, 5000).is_ok() is true
   - Expected: clip.history("seat0", "alice").unwrap().len() equals `1`
   - Expected: clip.paste("seat0", "bob", 200).unwrap() == nil is true
- Compose canonical Korean Hangul phrase and enable accessibility magnifier
   - Expected: ime.feed_sequence("gksrmf dlqfur xptmxm") equals `한글 입력 테스트`
   - Expected: acc.set_magnifier_zoom(150).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Keep sensitive clipboard entries out of history and isolate across user switches")
var clip = SeatClipboardService.new(8)
clip.open_seat("seat0", "alice")
expect(clip.copy("seat0", "alice", "text/plain", "public", false, 100, 0).is_ok()).to_equal(true)
expect(clip.copy("seat0", "alice", "text/plain", "otp-9999", true, 120, 5000).is_ok()).to_equal(true)
expect(clip.history("seat0", "alice").unwrap().len()).to_equal(1)
clip.switch_user("seat0", "bob")
expect(clip.paste("seat0", "bob", 200).unwrap() == nil).to_equal(true)

step("Compose canonical Korean Hangul phrase and enable accessibility magnifier")
var ime = HangulIme.new()
expect(ime.feed_sequence("gksrmf dlqfur xptmxm")).to_equal("한글 입력 테스트")
var acc = AccessibilityService.new()
acc.set_screen_reader(true)
expect(acc.set_magnifier_zoom(150).is_ok()).to_equal(true)
```

</details>

#### reports absent Wi-Fi honestly, cycles suspend cleanly, and revokes capture on disconnect

_Requirements: `REQ-SOS-017`_

_Section: Wireless, Power & Media Routing_

- Report honest Unsupported error when no physical Wi-Fi chipset exists
   - Expected: wifi.scan().is_err() is true
   - Expected: wifi.last_error equals `Unsupported(no-physical-wifi-chipset)`
- Run 50 suspend/resume cycles with zero stale device grants
   - Expected: r.stale_grants_remaining equals `0`
- Hot-switch active audio stream and revoke screen capture when target disconnects
   - Expected: mixer.set_default_output("usb").is_ok() is true
   - Expected: mixer.mix_period(st.stream_id, 1000u64, false).unwrap().active_output_id equals `usb`
   - Expected: mixer.revoke_captures_for_target("DP-2") equals `1`
   - Expected: mixer.emit_capture_frame(cap.session_id).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Report honest Unsupported error when no physical Wi-Fi chipset exists")
var wifi = WifiManager.new_absent()
expect(wifi.scan().is_err()).to_equal(true)
expect(wifi.last_error).to_equal("Unsupported(no-physical-wifi-chipset)")

step("Run 50 suspend/resume cycles with zero stale device grants")
var pwr = PowerService.new()
pwr.register_device_grant("nvme0", 1u64)
var n = 0
while n < 50:
    val r = pwr.run_suspend_resume_cycle()
    expect(r.stale_grants_remaining).to_equal(0)
    n = n + 1

step("Hot-switch active audio stream and revoke screen capture when target disconnects")
var mixer = AudioMixerService.new()
mixer.add_output(AudioOutputDevice(id: "spkr", name: "Speakers", kind: "hda", sample_rate_hz: 48000u32, connected: true))
mixer.add_output(AudioOutputDevice(id: "usb", name: "USB DAC", kind: "usb", sample_rate_hz: 48000u32, connected: true))
val st = mixer.open_stream("browser", "f32le", 512u32)
expect(mixer.set_default_output("usb").is_ok()).to_equal(true)
expect(mixer.mix_period(st.stream_id, 1000u64, false).unwrap().active_output_id).to_equal("usb")
val cap = mixer.request_capture(CaptureKind.Screen, "meet", "DP-2", true).unwrap()
expect(mixer.revoke_captures_for_target("DP-2")).to_equal(1)
expect(mixer.emit_capture_frame(cap.session_id).is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
