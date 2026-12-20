# simpleos_p2_desktop_spec

> SimpleOS P2 Professional Desktop & Devices Manual (D21–D27)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simpleos_p2_desktop_spec

SimpleOS P2 Professional Desktop & Devices Manual (D21–D27)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `test/03_system/os/simpleos/feature/simpleos_p2_desktop_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

SimpleOS P2 Professional Desktop & Devices Manual (D21–D27)

Demonstrates Wave B/C professional desktop services built over the shared
`os.services.extension_job_journal`: IPP print spooler with private queues,
quotas, unknown-outcome reprint gating, and flush-before-publish scan staging;
ICC color profile assignment, mixed-DPI topology, Korean font fallback, and
primary monitor unplug recovery; rational frame clock media pipeline with
30-minute AV sync verification, nondestructive edits, CPU fallback on device
loss without stream splicing, and flush-reopen-publish export; consented
screen sharing with remote-control reconnect safety and offline sync conflict
resolution; and verified firmware updates with SSD health alerts, power gates,
and simulator-only interruption testing.

## Scenarios

### SimpleOS P2 Professional Desktop and Devices

#### runs D21-D27 desktop device workflows with durability, safety gates, and honest recovery

_Requirements: `REQ-SOS-P2-DESK`_

_Section: Print, Color, Media, Conferencing & Firmware_

- D21: enforce private IPP print queues, block auto-reprint on lost response, and flush scan before publish
   - Expected: spool.list_queue_for_user("bob", false).len() equals `0`
   - Expected: spool.begin_transfer(pjob.job_id).is_ok() is true
   - Expected: spool.record_printer_accepted(pjob.job_id, "ipp-42").unwrap().remote_job_id equals `ipp-42`
   - Expected: spool.mark_lost_response(pjob.job_id, "network_drop").unwrap().stage equals `PrintJobStage.Unknown`
   - Expected: spool.request_reprint(pjob.job_id, "alice", "req-p2").unwrap_err() equals `user_decision_required`
   - Expected: spool.resolve_unknown_decision(pjob.job_id, "alice", UnknownDecision.AuthorizedReprint).is_ok() is true
   - Expected: spool.request_reprint(pjob.job_id, "alice", "req-p2").is_ok() is true
   - Expected: spool.publish_scan(scan.scan_id, "/docs/s1.pdf").unwrap_err() equals `flush_required_before_publish`
   - Expected: spool.flush_scan_staging(scan.scan_id, true).is_ok() is true
   - Expected: spool.publish_scan(scan.scan_id, "/docs/s1.pdf").unwrap().state equals `ScanStageState.Published`
- D22: assign ICC output profile, ensure Korean Hangul fallback, and relocate windows/dialogs on primary unplug
   - Expected: color.assign_icc_profile("DP-1", "p3", 1u64).unwrap().gamut equals `P3-D65`
   - Expected: color.resolve_font_for_script("hangul").unwrap().family_name equals `Noto Sans KR`
   - Expected: unplug.new_primary_output_id equals `eDP-1`
   - Expected: unplug.relocated_count equals `2`
- D23-D24: verify 30-min 29.97fps sync drift, nondestructive undo, fresh-staging CPU fallback, and flush-reopen-publish
   - Expected: drift.within_one_frame is true
   - Expected: media.apply_edit("a1", EditOpKind.Split, 300, 0, "split").is_ok() is true
   - Expected: media.undo_last_edit().is_some() is true
   - Expected: fb.active_backend equals `cpu`
   - Expected: fb.spliced_incompatible_streams is false
   - Expected: fb.state equals `ExportState.FallbackRestarted`
   - Expected: media.flush_export_staging(ex.export_id, 1000, 1000).is_ok() is true
   - Expected: media.reopen_and_publish_export(ex.export_id, 1000, 1000).unwrap().published is true
- D25-D26: enforce remote-control reconnect safety, immediate revocation, and offline conflict restore
   - Expected: sess.local_indicator_active is true
   - Expected: conf.grant_remote_control(sess.session_id, true).unwrap().remote_control_enabled is true
   - Expected: conf.disconnect_session(sess.session_id).unwrap().state equals `SessionState.Disconnected`
   - Expected: conf.reconnect_session(sess.session_id).unwrap().remote_control_enabled is false
   - Expected: conf.revoke_session(sess.session_id).unwrap().local_indicator_active is false
   - Expected: conf.send_media_frame(sess.session_id).is_err() is true
   - Expected: open_conflicts.len() equals `1`
   - Expected: conf.resolve_conflict(open_conflicts[0].conflict_id, ConflictResolutionChoice.Merged, "alice", "h3").is_ok() is true
   - Expected: conf.restore_previous_version("doc", 1u64, "alice").unwrap().content_digest equals `h1`
- D27: alert on SSD health, enforce firmware model/power gates, and restrict interruption tests to simulators
   - Expected: alerts[0].severity equals `AlertSeverity.Critical`
   - Expected: fw.simulate_interruption_test(real_u.update_id, "power cut").unwrap_err() equals `interruption_test_forbidden_on_non_simulator`
   - Expected: fw.simulate_interruption_test(sim_u.update_id, "power cut").unwrap().state equals `FirmwareUpdateState.InterruptedUnknown`
   - Expected: fw.recover_simulated_update(sim_u.update_id, true).unwrap().state equals `FirmwareUpdateState.Recovered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 107 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("D21: enforce private IPP print queues, block auto-reprint on lost response, and flush scan before publish")
var spool = PrintSpoolerService.new(8192u64)
spool.register_destination(PrintDestination(
    dest_id: "ipp-office", name: "Office IPP", kind: DeviceKind.PrinterIpp,
    uri: "ipp://office.local/ipp/print", supports_duplex: true, supports_color: true,
    supports_pdf: true, state: DeviceState.Ready, generation: 1u64, last_error: ""
))
spool.register_destination(PrintDestination(
    dest_id: "scan-office", name: "Office Scanner", kind: DeviceKind.Scanner,
    uri: "escl://office.local", supports_duplex: false, supports_color: true,
    supports_pdf: true, state: DeviceState.Ready, generation: 1u64, last_error: ""
))
val pjob = spool.submit_print_job("alice", "ipp-office", "req-p1", "report.pdf", "sha256:rep", 512u64, 1u32, true, true, 0u64).unwrap()
expect(spool.list_queue_for_user("bob", false).len()).to_equal(0)
expect(spool.begin_transfer(pjob.job_id).is_ok()).to_equal(true)
expect(spool.record_printer_accepted(pjob.job_id, "ipp-42").unwrap().remote_job_id).to_equal("ipp-42")
expect(spool.mark_lost_response(pjob.job_id, "network_drop").unwrap().stage).to_equal(PrintJobStage.Unknown)
expect(spool.request_reprint(pjob.job_id, "alice", "req-p2").unwrap_err()).to_equal("user_decision_required")
expect(spool.resolve_unknown_decision(pjob.job_id, "alice", UnknownDecision.AuthorizedReprint).is_ok()).to_equal(true)
expect(spool.request_reprint(pjob.job_id, "alice", "req-p2").is_ok()).to_equal(true)

val scan = spool.stage_scan("alice", "scan-office", "req-s1", "/tmp/s1.stage", 256u64).unwrap()
expect(spool.publish_scan(scan.scan_id, "/docs/s1.pdf").unwrap_err()).to_equal("flush_required_before_publish")
expect(spool.flush_scan_staging(scan.scan_id, true).is_ok()).to_equal(true)
expect(spool.publish_scan(scan.scan_id, "/docs/s1.pdf").unwrap().state).to_equal(ScanStageState.Published)

step("D22: assign ICC output profile, ensure Korean Hangul fallback, and relocate windows/dialogs on primary unplug")
var color = ColorProfileService.new()
color.register_profile(IccColorProfile(
    profile_id: "p3", name: "Display P3", gamut: "P3-D65",
    white_point_k: 6500u32, gamma_x100: 220u32,
    intent: RenderingIntent.Perceptual, is_calibrated: true, icc_digest: "sha256:p3"
))
expect(color.register_monitor(MonitorTopologyNode(
    output_id: "DP-1", name: "External 4K", connected: true, primary: true,
    generation: 1u64, physical_width: 3840u32, physical_height: 2160u32,
    pos_x: 0, pos_y: 0, scale_pct: 200, assigned_profile_id: ""
)).is_ok()).to_equal(true)
expect(color.register_monitor(MonitorTopologyNode(
    output_id: "eDP-1", name: "Panel", connected: true, primary: false,
    generation: 1u64, physical_width: 1920u32, physical_height: 1080u32,
    pos_x: 1920, pos_y: 0, scale_pct: 125, assigned_profile_id: ""
)).is_ok()).to_equal(true)
expect(color.assign_icc_profile("DP-1", "p3", 1u64).unwrap().gamut).to_equal("P3-D65")
expect(color.set_font_fallback_chain([
    FontFallbackEntry(font_id: "ui", family_name: "Inter", covers_latin: true, covers_hangul: false, covers_cjk: false, covers_symbol: false),
    FontFallbackEntry(font_id: "ko", family_name: "Noto Sans KR", covers_latin: false, covers_hangul: true, covers_cjk: true, covers_symbol: false)
]).unwrap()).to_equal(2)
expect(color.resolve_font_for_script("hangul").unwrap().family_name).to_equal("Noto Sans KR")
color.track_window(DesktopWindowRect(window_id: "w1", title: "Docs", is_dialog: false, parent_window_id: "", output_id: "DP-1", x: 10, y: 10, width: 1200, height: 800))
color.track_window(DesktopWindowRect(window_id: "d1", title: "Print", is_dialog: true, parent_window_id: "w1", output_id: "DP-1", x: 200, y: 150, width: 400, height: 300))
val unplug = color.unplug_monitor("DP-1").unwrap()
expect(unplug.new_primary_output_id).to_equal("eDP-1")
expect(unplug.relocated_count).to_equal(2)

step("D23-D24: verify 30-min 29.97fps sync drift, nondestructive undo, fresh-staging CPU fallback, and flush-reopen-publish")
val drift = check_av_sync_drift(rate_2997(), 48000, 1800, 86400000).unwrap()
expect(drift.within_one_frame).to_equal(true)
var media = MediaPipelineService.new(2048u64)
expect(media.import_asset(MediaAssetRef(
    asset_id: "a1", content_digest: "sha256:orig", source_path: "/src/a1.mov",
    sample_rate_hz: 48000, channel_layout: "stereo", color_space: "rec709",
    rotation_deg: 0, has_alpha: false, moved: false, relocated_path: ""
)).is_ok()).to_equal(true)
expect(media.apply_edit("a1", EditOpKind.Split, 300, 0, "split").is_ok()).to_equal(true)
expect(media.undo_last_edit().is_some()).to_equal(true)
media.register_codec(CodecCapability(codec_id: "hw-enc", backend: "hw", profile: "main", memory_domain: "dma", max_width: 3840u32, max_height: 2160u32, precision_bits: 8u32, lossless: false, fallback_codec_id: "cpu-enc"))
media.register_codec(CodecCapability(codec_id: "cpu-enc", backend: "cpu", profile: "main", memory_domain: "host", max_width: 3840u32, max_height: 2160u32, precision_bits: 8u32, lossless: false, fallback_codec_id: ""))
val ex = media.start_export("proj", "alice", "exp-1", "hw-enc", "/tmp/hw.stage", "/out/movie.mp4", rate_2997(), 1000, 1000, false).unwrap()
val fb = media.handle_device_loss_fallback(ex.export_id, 90, "/tmp/cpu.stage").unwrap()
expect(fb.active_backend).to_equal("cpu")
expect(fb.spliced_incompatible_streams).to_equal(false)
expect(fb.state).to_equal(ExportState.FallbackRestarted)
expect(media.flush_export_staging(ex.export_id, 1000, 1000).is_ok()).to_equal(true)
expect(media.reopen_and_publish_export(ex.export_id, 1000, 1000).unwrap().published).to_equal(true)

step("D25-D26: enforce remote-control reconnect safety, immediate revocation, and offline conflict restore")
var conf = ConferencingRemoteService.new()
val sess = conf.start_share_session("alice", "peer", ShareKind.Window, "w1", "headset", true).unwrap()
expect(sess.local_indicator_active).to_equal(true)
expect(conf.grant_remote_control(sess.session_id, true).unwrap().remote_control_enabled).to_equal(true)
expect(conf.disconnect_session(sess.session_id).unwrap().state).to_equal(SessionState.Disconnected)
expect(conf.reconnect_session(sess.session_id).unwrap().remote_control_enabled).to_equal(false)
expect(conf.revoke_session(sess.session_id).unwrap().local_indicator_active).to_equal(false)
expect(conf.send_media_frame(sess.session_id).is_err()).to_equal(true)

conf.save_document_version("doc", "c1", "alice", 0u64, "h1", "base", false)
conf.save_document_version("doc", "c1", "alice", 1u64, "h2a", "edit A", true)
conf.save_document_version("doc", "c2", "alice", 1u64, "h2b", "edit B", true)
val open_conflicts = conf.list_open_conflicts("doc")
expect(open_conflicts.len()).to_equal(1)
expect(conf.resolve_conflict(open_conflicts[0].conflict_id, ConflictResolutionChoice.Merged, "alice", "h3").is_ok()).to_equal(true)
expect(conf.restore_previous_version("doc", 1u64, "alice").unwrap().content_digest).to_equal("h1")

step("D27: alert on SSD health, enforce firmware model/power gates, and restrict interruption tests to simulators")
var fw = FirmwareUpdateService.new()
fw.register_device(HardwareDevice(device_id: "sim0", bus: "virt", model: "SSD-P2", hardware_rev: "r1", current_firmware: "1.0", vendor_workflow: true, is_simulator: true, recovery_capable: true, connected: true, generation: 1u64))
fw.register_device(HardwareDevice(device_id: "real0", bus: "pcie", model: "SSD-P2", hardware_rev: "r1", current_firmware: "1.0", vendor_workflow: true, is_simulator: false, recovery_capable: true, connected: true, generation: 1u64))
val alerts = fw.record_ssd_health(SsdHealthSnapshot(device_id: "real0", wear_pct: 90u32, spare_pct: 5u32, media_errors: 1u64, temp_c: 75, unsafe_shutdowns: 2u64))
expect(alerts[0].severity).to_equal(AlertSeverity.Critical)
val pkg = FirmwarePackage(package_id: "p1", target_model: "SSD-P2", required_hw_rev: "r1", min_current_fw: "1.0", target_fw: "1.1", digest: "sha256:fw", size_bytes: 2048u64, signature_valid: true, vendor_workflow_verified: true, recovery_guidance: "rescue boot")
val pwr = PowerPrerequisites(ac_connected: true, battery_pct: 100u32, min_battery_pct: 50u32, require_ac: true)
val real_u = fw.stage_update("real0", pkg, pwr, "admin", "fw-r").unwrap()
expect(fw.simulate_interruption_test(real_u.update_id, "power cut").unwrap_err()).to_equal("interruption_test_forbidden_on_non_simulator")
val sim_u = fw.stage_update("sim0", pkg, pwr, "admin", "fw-s").unwrap()
expect(fw.simulate_interruption_test(sim_u.update_id, "power cut").unwrap().state).to_equal(FirmwareUpdateState.InterruptedUnknown)
expect(fw.recover_simulated_update(sim_u.update_id, true).unwrap().state).to_equal(FirmwareUpdateState.Recovered)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
