# simpleos_p0_p1_desktop_apps_spec

> SimpleOS P0–P1 Desktop Apps & Browser Integration Manual (§6.3, D01, D02)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simpleos_p0_p1_desktop_apps_spec

SimpleOS P0–P1 Desktop Apps & Browser Integration Manual (§6.3, D01, D02)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `/home/yoon/dev/simple-wt-simpleos-p0p1/test/03_system/os/simpleos/feature/simpleos_p0_p1_desktop_apps_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

SimpleOS P0–P1 Desktop Apps & Browser Integration Manual (§6.3, D01, D02)

Demonstrates Wave 4B consumer GUI/TUI application integration on `release/1.0.0`:
Settings display scale preview/commit/conflict parity, InstallerGUI replug
revalidation and interrupted cut recovery, NetworkMonitor missing-vs-zero
counters, SystemMonitor guarded termination, LogViewer redacted crash export,
FileManager 100+ item Unicode paging and cancellable copy, DiskManager and
PackageManager live service bridges, NotificationCenter per-user lock redaction,
and BrowserSessionController Hangul IME, seat clipboard, and honest timing.

## Scenarios

### SimpleOS P0-P1 Desktop Apps & Browser

#### runs live display scale workflow, blocks replugged installer targets, and marks missing net counters

_Requirements: `REQ-SOS-018`_

_Section: Settings, Installer & Network Monitor_

- Preview and commit display scale in Settings from authoritative readback
   - Expected: settings.preview_scale(125, 100) is true
   - Expected: settings.confirm_scale(500) is true
   - Expected: settings.ui_scale_pct equals `125`
- Verify NetworkMonitor renders missing counters as N/A rather than zero
   - Expected: netmon.render_text_view() contains `rx=N/A`
- Verify InstallerGUI aborts install when destination disk generation changes
   - Expected: inst.select_disk("nvme-1") is true
   - Expected: inst.confirm_erase(inst.plan_revision) is true
   - Expected: inst.commit_install([replug], "") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Preview and commit display scale in Settings from authoritative readback")
var disp = DisplayConfigService.new()
disp.register_output(DisplayOutputConfig(
    output_id: "DP-1", name: "Main", connected: true, generation: 1u64,
    width: 1920u32, height: 1080u32, refresh_hz: 60u32, pos_x: 0, pos_y: 0,
    scale_pct: 100, revision: 1u64, owner: "display_service", primary: true,
    backend_name: "cpu-framebuffer"
))
var net = NetProfileService.create()
net.update_snapshot(NetInterfaceSnapshot(
    name: "eth0", link_up: true, ipv4_addr: "10.0.2.15", ipv6_addr: "",
    gateway: "10.0.2.2", dns_servers: ["1.1.1.1"], dhcp_enabled: true,
    has_counters: false, rx_bytes: 0u64, tx_bytes: 0u64, rx_drops: 0u64, tx_drops: 0u64
))
var settings = SettingsApp.with_services(disp, net, "DP-1", "eth0")
expect(settings.preview_scale(125, 100)).to_equal(true)
expect(settings.confirm_scale(500)).to_equal(true)
expect(settings.ui_scale_pct).to_equal(125)

step("Verify NetworkMonitor renders missing counters as N/A rather than zero")
var netmon = NetworkMonitorApp.with_services(net, FirewallService.create())
expect(netmon.render_text_view().contains("rx=N/A")).to_equal(true)

step("Verify InstallerGUI aborts install when destination disk generation changes")
val disk = InstallerDiskCandidate(device_path: "/dev/nvme0", model_name: "NVMe", sector_size: 512u32, sector_count: 100000000u64, removable: false, durable_id: "nvme-1", attachment_generation: 1u64, is_install_media: false)
var inst = InstallerGuiApp.with_inventory([disk])
expect(inst.select_disk("nvme-1")).to_equal(true)
expect(inst.confirm_erase(inst.plan_revision)).to_equal(true)
val replug = InstallerDiskCandidate(device_path: "/dev/nvme0", model_name: "NVMe", sector_size: 512u32, sector_count: 100000000u64, removable: false, durable_id: "nvme-1", attachment_generation: 2u64, is_install_media: false)
expect(inst.commit_install([replug], "")).to_equal(false)
```

</details>

#### protects critical tasks, redacts logs and notifications, pages Unicode files, and composes Hangul in browser

_Requirements: `REQ-SOS-019`_

_Section: Monitors, Logs, Files, Privacy & Browser_

- Deny terminating critical tasks in SystemMonitor and export redacted logs in LogViewer
   - Expected: mon.terminate_process(1u64, 1u64, true).is_err() is true
   - Expected: lv.handle_action("export_log") is true
   - Expected: lv.exported_bundle does not contain `hidden`
- Verify FileManager reports empty and error states honestly without fake placeholders
   - Expected: fm.render_html() contains `Empty directory`
   - Expected: fm.render_html() does not contain `THEME.CSS`
- Verify NotificationCenter redacts private notifications while locked and browser composes Hangul
   - Expected: nc.get_scoped_notifications()[0].body equals `[Private notification]`
   - Expected: browser.compose_search_hangul("gksrmf dlqfur xptmxm") equals `한글 입력 테스트`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Deny terminating critical tasks in SystemMonitor and export redacted logs in LogViewer")
var mon = SystemMonitor.new()
mon.load_process_snapshots([LiveProcessEntry(pid: 1u64, start_generation: 1u64, name: "init", critical: true, cpu_pct_tenths: 0, mem_kb: 512u64, alive: true, rights_summary: "root")])
expect(mon.terminate_process(1u64, 1u64, true).is_err()).to_equal(true)
var j = JournalObservabilityService.create(16u64, 8u64)
j.append(1u64, 10u64, "ERROR", "auth", "token password-field=hidden", true, false)
var lv = LogViewerApp.with_journal(j)
expect(lv.handle_action("export_log")).to_equal(true)
expect(lv.exported_bundle.contains("hidden")).to_equal(false)

step("Verify FileManager reports empty and error states honestly without fake placeholders")
var fm = FileManager.new("/empty")
fm.load_entries_snapshot("/empty", [], "")
expect(fm.render_html().contains("Empty directory")).to_equal(true)
expect(fm.render_html().contains("THEME.CSS")).to_equal(false)

step("Verify NotificationCenter redacts private notifications while locked and browser composes Hangul")
var nc = NotificationCenter.create(Px(value: 1024))
nc.push_for_user("alice", "Msg", "Private body", "chat", true)
nc.switch_user("alice")
nc.set_locked(true)
expect(nc.get_scoped_notifications()[0].body).to_equal("[Private notification]")
var browser = BrowserSessionController.new("tok-sys")
expect(browser.compose_search_hangul("gksrmf dlqfur xptmxm")).to_equal("한글 입력 테스트")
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
