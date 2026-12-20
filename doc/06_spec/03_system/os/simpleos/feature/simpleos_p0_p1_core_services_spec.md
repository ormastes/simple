# simpleos_p0_p1_core_services_spec

> SimpleOS P0–P1 Core Services Manual (Identity, Init, Net, Updates & Observability)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simpleos_p0_p1_core_services_spec

SimpleOS P0–P1 Core Services Manual (Identity, Init, Net, Updates & Observability)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `/home/yoon/dev/simple-wt-simpleos-p0p1/test/03_system/os/simpleos/feature/simpleos_p0_p1_core_services_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

SimpleOS P0–P1 Core Services Manual (Identity, Init, Net, Updates & Observability)

Demonstrates Wave 3 core services delivered on `release/1.0.0`: OS identity and
credential references, DAG cycle-detecting persistent init profiles, IPv6 live
dispatch with server revert timers, firewall and trust-root validation gated on
trusted SNTP time, TUF-verified A/B updates with boot-attempt rollback,
CRC32-verified incremental backups, and persistent redacted journal/watchdog.

## Scenarios

### SimpleOS P0-P1 Core Services

#### provisions accounts and launches a headless server profile without GUI

_Requirements: `REQ-SOS-012`_

_Section: Identity & Persistent Init_

- Bootstrap first admin and verify redacted account export
   - Expected: ids.bootstrap_first_admin("admin", "s0", "adminpass99").is_ok() is true
   - Expected: ids.export_accounts_sdn() does not contain `adminpass99`
- Verify HeadlessServer profile contains no compositor or desktop and passes DAG check
   - Expected: svc.name != "compositor" is true
   - Expected: init.resolve_start_order_checked().is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Bootstrap first admin and verify redacted account export")
var ids = IdentityService.create()
expect(ids.bootstrap_first_admin("admin", "s0", "adminpass99").is_ok()).to_equal(true)
expect(ids.export_accounts_sdn().contains("adminpass99")).to_equal(false)

step("Verify HeadlessServer profile contains no compositor or desktop and passes DAG check")
var init = InitService.new()
for svc in services_for_profile(SystemProfile.HeadlessServer):
    expect(svc.name != "compositor").to_equal(true)
    init.register(svc)
expect(init.resolve_start_order_checked().is_ok()).to_equal(true)
```

</details>

#### gates TLS roots on SNTP trusted time and reverts unconfirmed server network edits

_Requirements: `REQ-SOS-013`, `REQ-SOS-014`_

_Section: Connectivity, Firewall & Trusted Time_

- Sync trusted wall-clock time via SNTP before validating a trust root
   - Expected: store.verify_trusted("ca-1", 500u64, clock.is_trusted_time_ready()).is_err() is true
   - Expected: clock.sync_from_sntp(500u64, 2u8).is_ok() is true
   - Expected: store.verify_trusted("ca-1", 500u64, clock.is_trusted_time_ready()).is_ok() is true
- Verify firewall profile and automatic revert timer for unconfirmed network change
   - Expected: fw.evaluate_packet(true, "tcp", 22u16) is true
   - Expected: fw.evaluate_packet(true, "tcp", 9999u16) is false
   - Expected: net.tick_revert_timers(70u64).len() equals `1`
   - Expected: net.get_profile("eth0").unwrap().ipv4_cidr equals `10.0.2.15/24`
   - Expected: classify_ethertype_live(0x0800u16, []).unwrap() equals `ipv4`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Sync trusted wall-clock time via SNTP before validating a trust root")
var clock = SystemTimeService.create()
var store = TrustRootStore.create()
store.add_root(TrustRootCert(
    cert_id: "ca-1", subject: "CN=SimpleOS CA", fingerprint_sha256: "f00d",
    not_before_unix: 100u64, not_after_unix: 900u64, pinned: true, revoked: false
))
expect(store.verify_trusted("ca-1", 500u64, clock.is_trusted_time_ready()).is_err()).to_equal(true)
expect(clock.sync_from_sntp(500u64, 2u8).is_ok()).to_equal(true)
expect(store.verify_trusted("ca-1", 500u64, clock.is_trusted_time_ready()).is_ok()).to_equal(true)

step("Verify firewall profile and automatic revert timer for unconfirmed network change")
var fw = FirewallService.create()
fw.apply_profile(FirewallProfile.ServerSshWeb)
expect(fw.evaluate_packet(true, "tcp", 22u16)).to_equal(true)
expect(fw.evaluate_packet(true, "tcp", 9999u16)).to_equal(false)

var net = NetProfileService.create()
net.save_profile(SavedNetProfile(iface: "eth0", ipv4_cidr: "10.0.2.15/24", ipv6_cidr: "", gateway: "10.0.2.2", dns_servers: [], dhcp_enabled: false))
net.stage_profile_change(SavedNetProfile(iface: "eth0", ipv4_cidr: "198.51.100.2/24", ipv6_cidr: "", gateway: "198.51.100.1", dns_servers: [], dhcp_enabled: false), 10u64, 50u64)
expect(net.tick_revert_timers(70u64).len()).to_equal(1)
expect(net.get_profile("eth0").unwrap().ipv4_cidr).to_equal("10.0.2.15/24")
expect(classify_ethertype_live(0x0800u16, []).unwrap()).to_equal("ipv4")
```

</details>

#### commits verified A/B updates, restores incremental backups, and redacts crash logs

_Requirements: `REQ-SOS-015`, `REQ-SOS-016`_

_Section: Updates, Backup & Observability_

- Stage and commit a TUF/SLSA-verified update and verify backup restore
   - Expected: upd.stage_verified_update("1.1.0", 2u64, true, true).is_ok() is true
   - Expected: upd.commit_after_health_check().is_ok() is true
   - Expected: upd.active_version() equals `1.1.0`
   - Expected: bk.restore_to_clean_target([full, inc]).unwrap()[0].content equals `updated`
- Verify redacted crash bundle and single watchdog alert on stalled service
   - Expected: log.export_redacted_crash_bundle("web") does not contain `xyz123`
   - Expected: log.check_watchdogs(250u64, 100u64).len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Stage and commit a TUF/SLSA-verified update and verify backup restore")
var upd = TransactionalUpdateManager.new("1.0.0")
expect(upd.stage_verified_update("1.1.0", 2u64, true, true).is_ok()).to_equal(true)
expect(upd.commit_after_health_check().is_ok()).to_equal(true)
expect(upd.active_version()).to_equal("1.1.0")

var bk = BackupRestoreService.create()
val full = bk.create_full_backup("f1", 10u64, [make_backup_entry("/var/db/x", 0o600u32, 1001u32, "ok")]).unwrap()
val inc = bk.create_incremental_backup("i1", full, 20u64, [make_backup_entry("/var/db/x", 0o600u32, 1001u32, "updated")]).unwrap()
expect(bk.restore_to_clean_target([full, inc]).unwrap()[0].content).to_equal("updated")

step("Verify redacted crash bundle and single watchdog alert on stalled service")
var log = JournalObservabilityService.create(8u64, 4u64)
log.append(1u64, 1u64, "INFO", "kernel", "boot-ok", false, true)
log.append(1u64, 2u64, "ERROR", "web", "auth error token=xyz123", true, false)
expect(log.export_redacted_crash_bundle("web").contains("xyz123")).to_equal(false)
log.record_heartbeat("web", 100u64)
expect(log.check_watchdogs(250u64, 100u64).len()).to_equal(1)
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
