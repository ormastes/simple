# simpleos_p0_p1_server_fleet_spec

> SimpleOS P0–P1 Server Roles, Containers & Fleet Admin Manual (S01, S11–S13, C13)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simpleos_p0_p1_server_fleet_spec

SimpleOS P0–P1 Server Roles, Containers & Fleet Admin Manual (S01, S11–S13, C13)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `/home/yoon/dev/simple-wt-simpleos-p0p1/test/03_system/os/simpleos/feature/simpleos_p0_p1_server_fleet_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

SimpleOS P0–P1 Server Roles, Containers & Fleet Admin Manual (S01, S11–S13, C13)

Demonstrates Wave 5 headless server capabilities on `release/1.0.0`:
separate-identity Web+DB server with WAL flush/kill/reboot and CRC32 backup
restore, opt-in DHCP/DNS/NTP/VLAN/route-revert network roles, directory/SSO and
ACL file sharing with live group revocation, durable container reconciliation
across controller loss with zero orphan mounts, and idempotent fleet admin.

## Scenarios

### SimpleOS P0-P1 Server & Fleet

#### runs Web+DB headless profile across kill, reboot, and CRC32 backup restore

_Requirements: `REQ-SOS-020`_

_Section: Headless Server & Backup Recovery_

- Bootstrap separate svc-web and svc-db principals with zero GUI dependencies
   - Expected: srv.remote_status().has_gui_dependency is false
   - Expected: srv.start().is_ok() is true
- Write row, flush WAL, simulate kill/reboot, and verify row durability
   - Expected: srv.web_execute_write("svc-web", "CREATE orders").is_ok() is true
   - Expected: srv.web_execute_write("svc-web", "INSERT orders o1 paid").is_ok() is true
   - Expected: srv.simulate_kill_and_reboot().is_ok() is true
   - Expected: srv.web_execute_query("svc-web", "orders", "o1").unwrap() equals `paid`
- Create independent backup archive and restore onto clean DB
   - Expected: srv.restore_to_clean_db(bk).is_ok() is true
   - Expected: srv.web_execute_query("svc-web", "orders", "o1").unwrap() equals `paid`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Bootstrap separate svc-web and svc-db principals with zero GUI dependencies")
var srv = HeadlessServerProfile.bootstrap("admin-s01-pass").unwrap()
expect(srv.remote_status().has_gui_dependency).to_equal(false)
expect(srv.start().is_ok()).to_equal(true)

step("Write row, flush WAL, simulate kill/reboot, and verify row durability")
expect(srv.web_execute_write("svc-web", "CREATE orders").is_ok()).to_equal(true)
expect(srv.web_execute_write("svc-web", "INSERT orders o1 paid").is_ok()).to_equal(true)
expect(srv.simulate_kill_and_reboot().is_ok()).to_equal(true)
expect(srv.web_execute_query("svc-web", "orders", "o1").unwrap()).to_equal("paid")

step("Create independent backup archive and restore onto clean DB")
val bk = srv.create_independent_backup("bk-manual-1", 1700000000u64).unwrap()
expect(srv.restore_to_clean_db(bk).is_ok()).to_equal(true)
expect(srv.web_execute_query("svc-web", "orders", "o1").unwrap()).to_equal("paid")
```

</details>

#### keeps network roles opt-in, reconciles containers without duplicates, and applies fleet config idempotently

_Requirements: `REQ-SOS-021`_

_Section: Network Roles, SSO, Containers & Fleet Admin_

- Verify DHCP/DNS are disabled by default and revert unconfirmed routes
   - Expected: roles.resolve_dns("svc.local", "A").is_err() is true
   - Expected: roles.add_dns_record(DnsRecord(name: "svc.local", rtype: "A", value: "10.99.0.5", ttl_sec: 60u32)).is_ok() is true
   - Expected: roles.resolve_dns("svc.local", "A").unwrap() equals `10.99.0.5`
   - Expected: roles.tick_route_reverts(700u64) is true
- Revoke SSO account immediately across shared file access
   - Expected: ids.create_user("bob", "/home/bob", "s2", "bob-pw", false).is_ok() is true
   - Expected: hub.validate_session(sess.token_id, 20u64).is_err() is true
- Adopt live container worker after controller loss and confirm zero orphan mounts on delete
   - Expected: rec.create_and_start(spec).unwrap().worker_pid equals `st.worker_pid`
   - Expected: rec.stop_and_delete("api-1").is_ok() is true
   - Expected: rec.orphan_mount_count() equals `0`
- Apply declarative fleet config twice and verify zero extra mutations
   - Expected: fleet.enroll_first_boot("edge-1", "edge", 10u64).is_ok() is true
   - Expected: fleet.apply_declarative_config("edge-1", 1u64, "port = 8080\n", 20u64).unwrap().mutations_applied equals `1u64`
   - Expected: fleet.apply_declarative_config("edge-1", 2u64, "port = 8080\n", 30u64).unwrap().idempotent_noop is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify DHCP/DNS are disabled by default and revert unconfirmed routes")
var roles = NetServerRolesService.new()
expect(roles.resolve_dns("svc.local", "A").is_err()).to_equal(true)
roles.enable_dns("1.1.1.1")
expect(roles.add_dns_record(DnsRecord(name: "svc.local", rtype: "A", value: "10.99.0.5", ttl_sec: 60u32)).is_ok()).to_equal(true)
expect(roles.resolve_dns("svc.local", "A").unwrap()).to_equal("10.99.0.5")
roles.stage_routes([HostRoute(destination_cidr: "10.1.0.0/16", gateway: "10.99.0.1", iface: "eth0", metric: 5u32)], 100u64, 500u64)
expect(roles.tick_route_reverts(700u64)).to_equal(true)

step("Revoke SSO account immediately across shared file access")
var ids = IdentityService.create()
expect(ids.create_user("bob", "/home/bob", "s2", "bob-pw", false).is_ok()).to_equal(true)
var hub = SharedServicesHub.create(ids, TrustRootStore.create())
hub.add_user_to_group("bob", "ops")
val sess = hub.login_sso("bob", "bob-pw", 10u64, 300u64).unwrap()
hub.revoke_account("bob")
expect(hub.validate_session(sess.token_id, 20u64).is_err()).to_equal(true)

step("Adopt live container worker after controller loss and confirm zero orphan mounts on delete")
var c = DurableContainerReconciler.new(1000u64, 512u64)
val spec = OciContainerSpec(
    container_id: "api-1", image_digest: "sha256:abc", cpu_millicores_limit: 200u64,
    memory_mb_limit: 128u64, pids_limit: 16u64,
    mounts: [PersistentMountSpec(volume_name: "v1", target_path: "/var", read_only: false)],
    virtual_net_cidr: "10.88.0.0/24", restart_policy: "always"
)
val st = c.create_and_start(spec).unwrap()
var rec = DurableContainerReconciler.recover_after_controller_loss(c.export_journal_sdn(), [st.worker_pid], 1000u64, 512u64)
expect(rec.create_and_start(spec).unwrap().worker_pid).to_equal(st.worker_pid)
expect(rec.stop_and_delete("api-1").is_ok()).to_equal(true)
expect(rec.orphan_mount_count()).to_equal(0)

step("Apply declarative fleet config twice and verify zero extra mutations")
var fleet = FleetAdminService.new()
fleet.register_install_profile(UnattendedInstallProfile(
    profile_name: "edge", os_version: "1.0.0", system_profile: "headless-server",
    packages: ["simple-web"], network_cidr: "10.20.0.0/24", ssh_key_ref: "cred:edge"
))
expect(fleet.enroll_first_boot("edge-1", "edge", 10u64).is_ok()).to_equal(true)
expect(fleet.apply_declarative_config("edge-1", 1u64, "port = 8080\n", 20u64).unwrap().mutations_applied).to_equal(1u64)
expect(fleet.apply_declarative_config("edge-1", 2u64, "port = 8080\n", 30u64).unwrap().idempotent_noop).to_equal(true)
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
