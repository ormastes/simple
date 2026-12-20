# simpleos_p2_server_spec

> SimpleOS P2 Server & Storage Roles Manual (S21-S28)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simpleos_p2_server_spec

SimpleOS P2 Server & Storage Roles Manual (S21-S28)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `test/03_system/os/simpleos/feature/simpleos_p2_server_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

SimpleOS P2 Server & Storage Roles Manual (S21-S28)

End-to-end verification of P2 production server and storage roles reusing
`DurableJobJournal`: write-safe reverse proxy routing with shared GUI/TUI
revisions, mirrored pooled volumes with metadata headroom and reboot-safe
rebuilds, 6-step snapshot replication with lost-ack base pin protection and
clone restore drills, versioned object/file gateway with quotas and revocation,
3-voter HA quorum fencing and read-only rejoin, and enterprise container lease,
BMC/Redfish/SNMP, federation, cert lifecycle, and audit-redaction controls.

## Scenarios

### SimpleOS P2 Server & Storage Roles

#### runs reverse proxy, mirrored storage, replication, object gateway, HA quorum, and enterprise ops safely

_Requirements: `REQ-SOS-P2-SRV-001`_

_Section: P2 Server, Storage, HA & Enterprise Operations_

- S21: Remove unhealthy backend without duplicating a submitted write and share route revision across GUI/TUI
   - Expected: proxy.register_backend("b1", "10.0.1.1:8080", 1u64, 1u64).is_ok() is true
   - Expected: proxy.register_backend("b2", "10.0.1.2:8080", 1u64, 1u64).is_ok() is true
   - Expected: proxy.upsert_route("api", "api.local", "/v1", ["b1", "b2"], 2u64, 1000u64).is_ok() is true
   - Expected: proxy.reload_certificate("c-1", "fp-1", 5000u64, 200u64).unwrap() equals `1u64`
   - Expected: proxy.begin_drain("b2").is_ok() is true
   - Expected: wr.unknown_outcome is true
   - Expected: wr.duplicated_write is false
   - Expected: proxy.can_auto_retry_job(wr.job_id) is false
   - Expected: proxy.reconcile_write(wr.job_id, JobEffect.Confirmed, "tx-1") is true
   - Expected: proxy.gui_route_view().active_route_revision equals `proxy.tui_route_view().active_route_revision`
- S22: Protect metadata headroom, log dirty intents before ack, and recover safely from mid-rebuild reboot
   - Expected: pool.add_mirror_member("m1", "u1", "rack-a", 1000u64).is_ok() is true
   - Expected: pool.add_mirror_member("m2", "u2", "rack-b", 1000u64).is_ok() is true
   - Expected: pool.create_thin_volume("data", 2000u64, 1500u64).is_ok() is true
   - Expected: pool.write_with_intent("data", 0u64, 800u64, 20u64, true).intent_persisted_before_ack is true
   - Expected: pool.write_with_intent("data", 800u64, 10u64, 0u64, true).ok is false
   - Expected: pool.remove_member_under_load("m2").is_ok() is true
   - Expected: pool.is_healthy() is false
   - Expected: pool.flush_dirty_regions() equals `1u64`
   - Expected: pool.complete_rebuild_and_verify("m3", rjob, true).is_ok() is true
   - Expected: pool.is_healthy() is true
- S23: Hold base pin on lost commit ack until status query and independent clone restore drill pass
   - Expected: repl.prepare("t1", "ds1", 10u64, 11u64, "nvfs-v1", ConsistencyLevel.AppConsistent, 100u64, true).is_ok() is true
   - Expected: repl.stage("t1", 100u64).is_ok() is true
   - Expected: repl.transfer_extent("t1", rec).unwrap() equals `100u64`
   - Expected: repl.validate("t1", true, true).is_ok() is true
   - Expected: repl.commit("t1", "rcpt-11", true).unwrap() == ReplicationStep.CommitAckPending is true
   - Expected: repl.is_base_pinned("ds1", 10u64) is true
   - Expected: repl.query_commit_status("t1").unwrap() == ReplicationStep.Committed is true
   - Expected: repl.restore_and_verify_clone("t1", "ds1-clone", true, true, true, true).base_pin_released is true
- S24: Retain object versions, reject concurrent stale rename, clean failed uploads, and revoke access
   - Expected: gw.set_tenant_quota("t1", 500u64).is_ok() is true
   - Expected: gw.rename_object("t1", "alice", "a.txt", "b.txt", v1.version_id).is_err() is true
   - Expected: gw.rename_object("t1", "alice", "a.txt", "b.txt", v2.version_id).is_ok() is true
   - Expected: gw.begin_multipart("t1", "alice", "up-1", "tmp.bin").is_ok() is true
   - Expected: gw.upload_part("up-1", "alice", 1u64, 150u64, "p1").unwrap() equals `150u64`
   - Expected: gw.cleanup_failed_uploads() equals `1u64`
   - Expected: gw.list_objects("t1", "alice", "").is_err() is true
- S25: Enforce 3-voter quorum, require explicit fencing proof, and resync returning member read-only
   - Expected: ha.write_with_epoch("n1", 1u64, "tx-1").accepted is true
   - Expected: ha.set_partition_group("n1", 2u64).is_ok() is true
   - Expected: ha.write_with_epoch("n1", 1u64, "tx-split").accepted is false
   - Expected: ha.promote_leader("n2", fence, "prom-1").new_epoch equals `2u64`
   - Expected: ha.rejoin_member_readonly("n1", 1u64).unwrap() == MemberRole.ReadOnlySyncing is true
   - Expected: ha.resync_member("n1", 1u64).unwrap() == MemberRole.Follower is true
- S26-S28: Reconcile container leases, reject stale BMC targets, renew/revoke certs, and redact audits
   - Expected: ops.allocate_endpoint_lease("wk-1", 1u64, "veth1").is_ok() is true
   - Expected: ops.allocate_mount_lease("wk-1", 1u64, "vol-1", "/data", false).is_ok() is true
   - Expected: ops.reconcile_leases_after_controller_loss().duplicate_ips_found equals `0u64`
   - Expected: ops.execute_redfish_op("srv-1", 4u64, "chassis.status", "rf-old").is_err() is true
   - Expected: ops.execute_redfish_op("srv-1", 5u64, "chassis.status", "rf-new").is_ok() is true
   - Expected: ops.check_group_access("u1", "ops", "secret-tok") is true
   - Expected: ops.audit_log[ops.audit_log.len() - 1].detail_redacted equals `[REDACTED_SENSITIVE_FIELDS]`
   - Expected: ops.issue_service_cert("svc-c", "api.corp", 1000u64) equals `1u64`
   - Expected: ops.renew_service_cert("svc-c", 4000u64).unwrap() equals `2u64`
   - Expected: ops.revoke_service_cert("svc-c").is_ok() is true
   - Expected: ops.validate_service_cert("svc-c", 1500u64).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 80 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("S21: Remove unhealthy backend without duplicating a submitted write and share route revision across GUI/TUI")
var proxy = ReverseProxyService.new()
expect(proxy.register_backend("b1", "10.0.1.1:8080", 1u64, 1u64).is_ok()).to_equal(true)
expect(proxy.register_backend("b2", "10.0.1.2:8080", 1u64, 1u64).is_ok()).to_equal(true)
expect(proxy.upsert_route("api", "api.local", "/v1", ["b1", "b2"], 2u64, 1000u64).is_ok()).to_equal(true)
expect(proxy.reload_certificate("c-1", "fp-1", 5000u64, 200u64).unwrap()).to_equal(1u64)
expect(proxy.begin_drain("b2").is_ok()).to_equal(true)
val wr = proxy.dispatch_request("api", "req-w1", "svc", HttpMethodKind.WriteNonIdempotent, "dig-1", "b1", 10000u64)
expect(wr.unknown_outcome).to_equal(true)
expect(wr.duplicated_write).to_equal(false)
expect(proxy.can_auto_retry_job(wr.job_id)).to_equal(false)
expect(proxy.reconcile_write(wr.job_id, JobEffect.Confirmed, "tx-1")).to_equal(true)
expect(proxy.gui_route_view().active_route_revision).to_equal(proxy.tui_route_view().active_route_revision)

step("S22: Protect metadata headroom, log dirty intents before ack, and recover safely from mid-rebuild reboot")
var pool = PooledVolumeService.new("pool-main", 1000u64, 200u64).unwrap()
expect(pool.add_mirror_member("m1", "u1", "rack-a", 1000u64).is_ok()).to_equal(true)
expect(pool.add_mirror_member("m2", "u2", "rack-b", 1000u64).is_ok()).to_equal(true)
expect(pool.create_thin_volume("data", 2000u64, 1500u64).is_ok()).to_equal(true)
expect(pool.write_with_intent("data", 0u64, 800u64, 20u64, true).intent_persisted_before_ack).to_equal(true)
expect(pool.write_with_intent("data", 800u64, 10u64, 0u64, true).ok).to_equal(false)
expect(pool.remove_member_under_load("m2").is_ok()).to_equal(true)
val rjob = pool.begin_member_rebuild("m3", "u3", "rack-c", 1000u64, "reb-1").unwrap()
pool.simulate_reboot_mid_rebuild()
expect(pool.is_healthy()).to_equal(false)
expect(pool.flush_dirty_regions()).to_equal(1u64)
expect(pool.complete_rebuild_and_verify("m3", rjob, true).is_ok()).to_equal(true)
expect(pool.is_healthy()).to_equal(true)

step("S23: Hold base pin on lost commit ack until status query and independent clone restore drill pass")
var repl = ReplicationProtocolService.new(10000u64, "nvfs-v1", 10u64)
expect(repl.prepare("t1", "ds1", 10u64, 11u64, "nvfs-v1", ConsistencyLevel.AppConsistent, 100u64, true).is_ok()).to_equal(true)
expect(repl.stage("t1", 100u64).is_ok()).to_equal(true)
val rec = ExtentTransferRecord(dataset_id: "ds1", base_generation: 10u64, target_generation: 11u64, record_seq: 1u64, offset_bytes: 0u64, length_bytes: 100u64, checksum_tag: "cs1")
expect(repl.transfer_extent("t1", rec).unwrap()).to_equal(100u64)
expect(repl.validate("t1", true, true).is_ok()).to_equal(true)
expect(repl.commit("t1", "rcpt-11", true).unwrap() == ReplicationStep.CommitAckPending).to_equal(true)
expect(repl.is_base_pinned("ds1", 10u64)).to_equal(true)
expect(repl.query_commit_status("t1").unwrap() == ReplicationStep.Committed).to_equal(true)
expect(repl.restore_and_verify_clone("t1", "ds1-clone", true, true, true, true).base_pin_released).to_equal(true)

step("S24: Retain object versions, reject concurrent stale rename, clean failed uploads, and revoke access")
var gw = ObjectFileGateway.new()
expect(gw.set_tenant_quota("t1", 500u64).is_ok()).to_equal(true)
val v1 = gw.put_object_conditional("t1", "alice", "a.txt", 100u64, "d1", true, 0u64)
val v2 = gw.put_object_conditional("t1", "alice", "a.txt", 100u64, "d2", false, v1.version_id)
expect(gw.rename_object("t1", "alice", "a.txt", "b.txt", v1.version_id).is_err()).to_equal(true)
expect(gw.rename_object("t1", "alice", "a.txt", "b.txt", v2.version_id).is_ok()).to_equal(true)
expect(gw.begin_multipart("t1", "alice", "up-1", "tmp.bin").is_ok()).to_equal(true)
expect(gw.upload_part("up-1", "alice", 1u64, 150u64, "p1").unwrap()).to_equal(150u64)
gw.mark_upload_failed("up-1")
expect(gw.cleanup_failed_uploads()).to_equal(1u64)
gw.revoke_principal("alice")
expect(gw.list_objects("t1", "alice", "").is_err()).to_equal(true)

step("S25: Enforce 3-voter quorum, require explicit fencing proof, and resync returning member read-only")
var ha = HaQuorumService.new_three_voter("c1", "n1", "n2", "n3", 1u64).unwrap()
expect(ha.write_with_epoch("n1", 1u64, "tx-1").accepted).to_equal(true)
expect(ha.set_partition_group("n1", 2u64).is_ok()).to_equal(true)
expect(ha.write_with_epoch("n1", 1u64, "tx-split").accepted).to_equal(false)
val fence = FencingProof(fenced_node_id: "n1", fenced_epoch: 1u64, witness_token: "w-1", storage_target_revoked: true, verified: true)
expect(ha.promote_leader("n2", fence, "prom-1").new_epoch).to_equal(2u64)
expect(ha.rejoin_member_readonly("n1", 1u64).unwrap() == MemberRole.ReadOnlySyncing).to_equal(true)
expect(ha.resync_member("n1", 1u64).unwrap() == MemberRole.Follower).to_equal(true)

step("S26-S28: Reconcile container leases, reject stale BMC targets, renew/revoke certs, and redact audits")
var ops = EnterpriseOpsService.new("10.50.0")
expect(ops.allocate_endpoint_lease("wk-1", 1u64, "veth1").is_ok()).to_equal(true)
expect(ops.allocate_mount_lease("wk-1", 1u64, "vol-1", "/data", false).is_ok()).to_equal(true)
expect(ops.reconcile_leases_after_controller_loss().duplicate_ips_found).to_equal(0u64)
ops.register_bmc_node("srv-1", "10.90.0.1", 5u64, 70, 180u64)
expect(ops.execute_redfish_op("srv-1", 4u64, "chassis.status", "rf-old").is_err()).to_equal(true)
expect(ops.execute_redfish_op("srv-1", 5u64, "chassis.status", "rf-new").is_ok()).to_equal(true)
ops.federate_identity("u1", "corp", ["ops"])
expect(ops.check_group_access("u1", "ops", "secret-tok")).to_equal(true)
expect(ops.audit_log[ops.audit_log.len() - 1].detail_redacted).to_equal("[REDACTED_SENSITIVE_FIELDS]")
expect(ops.issue_service_cert("svc-c", "api.corp", 1000u64)).to_equal(1u64)
expect(ops.renew_service_cert("svc-c", 4000u64).unwrap()).to_equal(2u64)
expect(ops.revoke_service_cert("svc-c").is_ok()).to_equal(true)
expect(ops.validate_service_cert("svc-c", 1500u64).is_err()).to_equal(true)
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
