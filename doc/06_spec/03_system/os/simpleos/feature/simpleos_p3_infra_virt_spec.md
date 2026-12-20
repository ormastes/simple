# simpleos_p3_infra_virt_spec

> SimpleOS P3 Distributed Systems & Virtualization Manual (S31–S37)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simpleos_p3_infra_virt_spec

SimpleOS P3 Distributed Systems & Virtualization Manual (S31–S37)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `test/03_system/os/simpleos/feature/simpleos_p3_infra_virt_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

SimpleOS P3 Distributed Systems & Virtualization Manual (S31–S37)

Demonstrates Lane 4 P3 infrastructure capabilities on `release/1.0.0`:
multipath NVMe-oF/iSCSI storage fabric with ambiguous-write protection,
failure-domain-aware distributed storage with repair/rebalance/tiering and
last-verified-copy preservation, unified QEMU/native hypervisor with leak-free
teardown and IOMMU/mediated accelerator safety, 6-state VM migration ownership
with ambiguous commit reconciliation, and staged fleet rollout with blank
control-plane site-loss failover and failback.

## Scenarios

### SimpleOS P3 Distributed Systems & Virtualization

#### verifies multipath fabric, distributed storage, hypervisor passthrough, 6-state migration, and DR drills

_Requirements: `REQ-SOS-031`_

_Section: Storage Fabric, Distributed Placement, Hypervisor, Migration & DR_

- Negotiate NVMe-oF transport, verify geometry before path merge, and block duplicate ambiguous writes
   - Expected: fab.negotiate_transport("i1", "t1", FabricTransport.NvmeOf).ok is true
   - Expected: fab.create_multipath_group("vol-1", 4096u32, 1048576u64, 1u64, p1).is_ok() is true
   - Expected: fab.attach_path("vol-1", p2).is_ok() is true
   - Expected: amb.ambiguous is true
   - Expected: fab.retry_write("vol-1", amb.job_id).ok is false
   - Expected: fab.submit_read("vol-1", FabricConsistency.Strong).path_id equals `p2`
   - Expected: fab.reconcile_write("vol-1", amb.job_id, JobEffect.Confirmed, 2u64).is_ok() is true
- Repair and rebalance distributed replicas while refusing to discard the last verified copy
   - Expected: ds.register_node(StorageNode(node_id: "n1", domain: FailureDomain(device_id: "d1", host_id: "h1", site_id: "s1"), online: true, capacity_bytes: 1000u64, used_bytes: 100u64, tier: ExtentTier.HotNvme)).is_ok() is true
   - Expected: ds.register_node(StorageNode(node_id: "n2", domain: FailureDomain(device_id: "d2", host_id: "h2", site_id: "s1"), online: true, capacity_bytes: 1000u64, used_bytes: 100u64, tier: ExtentTier.HotNvme)).is_ok() is true
   - Expected: ds.register_node(StorageNode(node_id: "n3", domain: FailureDomain(device_id: "d3", host_id: "h3", site_id: "s2"), online: true, capacity_bytes: 1000u64, used_bytes: 100u64, tier: ExtentTier.WarmSsd)).is_ok() is true
   - Expected: ds.create_volume("dv-1", ProtectionMode.Replicated, 2u32, 0u32, 0u32).is_ok() is true
   - Expected: ds.write_extent("dv-1", "ext-1", 1u64, 64u64).is_ok() is true
   - Expected: ds.set_node_online("n2", false) is true
   - Expected: ds.repair_volume("dv-1", "admin", "rep-1").unwrap().map_version equals `2u64`
   - Expected: ds.try_discard_replica("dv-1", "ext-1", "n1", true).is_ok() is true
   - Expected: ds.try_discard_replica("dv-1", "ext-1", "n3", true).is_err() is true
- Boot native VM, enforce IOMMU isolation, and verify zero-leak teardown
   - Expected: hv.attach_passthrough_group("vm-1", "g-safe").is_ok() is true
   - Expected: td.reclaimed is true
   - Expected: td.pinned_pages_remaining + td.irq_bindings_remaining + td.pending_io_remaining equals `0u64`
- Execute 6-state VM migration with single running owner invariant
   - Expected: mig.begin_prepare("m1", "vm-1", "ops", src, dst, 256u64, false, 3u32).unwrap().state equals `MigrationState.Prepare`
   - Expected: mig.advance_copy("m1", 2048u64, 0u64).unwrap().state equals `MigrationState.Copy`
   - Expected: mig.stop_and_seal("m1").unwrap().state equals `MigrationState.StopAndSeal`
   - Expected: mig.transfer_ownership("m1", true, false).unwrap().state equals `MigrationState.TransferOwnership`
   - Expected: mig.resume_and_verify("m1", true, true, true).unwrap().state equals `MigrationState.ResumeAndVerify`
   - Expected: mig.can_host_run("m1", "h1") is false
   - Expected: mig.can_host_run("m1", "h2") is true
   - Expected: mig.retire_source("m1").unwrap().state equals `MigrationState.Retire`
- Complete staged fleet rollout and blank control-plane site-loss failover/failback
   - Expected: fleet.start_rollout("ro-1", "ops", "r1", "v2", 2u64, false, true, 2u32).is_ok() is true
   - Expected: fleet.advance_rollout_cohort("ro-1", ok_tel).unwrap().cohort equals `RolloutCohort.Canary`
   - Expected: fleet.advance_rollout_cohort("ro-1", ok_tel).unwrap().cohort equals `RolloutCohort.FailureDomain`
   - Expected: fleet.advance_rollout_cohort("ro-1", ok_tel).unwrap().cohort equals `RolloutCohort.Broad`
   - Expected: fleet.advance_rollout_cohort("ro-1", ok_tel).unwrap().status equals `RolloutStatus.Completed`
   - Expected: fleet.register_site(SiteDescriptor(site_id: "sa", region_id: "r1", role: SiteRole.Primary, healthy: true, last_durable_generation: 10u64, data_digest: "d10", writer_epoch: 1u64, routing_active: true, independent_cred_verified: true)).is_ok() is true
   - Expected: fleet.register_site(SiteDescriptor(site_id: "sb", region_id: "r2", role: SiteRole.Standby, healthy: true, last_durable_generation: 10u64, data_digest: "d10", writer_epoch: 1u64, routing_active: false, independent_cred_verified: true)).is_ok() is true
   - Expected: dr.from_blank_control_plane is true
   - Expected: dr.routing_recovered is true
   - Expected: fleet.execute_failback("fb-1", "sa", "sb", true, true).unwrap().promoted_site_id equals `sa`


<details>
<summary>Executable SSpec</summary>

Runnable source: 107 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Negotiate NVMe-oF transport, verify geometry before path merge, and block duplicate ambiguous writes")
var fab = StorageFabricService.new()
expect(fab.register_endpoint(FabricEndpoint(
    endpoint_id: "i1", role: FabricRole.Initiator, transport: FabricTransport.NvmeOf,
    rdma_qualified: false, address: "10.10.0.1", port: 4420u16, package_id: "pkg:init"
)).is_ok()).to_equal(true)
expect(fab.register_endpoint(FabricEndpoint(
    endpoint_id: "t1", role: FabricRole.Target, transport: FabricTransport.NvmeOf,
    rdma_qualified: false, address: "10.10.0.2", port: 4420u16, package_id: "pkg:tgt"
)).is_ok()).to_equal(true)
expect(fab.negotiate_transport("i1", "t1", FabricTransport.NvmeOf).ok).to_equal(true)
val p1 = FabricPath(
    path_id: "p1", endpoint_id: "i1", transport: FabricTransport.NvmeOf,
    stable_device_id: "vol-1", block_size_bytes: 4096u32, capacity_bytes: 1048576u64,
    generation: 1u64, healthy: true, active: false, priority: 1u32, latency_us: 100u64
)
val p2 = FabricPath(
    path_id: "p2", endpoint_id: "i1", transport: FabricTransport.NvmeOf,
    stable_device_id: "vol-1", block_size_bytes: 4096u32, capacity_bytes: 1048576u64,
    generation: 1u64, healthy: true, active: false, priority: 2u32, latency_us: 150u64
)
expect(fab.create_multipath_group("vol-1", 4096u32, 1048576u64, 1u64, p1).is_ok()).to_equal(true)
expect(fab.attach_path("vol-1", p2).is_ok()).to_equal(true)
val amb = fab.submit_write("vol-1", "db", "req-1", "sha256:w1", true)
expect(amb.ambiguous).to_equal(true)
expect(fab.retry_write("vol-1", amb.job_id).ok).to_equal(false)
expect(fab.submit_read("vol-1", FabricConsistency.Strong).path_id).to_equal("p2")
expect(fab.reconcile_write("vol-1", amb.job_id, JobEffect.Confirmed, 2u64).is_ok()).to_equal(true)

step("Repair and rebalance distributed replicas while refusing to discard the last verified copy")
var ds = DistributedStorageService.new(ThrottlePolicy(
    max_fg_latency_us: 5000u64, min_free_pct: 15u32, max_bg_bandwidth_mbps: 400u32
))
expect(ds.register_node(StorageNode(node_id: "n1", domain: FailureDomain(device_id: "d1", host_id: "h1", site_id: "s1"), online: true, capacity_bytes: 1000u64, used_bytes: 100u64, tier: ExtentTier.HotNvme)).is_ok()).to_equal(true)
expect(ds.register_node(StorageNode(node_id: "n2", domain: FailureDomain(device_id: "d2", host_id: "h2", site_id: "s1"), online: true, capacity_bytes: 1000u64, used_bytes: 100u64, tier: ExtentTier.HotNvme)).is_ok()).to_equal(true)
expect(ds.register_node(StorageNode(node_id: "n3", domain: FailureDomain(device_id: "d3", host_id: "h3", site_id: "s2"), online: true, capacity_bytes: 1000u64, used_bytes: 100u64, tier: ExtentTier.WarmSsd)).is_ok()).to_equal(true)
expect(ds.create_volume("dv-1", ProtectionMode.Replicated, 2u32, 0u32, 0u32).is_ok()).to_equal(true)
expect(ds.write_extent("dv-1", "ext-1", 1u64, 64u64).is_ok()).to_equal(true)
expect(ds.set_node_online("n2", false)).to_equal(true)
expect(ds.repair_volume("dv-1", "admin", "rep-1").unwrap().map_version).to_equal(2u64)
expect(ds.try_discard_replica("dv-1", "ext-1", "n1", true).is_ok()).to_equal(true)
expect(ds.try_discard_replica("dv-1", "ext-1", "n3", true).is_err()).to_equal(true)

step("Boot native VM, enforce IOMMU isolation, and verify zero-leak teardown")
var hv = NativeHypervisorService.new(1024u64)
hv.register_capabilities(VmCapabilities(
    provider: VmProviderKind.NativeVmm, arch: "x86_64", accel_mode: "native-vmx",
    hardware_virt: true, stage2_paging: true, timer_virtualization: true,
    serial_console: true, virtual_block: true, virtual_net: true, smp: true,
    iommu_passthrough: true, mediated_gpu: true, mediated_nic: true, live_migration: true
))
expect(hv.register_iommu_group(IommuGroupDescriptor(
    group_id: "g-safe", device_ids: ["03:00.0"],
    isolated: true, dma_revocation_verified: true, reset_boundary_verified: true,
    assigned_vm_id: "", quarantined: false
)).is_ok()).to_equal(true)
expect(hv.create_vm(VmCreateSpec(
    vm_id: "vm-1", owner_id: "ops", provider: VmProviderKind.NativeVmm,
    memory_quota_mb: 256u64, vcpu_count: 1u32, guest_image_ref: "img:1",
    guest_image_bytes: 4096u64, cpu_model: "host", firmware: "ovmf",
    page_size_bytes: 4096u64, serial_enabled: true, network_id: "net-1", storage_generation: 1u64
)).is_ok()).to_equal(true)
expect(hv.attach_passthrough_group("vm-1", "g-safe").is_ok()).to_equal(true)
val td = hv.destroy_vm("vm-1", true, true).unwrap()
expect(td.reclaimed).to_equal(true)
expect(td.pinned_pages_remaining + td.irq_bindings_remaining + td.pending_io_remaining).to_equal(0u64)

step("Execute 6-state VM migration with single running owner invariant")
var mig = VmMigrationService.new()
val src = HostCompatibilityProfile(
    host_id: "h1", cpu_model: "x86-v3", firmware: "ovmf",
    page_size_bytes: 4096u64, storage_generation: 2u64, device_state_version: 1u32,
    network_id: "net-1", free_memory_mb: 2048u64, supports_passthrough_migration: false
)
val dst = HostCompatibilityProfile(
    host_id: "h2", cpu_model: "x86-v3", firmware: "ovmf",
    page_size_bytes: 4096u64, storage_generation: 2u64, device_state_version: 1u32,
    network_id: "net-1", free_memory_mb: 2048u64, supports_passthrough_migration: false
)
expect(mig.begin_prepare("m1", "vm-1", "ops", src, dst, 256u64, false, 3u32).unwrap().state).to_equal(MigrationState.Prepare)
expect(mig.advance_copy("m1", 2048u64, 0u64).unwrap().state).to_equal(MigrationState.Copy)
expect(mig.stop_and_seal("m1").unwrap().state).to_equal(MigrationState.StopAndSeal)
expect(mig.transfer_ownership("m1", true, false).unwrap().state).to_equal(MigrationState.TransferOwnership)
expect(mig.resume_and_verify("m1", true, true, true).unwrap().state).to_equal(MigrationState.ResumeAndVerify)
expect(mig.can_host_run("m1", "h1")).to_equal(false)
expect(mig.can_host_run("m1", "h2")).to_equal(true)
expect(mig.retire_source("m1").unwrap().state).to_equal(MigrationState.Retire)

step("Complete staged fleet rollout and blank control-plane site-loss failover/failback")
var fleet = FleetSiteRecoveryService.new()
expect(fleet.register_node(RegionalNode(
    node_id: "fn-1", region_id: "r1", failure_domain: "fd1", online: true,
    desired_digest: "v1", actual_digest: "v1", config_revision: 1u64,
    exclusive_role_held: false, workload_running: true, retry_count: 0u32, max_retries: 2u32
)).is_ok()).to_equal(true)
expect(fleet.start_rollout("ro-1", "ops", "r1", "v2", 2u64, false, true, 2u32).is_ok()).to_equal(true)
val ok_tel = CohortTelemetry(data_loss_detected: false, duplicate_writers_detected: false, unauthorized_effects: false, max_observed_retries: 0u32, recovery_path_ok: true, error_rate_pct: 0u32)
expect(fleet.advance_rollout_cohort("ro-1", ok_tel).unwrap().cohort).to_equal(RolloutCohort.Canary)
expect(fleet.advance_rollout_cohort("ro-1", ok_tel).unwrap().cohort).to_equal(RolloutCohort.FailureDomain)
expect(fleet.advance_rollout_cohort("ro-1", ok_tel).unwrap().cohort).to_equal(RolloutCohort.Broad)
expect(fleet.advance_rollout_cohort("ro-1", ok_tel).unwrap().status).to_equal(RolloutStatus.Completed)
expect(fleet.register_site(SiteDescriptor(site_id: "sa", region_id: "r1", role: SiteRole.Primary, healthy: true, last_durable_generation: 10u64, data_digest: "d10", writer_epoch: 1u64, routing_active: true, independent_cred_verified: true)).is_ok()).to_equal(true)
expect(fleet.register_site(SiteDescriptor(site_id: "sb", region_id: "r2", role: SiteRole.Standby, healthy: true, last_durable_generation: 10u64, data_digest: "d10", writer_epoch: 1u64, routing_active: false, independent_cred_verified: true)).is_ok()).to_equal(true)
val dr = fleet.execute_site_failover_drill("dr-1", "sa", "sb", true, 60u64, 300u64, true, true, DrDrillPolicy(max_rpo_sec: 300u64, max_rto_sec: 1800u64, require_independent_cred: true)).unwrap()
expect(dr.from_blank_control_plane).to_equal(true)
expect(dr.routing_recovered).to_equal(true)
expect(fleet.execute_failback("fb-1", "sa", "sb", true, true).unwrap().promoted_site_id).to_equal("sa")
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
