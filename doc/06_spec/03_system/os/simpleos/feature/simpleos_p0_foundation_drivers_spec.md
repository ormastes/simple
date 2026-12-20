# simpleos_p0_foundation_drivers_spec

> SimpleOS P0–P1 Foundation & Driver Platform Manual

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simpleos_p0_foundation_drivers_spec

SimpleOS P0–P1 Foundation & Driver Platform Manual

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `/home/yoon/dev/simple-wt-simpleos-p0p1/test/03_system/os/simpleos/feature/simpleos_p0_foundation_drivers_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

SimpleOS P0–P1 Foundation & Driver Platform Manual

This scenario manual walks through the Wave 1 foundation contracts delivered on
`release/1.0.0`: scoped plugin admission, bounded AppInterface runtime and host
locality enforcement, explicit SDK-to-OS driver class mapping, instance-aware
device registration, reconciled 64-slot grant pools, queue-owned NVMe
completion dispatch with SMART/GUID decoding, and the `os.block.health`
reference package exercise.

## Scenarios

### SimpleOS P0 Foundation & Driver Platform

#### admits scoped plugin digests and blocks deferred ABI from native execution

_Requirements: `REQ-SOS-002`_

_Section: Plugin Admission_

- Prepare a host offer for os.block.health with a scoped alternate digest pin
- Verify scoped negotiation succeeds and authorizes native execution
   - Expected: verdict.code() equals `OK`
   - Expected: verdict_admits_native_execution(verdict) is true
- Reject an unpinned digest and refuse native execution for OkAbiDeferred
   - Expected: negotiate_scoped(host, answer, wrong_pins).code() equals `PLUG-E-DIGEST`
   - Expected: verdict_admits_native_execution(NegotiateVerdict.OkAbiDeferred) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare a host offer for os.block.health with a scoped alternate digest pin")
val host = setup_block_health_host_offer(false)
val answer = PluginAnswerV1(
    hdr: ParamHeader(schema_name: PLUGIN_ANSWER_SCHEMA_V1, schema_major: 1, schema_minor: 0, present: 0),
    implements: IfaceId(name: "os.block.health", major: 1, minor: 1, abi_digest: "digest-pinned"),
    simple_abi_version: 2,
    simple_abi_deferred: false,
    requires_caps: ["storage.health.read"],
    plugin_digest: "pkg-sha256-abc",
    ext: []
)
val pins = [IfaceDigestPinV1(iface_name: "os.block.health", major: 1, minor: 1, abi_digest: "digest-pinned")]

step("Verify scoped negotiation succeeds and authorizes native execution")
val verdict = negotiate_scoped(host, answer, pins)
expect(verdict.code()).to_equal("OK")
expect(verdict_admits_native_execution(verdict)).to_equal(true)

step("Reject an unpinned digest and refuse native execution for OkAbiDeferred")
val wrong_pins = [IfaceDigestPinV1(iface_name: "os.other", major: 1, minor: 1, abi_digest: "digest-pinned")]
expect(negotiate_scoped(host, answer, wrong_pins).code()).to_equal("PLUG-E-DIGEST")
expect(verdict_admits_native_execution(NegotiateVerdict.OkAbiDeferred)).to_equal(false)
```

</details>

#### enforces explicit target locality without silent remote-to-local fallback

_Requirements: `REQ-SOS-003`, `REQ-SOS-004`_

_Section: Execution Locality & Authority_

- Validate local, unreachable remote, read-only, and unsupported target banners
   - Expected: validate_target_mutation_dispatch(local_b, false).is_ok() is true
   - Expected: validate_target_mutation_dispatch(remote_b, false).is_err() is true
   - Expected: validate_target_mutation_dispatch(remote_b, true).is_ok() is true
   - Expected: validate_target_mutation_dispatch(ro_b, true).is_err() is true
- Verify SOSIX host capability checks mirror the same locality rules
   - Expected: sosix_operation_allows_mutation(cap, false).is_err() is true
   - Expected: sosix_operation_allows_mutation(cap, true).is_ok() is true
   - Expected: APP_DEDUPE_MAX_ENTRIES equals `256`
- Parse a deny-by-default authority policy SDN document
   - Expected: parsed.is_ok() is true
   - Expected: parsed.unwrap().revision equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Validate local, unreachable remote, read-only, and unsupported target banners")
val local_b = HostTargetBanner(host_name: "thor", os_name: "linux", target_device: "nvme0n1", locality: ExecutionLocality.Local)
val remote_b = HostTargetBanner(host_name: "srv01", os_name: "simpleos", target_device: "nvme0n1", locality: ExecutionLocality.Remote)
val ro_b = HostTargetBanner(host_name: "ro01", os_name: "simpleos", target_device: "sda", locality: ExecutionLocality.ReadOnly)
expect(validate_target_mutation_dispatch(local_b, false).is_ok()).to_equal(true)
expect(validate_target_mutation_dispatch(remote_b, false).is_err()).to_equal(true)
expect(validate_target_mutation_dispatch(remote_b, true).is_ok()).to_equal(true)
expect(validate_target_mutation_dispatch(ro_b, true).is_err()).to_equal(true)

step("Verify SOSIX host capability checks mirror the same locality rules")
val cap = SosixOperationCapabilityV1(
    operation_name: "display.scale.set",
    host_name: "srv01",
    os_name: "simpleos",
    target_device: "display0",
    locality: SosixOperationLocality.Remote
)
expect(sosix_operation_allows_mutation(cap, false).is_err()).to_equal(true)
expect(sosix_operation_allows_mutation(cap, true).is_ok()).to_equal(true)
expect(APP_DEDUPE_MAX_ENTRIES).to_equal(256)

step("Parse a deny-by-default authority policy SDN document")
val sdn = "policy:\n  default: \"deny\"\n  revision: 3\nregions:\n  root:\n    parent: null\n    ceiling: [\"read\", \"update\"]\n"
val parsed = authority_parse_policy_sdn(sdn)
expect(parsed.is_ok()).to_equal(true)
expect(parsed.unwrap().revision).to_equal(3)
```

</details>

#### maps driver classes explicitly and supervises two block devices on a 64-slot pool

_Requirements: `REQ-SOS-006`, `REQ-SOS-007`, `REQ-SOS-008`_

_Section: Device Platform & Grant Pool_

- Map SDK driver classes explicitly to OS registry IDs without ordinal casts
   - Expected: DRVS_ABI_REV equals `1`
   - Expected: driver_class_to_os_class_id(DriverClass.Block, false).unwrap() equals `CLASS_BLOCK`
   - Expected: driver_class_to_os_class_id(DriverClass.Char, true).unwrap() equals `4`
   - Expected: driver_class_to_os_class_id(DriverClass.Char, false).is_err() is true
- Register two concurrent block devices and switch the configured default
   - Expected: registry_register_instance(10, CLASS_BLOCK, 0, "virtio-blk", 10, 40).is_ok() is true
   - Expected: registry_register_instance(10, CLASS_BLOCK, 1, "nvme0n1", 11, 41).is_ok() is true
   - Expected: registry_set_default(CLASS_BLOCK, 1) is true
   - Expected: registry_lookup(CLASS_BLOCK) equals `11`
   - Expected: registry_select(CLASS_BLOCK, 0).unwrap().driver_name equals `virtio-blk`
- Reserve and issue a managed grant through the 64-slot supervisor pool, then revoke
   - Expected: supervisor_register_managed("nvme0n1", 41, 0, 0x1000, req).is_ok() is true
   - Expected: supervisor_grant_available_slots() equals `63`
   - Expected: supervisor_revoke_and_quarantine(41) equals `1`
   - Expected: supervisor_grant_available_slots() equals `64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Map SDK driver classes explicitly to OS registry IDs without ordinal casts")
expect(DRVS_ABI_REV).to_equal(1)
expect(driver_class_to_os_class_id(DriverClass.Block, false).unwrap()).to_equal(CLASS_BLOCK)
expect(driver_class_to_os_class_id(DriverClass.Char, true).unwrap()).to_equal(4)
expect(driver_class_to_os_class_id(DriverClass.Char, false).is_err()).to_equal(true)

step("Register two concurrent block devices and switch the configured default")
registry_init()
expect(registry_register_instance(10, CLASS_BLOCK, 0, "virtio-blk", 10, 40).is_ok()).to_equal(true)
expect(registry_register_instance(10, CLASS_BLOCK, 1, "nvme0n1", 11, 41).is_ok()).to_equal(true)
expect(registry_set_default(CLASS_BLOCK, 1)).to_equal(true)
expect(registry_lookup(CLASS_BLOCK)).to_equal(11)
expect(registry_select(CLASS_BLOCK, 0).unwrap().driver_name).to_equal("virtio-blk")

step("Reserve and issue a managed grant through the 64-slot supervisor pool, then revoke")
supervisor_reset()
val req = managed_device_grant_request(41, 0, 4, 0, 0, 65536, 9)
expect(supervisor_register_managed("nvme0n1", 41, 0, 0x1000, req).is_ok()).to_equal(true)
expect(supervisor_grant_available_slots()).to_equal(63)
expect(supervisor_revoke_and_quarantine(41)).to_equal(1)
expect(supervisor_grant_available_slots()).to_equal(64)
```

</details>

#### decodes NVMe SMART logs, rejects stale epochs, and isolates block.health generations

_Requirements: `REQ-SOS-005`, `REQ-SOS-009`_

_Section: NVMe Health & Reference Service_

- Dispatch an NVMe operation and reject a stale completion after epoch advance
   - Expected: disp.submit_tracked(77, op).is_ok() is true
   - Expected: disp.quiesce_and_advance_epoch() equals `2`
   - Expected: disp.deliver_cqe(1, 77, 0).is_err() is true
- Parse SMART/Health telemetry and register a disk in os.block.health
   - Expected: smart.temperature_celsius equals `38`
   - Expected: nvme_parse_namespace_durable_id(1, ns_buf).unwrap().has_durable_id is true
   - Expected: svc.register_disk_nvme_raw_log("nvme0n1", raw).is_ok() is true
   - Expected: svc.read_health(h1, 5000).unwrap().healthy is true
- Upgrade and roll back the provider while blocking cross-generation handles
   - Expected: svc.stage_and_upgrade_provider(NegotiateVerdict.Ok, BlockHealthProviderKind.Fixture).unwrap() equals `2`
   - Expected: svc.read_health(h1, 6000).is_err() is true
   - Expected: svc.rollback_provider().unwrap() equals `3`
   - Expected: svc.read_health(svc.open_handle("nvme0n1").unwrap(), 7000).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Dispatch an NVMe operation and reject a stale completion after epoch advance")
var disp = NvmeCompletionDispatcher.create(1, 1, 8)
val op = SosixOperationId(slot: 3, generation: 1)
expect(disp.submit_tracked(77, op).is_ok()).to_equal(true)
expect(disp.quiesce_and_advance_epoch()).to_equal(2)
expect(disp.deliver_cqe(1, 77, 0).is_err()).to_equal(true)

step("Parse SMART/Health telemetry and register a disk in os.block.health")
val raw = build_smart_health_log_fixture(311, 96)
val smart = nvme_parse_smart_health_log(raw).unwrap()
expect(smart.temperature_celsius).to_equal(38)
var ns_buf: [u8] = []
var i: i64 = 0
while i < 128:
    ns_buf.push(0u8)
    i = i + 1
ns_buf[127] = 0x55u8
expect(nvme_parse_namespace_durable_id(1, ns_buf).unwrap().has_durable_id).to_equal(true)

var svc = BlockHealthService.create(BlockHealthProviderKind.LiveNvme)
expect(svc.register_disk_nvme_raw_log("nvme0n1", raw).is_ok()).to_equal(true)
val h1 = svc.open_handle("nvme0n1").unwrap()
expect(svc.read_health(h1, 5000).unwrap().healthy).to_equal(true)

step("Upgrade and roll back the provider while blocking cross-generation handles")
expect(svc.stage_and_upgrade_provider(NegotiateVerdict.Ok, BlockHealthProviderKind.Fixture).unwrap()).to_equal(2)
expect(svc.read_health(h1, 6000).is_err()).to_equal(true)
expect(svc.rollback_provider().unwrap()).to_equal(3)
expect(svc.read_health(svc.open_handle("nvme0n1").unwrap(), 7000).is_ok()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
