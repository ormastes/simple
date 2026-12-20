# simpleos_p0_p1_storage_nvfs_spec

> SimpleOS P0–P1 Boot, Storage & NVFS Manual

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simpleos_p0_p1_storage_nvfs_spec

SimpleOS P0–P1 Boot, Storage & NVFS Manual

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `/home/yoon/dev/simple-wt-simpleos-p0p1/test/03_system/os/simpleos/feature/simpleos_p0_p1_storage_nvfs_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

SimpleOS P0–P1 Boot, Storage & NVFS Manual

This scenario manual demonstrates the Wave 2 storage foundation delivered on
`release/1.0.0`: multi-partition GPT provisioning with backup fallback, VFS
mount-by-identity resolution, installer replug revalidation and cut-point
recovery, wired NVFS extension handles, 5-phase offline integrity walking, and
partition resize/quota enforcement.

## Scenarios

### SimpleOS P0-P1 Boot, Storage & NVFS

#### provisions mirrored ESP and root partitions, recovers backup GPT, and guards replug

_Requirements: `REQ-SOS-010`_

_Section: GPT Provisioning & Mount-by-Identity_

- Write mirrored FAT32 ESP and root GPT partitions to a disposable block device
   - Expected: parts.len() equals `2`
- Verify backup GPT fallback recovers the root partition after primary header loss
   - Expected: gpt_find_by_unique_guid(tbl, 20u64, 21u64).is_some() is true
- Resolve mount targets by PARTUUID and abort installer commit after replug
   - Expected: resolver.resolve_for_destructive_op("root-partuuid", 4u64).is_ok() is true
   - Expected: resolver.resolve_for_destructive_op("/dev/nvme0n1p2", 4u64).is_err() is true
   - Expected: revalidate_destination(tx, replugged).is_err() is true
   - Expected: recovered is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write mirrored FAT32 ESP and root GPT partitions to a disposable block device")
val mem = MemBlockDevice.new(16384u64, 512u32)
val dev: BlockDevice = mem
val parts = apply_partition_plan_on_block_device(
    dev, 16384u64, 1u64, 2u64, 10u64, 11u64, 20u64, 21u64, 4096u64
).unwrap()
expect(parts.len()).to_equal(2)

step("Verify backup GPT fallback recovers the root partition after primary header loss")
var zero: [u8] = []
var i: i64 = 0
while i < 512:
    zero.push(0u8)
    i = i + 1
dev.write_sector(1u64, zero)
val tbl = gpt_read_with_backup_fallback(dev, 16384u64).unwrap()
expect(gpt_find_by_unique_guid(tbl, 20u64, 21u64).is_some()).to_equal(true)

step("Resolve mount targets by PARTUUID and abort installer commit after replug")
var resolver = MountIdentityResolver.create()
resolver.register_volume(VolumeIdentity(
    partuuid: "root-partuuid", nguid: "", eui64: "", fs_uuid: "fs-1",
    label: "root", device_path: "/dev/nvme0n1p2", attachment_generation: 4u64
))
expect(resolver.resolve_for_destructive_op("root-partuuid", 4u64).is_ok()).to_equal(true)
expect(resolver.resolve_for_destructive_op("/dev/nvme0n1p2", 4u64).is_err()).to_equal(true)
expect(generate_fstab_by_identity("root-partuuid", "esp-partuuid").unwrap()).to_contain("PARTUUID=root-partuuid")
expect(generate_boot_config_by_identity(PkgArch.X86_64, "root-partuuid").unwrap()).to_contain("Recovery")

val tx = InstallerTransaction(
    tx_id: "tx-s", target_durable_id: "disk-1", target_generation: 4u64,
    esp_partuuid: "esp-partuuid", root_partuuid: "root-partuuid",
    cut_point: InstallerCutPoint.BootSelect, previous_boot_entry: "slot-a", recovery_log: []
)
val replugged = [InstallerDiskCandidate(
    device_path: "/dev/nvme0n1", model_name: "NVMe", sector_size: 512u32,
    sector_count: 16384u64, removable: false, durable_id: "disk-1",
    attachment_generation: 5u64, is_install_media: false
)]
expect(revalidate_destination(tx, replugged).is_err()).to_equal(true)
var recovered = false
match recover_interrupted_install(tx).cut_point:
    case RolledBack(_): recovered = true
    case _: recovered = false
expect(recovered).to_equal(true)
```

</details>

#### runs wired NVFS snapshots, key rotation, offline integrity check, and quota enforcement

_Requirements: `REQ-SOS-011`_

_Section: NVFS Extensions, Walker & Quotas_

- Create a snapshot, emit a send stream, and rotate the volume encryption key
   - Expected: enc.set_volume_key(10).is_ok() is true
   - Expected: enc.rotate_key(10, 20).is_ok() is true
- Verify offline nvfs_check flags corrupt superblock replicas with exit code 3
   - Expected: nvfs_check_exit_code(nvfs_check_run(opts, bad)) equals `3`
- Enforce safe partition resize preview and hard logical-volume quotas
   - Expected: preview_partition_resize(parts_zero(), 8192u64, 16000u64, 2048u64, 1024u64).safe_to_apply is false
   - Expected: q.create_volume("srv-db", 4096u64).is_ok() is true
   - Expected: q.consume_bytes("srv-db", 4096u64).is_ok() is true
   - Expected: q.consume_bytes("srv-db", 1u64).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a snapshot, emit a send stream, and rotate the volume encryption key")
nvfs_ext_reset_state()
val snap = SnapshotExt(volume_name: "root", snap_count: 0)
val g1 = snap.create("initial").unwrap()
val sr = SendRecvExt(last_sent_gen: 0, stream_format: 1)
expect(sr.send_full(g1).unwrap().len()).to_be_greater_than(12)
val enc = EncryptExt(key_id: 0, key_bits: 256)
expect(enc.set_volume_key(10).is_ok()).to_equal(true)
expect(enc.rotate_key(10, 20).is_ok()).to_equal(true)

step("Verify offline nvfs_check flags corrupt superblock replicas with exit code 3")
val opts = NvfsCheckOpts(path: "nvfs0", verbose: false, check_checksums: true, check_refcount: true)
val bad = NvfsCheckSnapshot(
    live_arena_ids: [], ring_capacity: 8, last_checkpoint_gen: 0, checkpoint_lsn: 0,
    superblocks: [SuperblockReplicaSnap(replica_id: 0, magic: "CORRUPT", generation: 1, stored_crc: 1u32, computed_crc: 2u32)],
    checkpoints: [], pmap_extents: [], reflinks: [], intent_log: []
)
expect(nvfs_check_exit_code(nvfs_check_run(opts, bad))).to_equal(3)

step("Enforce safe partition resize preview and hard logical-volume quotas")
expect(preview_partition_resize(parts_zero(), 8192u64, 16000u64, 2048u64, 1024u64).safe_to_apply).to_equal(false)
var q = VolumeQuotaService.create()
expect(q.create_volume("srv-db", 4096u64).is_ok()).to_equal(true)
expect(q.consume_bytes("srv-db", 4096u64).is_ok()).to_equal(true)
expect(q.consume_bytes("srv-db", 1u64).is_err()).to_equal(true)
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
