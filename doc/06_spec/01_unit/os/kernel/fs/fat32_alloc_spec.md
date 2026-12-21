# FAT32 Allocator — Wave-4d Spec

> Verifies:

<!-- sdn-diagram:id=fat32_alloc_spec.arch -->
<details class="sdn-source">
<summary>SDN source</summary>

```sdn id=fat32_alloc_spec.arch hash=sha256:auto render=ascii
@layout dag
@direction LR

fat32_alloc_spec -> std
fat32_alloc_spec -> os
```

</details>

<details class="sdn-ascii" open>
<summary>Diagram</summary>

```ascii generated-from=fat32_alloc_spec.arch hash=sha256:auto
# run: simple md-diagram-update
```

</details>
<!-- sdn-diagram:end -->

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 19 | 19 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# FAT32 Allocator — Wave-4d Spec

Verifies:

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `test/01_unit/os/kernel/fs/fat32_alloc_spec.spl` |
| Updated | 2026-06-01 |
| Generator | `simple spipe-docgen` (Simple) |

**Bug:** fat32_no_cycle_guard_chain_walk_2026-06-11  FINDING-T2
Verifies:
  1. allocate_cluster picks cluster 2 from an empty FAT and marks it EOC.
  2. allocate_cluster skips clusters already in use.
  3. Full FAT (all clusters used) → Err(ENOSPC=-28).
  4. append_cluster links chain_end → new_cluster correctly.
  5. write() to a fresh handle allocates a cluster and stores bytes
     readable back via read().
  6. Multi-cluster write extends the chain.
  7. _write_fat_entry preserves the top 4 reserved bits.

Geometry used throughout:
  fat_start=32, data_start=64, bps=512, spc=1, data_clusters=8.
  Cluster N → LBA = 64 + (N - 2).
  FAT entry for cluster N: 4-byte little-endian at sector 32 byte-offset N*4.

## Scenarios

### fat32 allocator — wave-4d

### allocate_cluster

#### Secondary FAT write failure (REQ-SSPEC-OS)

The primary write succeeds and the secondary rejects allocation. Expect EIO, a compensating primary write, a free cluster 2 and the original reserved nibble.

```simple
it "restores the primary entry when the secondary FAT rejects allocation":
            # @req REQ-SSPEC-OS
            step("Reject the secondary FAT write and inspect the primary after rollback")
            var fs = _make_fs()
            fs.fat_count = 2u32
            var dev = MockAllocDev.new()
            dev.observe_primary = true
            dev.fault_lba = _fat_lba() + fs.fat_size_sectors.to_u64()
            g_mirror_primary = _fat_put(_zero_sector(), 2u32, 0xA0000000u32)
            g_alloc_io_trace = ""
            val result = fs.allocate_cluster(dev)
            assert_true(result.is_err())
            expect(result.unwrap_err()).to_equal(-5)
            expect(g_alloc_io_trace).to_equal("MFM")
            expect(_read_fat32_entry(g_mirror_primary, 2u32)).to_equal(_free())
            expect(g_mirror_primary[11]).to_equal(0xA0u8)
            g_alloc_io_trace = ""
            g_mirror_primary = []
```

#### allocates cluster 2 from an empty FAT and marks it EOC

- var dev = MockAllocDev new
- dev = dev with sector
- assert true
   - Expected: result.unwrap() equals `2u32`
- assert true
   - Expected: entry2 equals `_eoc()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Empty FAT: all entries are 0 (FREE).
val fat = _zero_sector()
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), fat)
val fs = _make_fs()
val result = fs.allocate_cluster(dev)
assert_true(result.is_ok())
expect(result.unwrap()).to_equal(2u32)
# Verify the FAT sector was written with EOC at cluster 2.
val written_fat_result = dev.read_sector(_fat_lba())
assert_true(written_fat_result.is_ok())
val written_fat = written_fat_result.unwrap()
val entry2 = _read_fat32_entry(written_fat, 2u32)
expect(entry2).to_equal(_eoc())
```

</details>

#### skips used clusters and allocates the first free one

- var fat =  zero sector
- fat =  fat put
- fat =  fat put
- var dev = MockAllocDev new
- dev = dev with sector
- assert true
   - Expected: result.unwrap() equals `4u32`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Mark clusters 2 and 3 as used (EOC); cluster 4 is free.
var fat = _zero_sector()
fat = _fat_put(fat, 2u32, _eoc())
fat = _fat_put(fat, 3u32, _eoc())
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), fat)
val fs = _make_fs()
val result = fs.allocate_cluster(dev)
assert_true(result.is_ok())
expect(result.unwrap()).to_equal(4u32)
```

</details>

#### returns Err(ENOSPC=-28) when all clusters are used

- var fat =  zero sector
- fat =  fat put
- var dev = MockAllocDev new
- dev = dev with sector
- assert true
   - Expected: result.unwrap_err() equals `-28`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# data_clusters=8 means clusters 2..9 are valid.
# Mark all 8 as used.
var fat = _zero_sector()
var ci: u32 = 2u32
while ci < 10u32:
    fat = _fat_put(fat, ci, _eoc())
    ci = ci + 1u32
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), fat)
val fs = _make_fs()
val result = fs.allocate_cluster(dev)
assert_true(result.is_err())
expect(result.unwrap_err()).to_equal(-28)
```

</details>

### append_cluster

#### links chain_end to new_cluster in the FAT

- var fat =  zero sector
- fat =  fat put
- fat =  fat put
- var dev = MockAllocDev new
- dev = dev with sector
- assert true
- assert true
   - Expected: entry2 equals `3u32`
   - Expected: entry3 equals `_eoc()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# cluster 2 is EOC (chain end), cluster 3 is EOC (freshly allocated).
var fat = _zero_sector()
fat = _fat_put(fat, 2u32, _eoc())
fat = _fat_put(fat, 3u32, _eoc())
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), fat)
val fs = _make_fs()
val result = fs.append_cluster(dev, 2u32, 3u32)
assert_true(result.is_ok())
# cluster 2 should now point to cluster 3.
val written_fat_result = dev.read_sector(_fat_lba())
assert_true(written_fat_result.is_ok())
val written_fat = written_fat_result.unwrap()
val entry2 = _read_fat32_entry(written_fat, 2u32)
expect(entry2).to_equal(3u32)
# cluster 3 should still be EOC.
val entry3 = _read_fat32_entry(written_fat, 3u32)
expect(entry3).to_equal(_eoc())
```

</details>

#### keeps EOC at new tail after append

- var fat =  zero sector
- fat =  fat put
- fat =  fat put
- fat =  fat put
- var dev = MockAllocDev new
- dev = dev with sector
- assert true
- assert true
- assert true
   - Expected: _read_fat32_entry(wf, 2u32) equals `3u32`
   - Expected: _read_fat32_entry(wf, 3u32) equals `4u32`
   - Expected: _read_fat32_entry(wf, 4u32) equals `_eoc()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var fat = _zero_sector()
fat = _fat_put(fat, 2u32, _eoc())
fat = _fat_put(fat, 3u32, _eoc())
fat = _fat_put(fat, 4u32, _eoc())
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), fat)
val fs = _make_fs()
# Append 3 after 2, then 4 after 3.
val r1 = fs.append_cluster(dev, 2u32, 3u32)
assert_true(r1.is_ok())
val r2 = fs.append_cluster(dev, 3u32, 4u32)
assert_true(r2.is_ok())
val written_fat_result = dev.read_sector(_fat_lba())
assert_true(written_fat_result.is_ok())
val wf = written_fat_result.unwrap()
# 2 → 3 → 4 → EOC
expect(_read_fat32_entry(wf, 2u32)).to_equal(3u32)
expect(_read_fat32_entry(wf, 3u32)).to_equal(4u32)
expect(_read_fat32_entry(wf, 4u32)).to_equal(_eoc())
```

</details>

### _write_fat_entry preserves reserved top 4 bits

#### preserves bits 28-31 of existing entry when writing

- var fat =  zero sector
- var dev = MockAllocDev new
- dev = dev with sector
- assert true
- assert true
   - Expected: byte3 equals `0xF0u8`
   - Expected: rb[off5] equals `0x03u8`
   - Expected: rb[off5 + 1] equals `0x00u8`
   - Expected: rb[off5 + 2] equals `0x00u8`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Plant an entry at cluster 5 with top nibble 0xF0 (bits 28-31 set).
var fat = _zero_sector()
val off5 = (5u32 * 4u32).to_i32()
# Write raw bytes: value = 0xF0000000 (top nibble set, lower 28 bits zero).
fat[off5 + 3] = 0xF0u8
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), fat)
val fs = _make_fs()
# Write value 0x00000003 — should result in on-disk word 0xF0000003.
val wr = fs._write_fat_entry(dev, 5u32, 3u32)
assert_true(wr.is_ok())
val read_back_result = dev.read_sector(_fat_lba())
assert_true(read_back_result.is_ok())
val rb = read_back_result.unwrap()
# Check raw byte 3 of entry 5: top nibble preserved = 0xF0.
val byte3 = rb[off5 + 3]
expect(byte3).to_equal(0xF0u8)
# Bottom 3 bytes encode value 3 = 0x00000003.
expect(rb[off5]).to_equal(0x03u8)
expect(rb[off5 + 1]).to_equal(0x00u8)
expect(rb[off5 + 2]).to_equal(0x00u8)
```

</details>

### write()

#### allocates a cluster and stores bytes on a fresh handle

- var fat =  zero sector
- var dev = MockAllocDev new
- dev = dev with sector
- assert true
- var h = wr unwrap
   - Expected: h.start_cluster equals `2u32`
   - Expected: h.file_size equals `10u64`
- var rbuf =  make buf
- assert true
   - Expected: rd.unwrap() equals `10u64`
   - Expected: rbuf[0] equals `0xBBu8`
   - Expected: rbuf[9] equals `0xBBu8`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var fat = _zero_sector()
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), fat)
val fs = _make_fs()
val h0 = _make_fresh_handle()
val data = _fill_bytes(0xBBu8, 10)
val wr = fs.write(dev, h0, data)
assert_true(wr.is_ok())
var h = wr.unwrap()
# h.start_cluster should be set to cluster 2.
expect(h.start_cluster).to_equal(2u32)
# h.file_size should now be 10.
expect(h.file_size).to_equal(10u64)
# Read back the bytes via read().
var rbuf = _make_buf(10)
h.offset = 0u64
val rd = fs.read(dev, h, rbuf)
assert_true(rd.is_ok())
expect(rd.unwrap()).to_equal(10u64)
expect(rbuf[0]).to_equal(0xBBu8)
expect(rbuf[9]).to_equal(0xBBu8)
```

</details>

#### multi-cluster write extends the chain

- var fat =  zero sector
- var dev = MockAllocDev new
- dev = dev with sector
- assert true
- var h = wr unwrap
   - Expected: h.file_size equals `600u64`
- var rbuf =  make buf
- assert true
   - Expected: rd.unwrap() equals `600u64`
   - Expected: rbuf[0] equals `0xCCu8`
   - Expected: rbuf[599] equals `0xCCu8`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Write 600 bytes — spans 2 sectors = 2 clusters (spc=1, bps=512).
var fat = _zero_sector()
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), fat)
val fs = _make_fs()
val h0 = _make_fresh_handle()
val data = _fill_bytes(0xCCu8, 600)
val wr = fs.write(dev, h0, data)
assert_true(wr.is_ok())
var h = wr.unwrap()
expect(h.file_size).to_equal(600u64)
# Read back.
var rbuf = _make_buf(600)
h.offset = 0u64
val rd = fs.read(dev, h, rbuf)
assert_true(rd.is_ok())
expect(rd.unwrap()).to_equal(600u64)
expect(rbuf[0]).to_equal(0xCCu8)
expect(rbuf[599]).to_equal(0xCCu8)
```

</details>

#### write to full FAT returns Err(ENOSPC)

- var fat =  zero sector
- fat =  fat put
- var dev = MockAllocDev new
- dev = dev with sector
- assert true
   - Expected: wr.unwrap_err() equals `-28`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Mark all 8 clusters used.
var fat = _zero_sector()
var ci: u32 = 2u32
while ci < 10u32:
    fat = _fat_put(fat, ci, _eoc())
    ci = ci + 1u32
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), fat)
val fs = _make_fs()
val h0 = _make_fresh_handle()
val data = _fill_bytes(0xAAu8, 10)
val wr = fs.write(dev, h0, data)
assert_true(wr.is_err())
expect(wr.unwrap_err()).to_equal(-28)
```

</details>

#### rejects a short allocation before writing any FAT or data sector

```simple
# @req REQ-SSPEC-OS
step("Leave only cluster 9 free and forbid sector writes")
var fat = _zero_sector()
var ci = 2u32
while ci < 9u32:
    fat = _fat_put(fat, ci, _eoc())
    ci = ci + 1u32
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), fat)
dev.reject_writes = true
val fs = _make_fs()
val data = _fill_bytes(0xCCu8, 513)
step("A new file needs two clusters and must not reserve the first")
val fresh = fs.write(dev, _make_fresh_handle(), data)
assert_true(fresh.is_err())
expect(fresh.unwrap_err()).to_equal(-28)
step("Extending a one-cluster file must not change its existing tail")
var h = _make_fresh_handle()
h.start_cluster = 2u32
h.current_cluster = 2u32
h.file_size = 512u64
val extended = fs.write_at(dev, h, 512u64, data)
assert_true(extended.is_err())
expect(extended.unwrap_err()).to_equal(-28)
```

#### keeps allocation metadata untouched when the second data sector fails

```simple
# @req REQ-SSPEC-OS
step("Fail the second free cluster of a fresh file")
val fs = _make_fs()
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), _zero_sector())
dev.fault_lba = _cluster_lba(3u32)
g_alloc_io_trace = ""
val wr = fs.write_at(dev, _make_fresh_handle(), 0u64, _fill_bytes(0xAAu8, 513))
assert_true(wr.is_err())
expect(wr.unwrap_err()).to_equal(-5)
expect(g_alloc_io_trace).to_equal("WF")
g_alloc_io_trace = ""
```

#### requires a positive device acknowledgement before publishing an extension

```simple
# @req REQ-SSPEC-OS
step("Refuse the second new sector after an existing noncanonical EOC")
val fs = _make_fs()
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), _fat_put(_zero_sector(), 2u32, 0x0FFFFFF8u32))
dev.fault_lba = _cluster_lba(4u32)
dev.negative_ack = true
var h = _make_fresh_handle()
h.start_cluster = 2u32
h.current_cluster = 2u32
h.file_size = 512u64
g_alloc_io_trace = ""
val wr = fs.write_at(dev, h, 512u64, _fill_bytes(0xCCu8, 513))
assert_true(wr.is_err())
expect(wr.unwrap_err()).to_equal(-5)
expect(g_alloc_io_trace).to_equal("WF")
g_alloc_io_trace = ""
```

#### refuses an existing chain shorter than the recorded file size before writing

```simple
# @req REQ-SSPEC-OS
step("A single 512-byte cluster cannot contain 513 bytes")
val fs = _make_fs()
var dev = MockAllocDev.new()
dev = dev.with_sector(_fat_lba(), _fat_put(_zero_sector(), 2u32, _eoc()))
dev.fault_lba = _cluster_lba(3u32)
var h = _make_fresh_handle()
h.start_cluster = 2u32
h.current_cluster = 2u32
h.file_size = 513u64
g_alloc_io_trace = ""
val wr = fs.write_at(dev, h, 0u64, _fill_bytes(0xDDu8, 1))
assert_true(wr.is_err())
expect(wr.unwrap_err()).to_equal(-5)
expect(g_alloc_io_trace).to_equal("")
```

#### releases detached clusters after a failed new head reservation

```simple
# @req REQ-SSPEC-OS
step("Reject the link from cluster 2 after reserving clusters 4 and 3")
val fs = _make_fs()
var dev = MockAllocDev.new()
dev.observe_primary = true
dev.reject_first_link = true
g_alloc_io_trace = ""
g_mirror_primary = _fat_put(_zero_sector(), 2u32, _free())
var h = _make_fresh_handle()
val wr = fs.write_at(dev, h, 512u64, _fill_bytes(0xAAu8, 513))
assert_true(wr.is_err())
expect(wr.unwrap_err()).to_equal(-5)
expect(_read_fat32_entry(g_mirror_primary, 2u32)).to_equal(_free())
expect(_read_fat32_entry(g_mirror_primary, 3u32)).to_equal(_free())
expect(_read_fat32_entry(g_mirror_primary, 4u32)).to_equal(_free())
expect(g_alloc_io_trace).to_equal("MMFMM")
g_alloc_io_trace = ""
g_mirror_primary = []
```

#### releases detached clusters after a failed old tail link

```simple
# @req REQ-SSPEC-OS
step("Reject the link from cluster 2 after reserving clusters 4 and 3")
val fs = _make_fs()
var dev = MockAllocDev.new()
dev.observe_primary = true
dev.reject_first_link = true
g_alloc_io_trace = ""
g_mirror_primary = _fat_put(_zero_sector(), 2u32, 0x0FFFFFF8u32)
var h = _make_fresh_handle()
h.start_cluster = 2u32
h.current_cluster = 2u32
h.file_size = 512u64
val wr = fs.write_at(dev, h, 512u64, _fill_bytes(0xAAu8, 513))
assert_true(wr.is_err())
expect(wr.unwrap_err()).to_equal(-5)
expect(_read_fat32_entry(g_mirror_primary, 2u32)).to_equal(0x0FFFFFF8u32)
expect(_read_fat32_entry(g_mirror_primary, 3u32)).to_equal(_free())
expect(_read_fat32_entry(g_mirror_primary, 4u32)).to_equal(_free())
expect(g_alloc_io_trace).to_equal("MMFMM")
g_alloc_io_trace = ""
g_mirror_primary = []
```

#### releases a detached chain after directory refusal

```simple
# @req REQ-SSPEC-OS
step("Fail the directory sector write and check the on-disk reference")
val fs = _make_fs()
var dev = MockAllocDev.new()
dev.observe_primary = true
dev.fault_lba = 48u64
dev.commit_dirent = false
g_mirror_primary = _zero_sector()
g_dirent_image = _zero_sector()
g_dirent_image[0] = 65u8
g_alloc_io_trace = ""
var h = _make_fresh_handle()
h.dirent_sector = 48u64
val wr = fs.write_at(dev, h, 0u64, _fill_bytes(0xAAu8, 1))
assert_true(wr.is_err())
expect(wr.unwrap_err()).to_equal(-5)
expect(g_alloc_io_trace).to_equal("WMFM")
expect(g_dirent_image[26]).to_equal(0u8)
expect(g_dirent_image[28]).to_equal(0u8)
expect(_read_fat32_entry(g_mirror_primary, 2u32)).to_equal(_free())
g_alloc_io_trace = ""
g_mirror_primary = []
g_dirent_image = []
```

#### keeps a published chain after a lost directory acknowledgement

```simple
# @req REQ-SSPEC-OS
step("Fail the directory sector write and check the on-disk reference")
val fs = _make_fs()
var dev = MockAllocDev.new()
dev.observe_primary = true
dev.fault_lba = 48u64
dev.commit_dirent = true
g_mirror_primary = _zero_sector()
g_dirent_image = _zero_sector()
g_dirent_image[0] = 65u8
g_alloc_io_trace = ""
var h = _make_fresh_handle()
h.dirent_sector = 48u64
val wr = fs.write_at(dev, h, 0u64, _fill_bytes(0xAAu8, 1))
assert_true(wr.is_err())
expect(wr.unwrap_err()).to_equal(-5)
expect(g_alloc_io_trace).to_equal("WMF")
expect(g_dirent_image[26]).to_equal(2u8)
expect(g_dirent_image[28]).to_equal(1u8)
expect(_read_fat32_entry(g_mirror_primary, 2u32)).to_equal(_eoc())
g_alloc_io_trace = ""
g_mirror_primary = []
g_dirent_image = []
```

#### rejects a stale size before overwriting within an existing cluster

```simple
# @req REQ-SSPEC-OS
step("Reuse a one-byte handle after the directory grew to two bytes")
val fs = _make_fs()
var dev = MockAllocDev.new()
dev.observe_primary = true
dev.fault_lba = 48u64
g_mirror_primary = _fat_put(_zero_sector(), 2u32, _eoc())
g_dirent_image = _zero_sector()
g_dirent_image[0] = 65u8
g_dirent_image[26] = 2u8
g_dirent_image[28] = 2u8
g_alloc_io_trace = ""
var h = _make_fresh_handle()
h.dirent_sector = 48u64
h.start_cluster = 2u32
h.current_cluster = 2u32
h.file_size = 1u64
val wr = fs.write_at(dev, h, 0u64, _fill_bytes(0xAAu8, 1))
assert_true(wr.is_err())
expect(wr.unwrap_err()).to_equal(-5)
expect(g_alloc_io_trace).to_equal("")
expect(g_dirent_image[28]).to_equal(2u8)
g_mirror_primary = []
g_dirent_image = []
```

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 19 |
| Active scenarios | 19 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
