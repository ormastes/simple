# retained_zip_inventory_spec

> Read bounded metadata through a single retained handle. STORE payload ranges are inventoried only after exact central and local coverage. The scenarios exercise archive files on disk, authenticate exact archive bytes, and return member SHA-256 readback evidence without authorizing extraction or promotion.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# retained_zip_inventory_spec

Read bounded metadata through a single retained handle. STORE payload ranges are inventoried only after exact central and local coverage. The scenarios exercise archive files on disk, authenticate exact archive bytes, and return member SHA-256 readback evidence without authorizing extraction or promotion.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Requirements | N/A |
| Plan | doc/08_tracking/todo/package_registry_remaining_acceptance_2026-12-02.md |
| Design | doc/05_design/infra/archived_candidate_preflight.md |
| Research | N/A |
| Source | `test/01_unit/lib/nogc_sync_mut/archive/retained_zip_inventory_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Read bounded metadata through a single retained handle. STORE payload ranges
are inventoried only after exact central and local coverage. The scenarios
exercise archive files on disk, authenticate exact archive bytes, and return member SHA-256 readback evidence without authorizing extraction or promotion.

## Examples

Run the scenarios with the admitted Windows or Linux FullCLI.
Execution evidence is pending an admitted runtime.

**Requirements:** N/A
**Plan:** doc/08_tracking/todo/package_registry_remaining_acceptance_2026-12-02.md
**Design:** doc/05_design/infra/archived_candidate_preflight.md
**Research:** N/A

## Scenarios

### Strict retained flat ZIP inventory

#### returns exact stored payload ranges on the original handle

- Inspect a standard two-member STORE archive at exact metadata and expansion limits
   - Expected: members.len() equals `2`
   - Expected: members[0].name equals `a.bin`
   - Expected: members[1].name equals `b.sha`
   - Expected: members[0].data_offset equals `35u64`
   - Expected: members[1].data_offset equals `73u64`
   - Expected: members[0].expanded_size equals `3u64`
   - Expected: members[1].compressed_size equals `2u64`
   - Expected: members[0].crc32 equals `114623634u32`
   - Expected: members[1].crc32 equals `1142367240u32`
   - Expected: members[0].flags equals `0u16`
   - Expected: members[0].method equals `0u16`
- Accept the standard Unix regular-file mode without changing data ranges
   - Expected: unix_members[0].data_offset equals `35u64`
   - Expected: unix_members[1].data_offset equals `73u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect a standard two-member STORE archive at exact metadata and expansion limits")
val members = _inspect(_fixture(), ["a.bin", "b.sha"], _limits()).unwrap()
expect(members.len()).to_equal(2)
expect(members[0].name).to_equal("a.bin")
expect(members[1].name).to_equal("b.sha")
expect(members[0].data_offset).to_equal(35u64)
expect(members[1].data_offset).to_equal(73u64)
expect(members[0].expanded_size).to_equal(3u64)
expect(members[1].compressed_size).to_equal(2u64)
expect(members[0].crc32).to_equal(114623634u32)
expect(members[1].crc32).to_equal(1142367240u32)
expect(members[0].flags).to_equal(0u16)
expect(members[0].method).to_equal(0u16)
step("Accept the standard Unix regular-file mode without changing data ranges")
var unix = _fixture()
unix[80] = 3u8
unix[115] = 164u8
unix[116] = 129u8
unix[131] = 3u8
unix[166] = 164u8
unix[167] = 129u8
val unix_members = _inspect(unix, ["a.bin", "b.sha"], _limits()).unwrap()
expect(unix_members[0].data_offset).to_equal(35u64)
expect(unix_members[1].data_offset).to_equal(73u64)
```

</details>

#### refuses mismatched member names and insufficient metadata or expansion budgets

- Require the full exact name set and forbid aliasing in the reviewed allowlist
   - Expected: _inspect(_fixture(), ["a.bin"], _limits()).unwrap_err() equals `ZIP_RETAINED_MEMBER_COUNT`
   - Expected: _inspect(_fixture(), ["a.bin", "other.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_MEMBER_ALLOWLIST`
   - Expected: _inspect(_fixture(), ["a.bin", "A.BIN"], _limits()).unwrap_err() equals `ZIP_RETAINED_ALLOWLIST`
   - Expected: _inspect(duplicate, ["a.bin", "b.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_MEMBER_ALLOWLIST`
- Enforce each byte budget with a one-byte-short boundary
   - Expected: _inspect(_fixture(), ["a.bin", "b.sha"], metadata_limit).unwrap_err() equals `ZIP_RETAINED_METADATA_QUOTA`
   - Expected: _inspect(_fixture(), ["a.bin", "b.sha"], member_limit).unwrap_err() equals `ZIP_RETAINED_EXPANSION_QUOTA`
   - Expected: _inspect(_fixture(), ["a.bin", "b.sha"], total_limit).unwrap_err() equals `ZIP_RETAINED_EXPANSION_QUOTA`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Require the full exact name set and forbid aliasing in the reviewed allowlist")
expect(_inspect(_fixture(), ["a.bin"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_MEMBER_COUNT")
expect(_inspect(_fixture(), ["a.bin", "other.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_MEMBER_ALLOWLIST")
expect(_inspect(_fixture(), ["a.bin", "A.BIN"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_ALLOWLIST")
var duplicate = _fixture()
for i in 0..5:
    duplicate[68 + i] = duplicate[30 + i]
    duplicate[172 + i] = duplicate[121 + i]
expect(_inspect(duplicate, ["a.bin", "b.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_MEMBER_ALLOWLIST")
step("Enforce each byte budget with a one-byte-short boundary")
val metadata_limit = RetainedZipLimits(max_metadata_bytes: 193u64, max_member_bytes: 3u64, max_total_expanded_bytes: 5u64)
expect(_inspect(_fixture(), ["a.bin", "b.sha"], metadata_limit).unwrap_err()).to_equal("ZIP_RETAINED_METADATA_QUOTA")
val member_limit = RetainedZipLimits(max_metadata_bytes: 194u64, max_member_bytes: 2u64, max_total_expanded_bytes: 5u64)
expect(_inspect(_fixture(), ["a.bin", "b.sha"], member_limit).unwrap_err()).to_equal("ZIP_RETAINED_EXPANSION_QUOTA")
val total_limit = RetainedZipLimits(max_metadata_bytes: 194u64, max_member_bytes: 3u64, max_total_expanded_bytes: 4u64)
expect(_inspect(_fixture(), ["a.bin", "b.sha"], total_limit).unwrap_err()).to_equal("ZIP_RETAINED_EXPANSION_QUOTA")
```

</details>

#### refuses unsupported or inconsistent metadata instead of partial inventory

- Refuse unsupported method, flag and special entry metadata
   - Expected: _inspect(method, ["a.bin", "b.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_MEMBER_UNSUPPORTED`
   - Expected: _inspect(flag, ["a.bin", "b.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_MEMBER_UNSUPPORTED`
   - Expected: _inspect(directory, ["a.bin", "b.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_MEMBER_KIND`
- Require local and central byte agreement and complete directory accounting
   - Expected: _inspect(crc, ["a.bin", "b.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_LOCAL_MISMATCH`
   - Expected: _inspect(local_name, ["a.bin", "b.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_NAME_MISMATCH`
   - Expected: _inspect(local_order, ["a.bin", "b.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_LOCAL_ORDER`
   - Expected: _inspect(count, ["a.bin", "b.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_MEMBER_COUNT`
- Refuse unsupported ZIP64 metadata and trailing bytes
   - Expected: _inspect(zip64, ["a.bin", "b.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_ZIP64_UNSUPPORTED`
   - Expected: _inspect(trailing, ["a.bin", "b.sha"], _limits()).unwrap_err() equals `ZIP_RETAINED_EOCD_UNSUPPORTED`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Refuse unsupported method, flag and special entry metadata")
var method = _fixture()
method[85] = 8u8
expect(_inspect(method, ["a.bin", "b.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_MEMBER_UNSUPPORTED")
var flag = _fixture()
flag[83] = 8u8
expect(_inspect(flag, ["a.bin", "b.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_MEMBER_UNSUPPORTED")
var directory = _fixture()
directory[113] = 16u8
expect(_inspect(directory, ["a.bin", "b.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_MEMBER_KIND")
step("Require local and central byte agreement and complete directory accounting")
var crc = _fixture()
crc[14] = 0u8
expect(_inspect(crc, ["a.bin", "b.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_LOCAL_MISMATCH")
var local_name = _fixture()
local_name[30] = 65u8
expect(_inspect(local_name, ["a.bin", "b.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_NAME_MISMATCH")
var local_order = _fixture()
local_order[168] = 39u8
expect(_inspect(local_order, ["a.bin", "b.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_LOCAL_ORDER")
var count = _fixture()
count[187] = 1u8
expect(_inspect(count, ["a.bin", "b.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_MEMBER_COUNT")
step("Refuse unsupported ZIP64 metadata and trailing bytes")
var zip64 = _fixture()
zip64[193] = 255u8
zip64[194] = 255u8
zip64[195] = 255u8
zip64[196] = 255u8
expect(_inspect(zip64, ["a.bin", "b.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_ZIP64_UNSUPPORTED")
var trailing = _fixture()
trailing.push(0u8)
expect(_inspect(trailing, ["a.bin", "b.sha"], _limits()).unwrap_err()).to_equal("ZIP_RETAINED_EOCD_UNSUPPORTED")
```

</details>

#### verifies every stored payload across bounded reads including an empty member

- Verify a standard member larger than one chunk and a zero-length member
   - Expected: members.len() equals `2`
   - Expected: members[0].compressed_size equals `65539u64`
   - Expected: members[0].crc32 equals `2443007398u32`
   - Expected: members[1].compressed_size equals `0u64`
   - Expected: members[1].crc32 equals `0u32`
- Refuse a same-length changed payload that still passes metadata inspection
   - Expected: _verify_large(changed).unwrap_err() equals `ZIP_RETAINED_PAYLOAD_CRC`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify a standard member larger than one chunk and a zero-length member")
val members = _verify_large(_large_fixture()).unwrap()
expect(members.len()).to_equal(2)
expect(members[0].compressed_size).to_equal(65539u64)
expect(members[0].crc32).to_equal(2443007398u32)
expect(members[1].compressed_size).to_equal(0u64)
expect(members[1].crc32).to_equal(0u32)
step("Refuse a same-length changed payload that still passes metadata inspection")
var changed = _large_fixture()
changed[65571] = 1u8
expect(_verify_large(changed).unwrap_err()).to_equal("ZIP_RETAINED_PAYLOAD_CRC")
```

</details>

### Authenticated retained ZIP member readback evidence

#### binds exact approved archive bytes to each binary member digest

- Supply the independently calculated digest and byte count for the standard binary fixture
- Compare each member name, byte count and independent SHA-256 vector
   - Expected: result.len() equals `2`
   - Expected: result[0].name equals `a.bin`
   - Expected: result[0].size equals `3u64`
   - Expected: result[0].sha256 equals `30839c5ca1457fbfcc1eb092105577319fe48cb01ba11aee56736d17f2d2d406`
   - Expected: result[1].name equals `b.sha`
   - Expected: result[1].size equals `2u64`
   - Expected: result[1].sha256 equals `247a8d4ce5bdc3b3a5bbf4fbd392899c7b96d931553e2386b51e18373e33ef95`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Supply the independently calculated digest and byte count for the standard binary fixture")
val digest = "99f84d0081959e7dc537427a4921f31cfd50272788331ce93d81ca6f42a303f4"
val result = _bind(_fixture(), ["a.bin", "b.sha"], _limits(), 199u64, digest).unwrap()
step("Compare each member name, byte count and independent SHA-256 vector")
expect(result.len()).to_equal(2)
expect(result[0].name).to_equal("a.bin")
expect(result[0].size).to_equal(3u64)
expect(result[0].sha256).to_equal("30839c5ca1457fbfcc1eb092105577319fe48cb01ba11aee56736d17f2d2d406")
expect(result[1].name).to_equal("b.sha")
expect(result[1].size).to_equal(2u64)
expect(result[1].sha256).to_equal("247a8d4ce5bdc3b3a5bbf4fbd392899c7b96d931553e2386b51e18373e33ef95")
```

</details>

#### authenticates a multi-chunk member and empty member without moving the retained cursor

- Bind the standard large fixture with exact expansion budget and independently computed archive digest
- Check SHA-256 covers the complete large member and exactly zero bytes for the empty member
   - Expected: result[0].size equals `65539u64`
   - Expected: result[0].sha256 equals `d4f9bcbd9be765d114b85ab79d16c218fb5c1e03315f689603d48eed00bff97f`
   - Expected: result[1].size equals `0u64`
   - Expected: result[1].sha256 equals `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Bind the standard large fixture with exact expansion budget and independently computed archive digest")
val limits = RetainedZipLimits(max_metadata_bytes: 194u64, max_member_bytes: 65539u64, max_total_expanded_bytes: 65539u64)
val digest = "29a6c56412d3159b3d57bc64c490da8043d04b79fdf9c3200b6947fa754c9365"
val result = _bind(_large_fixture(), ["a.bin", "b.sha"], limits, 65733u64, digest).unwrap()
step("Check SHA-256 covers the complete large member and exactly zero bytes for the empty member")
expect(result[0].size).to_equal(65539u64)
expect(result[0].sha256).to_equal("d4f9bcbd9be765d114b85ab79d16c218fb5c1e03315f689603d48eed00bff97f")
expect(result[1].size).to_equal(0u64)
expect(result[1].sha256).to_equal("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
```

</details>

#### refuses absent or mismatched archive authority and inconsistent payload CRC

- Reject missing digest, different byte count and different exact member set
   - Expected: _bind(_fixture(), ["a.bin", "b.sha"], _limits(), 199u64, "").unwrap_err() equals `ZIP_RETAINED_ARCHIVE_DIGEST_REQUIRED`
   - Expected: _bind(_fixture(), ["a.bin", "b.sha"], _limits(), 198u64, digest).unwrap_err() equals `ZIP_RETAINED_ARCHIVE_SIZE`
   - Expected: _bind(_fixture(), ["a.bin", "other.sha"], _limits(), 199u64, digest).unwrap_err() equals `ZIP_RETAINED_MEMBER_ALLOWLIST`
- Reject a different valid archive digest even though all payload CRCs pass
   - Expected: _bind(_fixture(), ["a.bin", "b.sha"], _limits(), 199u64, wrong).unwrap_err() equals `ZIP_RETAINED_ARCHIVE_DIGEST`
- Reject a modified payload even if its exact archive SHA-256 was supplied
   - Expected: _bind(changed, ["a.bin", "b.sha"], limits, 65733u64, changed_digest).unwrap_err() equals `ZIP_RETAINED_PAYLOAD_CRC`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject missing digest, different byte count and different exact member set")
val digest = "99f84d0081959e7dc537427a4921f31cfd50272788331ce93d81ca6f42a303f4"
expect(_bind(_fixture(), ["a.bin", "b.sha"], _limits(), 199u64, "").unwrap_err()).to_equal("ZIP_RETAINED_ARCHIVE_DIGEST_REQUIRED")
expect(_bind(_fixture(), ["a.bin", "b.sha"], _limits(), 198u64, digest).unwrap_err()).to_equal("ZIP_RETAINED_ARCHIVE_SIZE")
expect(_bind(_fixture(), ["a.bin", "other.sha"], _limits(), 199u64, digest).unwrap_err()).to_equal("ZIP_RETAINED_MEMBER_ALLOWLIST")
step("Reject a different valid archive digest even though all payload CRCs pass")
val wrong = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
expect(_bind(_fixture(), ["a.bin", "b.sha"], _limits(), 199u64, wrong).unwrap_err()).to_equal("ZIP_RETAINED_ARCHIVE_DIGEST")
step("Reject a modified payload even if its exact archive SHA-256 was supplied")
val limits = RetainedZipLimits(max_metadata_bytes: 194u64, max_member_bytes: 65539u64, max_total_expanded_bytes: 65539u64)
var changed = _large_fixture()
changed[65571] = 1u8
val changed_digest = "f53e1586d4b19aec0873deafcff7b9af5916ce89de08e9598601f9d67bbff96a"
expect(_bind(changed, ["a.bin", "b.sha"], limits, 65733u64, changed_digest).unwrap_err()).to_equal("ZIP_RETAINED_PAYLOAD_CRC")
```

</details>

### Private staging member readback

#### checks exact retained member content without moving its cursor

- Bind the standard archive to its independent SHA-256
- Read back the separate physical member with exact digest
   - Expected: _readback(bytes, receipts[0]).unwrap() is true
- Refuse incomplete readback
   - Expected: _readback([bytes[0]], receipts[0]).unwrap_err() equals `ZIP_RETAINED_MEMBER_READBACK_SIZE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Bind the standard archive to its independent SHA-256")
val receipts = _bind(_fixture(), ["a.bin", "b.sha"], _limits(), 199u64, "99f84d0081959e7dc537427a4921f31cfd50272788331ce93d81ca6f42a303f4").unwrap()
step("Read back the separate physical member with exact digest")
val bytes = [_fixture()[35], _fixture()[36], _fixture()[37]]
expect(_readback(bytes, receipts[0]).unwrap()).to_equal(true)
step("Refuse incomplete readback")
expect(_readback([bytes[0]], receipts[0]).unwrap_err()).to_equal("ZIP_RETAINED_MEMBER_READBACK_SIZE")
```

</details>

### Approved flat staging member batch readback

#### verifies all approved physical files and refuses a missing or changed member

- Bind the independently hashed archive and prepare its two binary staged files
   - Expected: first.write([bytes[35], bytes[36], bytes[37]]).unwrap() is true
   - Expected: first.close() is true
- Reject an incomplete batch before accepting the full inventory
   - Expected: verify_retained_zip_stage_members(root, receipts).is_err() is true
   - Expected: second.write([bytes[73], bytes[74]]).unwrap() is true
   - Expected: second.close() is true
   - Expected: verify_retained_zip_stage_members(root, receipts).unwrap() is true
- Reject duplicate receipt identities and same-length changed bytes
   - Expected: verify_retained_zip_stage_members(root, [receipts[0], receipts[0]]).unwrap_err() equals `ZIP_RETAINED_STAGE_MEMBER_IDENTITY`
   - Expected: file_remove(root + "/b.sha") is true
   - Expected: changed.write([0u8, 0u8]).unwrap() is true
   - Expected: changed.close() is true
   - Expected: verify_retained_zip_stage_members(root, receipts).unwrap_err() equals `ZIP_RETAINED_MEMBER_READBACK_DIGEST`
- Release and remove only the private test fixture
   - Expected: file_remove(root + "/a.bin") is true
   - Expected: file_remove(root + "/b.sha") is true
   - Expected: dir_remove(root, false) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Bind the independently hashed archive and prepare its two binary staged files")
val receipts = _bind(_fixture(), ["a.bin", "b.sha"], _limits(), 199u64, "99f84d0081959e7dc537427a4921f31cfd50272788331ce93d81ca6f42a303f4").unwrap()
val root = secure_temp_dir(".", "retained-stage-readback-").unwrap()
val bytes = _fixture()
var first = retained_file_open(root + "/a.bin", 3u64, true).unwrap()
expect(first.write([bytes[35], bytes[36], bytes[37]]).unwrap()).to_equal(true)
expect(first.close()).to_equal(true)
step("Reject an incomplete batch before accepting the full inventory")
expect(verify_retained_zip_stage_members(root, receipts).is_err()).to_equal(true)
var second = retained_file_open(root + "/b.sha", 2u64, true).unwrap()
expect(second.write([bytes[73], bytes[74]]).unwrap()).to_equal(true)
expect(second.close()).to_equal(true)
expect(verify_retained_zip_stage_members(root, receipts).unwrap()).to_equal(true)
step("Reject duplicate receipt identities and same-length changed bytes")
expect(verify_retained_zip_stage_members(root, [receipts[0], receipts[0]]).unwrap_err()).to_equal("ZIP_RETAINED_STAGE_MEMBER_IDENTITY")
expect(file_remove(root + "/b.sha")).to_equal(true)
var changed = retained_file_open(root + "/b.sha", 2u64, true).unwrap()
expect(changed.write([0u8, 0u8]).unwrap()).to_equal(true)
expect(changed.close()).to_equal(true)
expect(verify_retained_zip_stage_members(root, receipts).unwrap_err()).to_equal("ZIP_RETAINED_MEMBER_READBACK_DIGEST")
step("Release and remove only the private test fixture")
expect(file_remove(root + "/a.bin")).to_equal(true)
expect(file_remove(root + "/b.sha")).to_equal(true)
expect(dir_remove(root, false)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/08_tracking/todo/package_registry_remaining_acceptance_2026-12-02.md`
- **Design:** `doc/05_design/infra/archived_candidate_preflight.md`


</details>
