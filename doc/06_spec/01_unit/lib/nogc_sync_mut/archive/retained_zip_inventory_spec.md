# retained_zip_inventory_spec

> Read bounded metadata through a single retained handle. STORE payload ranges are inventoried only after exact central and local coverage. The scenarios exercise archive files on disk and do not authorize extraction or promotion.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# retained_zip_inventory_spec

Read bounded metadata through a single retained handle. STORE payload ranges are inventoried only after exact central and local coverage. The scenarios exercise archive files on disk and do not authorize extraction or promotion.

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
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Read bounded metadata through a single retained handle. STORE payload ranges
are inventoried only after exact central and local coverage. The scenarios
exercise archive files on disk and do not authorize extraction or promotion.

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

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/08_tracking/todo/package_registry_remaining_acceptance_2026-12-02.md`
- **Design:** `doc/05_design/infra/archived_candidate_preflight.md`


</details>
