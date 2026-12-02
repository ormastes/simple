# archive_stream_spec

> The fixture verifies the same packed bytes through buffered and incremental integrity readers. No registry authority or filesystem activation is implied.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# archive_stream_spec

The fixture verifies the same packed bytes through buffered and incremental integrity readers. No registry authority or filesystem activation is implied.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/package_stream_integrity_v1.md |
| Research | N/A |
| Source | `test/01_unit/app/pkg/archive_stream_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The fixture verifies the same packed bytes through buffered and incremental
integrity readers. No registry authority or filesystem activation is implied.

## Examples

Run the focused scenario file with an admitted FullCLI and `--mode=interpreter --assert-ran`.

**Requirements:** N/A
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/package_stream_integrity_v1.md
**Research:** N/A

## Scenarios

### bounded gzip to USTAR composition

#### preserves binary payload under one-byte compressed splits and completes only at EOF

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val tar = ustar_write([UstarFile(path: "lib/binary", mode: 420,
    data: [0u8,255u8,128u8,1u8])], 4096).unwrap()
expect(_consume_archive(gzip_compress(tar)).unwrap()).to_equal([0u8,255u8,128u8,1u8])
```

</details>

#### refuses a valid gzip whose tar terminator is corrupt after provisional events

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var tar = ustar_write([UstarFile(path: "lib/binary", mode: 420,
    data: [0u8,255u8,128u8,1u8])], 4096).unwrap()
tar[1536] = 1u8
expect(_consume_archive(gzip_compress(tar)).is_err()).to_be(true)
```

</details>

#### enforces accepted compressed bytes and preserves the first terminal failure

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val limits = PackageArchiveLimits(compressed_bytes: 18, expanded_bytes: 1024, files: 0)
var stream = PackageArchiveStream.create(limits, 0).unwrap()
var oversized: [u8] = []
for index in 0..19: oversized.push(0u8)
expect(stream.feed(oversized).unwrap_err()).to_equal(PackageArchiveStreamError.CompressedLimit)
expect(stream.feed([]).unwrap_err()).to_equal(PackageArchiveStreamError.CompressedLimit)
expect(stream.finish_input().unwrap_err()).to_equal(PackageArchiveStreamError.CompressedLimit)
expect(stream.pull().unwrap_err()).to_equal(PackageArchiveStreamError.CompressedLimit)
```

</details>

### streamed package descriptor canonical bytes

#### accepts the exact descriptor with and without the packer's terminal LF

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(_stream_descriptor_with_suffix("").is_ok()).to_be(true)
expect(_stream_descriptor_with_suffix("\n").is_ok()).to_be(true)
```

</details>

#### refuses any additional descriptor whitespace

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for suffix in ["\n\n", "\r\n", " "]:
    expect(_stream_descriptor_with_suffix(suffix).is_err()).to_be(true)
```

</details>

### canonical package writers and compatible bounded v1 readers

#### validates a packed archive with sorted regular payload in both readers

- Pack reverse-ordered input using the production encoder
- Verify its exact digest and integrity with the buffered reader
   - Expected: _verify_buffered_member_layout(wire).is_ok() is true
- Verify the same compressed bytes through the incremental reader
   - Expected: _verify_streamed_member_layout(wire).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pack reverse-ordered input using the production encoder")
val wire = encode_package_archive(_member_layout_input(), _member_layout_limits()).unwrap()
step("Verify its exact digest and integrity with the buffered reader")
expect(_verify_buffered_member_layout(wire).is_ok()).to_equal(true)
step("Verify the same compressed bytes through the incremental reader")
expect(_verify_streamed_member_layout(wire).is_ok()).to_equal(true)
```

</details>

#### reads established v1 noncanonical payload order consistently

- Encode regular USTAR members in reverse payload order with the original integrity table
- Verify the historical layout without weakening exact payload hashes
   - Expected: _verify_buffered_member_layout(wire).is_ok() is true
   - Expected: _verify_streamed_member_layout(wire).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val files = package_members_with_integrity(_member_layout_input()).unwrap()
step("Encode regular USTAR members in reverse payload order with the original integrity table")
val wire = gzip_compress(ustar_write([files[0], files[1], files[3], files[2]], 8192).unwrap())
step("Verify the historical layout without weakening exact payload hashes")
expect(_verify_buffered_member_layout(wire).is_ok()).to_equal(true)
expect(_verify_streamed_member_layout(wire).is_ok()).to_equal(true)
```

</details>

#### reads historical descriptor permissions while requiring canonical mode for new writes

- Encode an established v1 descriptor with a historical regular-file permission mode
- Verify historical bytes in both readers
   - Expected: _verify_buffered_member_layout(wire).is_ok() is true
   - Expected: _verify_streamed_member_layout(wire).is_ok() is true
- Refuse to create new archives with that descriptor mode


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val files = package_members_with_integrity(_member_layout_input()).unwrap()
step("Encode an established v1 descriptor with a historical regular-file permission mode")
val other = UstarFile(path: files[0].path, mode: 493, data: files[0].data)
val wire = gzip_compress(ustar_write([other, files[1], files[2], files[3]], 8192).unwrap())
step("Verify historical bytes in both readers")
expect(_verify_buffered_member_layout(wire).is_ok()).to_equal(true)
expect(_verify_streamed_member_layout(wire).is_ok()).to_equal(true)
step("Refuse to create new archives with that descriptor mode")
expect(encode_package_archive([other, files[2], files[3]], _member_layout_limits()).unwrap_err()).to_contain("mode 0644")
var writer = PackageStoredArchiveWriterV1.create(_member_layout_limits()).unwrap()
writer.start().unwrap()
expect(writer.begin_entry(UstarEntryHeader(path: other.path, mode: other.mode,
    size: other.data.len())).unwrap_err()).to_contain("mode 0644")
```

</details>

#### reads historical ordinary metadata payload but reserves metadata for new packing

- Construct the historical regular-file archive with the exact ordinary payload hash
- Confirm that both readers preserve established v1 compatibility
   - Expected: _verify_buffered_member_layout(wire).is_ok() is true
   - Expected: _verify_streamed_member_layout(wire).is_ok() is true
- Request a package whose ordinary payload occupies the reserved metadata namespace


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val input = _member_layout_input()
val notes = UstarFile(path: "metadata/notes.txt", mode: 420, data: [1u8])
step("Construct the historical regular-file archive with the exact ordinary payload hash")
val entries = SdnValue.Dict({"metadata/notes.txt": SdnValue.String(package_bytes_sha256(notes.data).unwrap())})
val table = SdnValue.Dict({"schema": SdnValue.String(INTEGRITY_SCHEMA), "files": entries})
val integrity = UstarFile(path: "metadata/integrity.sdn", mode: 420,
    data: text_to_bytes_linear(sdn_encode_canonical(table)))
val wire = gzip_compress(ustar_write([input[0], integrity, notes], 8192).unwrap())
step("Confirm that both readers preserve established v1 compatibility")
expect(_verify_buffered_member_layout(wire).is_ok()).to_equal(true)
expect(_verify_streamed_member_layout(wire).is_ok()).to_equal(true)
step("Request a package whose ordinary payload occupies the reserved metadata namespace")
expect(encode_package_archive([input[0], notes], _member_layout_limits()).unwrap_err()).to_contain("reserved metadata directory")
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

- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/package_stream_integrity_v1.md`


</details>
