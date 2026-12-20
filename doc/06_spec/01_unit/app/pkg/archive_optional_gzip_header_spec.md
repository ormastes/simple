# archive_optional_gzip_header_spec

> Canonical package streams remain strict. An explicitly selected bounded interoperability reader accepts optional metadata, never destination paths.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# archive_optional_gzip_header_spec

Canonical package streams remain strict. An explicitly selected bounded interoperability reader accepts optional metadata, never destination paths.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/package_stream_integrity_v1.md |
| Research | N/A |
| Source | `test/01_unit/app/pkg/archive_optional_gzip_header_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Canonical package streams remain strict. An explicitly selected bounded
interoperability reader accepts optional metadata, never destination paths.

## Examples

Run this acceptance spec with an admitted FullCLI and
`--mode=interpreter --assert-ran`. The result is structural, not registry admission.

**Requirements:** N/A
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/package_stream_integrity_v1.md
**Research:** N/A

## Scenarios

### Explicit bounded gzip header interoperability

#### admits every optional header field at the exact cap while keeping canonical defaults strict

- Read an independent gzip member with all optional fields, one input byte at a time
   - Expected: _decode_optional(_optional_header_wire(), 23).unwrap() equals `[97u8,98u8,99u8]`
- Use the unchanged canonical decoder instead of selecting interoperability
   - Expected: strict.pull(1).unwrap_err() equals `GzipStreamErrorV1.UnsupportedProfile`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read an independent gzip member with all optional fields, one input byte at a time")
expect(_decode_optional(_optional_header_wire(), 23).unwrap()).to_equal([97u8,98u8,99u8])
step("Use the unchanged canonical decoder instead of selecting interoperability")
var strict = GzipPackageStreamV1.create(3).unwrap()
strict.feed(_optional_header_wire()).unwrap()
expect(strict.pull(1).unwrap_err()).to_equal(GzipStreamErrorV1.UnsupportedProfile)
```

</details>

#### enforces the header budget and refuses malformed or incomplete metadata

- Set the header budget one byte below the independent member header
   - Expected: _decode_optional(_optional_header_wire(), 22).unwrap_err() equals `GzipStreamErrorV1.HeaderLimit`
- Corrupt the independent header checksum without changing the payload or footer
   - Expected: _decode_optional(wrong_crc, 23).unwrap_err() equals `GzipStreamErrorV1.MalformedHeader`
- End input inside an optional extra field
   - Expected: _decode_optional(incomplete, 23).unwrap_err() equals `GzipStreamErrorV1.Truncated`
- Refuse an unterminated optional filename at the exact header budget
   - Expected: _decode_optional(name, 13).unwrap_err() equals `GzipStreamErrorV1.HeaderLimit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Set the header budget one byte below the independent member header")
expect(_decode_optional(_optional_header_wire(), 22).unwrap_err()).to_equal(GzipStreamErrorV1.HeaderLimit)
step("Corrupt the independent header checksum without changing the payload or footer")
var wrong_crc = _optional_header_wire()
wrong_crc[21] = 0u8
expect(_decode_optional(wrong_crc, 23).unwrap_err()).to_equal(GzipStreamErrorV1.MalformedHeader)
step("End input inside an optional extra field")
val incomplete = [31u8,139u8,8u8,4u8,0u8,0u8,0u8,0u8,0u8,3u8,5u8,0u8,65u8]
expect(_decode_optional(incomplete, 23).unwrap_err()).to_equal(GzipStreamErrorV1.Truncated)
step("Refuse an unterminated optional filename at the exact header budget")
val name = [31u8,139u8,8u8,8u8,0u8,0u8,0u8,0u8,0u8,3u8,65u8,66u8,67u8]
expect(_decode_optional(name, 13).unwrap_err()).to_equal(GzipStreamErrorV1.HeaderLimit)
```

</details>

#### uses only USTAR member names and retains exact archive bytes and EOF receipt

- Select a bounded structural compatibility reader for gzip with a path-like original filename
- Inspect actual USTAR member events; the gzip filename must not become a destination
   - Expected: receipt.compressed_bytes equals `wire.len()`
   - Expected: receipt.files equals `1`
   - Expected: paths equals `["lib/payload"]`
   - Expected: payload equals `[0u8,255u8]`
   - Expected: ends equals `1`
- Verify the canonical structural reader still refuses the same compatibility-profile bytes
   - Expected: strict.pull().unwrap_err() equals `PackageArchiveStreamError.Gzip(GzipStreamErrorV1.UnsupportedProfile)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val limits = PackageArchiveLimits(compressed_bytes: 8192, expanded_bytes: 4096, files: 1)
val wire = _gzip_named_tar()
step("Select a bounded structural compatibility reader for gzip with a path-like original filename")
var archive = PackageArchiveStream.create_with_optional_headers(limits, 1024, 15).unwrap()
archive.feed(wire).unwrap()
archive.finish_input().unwrap()
var paths: [text] = []
var payload: [u8] = []
var finished = false
var ends = 0
step("Inspect actual USTAR member events; the gzip filename must not become a destination")
while not finished:
    match archive.pull().unwrap():
        case PackageArchiveStreamStep.NeedInput: panic("Reader requested more input after EOF")
        case PackageArchiveStreamStep.Events(events):
            for event in events:
                match event:
                    case UstarStreamEvent.Start(header): paths.push(header.path)
                    case UstarStreamEvent.Data(bytes):
                        for byte in bytes: payload.push(byte)
                    case UstarStreamEvent.End: ends = ends + 1
        case PackageArchiveStreamStep.Finished(receipt):
            expect(receipt.compressed_bytes).to_equal(wire.len())
            expect(receipt.files).to_equal(1)
            finished = true
expect(paths).to_equal(["lib/payload"])
expect(payload).to_equal([0u8,255u8])
expect(ends).to_equal(1)
step("Verify the canonical structural reader still refuses the same compatibility-profile bytes")
var strict = PackageArchiveStream.create(limits, 1024).unwrap()
strict.feed(wire).unwrap()
expect(strict.pull().unwrap_err()).to_equal(PackageArchiveStreamError.Gzip(GzipStreamErrorV1.UnsupportedProfile))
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


## Related Documentation

- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/package_stream_integrity_v1.md`


</details>
