# archive_local_pax_framing_spec

> An explicit local PAX reader binds bounded metadata to its immediate regular member. Strict USTAR and canonical package admission remain unchanged.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# archive_local_pax_framing_spec

An explicit local PAX reader binds bounded metadata to its immediate regular member. Strict USTAR and canonical package admission remain unchanged.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/package_stream_integrity_v1.md |
| Research | N/A |
| Source | `test/01_unit/app/pkg/archive_local_pax_framing_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

An explicit local PAX reader binds bounded metadata to its immediate regular
member. Strict USTAR and canonical package admission remain unchanged.

## Examples

Run this focused fixture with an admitted FullCLI using
`--mode=interpreter --assert-ran`.

**Requirements:** N/A
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/package_stream_integrity_v1.md
**Research:** N/A

## Scenarios

### Bounded local PAX archive framing

#### applies the typed local record to exactly one following regular member

- Select the explicit local metadata profile and feed the archive one byte at a time
- Complete the stream and observe only the two selected regular files
   - Expected: reader.files equals `2`
   - Expected: paths equals `["bin/simple", "share/next"]`
   - Expected: sizes equals `[4, 0]`
   - Expected: payload equals `[0u8, 255u8, 128u8, 1u8]`
   - Expected: ends equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Select the explicit local metadata profile and feed the archive one byte at a time")
val wire = _fixture()
var reader = UstarStreamReader.create_with_local_pax(3584, 2, 4, 1, 28).unwrap()
var paths: [text] = []
var sizes: [i64] = []
var payload: [u8] = []
var ends = 0
for byte in wire:
    val events = reader.feed([byte]).unwrap()
    for event in events:
        match event:
            case UstarStreamEvent.Start(header):
                paths.push(header.path)
                sizes.push(header.size)
            case UstarStreamEvent.Data(data):
                for member_byte in data: payload.push(member_byte)
            case UstarStreamEvent.End: ends = ends + 1
step("Complete the stream and observe only the two selected regular files")
expect(reader.finish().is_ok()).to_be(true)
expect(reader.files).to_equal(2)
expect(paths).to_equal(["bin/simple", "share/next"])
expect(sizes).to_equal([4, 0])
expect(payload).to_equal([0u8, 255u8, 128u8, 1u8])
expect(ends).to_equal(2)
```

</details>

#### preserves the default strict profile and separately enforces metadata and member budgets

- Submit the same valid metadata block to the canonical USTAR reader
- Require an explicit metadata budget sufficient for the declared metadata record
- Require the resolved member size to fit its own independent budget


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Submit the same valid metadata block to the canonical USTAR reader")
var strict = UstarStreamReader.create(3584, 2, 4, 1024).unwrap()
expect(strict.feed(_metadata_block()).is_err()).to_be(true)
step("Require an explicit metadata budget sufficient for the declared metadata record")
var bounded = UstarStreamReader.create_with_local_pax(3584, 2, 4, 1024, 27).unwrap()
expect(bounded.feed(_metadata_block()).is_err()).to_be(true)
step("Require the resolved member size to fit its own independent budget")
var tiny = UstarStreamReader.create_with_local_pax(3584, 2, 3, 1024, 28).unwrap()
expect(tiny.feed(_metadata_block()).is_err()).to_be(true)
```

</details>

#### does not emit metadata as a file or accept a local record without a following member

- Feed a valid complete local metadata envelope without any regular header
   - Expected: reader.feed(_metadata_block()).unwrap().len() equals `0`
   - Expected: reader.files equals `0`
- Request completion with no following member and require refusal


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Feed a valid complete local metadata envelope without any regular header")
var reader = UstarStreamReader.create_with_local_pax(3584, 2, 4, 1024, 28).unwrap()
expect(reader.feed(_metadata_block()).unwrap().len()).to_equal(0)
expect(reader.files).to_equal(0)
step("Request completion with no following member and require refusal")
expect(reader.finish().is_err()).to_be(true)
expect(reader.feed([]).is_err()).to_be(true)
```

</details>

#### refuses consecutive local envelopes and duplicate resolved member names

- A completed local envelope must be followed by a regular header
   - Expected: pending.feed(_metadata_block()).unwrap().len() equals `0`
- Require regular member names to remain unique after applying local metadata


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A completed local envelope must be followed by a regular header")
var pending = UstarStreamReader.create_with_local_pax(4096, 2, 4, 1024, 28).unwrap()
expect(pending.feed(_metadata_block()).unwrap().len()).to_equal(0)
expect(pending.feed(_metadata_block()).is_err()).to_be(true)
step("Require regular member names to remain unique after applying local metadata")
var duplicate = UstarStreamReader.create_with_local_pax(3584, 2, 4, 3584, 28).unwrap()
expect(duplicate.feed(_fixture("bin/simple")).is_err()).to_be(true)
expect(duplicate.finish().is_err()).to_be(true)
```

</details>

#### exposes resolved regular-member events through the explicit package archive codec composition

- Compress the independently checked local PAX fixture and select structural inspection
   - Expected: receipt.expanded_bytes equals `3584`
   - Expected: receipt.files equals `2`
- Observe both resolved files and a completed expanded-byte receipt
   - Expected: paths equals `["bin/simple", "share/next"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compress the independently checked local PAX fixture and select structural inspection")
val wire = gzip_compress(_fixture())
val limits = PackageArchiveLimits(compressed_bytes: 8192, expanded_bytes: 3584, files: 2)
var stream = PackageArchiveStream.create_with_local_pax(limits, 4, 28).unwrap()
expect(stream.feed(wire).is_ok()).to_be(true)
expect(stream.finish_input().is_ok()).to_be(true)
var paths: [text] = []
var finished = false
for index in 0..16:
    match stream.pull().unwrap():
        case PackageArchiveStreamStep.Events(events):
            for event in events:
                match event:
                    case UstarStreamEvent.Start(header): paths.push(header.path)
                    case UstarStreamEvent.Data(_): ()
                    case UstarStreamEvent.End: ()
        case PackageArchiveStreamStep.Finished(receipt):
            expect(receipt.expanded_bytes).to_equal(3584)
            expect(receipt.files).to_equal(2)
            finished = true
            break
        case PackageArchiveStreamStep.NeedInput: break
step("Observe both resolved files and a completed expanded-byte receipt")
expect(paths).to_equal(["bin/simple", "share/next"])
expect(finished).to_be(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/package_stream_integrity_v1.md`


</details>
