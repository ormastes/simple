# package_native_macos_retained_read_spec

> The fixture creates a private package payload with binary content, a nested directory and real symlinks. It opens one file through the production retained root-relative reader and verifies sequential/positional bytes, stable metadata and owner closure. It then checks actual input mutation and unsafe leaf refusal.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# package_native_macos_retained_read_spec

The fixture creates a private package payload with binary content, a nested directory and real symlinks. It opens one file through the production retained root-relative reader and verifies sequential/positional bytes, stable metadata and owner closure. It then checks actual input mutation and unsafe leaf refusal.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/05_design/infra/simple_registry_package_distribution.md |
| Plan | doc/03_plan/sys_test/package_native_macos_retained_read.md |
| Design | doc/05_design/infra/simple_registry_package_distribution.md |
| Research | N/A |
| Source | `test/03_system/app/pkg/feature/fixtures/package_native_macos_retained_read_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The fixture creates a private package payload with binary content, a nested
directory and real symlinks. It opens one file through the production retained
root-relative reader and verifies sequential/positional bytes, stable metadata
and owner closure. It then checks actual input mutation and unsafe leaf refusal.

## Examples

Run the exact fixture on the native macOS FullCLI with the new provider;
the fixture needs no downloads or external archives. Missing native authority
is an error, not a skipped or successful test.

**Requirements:** doc/05_design/infra/simple_registry_package_distribution.md
**Plan:** doc/03_plan/sys_test/package_native_macos_retained_read.md
**Design:** doc/05_design/infra/simple_registry_package_distribution.md
**Research:** N/A

## Scenarios

### PACK-02 PACK-04: native Darwin retained payload reader

#### reads bounded binary bytes on the original descriptor and closes it exactly once

- Create actual private binary package input
- Open nested input under the trusted root without following links
- Read positional bytes and confirm sequential reads still start at the beginning
- Close the retained owner and refuse any further access
   - Expected: size equals `7u64`
   - Expected: middle equals `Ok([1u8, 2u8, 3u8])`
   - Expected: prefix equals `Ok([0u8, 255u8, 128u8])`
   - Expected: tail equals `Ok([1u8, 2u8, 3u8, 4u8])`
   - Expected: valid equals `Ok(true)`
   - Expected: closed is true
   - Expected: closed_twice is false
   - Expected: after_close.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create actual private binary package input")
val root = match darwin_payload_fixture():
    case Ok(value): value
    case Err(reason):
        fail(reason)
        return
step("Open nested input under the trusted root without following links")
var owner = match retained_file_open_under_root_v1(root, "nested/data", 7u64):
    case Ok(value): value
    case Err(reason):
        fail(reason)
        return
step("Read positional bytes and confirm sequential reads still start at the beginning")
val middle = retained_file_read_exact_at(owner, 3u64, 3)
val prefix = owner.read(3)
val tail = owner.read(4)
val valid = retained_file_identity_unchanged(owner)
val size = owner.size
step("Close the retained owner and refuse any further access")
val closed = owner.close()
val closed_twice = owner.close()
val after_close = owner.read(1)
expect(size).to_equal(7u64)
expect(middle).to_equal(Ok([1u8, 2u8, 3u8]))
expect(prefix).to_equal(Ok([0u8, 255u8, 128u8]))
expect(tail).to_equal(Ok([1u8, 2u8, 3u8, 4u8]))
expect(valid).to_equal(Ok(true))
expect(closed).to_equal(true)
expect(closed_twice).to_equal(false)
expect(after_close.is_err()).to_equal(true)
```

</details>

#### refuses traversal, real symlinks, directories, quota excess and changed retained bytes

- Create private binary fixture and real symlinks to its directory and file
- Refuse every unsafe or oversized input without retaining an opened owner
- Mutate the same retained file through a separate writer and require identity refusal
   - Expected: appended is true
   - Expected: changed.is_err() is true
   - Expected: refused_read.is_err() is true
   - Expected: closed is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 49 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create private binary fixture and real symlinks to its directory and file")
val root = match darwin_payload_fixture():
    case Ok(value): value
    case Err(reason):
        fail(reason)
        return
if not snapshot_symlink_create_nofollow_v1(root, root + "/alias", "nested", 2):
    fail("Cannot create physical directory symlink")
    return
if not snapshot_symlink_create_nofollow_v1(root, root + "/leaf", "nested/data", 1):
    fail("Cannot create physical file symlink")
    return
step("Refuse every unsafe or oversized input without retaining an opened owner")
for relative in ["../outside", "/absolute", "nested/../data", "nested", "nested//data", "nested/missing", "alias/data", "leaf"]:
    match retained_file_open_under_root_v1(root, relative, 7u64):
        case Ok(owner):
            var unexpected = owner
            val released = unexpected.close()
            fail("Unexpected retained input: " + relative)
            return
        case Err(_): ()
match retained_file_open_under_root_v1(root + "/alias/", "data", 7u64):
    case Ok(owner):
        var unexpected = owner
        val released = unexpected.close()
        fail("Root symlink with terminal separator was followed")
        return
    case Err(_): ()
match retained_file_open_under_root_v1(root, "nested/data", 6u64):
    case Ok(owner):
        var unexpected = owner
        val released = unexpected.close()
        fail("Oversized file was admitted")
        return
    case Err(_): ()
step("Mutate the same retained file through a separate writer and require identity refusal")
var owner = match retained_file_open_under_root_v1(root, "nested/data", 8u64):
    case Ok(value): value
    case Err(reason):
        fail(reason)
        return
val appended = file_append(root + "/nested/data", "x")
val changed = retained_file_identity_unchanged(owner)
val refused_read = retained_file_read_exact_at(owner, 0u64, 1)
val closed = owner.close()
expect(appended).to_equal(true)
expect(changed.is_err()).to_equal(true)
expect(refused_read.is_err()).to_equal(true)
expect(closed).to_equal(true)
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


## Related Documentation

- **Requirements:** `doc/05_design/infra/simple_registry_package_distribution.md`
- **Plan:** `doc/03_plan/sys_test/package_native_macos_retained_read.md`
- **Design:** `doc/05_design/infra/simple_registry_package_distribution.md`


</details>
