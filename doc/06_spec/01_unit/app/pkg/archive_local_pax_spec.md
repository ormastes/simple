# archive_local_pax_spec

> Inspect a narrow local PAX profile for regular-member metadata. The production canonical USTAR reader is unchanged; this inspection never stages a file.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# archive_local_pax_spec

Inspect a narrow local PAX profile for regular-member metadata. The production canonical USTAR reader is unchanged; this inspection never stages a file.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/package_stream_integrity_v1.md |
| Research | N/A |
| Source | `test/01_unit/app/pkg/archive_local_pax_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Inspect a narrow local PAX profile for regular-member metadata. The production
canonical USTAR reader is unchanged; this inspection never stages a file.

**Requirements:** N/A
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/package_stream_integrity_v1.md
**Research:** N/A

## Scenarios

### Bounded local PAX metadata inspection

#### decodes a path and payload-size record within exact budgets

- Inspect independent POSIX length-prefixed ASCII records
   - Expected: metadata.path equals `Some("share/simple/long-name")`
   - Expected: metadata.size equals `Some(123)`
- Enforce metadata and eventual payload byte budgets independently


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect independent POSIX length-prefixed ASCII records")
val wire = _wire("31 path=share/simple/long-name\n12 size=123\n")
val metadata = pax_local_metadata_v1(wire, 43, 123).unwrap()
expect(metadata.path).to_equal(Some("share/simple/long-name"))
expect(metadata.size).to_equal(Some(123))
step("Enforce metadata and eventual payload byte budgets independently")
expect(pax_local_metadata_v1(wire, 42, 123).is_err()).to_be(true)
expect(pax_local_metadata_v1(wire, 43, 122).is_err()).to_be(true)
```

</details>

#### preserves absent fields and represents a zero-length regular member

- Inspect only a size field, leaving the path unspecified
   - Expected: metadata.path equals `None`
   - Expected: metadata.size equals `Some(0)`
- Inspect a path-only field without fabricating a size
   - Expected: named.path equals `Some("bin/simple")`
   - Expected: named.size equals `None`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect only a size field, leaving the path unspecified")
val metadata = pax_local_metadata_v1(_wire("9 size=0\n"), 9, 0).unwrap()
expect(metadata.path).to_equal(None)
expect(metadata.size).to_equal(Some(0))
step("Inspect a path-only field without fabricating a size")
val named = pax_local_metadata_v1(_wire("19 path=bin/simple\n"), 19, 0).unwrap()
expect(named.path).to_equal(Some("bin/simple"))
expect(named.size).to_equal(None)
```

</details>

#### refuses ambiguous or incomplete metadata records before returning a plan

- Refuse duplicate size fields and a noncanonical decimal
- Refuse an incomplete record and unsupported keys
- Refuse empty metadata and invalid inspection budget


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Refuse duplicate size fields and a noncanonical decimal")
expect(pax_local_metadata_v1(_wire("9 size=0\n9 size=0\n"), 64, 123).is_err()).to_be(true)
expect(pax_local_metadata_v1(_wire("13 size=0001\n"), 64, 123).is_err()).to_be(true)
step("Refuse an incomplete record and unsupported keys")
expect(pax_local_metadata_v1(_wire("12 size=123"), 64, 123).is_err()).to_be(true)
expect(pax_local_metadata_v1(_wire("12 time=123\n"), 64, 123).is_err()).to_be(true)
step("Refuse empty metadata and invalid inspection budget")
expect(pax_local_metadata_v1([], 64, 123).is_err()).to_be(true)
expect(pax_local_metadata_v1(_wire("9 size=0\n"), 4097, 123).is_err()).to_be(true)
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
