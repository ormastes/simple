# platform_archive_selection_spec

> The matrix uses explicit simulated host evidence. A separate scenario reads the real native provider; its result qualifies only the runner on which it executes. Neither case establishes product availability, relocation, or release admission.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# platform_archive_selection_spec

The matrix uses explicit simulated host evidence. A separate scenario reads the real native provider; its result qualifies only the runner on which it executes. Neither case establishes product availability, relocation, or release admission.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/05_design/infra/simple_registry_package_distribution.md |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/simple_registry_package_distribution.md |
| Research | N/A |
| Source | `test/01_unit/app/pkg/platform_archive_selection_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The matrix uses explicit simulated host evidence. A separate scenario reads the
real native provider; its result qualifies only the runner on which it executes.
Neither case establishes product availability, relocation, or release admission.

## Examples

An MSVC host must select the MSVC artifact rather than the GNU alternative from
the same release record. Linux GNU also requires compatible libc evidence.

**Requirements:** doc/05_design/infra/simple_registry_package_distribution.md
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/simple_registry_package_distribution.md
**Research:** N/A

## Scenarios

### REL-01: Package host variant selection

#### keeps OS, architecture and Windows ABI variants distinct in one release

- Declare the Windows, Linux GNU, macOS and FreeBSD variants with independent archive digests
- Select each variant using its own simulated host evidence
   - Expected: picked.artifact.variant.host equals `triples[index]`
   - Expected: picked.artifact.sha256 equals `digits[index].repeat(64)`
   - Expected: picked.artifact.length equals `128`
   - Expected: picked.sidecar_sha256 equals `"f".repeat(64)`
   - Expected: picked.identity.version equals `1.0.0-rc.1`
- Refuse an MSVC host when the same release contains only a GNU Windows artifact


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare the Windows, Linux GNU, macOS and FreeBSD variants with independent archive digests")
val triples = ["x86_64-pc-windows-msvc", "x86_64-pc-windows-gnu",
    "x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu",
    "x86_64-apple-darwin", "aarch64-apple-darwin", "x86_64-unknown-freebsd"]
val digits = ["1", "2", "3", "4", "5", "6", "7"]
var candidates: [PackageArchiveCandidate] = []
for index in 0..7:
    candidates.push(platform_fixture_candidate(triples[index], digits[index].repeat(64)))
val release = platform_fixture_release(candidates)
step("Select each variant using its own simulated host evidence")
for index in 0..7:
    val picked = platform_fixture_selected(release, platform_fixture_host(triples[index]))
    expect(picked.artifact.variant.host).to_equal(triples[index])
    expect(picked.artifact.sha256).to_equal(digits[index].repeat(64))
    expect(picked.artifact.length).to_equal(128)
    expect(picked.sidecar_sha256).to_equal("f".repeat(64))
    expect(picked.identity.version).to_equal("1.0.0-rc.1")
step("Refuse an MSVC host when the same release contains only a GNU Windows artifact")
expect(platform_fixture_refusal(platform_fixture_release([candidates[1]]), platform_fixture_host(triples[0]))).to_contain("No compatible")
```

</details>

#### requires numeric libc and every declared ABI on a matching Linux host

- Select using a newer numeric glibc release and matching compiler, runtime and plugin ABIs
   - Expected: platform_fixture_selected(release, matching).artifact.sha256 equals `"a".repeat(64)`
- Refuse an otherwise matching host with an older glibc release or missing plugin ABI


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Select using a newer numeric glibc release and matching compiler, runtime and plugin ABIs")
val triple = "x86_64-unknown-linux-gnu"
val release = platform_fixture_release([platform_fixture_candidate(triple, "a".repeat(64))])
val matching = platform_fixture_host(triple)
expect(platform_fixture_selected(release, matching).artifact.sha256).to_equal("a".repeat(64))
step("Refuse an otherwise matching host with an older glibc release or missing plugin ABI")
val older = PackageArchiveHost(triple: triple, cpu_baselines: matching.cpu_baselines,
    libc: Some("glibc"), libc_version: Some("2.9"), package_epoch: 3,
    compiler_abi: Some(7), runtime_abi: Some(8), plugin_abi: Some(9))
val missing_plugin = PackageArchiveHost(triple: triple, cpu_baselines: matching.cpu_baselines,
    libc: Some("glibc"), libc_version: Some("2.10"), package_epoch: 3,
    compiler_abi: Some(7), runtime_abi: Some(8), plugin_abi: None)
expect(platform_fixture_refusal(release, older)).to_contain("No compatible")
expect(platform_fixture_refusal(release, missing_plugin)).to_contain("No compatible")
```

</details>

#### accepts only architecture and platform spellings issued by the native evidence providers

- Decode the four native architecture spellings and five exact platform spellings
   - Expected: host.triple equals `triple`
   - Expected: host.cpu_baselines equals `[arch]`
- Reject consistent-looking but unsupported architecture and platform spellings
- Refuse missing Linux GNU libc evidence and contradictory non-Linux libc evidence


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val compatibility = PackageHostCompatibility(package_epoch: 3, compiler_abi: Some(7), runtime_abi: Some(8), plugin_abi: Some(9))
step("Decode the four native architecture spellings and five exact platform spellings")
for arch in ["x86_64", "aarch64", "i686", "riscv64"]:
    for platform in ["pc-windows-msvc", "pc-windows-gnu", "apple-darwin", "unknown-freebsd", "unknown-linux-gnu"]:
        val triple = arch + "-" + platform
        val libc_fields = if platform == "unknown-linux-gnu": "glibc|2.10" else: "-|-"
        val evidence = triple + "|" + arch + "|" + libc_fields
        val host = match _package_archive_host_from_evidence(evidence, compatibility):
            case Ok(value): value
            case Err(reason): panic("Expected native wire spelling: " + reason)
        expect(host.triple).to_equal(triple)
        expect(host.cpu_baselines).to_equal([arch])
step("Reject consistent-looking but unsupported architecture and platform spellings")
for invalid in ["other-pc-windows-msvc|other|-|-",
        "x86_64-pc-windows-msvc-extra|x86_64|-|-",
        "x86_64-pc-windows|x86_64|-|-",
        "x86_64-unknown-linux-musl|x86_64|-|-",
        "x86_64-other-linux-gnu|x86_64|glibc|2.10",
        "aarch64-apple-darwin|x86_64|-|-"]:
    match _package_archive_host_from_evidence(invalid, compatibility):
        case Ok(_): panic("Accepted unsupported native wire spelling: " + invalid)
        case Err(reason): expect(reason).to_contain("architecture or platform")
step("Refuse missing Linux GNU libc evidence and contradictory non-Linux libc evidence")
for invalid in ["x86_64-unknown-linux-gnu|x86_64|-|-",
        "x86_64-unknown-linux-gnu|x86_64|glibc|unknown",
        "aarch64-apple-darwin|aarch64|glibc|2.10"]:
    match _package_archive_host_from_evidence(invalid, compatibility):
        case Ok(_): panic("Accepted inconsistent libc evidence: " + invalid)
        case Err(reason): expect(reason).to_contain("libc")
```

</details>

#### preserves native provider architecture and explicit compatibility evidence

- Collect native host evidence using installed compatibility epochs supplied by the fixture
- Check that the provider retains its architecture and does not infer libc for a non-Linux GNU host
   - Expected: host.cpu_baselines equals `[host.triple.split("-")[0]]`
   - Expected: host.package_epoch equals `3`
   - Expected: host.compiler_abi equals `Some(7)`
   - Expected: host.runtime_abi equals `Some(8)`
   - Expected: host.plugin_abi equals `Some(9)`
   - Expected: host.libc equals `Some("glibc")`
   - Expected: (host.libc_version ?? "") == "" is false
   - Expected: host.libc.? is false
   - Expected: host.libc_version.? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Collect native host evidence using installed compatibility epochs supplied by the fixture")
val compatibility = PackageHostCompatibility(package_epoch: 3, compiler_abi: Some(7), runtime_abi: Some(8), plugin_abi: Some(9))
val host = match collect_package_archive_host(compatibility):
    case Ok(value): value
    case Err(reason): panic("Native platform evidence unavailable: " + reason)
step("Check that the provider retains its architecture and does not infer libc for a non-Linux GNU host")
expect(host.cpu_baselines).to_equal([host.triple.split("-")[0]])
expect(host.package_epoch).to_equal(3)
expect(host.compiler_abi).to_equal(Some(7))
expect(host.runtime_abi).to_equal(Some(8))
expect(host.plugin_abi).to_equal(Some(9))
if host.triple.ends_with("-linux-gnu"):
    expect(host.libc).to_equal(Some("glibc"))
    expect((host.libc_version ?? "") == "").to_equal(false)
else:
    expect(host.libc.?).to_equal(false)
    expect(host.libc_version.?).to_equal(false)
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

- **Requirements:** `doc/05_design/infra/simple_registry_package_distribution.md`
- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/simple_registry_package_distribution.md`


</details>
