# package_manager_live_https_manual_spec

> Run only against an operator-approved public read-only registry and an independently pinned leaf library fixture. This test installs into fresh owned local storage and executes no package code. It does not publish, sign, register, or change the remote registry.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# package_manager_live_https_manual_spec

Run only against an operator-approved public read-only registry and an independently pinned leaf library fixture. This test installs into fresh owned local storage and executes no package code. It does not publish, sign, register, or change the remote registry.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/03_plan/sys_test/package_live_https_acceptance_2026-12-02.md |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/simple_registry_package_distribution.md |
| Research | N/A |
| Source | `test/03_system/app/pkg/feature/fixtures/package_manager_live_https_manual_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Run only against an operator-approved public read-only registry and an
independently pinned leaf library fixture. This test installs into fresh
owned local storage and executes no package code. It does not publish,
sign, register, or change the remote registry.

## Examples

Prepare the exact fixture described by the test plan, then set the absolute
`SIMPLE_PKG_LIVE_FIXTURE_ROOT` and `SIMPLE_PACKAGE_CLI` values, and its
independently approved `SIMPLE_PKG_LIVE_EXPECTED_SHA256` pin. This fixture
directory is excluded from ordinary discovery. Select only this SSpec with
an admitted Windows native AOT runner. Missing prerequisites fail before any
network call. The existing child-environment provider is Windows native only.

**Requirements:** doc/03_plan/sys_test/package_live_https_acceptance_2026-12-02.md
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/simple_registry_package_distribution.md
**Research:** N/A

## Scenarios

### Approved live signed HTTPS registry acceptance

#### installs exact published leaf library bytes then repeats without replacing the active pointer

- Load the explicit approved binding, toolchain, and independent exact byte expectations
- Install from the configured HTTPS registry with the normal CLI into empty local stores
- Verify the committed snapshot and archive identities, all receipt members, and independent payload bytes
   - Expected: first.pointer.snapshot_sha256 equals `fixture.snapshot_sha256`
   - Expected: first.pointer.archive_sha256 equals `fixture.archive_sha256`
   - Expected: first.pointer.version equals `fixture.version`
   - Expected: payload equals `fixture.expected_payload`
   - Expected: package_bytes_sha256(payload) equals `Ok(fixture.payload_sha256)`
- Repeat through HTTPS and require the same committed generation and member bytes
   - Expected: repeated.pointer_sha256 equals `first.pointer_sha256`
   - Expected: repeated.payload_root equals `first.payload_root`
   - Expected: file_read_under_root_bytes(parent, "active.sdn", 8192) equals `Ok(pointer)`
   - Expected: file_read_under_root_bytes(repeated.payload_root, fixture.payload_relative_path, 65536) equals `Ok(fixture.expected_payload)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 65 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Load the explicit approved binding, toolchain, and independent exact byte expectations")
val fixture_root = env_get("SIMPLE_PKG_LIVE_FIXTURE_ROOT")
val expected_sha256 = env_get("SIMPLE_PKG_LIVE_EXPECTED_SHA256")
val binary = env_get("SIMPLE_PACKAGE_CLI")
if not is_absolute_path(binary) or not file_exists(binary):
    fail("Live registry suite requires an explicitly selected absolute admitted SIMPLE_PACKAGE_CLI")
    return
val fixture = match _live_https_fixture(fixture_root.replace("\\", "/"), expected_sha256):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
val workspace = cwd().replace("\\", "/")
val root = "{workspace}/build/test-artifacts/03_system/app/pkg/feature/live-https-{getpid()}-{time_now_unix_micros()}"
if dir_is_real_no_follow(root) or file_exists(root) or not dir_create_all(root):
    fail("Cannot create a fresh live registry acceptance store")
    return
match _live_https_copy_inputs(root, fixture):
    case Ok(_): ()
    case Err(message):
        fail(message)
        return
step("Install from the configured HTTPS registry with the normal CLI into empty local stores")
match _live_https_install(binary, root, fixture, "first", "activated"):
    case Ok(_): ()
    case Err(message):
        fail(message)
        return
step("Verify the committed snapshot and archive identities, all receipt members, and independent payload bytes")
val parent = "{root}/user-store/packages/simple-pkg/registry-generations-v1/{fixture.generation_slot}"
val first = match verify_active_package_member_bytes(parent, fixture.registry, fixture.package_name):
    case Ok(value): value.active
    case Err(message):
        fail(message)
        return
expect(first.pointer.snapshot_sha256).to_equal(fixture.snapshot_sha256)
expect(first.pointer.archive_sha256).to_equal(fixture.archive_sha256)
expect(first.pointer.version).to_equal(fixture.version)
val payload = match file_read_under_root_bytes(first.payload_root, fixture.payload_relative_path, 65536):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(payload).to_equal(fixture.expected_payload)
expect(package_bytes_sha256(payload)).to_equal(Ok(fixture.payload_sha256))
val pointer = match file_read_under_root_bytes(parent, "active.sdn", 8192):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
step("Repeat through HTTPS and require the same committed generation and member bytes")
match _live_https_install(binary, root, fixture, "repeat", "already_active"):
    case Ok(_): ()
    case Err(message):
        fail(message)
        return
val repeated = match verify_active_package_member_bytes(parent, fixture.registry, fixture.package_name):
    case Ok(value): value.active
    case Err(message):
        fail(message)
        return
expect(repeated.pointer_sha256).to_equal(first.pointer_sha256)
expect(repeated.payload_root).to_equal(first.payload_root)
expect(file_read_under_root_bytes(parent, "active.sdn", 8192)).to_equal(Ok(pointer))
expect(file_read_under_root_bytes(repeated.payload_root, fixture.payload_relative_path, 65536)).to_equal(Ok(fixture.expected_payload))
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/03_plan/sys_test/package_live_https_acceptance_2026-12-02.md`
- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/simple_registry_package_distribution.md`


</details>
