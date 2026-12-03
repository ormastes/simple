# Install and repeat an exact signed offline package

**Status: Windows package activation and no-op verified independently.** The
compiled scenario activated the signed package with the `515ecb333b3` client.
Its recursive lookup failed to find the committed receipt on the long path.
A separate direct check confirmed the exact installed bytes and that a second
install preserved the bytes and modification time of the 288-character
`active.sdn` path. The fixture now declares the independently calculated
generation slot for root-relative reads. It uses the Windows file timestamp
to check that the pointer remains untouched. The updated scenario still
requires a passing native run. The native generator rendered its current
steps and expected results with zero stubs.

Scenario source
[`package_manager_signed_offline_manual_spec.spl`](../../../../../../../test/03_system/app/pkg/feature/fixtures/package_manager_signed_offline_manual_spec.spl).

Select this suite by its exact path after preparing a fresh fixture. It requires
an absolute `SIMPLE_PKG_SIGNED_FIXTURE_ROOT` and independently pinned
`SIMPLE_PKG_SIGNED_EXPECTED_SHA256`; absent configuration fails rather
than skips or passes. The earlier seven-case manual suite is unchanged.
The [shared test plan](../../../../../../03_plan/sys_test/package_manager_manual.md#signed-offline-fixture-opt-in)
contains the external fixture layout, reproducible setup, and native runner
selection. Python/OpenSSL generate independent test data; the package CLI still
performs its production verification and archive algorithms.

## Check the signed fixture and original payload

Generate a fresh offline export with `test/fixtures/pkg/signed_registry.py`.
The fixture uses `simple.fixture`, `@ormastes/greeting@1.0.0`, kind `library`,
and the actual Windows/MSVC target. Select its trusted `snapshot/binding.sdn`
explicitly, along with a matching toolchain version manifest. Signatures expire
after 900 seconds, so prepare the data after compiling the test executable.

The fixture also supplies `expected.sdn` with independent archive/payload
SHA-256 values and the relative installed payload path. `expected-payload.bin`
contains the original publisher file, not content copied from an installation.
The scenario checks those bytes, the exact archive, the binding, snapshot and
toolchain digest pins before installing; the committed snapshot digest must match.

## Install into an empty isolated store

The scenario selects the native production CLI using the existing
`package_manual_cli` convention: `SIMPLE_PACKAGE_CLI`, then `SIMPLE_BINARY`.
It invokes the same product command documented in the main manual:

```text
simple pkg install @ormastes/greeting@1.0.0 --kind=library --registry=simple.fixture --registry-binding=/absolute/snapshot/binding.sdn --toolchain-version=/absolute/toolchain-version.sdn --registry-snapshot-dir=/absolute/snapshot
```

For this first integrated SSpec, the explicit child-environment facade requires
Windows AOT execution. Other platforms require their own provider evidence; the
product command itself remains platform-independent. Each invocation is bounded
to 45 seconds and 64 KiB captured output.

Fresh user/worktree stores belong to a unique directory below
`build/test-artifacts/03_system/app/pkg/feature/package_manager_manual/`.
The test passes those roots only to the child and does not mutate the runner's
environment or delete a shared cache. It requires successful activation and the
expected archive digest, then reads the production active-generation receipt and
compares the installed source bytes and digest to the independent fixture.

## Repeat without rewriting the activation pointer

Read the activation pointer's write time through the Windows UTC-tick
timestamp oracle, wait 1.1 seconds, and run the exact same install again.
Require `already_active`
and the same admitted archive digest. Read the activation record again and
compare its complete bytes, digest, modification time, and payload root. The
installed payload must still equal the publisher's original bytes.

The two actual command outputs are retained as `install-output.sdn` and
`repeat-output.sdn` in the unique artifact directory. This scenario checks
pointer preservation; it does not establish every download, extraction,
allocation, or filesystem-work counter or a performance distribution.

<details>
<summary>Executable checks and pending evidence</summary>

The SSpec calls `process_run_bounded_environment_v1`, bounded/no-follow file
read owners, `package_bytes_sha256`, and `read_active_package_generation`.
The fixture declares the expected generation slot independently. The scenario
reads it relative to the fresh store without walking an ambient user store.
The active reader verifies the committed generation receipt hash before
exposing payloads.

The source has normal BDD `step(...)` labels and typed exec captures. Missing
fixtures, unsupported runtime/provider, stale signatures, bad bytes, and command
failures remain explicit failures. A passing native scenario receipt, captures,
and executable SSpec maintenance review remain pending.

</details>

## SSpec steps and expected results

# package_manager_signed_offline_manual_spec

> Select this suite by its exact path; it fails when fixture configuration is absent. Independent fixtures come from test/fixtures/pkg/signed_registry.py plus original publisher bytes and independently calculated SHA-256 oracle values. An earlier Windows native run activated the package before its receipt lookup failed. Independent checks confirmed the payload and unchanged active pointer. This revised fixture requires a passing scenario receipt.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# package_manager_signed_offline_manual_spec

Select this suite by its exact path; it fails when fixture configuration is absent. Independent fixtures come from test/fixtures/pkg/signed_registry.py plus original publisher bytes and independently calculated SHA-256 oracle values. An earlier Windows native run activated the package before its receipt lookup failed. Independent checks confirmed the payload and unchanged active pointer. This revised fixture requires a passing scenario receipt.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/03_plan/sys_test/package_manager_manual.md |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/simple_registry_package_distribution.md |
| Research | N/A |
| Source | `test/03_system/app/pkg/feature/fixtures/package_manager_signed_offline_manual_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Select this suite by its exact path; it fails when fixture configuration is absent.
Independent fixtures come from test/fixtures/pkg/signed_registry.py plus original
publisher bytes and independently calculated SHA-256 oracle values.
An earlier Windows native run activated the package before its receipt lookup
failed. Independent checks confirmed the payload and unchanged active pointer.
This revised fixture requires a passing scenario receipt.

## Examples

Prepare a fresh fixture following the test plan, set its absolute path in
`SIMPLE_PKG_SIGNED_FIXTURE_ROOT`, independently pin `SIMPLE_PKG_SIGNED_EXPECTED_SHA256`,
and select only this suite under the fixture exclusion directory.

**Requirements:** doc/03_plan/sys_test/package_manager_manual.md
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/simple_registry_package_distribution.md
**Research:** N/A

## Scenarios

### Signed offline package installation manual

#### should activate an exact signed offline package and retain its pointer on a no-op repeat

- Reject an absent or mismatched independent fixture pin before installation
- Check the independently generated signed fixture and expected payload
   - Expected: checked_expected equals `payload_digest`
- Check independently pinned trust binding, snapshot and toolchain bytes
   - Expected: checked_archive equals `digest`
- Install the signed offline package into an empty isolated store
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: first.exit_code equals `0`
- Read the committed activation receipt and exact installed source bytes
   - Expected: active.pointer.archive_sha256 equals `digest`
   - Expected: active.pointer.version equals `1.0.0`
   - Expected: active.pointer.snapshot_sha256 equals `snapshot_digest`
   - Expected: payload equals `expected_payload`
   - Expected: package_bytes_sha256(payload) equals `Ok(payload_digest)`
- Repeat the signed offline install without rewriting the active generation
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: repeated.exit_code equals `0`
   - Expected: pointer_after equals `pointer_before`
   - Expected: signed_manual_pointer_mtime(root, pointer_path) equals `Ok(modified_before)`
   - Expected: current.pointer_sha256 equals `active.pointer_sha256`
   - Expected: current.payload_root equals `active.payload_root`
   - Expected: repeated_payload equals `expected_payload`


<details>
<summary>Executable SSpec</summary>

Runnable source: 165 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req INSTALL-01 PERF-01
val selected_fixture = env_get("SIMPLE_PKG_SIGNED_FIXTURE_ROOT")
if selected_fixture == "":
    fail("Explicit signed offline suite requires an absolute SIMPLE_PKG_SIGNED_FIXTURE_ROOT")
    return
val fixture = selected_fixture.replace("\\", "/")
step("Reject an absent or mismatched independent fixture pin before installation")
expect(signed_manual_record(fixture, "").is_err()).to_be(true)
expect(signed_manual_record(fixture, "0000000000000000000000000000000000000000000000000000000000000000").is_err()).to_be(true)
val oracle = match signed_manual_record(fixture, env_get("SIMPLE_PKG_SIGNED_EXPECTED_SHA256")):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
val binary = package_manual_cli()
if binary == "" or not is_absolute_path(binary) or not file_exists(binary):
    fail("Signed manual requires an explicit absolute native package client")
    return
val digest = signed_manual_text(oracle, "archive_sha256")
val payload_digest = signed_manual_text(oracle, "payload_sha256")
val payload_path = signed_manual_text(oracle, "payload_relative_path")
val slot = signed_manual_text(oracle, "generation_slot")
val snapshot_digest = signed_manual_text(oracle, "snapshot_sha256")
val binding_digest = signed_manual_text(oracle, "binding_sha256")
val toolchain_digest = signed_manual_text(oracle, "toolchain_sha256")
if not sha256_lower_hex_valid(digest) or not sha256_lower_hex_valid(payload_digest) or not sha256_lower_hex_valid(slot) or payload_path != "lib/greeting/greeting.spl":
    fail("Signed manual fixture must declare archive/payload SHA-256, a generation slot, and a relative payload path")
    return
step("Check the independently generated signed fixture and expected payload")
val expected_payload = match file_read_regular_no_follow_bounded_bytes("{fixture}/expected-payload.bin", 65536):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
val checked_expected = match package_bytes_sha256(expected_payload):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(checked_expected).to_equal(payload_digest)
if checked_expected != payload_digest:
    return
val snapshot = "{fixture}/snapshot"
step("Check independently pinned trust binding, snapshot and toolchain bytes")
for (relative, pin) in [("snapshot/binding.sdn", binding_digest),
                        ("snapshot/snapshot.sdn", snapshot_digest),
                        ("toolchain-version.sdn", toolchain_digest)]:
    if not sha256_lower_hex_valid(pin):
        fail("Missing independently pinned fixture digest: {relative}")
        return
    val checked = match file_read_under_root_bytes(fixture, relative, 65536):
        case Ok(value): value
        case Err(message):
            fail(message)
            return
    if package_bytes_sha256(checked) != Ok(pin):
        fail("Fixture bytes differ from independent pin: {relative}")
        return
val archive = match file_read_under_root_bytes(snapshot, "objects/sha256/{digest}.spk", 3145728):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
val checked_archive = match package_bytes_sha256(archive):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(checked_archive).to_equal(digest)
if checked_archive != digest:
    return
val root = match prepare_signed_install_store():
    case Ok(path): path
    case Err(message):
        fail(message)
        return
if not dir_create_all("{root}/user-store") or not dir_create_all("{root}/worktree-store"):
    fail("Cannot create isolated signed-install stores")
    return
val environment = signed_manual_environment(root)
val arguments = ["pkg", "install", "@ormastes/greeting@1.0.0", "--kind=library",
    "--registry=simple.fixture", "--registry-binding={snapshot}/binding.sdn",
    "--toolchain-version={fixture}/toolchain-version.sdn", "--registry-snapshot-dir={snapshot}"]
step("Install the signed offline package into an empty isolated store")
val first = match process_run_bounded_environment_v1(binary, arguments, environment, 45000, 65536):
    case Ok(value): value
    case Err(message):
        fail("Signed manual requires the supported Windows native child-environment provider: {message}")
        return
expect(first.limit_exceeded).to_be(false)
expect(first.exit_code).to_equal(0)
if first.limit_exceeded or first.exit_code != 0:
    fail(first.stdout + first.stderr)
    return
expect(first.stdout).to_contain("activated")
expect(first.stdout).to_contain(digest)
if not file_write("{root}/install-output.sdn", first.stdout):
    fail("Cannot retain signed-install command evidence")
    return
step("Read the committed activation receipt and exact installed source bytes")
# The fixture independently computes the exact expected generation slot.
val parent = "{root}/user-store/packages/simple-pkg/registry-generations-v1/{slot}"
val pointer_path = "{parent}/active.sdn"
val active = match read_active_package_generation(parent, "simple.fixture", "@ormastes/greeting"):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(active.pointer.archive_sha256).to_equal(digest)
expect(active.pointer.version).to_equal("1.0.0")
expect(active.pointer.snapshot_sha256).to_equal(snapshot_digest)
val payload = match file_read_under_root_bytes(active.payload_root, payload_path, 65536):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(payload).to_equal(expected_payload)
expect(package_bytes_sha256(payload)).to_equal(Ok(payload_digest))
val pointer_before = match file_read_under_root_bytes(parent, "active.sdn", 8192):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
val modified_before = match signed_manual_pointer_mtime(root, pointer_path):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
# Leave enough time for a replacement to change the observed write time.
thread_sleep(1100)
step("Repeat the signed offline install without rewriting the active generation")
val repeated = match process_run_bounded_environment_v1(binary, arguments, environment, 45000, 65536):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(repeated.limit_exceeded).to_be(false)
expect(repeated.exit_code).to_equal(0)
if repeated.limit_exceeded or repeated.exit_code != 0:
    fail(repeated.stdout + repeated.stderr)
    return
expect(repeated.stdout).to_contain("already_active")
expect(repeated.stdout).to_contain(digest)
val pointer_after = match file_read_under_root_bytes(parent, "active.sdn", 8192):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(pointer_after).to_equal(pointer_before)
expect(signed_manual_pointer_mtime(root, pointer_path)).to_equal(Ok(modified_before))
val current = match read_active_package_generation(parent, "simple.fixture", "@ormastes/greeting"):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(current.pointer_sha256).to_equal(active.pointer_sha256)
expect(current.payload_root).to_equal(active.payload_root)
val repeated_payload = match file_read_under_root_bytes(current.payload_root, payload_path, 65536):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(repeated_payload).to_equal(expected_payload)
if not file_write("{root}/repeat-output.sdn", repeated.stdout):
    fail("Cannot retain no-op command evidence")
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

- **Requirements:** `doc/03_plan/sys_test/package_manager_manual.md`
- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/simple_registry_package_distribution.md`


</details>
