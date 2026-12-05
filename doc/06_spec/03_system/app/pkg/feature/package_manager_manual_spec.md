# Create, register, and install a Simple package

The SSpec runs have yet to produce a passing scenario receipt. See
[execution blockers](../../../../../bug_report/package_manager_candidate_execution_2026_11_30.md).
The native pack and inspection smoke is documented below.

**Evidence status.**
The native generator rendered seven authored scenarios with zero stubs. The
SSpec interpreter child exited with status 1 and the result database lane also
failed. The generated steps describe expected results. Passing scenario
receipts and captures remain pending. See
[the executable SSpec](../../../../../../test/03_system/app/pkg/feature/package_manager_manual_spec.spl).

## Inspect a local archive

Use `simple pkg inspect --archive <file.spk>` to list archive members without
installing them. The executable scenario checks that `simple pkg --help`
lists the command and that omitting the filename produces a diagnostic and
exit status `1`. A separate package-only preview can be selected with
`SIMPLE_PACKAGE_CLI`. The SSpec runner keeps its full compiler path in
`SIMPLE_BINARY`.

## Pack a declared payload

Stage the files for one target in a payload directory. List each relative
path and numeric permission mode in a `simple-package-pack-plan/1` SDN
document whose `descriptor` contains the canonical package, archive,
artifact, platform and compatibility groups. Mode `420` means `0644`.

```text
simple pkg pack --plan=/absolute/path/pack.sdn --payload-root=/absolute/path/payload --output=/absolute/path/greeting.spk --target=x86_64-pc-windows-msvc
```

Keep the returned SHA-256 and byte length with the archive. The output
path must name a new `.spk`. The authored manual scenario packs a staged
greeting library and inspects the result.

Use `--release-sidecar` to print the release metadata for the packed
variant. Declare `dependencies: []` in the descriptor for a
dependency-free package. Capture the output as UTF-8 for publisher review.

**Native pack smoke.** The Windows package-client preview packed the
[published greeting source](https://github.com/ormastes/simple-package-greeting/tree/d1efbfa0e95d15ac1bcf3e49cabf5017619006c1).
The archive was 570 bytes with SHA-256
`f73b6c6be0bb518719edf82bc689b3cca5b05c36a442ea868f2b93760f5254c1`.
An independent tar/gzip reader verified its members and payload digest.
The same inputs produced the same bytes. The client listed the manifest,
integrity table, and greeting file, then refused to replace the existing
archive. This evidence comes from the shell smoke. The SSpec run and
generated receipt have their own status above.

## Install an exact registry release

An operator with a signed registry and a qualified client can select the
registry and toolchain authority explicitly:

```text
simple pkg install @manual/greeting@1.0.0 --registry=simple.fixture --registry-binding=/absolute/path/client.sdn --toolchain-version=/absolute/path/version.sdn
```

Use the operator-provisioned binding and the installed toolchain's version
manifest. This path accepts a release whose verified sidecar has an empty
dependency list. It reports the activated or already active archive digest.
The authored shell scenario checks that an exact selector without a trusted
binding fails with status `1`. A successful signed-registry install and
its generated execution receipt remain pending.

## Create a publisher repository

Create a directory containing `package.sdn` and the actual sources under `src/`.
For example, declare `name: manual-greeting` and `version: 1.0.0`. Initialize Git,
add the declared files, and commit them. The executable scenario uses an isolated
local repository and checks the committed source with `git show`; it never
creates a public GitHub repository during a test.

For a real publisher, create the remote repository through GitHub or an
authorized `gh repo create <owner>/<repository>` invocation, then push the exact
source commit. Remote creation is a separate provider operation and remains
outside this local fixture's coverage. The registry repository
`ormastes/simple_registry` is distinct from each publisher's source repository.

## Register a package

The development workflow uses an explicit local registry path:

```text
simple pkg register --repository https://github.com/manual-fixture/greeting --registry-path /absolute/path/to/development-registry
```

Run from the publisher directory with `name: "@manual/greeting"` in
`package.sdn`; the CLI reads that identity rather than accepting a positional
package name. Its `registry.sdn` must explicitly declare a development registry. The authored
scenario calls the same production registration owner with its own controlled
descriptor, then independently parses the persisted SDN record. It checks the
registry/package/repository identity, stable request ID, `status: submitted`,
`authority: local_development`, and `identity_verified: false`. An identical
retry must reuse the same request and record. Printed success alone cannot
satisfy this scenario.

For a public personal publisher, use the authenticated GitHub CLI to prepare
the PR record in an explicit registry checkout. Set `package.sdn` to a scoped
name under the current GitHub owner login.

```text
simple pkg register --repository https://github.com/alice/greeting --registry-path /absolute/registry-checkout --github-cli=/absolute/bin/gh
```

The command reports `prepared` and the path of the SDN request. Submit that
record as data in a registry pull request for independent review. The record
contains the repository and owner IDs. This workflow requires separately
verified admission before an install can discover the package.

The live example that exercises registry intake is
[`@ormastes/greeting`](https://github.com/ormastes/simple-package-greeting).
Its [registration request](https://github.com/ormastes/simple_registry/pull/2)
shows the data-only PR and the GitHub checks for that exact request.

**Boundary:** this records an unverified development submission. It does not
authenticate a GitHub publisher, establish namespace ownership, admit a release,
or enable installation. Governed public registration must independently prove
publisher/repository authority before admission. A submitted request is not
accepted publication. No live endpoint or signing authority is implied by the
development `registry/` submodule. The example URL is fixture data and is not
accessed or verified by this scenario.

## Install a package

The currently covered working path is a local development dependency. In the
consumer's `package.sdn`, add:

```sdn
name: manual-consumer
version: 0.1.0
dependencies:
    manual-greeting:
        path: "/absolute/path/to/publisher"
```

Run `simple pkg install` from the consumer. The scenario invokes the production
installer, requires status zero, reads
`packages/manual-greeting/src/greeting.spl`, compares its complete contents to
the declared publisher payload, and checks `package.lock.sdn` exists. A created
directory or printed success alone is insufficient.

A development path dependency remains mutable source. This scenario does not
prove registry authentication, archive verification, or durable cache-independent
generations.

## Install from a signed local snapshot

Obtain the trusted client binding and the signed snapshot export from your
registry operator. Use the release version manifest from your installed
toolchain. The snapshot export contains `snapshot.sdn` and its detached
signature, digest-addressed metadata, and the exact `.spk` object. The
binding selects the registry and its verification keys.

```text
simple pkg install @ormastes/greeting@1.0.0 --kind=library --registry=simple.fixture --registry-binding=/absolute/path/binding.sdn --toolchain-version=/absolute/path/version.sdn --registry-snapshot-dir=/absolute/path/snapshot
```

This example uses the development fixture identity. The package client checks
the signed expiry and recorded generation before activation. Use a fresh
signed export when the lease expires. The command performs local reads only.

The Windows native preview returned `activated` for an independent signed
greeting archive in an empty store. The installed source matched the
publisher fixture byte for byte. A second run returned `already_active`
and preserved the activation record's bytes and write time. See the
[candidate execution record](../../../../../bug_report/package_manager_candidate_execution_2026_11_30.md)
for the exact executable and archive hashes.

### Record and replay a registry graph

Add `--registry-lock=/absolute/path/package.lock.sdn` to the install command
to record the exact graph. The first install writes the lock before downloading
archives. An existing lock pins the graph on subsequent installs. Add
`--frozen` when the command must require the existing lock.

The lock records the requested package and target, exact dependency versions,
and archive and sidecar digests. Use the same package, target and toolchain
compatibility inputs when replaying it. Supply a current signed snapshot even
when all payloads are local. A current denial can block a locked dependency and
leave the active installation untouched.

The separate [signed offline manual suite](package_manager_signed_offline_manual_spec.md)
is **authored and unrun**. Select its exact executable path and set an absolute
`SIMPLE_PKG_SIGNED_FIXTURE_ROOT` containing a fresh
export from `test/fixtures/pkg/signed_registry.py`, its trusted binding, an
explicit toolchain version manifest, and independent expected archive/payload
hashes and original payload bytes. The [test plan](../../../../../03_plan/sys_test/package_manager_manual.md#signed-offline-fixture-opt-in)
provides the exact layout and reproducible setup. Generate the fixture just
before execution; its signed lease expires after 900 seconds.

The scenario checks the original archive and payload hashes, installs through
the selected native package CLI into unique isolated child stores, then reads
the committed generation and actual source bytes. After crossing the shared
stat owner's one-second precision boundary, it repeats the same command and
requires `already_active` with unchanged pointer bytes/hash, modification time,
payload root, and payload bytes. Command captures remain below the manual's
artifact directory. This is pointer-preservation evidence, not a benchmark of
every avoided-work counter.

This first integrated scenario requires the supported **Windows AOT** child
environment provider. The product commands above remain platform-independent;
other platforms need their own real provider evidence. The original seven-case
suite is unchanged. The dedicated signed suite fails if its fixture variable is
absent; missing fixtures, unsupported providers, expired signatures, and failed
commands also fail explicitly. It does not rely on skip/tag routing to avoid a
false pass. No generated SSpec execution receipt is claimed yet.

<details>
<summary>Failure behavior and executable details</summary>

The additional scenario supplies an unsupported registry dependency, requires
nonzero installation status, and verifies no placeholder source or successful
lock appears. When a real registry provider is implemented, this scenario must
use an explicitly unconfigured provider rather than assume every registry
dependency is unsupported.

A separate Git replay scenario creates commit A, moves the publisher's main
branch to different source at B, and resolves a lock still naming A. It requires
an isolated `SIMPLE_USER_STORAGE_ROOT` below the manual artifact directory,
confirms the cache is initially cold, and checks the actual cloned Git HEAD and
payload match A. Warm replay must retain that exact commit, payload, and path.
The scenario then modifies a tracked file in the owned cache and checks that
the resolver refuses to reuse the checkout even though HEAD still matches A.
This is authored resolver coverage, not an executed frozen-install result.

The executable source contains implemented fixture helpers, production calls,
manual `step(...)` labels, and explicit exec capture annotations. Fixture and
future capture artifacts belong under
`build/test-artifacts/03_system/app/pkg/feature/package_manager_manual/`.
No captures have been produced yet. The generated scenarios and folded
executable checks follow below.

</details>

See [the test plan](../../../../../03_plan/sys_test/package_manager_manual.md)
for traceability, fixture settings, execution commands, and remaining gates.

The pack refusal and registration retry also re-read persisted bytes to
prove the original archive and registration record were not changed.

## SSpec steps and expected results

# package_manager_manual_spec

> Evidence class: host-fixture. Git operations create local repositories only; they do not create GitHub accounts or remote repositories. Registration uses an explicit local development registry and remains identity-unverified. No authored scenario or capture annotation is an execution receipt.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# package_manager_manual_spec

Evidence class: host-fixture. Git operations create local repositories only; they do not create GitHub accounts or remote repositories. Registration uses an explicit local development registry and remains identity-unverified. No authored scenario or capture annotation is an execution receipt.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/03_plan/sys_test/package_manager_manual.md |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/simple_registry_package_distribution.md |
| Research | N/A |
| Source | `test/03_system/app/pkg/feature/package_manager_manual_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Evidence class: host-fixture. Git operations create local repositories only;
they do not create GitHub accounts or remote repositories. Registration uses
an explicit local development registry and remains identity-unverified.
No authored scenario or capture annotation is an execution receipt.

## Examples

Start with `simple pkg --help`. Use `simple pkg inspect --archive <file.spk>`
to inspect an existing archive without installing it.

**Requirements:** doc/03_plan/sys_test/package_manager_manual.md
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/simple_registry_package_distribution.md
**Research:** N/A

## Scenarios

### Package manager author and installation manual

#### should report a missing archive argument to the shell

- Open the package manager help
   - Expected: help_status equals `0`
- Inspect an archive without supplying its filename
   - Expected: inspect_status equals `1`
- Install a scoped release without selecting a trusted registry binding
   - Expected: install_status equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PKG-MANUAL-003
val binary = package_manual_cli()
if binary == "" or not file_exists(binary):
    fail("Set SIMPLE_PACKAGE_CLI to a native package-client preview or use the full CLI under test")
    return
step("Open the package manager help")
val (help, _, help_status) = process_run(binary, ["pkg", "--help"])
expect(help_status).to_equal(0)
expect(help).to_contain("inspect --archive")
step("Inspect an archive without supplying its filename")
val (output, errors, inspect_status) = process_run(binary, ["pkg", "inspect", "--archive"])
expect(inspect_status).to_equal(1)
expect(output + errors).to_contain("Specify one archive using --archive <file.spk>")
step("Install a scoped release without selecting a trusted registry binding")
val (install_output, install_errors, install_status) = process_run(binary, ["pkg", "install", "@manual/greeting@1.0.0"])
expect(install_status).to_equal(1)
expect(install_output + install_errors).to_contain("--registry-binding=FILE")
```

</details>

#### should pack a declared greeting payload and inspect the new archive

- Stage the declared library payload and write the pack plan
- Pack the exact target without replacing existing files
   - Expected: pack_status equals `0`
   - Expected: replace_status equals `1`
- Read back the original archive to prove refusal did not replace its bytes
   - Expected: file_read_regular_no_follow_bounded_bytes(output, 3145728) equals `Ok(original_archive)`
- Inspect the new archive and read its payload inventory
   - Expected: inspect_status equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 44 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PACK-01
val binary = package_manual_cli()
if binary == "" or not file_exists(binary):
    fail("Set SIMPLE_PACKAGE_CLI to a native package-client preview or use the full CLI under test")
    return
val root = match prepare_package_fixture("pack"):
    case Ok(path): path
    case Err(message):
        fail(message)
        return
val plan = "{root}/pack.sdn"
val target = "x86_64-pc-windows-msvc"
val plan_source = "{{schema: simple-package-pack-plan/1, descriptor: {{package: {{schema: simple-package/1, registry: simple.official, name: \"@manual/greeting\", version: \"1.0.0\", kind: library}}, archive: {{format: simple-spk-archive/1, container: tar, compression: gzip}}, artifact: {{role: distribution}}, platform: {{host: {target}, profile: release}}, compatibility: {{package_epoch: 3}}}}, entries: [{{path: \"lib/greeting/greeting.spl\", mode: 420}}]}}"
step("Stage the declared library payload and write the pack plan")
if not dir_create_all("{root}/payload/lib/greeting"):
    fail("Cannot create the package payload directory")
    return
if not file_write("{root}/payload/lib/greeting/greeting.spl", LIBRARY_PAYLOAD) or not file_write(plan, plan_source):
    fail("Cannot write the declared package payload and pack plan")
    return
val output = "{root}/greeting.spk"
step("Pack the exact target without replacing existing files")
val args = ["pkg", "pack", "--plan={plan}", "--payload-root={root}/payload", "--output={output}", "--target={target}"]
val (packed, pack_errors, pack_status) = process_run(binary, args)
expect(pack_status).to_equal(0)
expect(packed + pack_errors).to_contain("sha256")
expect(file_exists(output)).to_be(true)
val original_archive = match file_read_regular_no_follow_bounded_bytes(output, 3145728):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(original_archive.len()).to_be_greater_than(0)
val (replace_output, replace_errors, replace_status) = process_run(binary, args)
expect(replace_status).to_equal(1)
expect(replace_output + replace_errors).to_contain("output already exists")
step("Read back the original archive to prove refusal did not replace its bytes")
expect(file_read_regular_no_follow_bounded_bytes(output, 3145728)).to_equal(Ok(original_archive))
step("Inspect the new archive and read its payload inventory")
val (inspection, _, inspect_status) = process_run(binary, ["pkg", "inspect", "--archive", output])
expect(inspect_status).to_equal(0)
expect(inspection).to_contain("metadata/package.sdn")
expect(inspection).to_contain("metadata/integrity.sdn")
expect(inspection).to_contain("lib/greeting/greeting.spl")
```

</details>

#### should create a publisher repository containing the actual package payload

- Create a publisher repository
   - Exec capture: after_step
- Check the committed package source
   - Expected: status equals `0`
   - Expected: stderr equals ``
   - Expected: payload equals `LIBRARY_PAYLOAD`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PKG-MANUAL-001
val root = match prepare_package_fixture("repository"):
    case Ok(path): path
    case Err(message):
        fail(message)
        return
step("Create a publisher repository")
val commit = match create_publisher_repository(root):
    case Ok(identity): identity
    case Err(message):
        fail(message)
        return
expect(commit.len()).to_be_greater_than(39)
step("Check the committed package source")
val (payload, stderr, status) = process_run("git", ["-C", "{root}/publisher", "show", "HEAD:src/greeting.spl"])
expect(status).to_equal(0)
expect(stderr).to_equal("")
expect(payload).to_equal(LIBRARY_PAYLOAD)
```

</details>

#### should install a local development package with its real source files

- Install a package
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: status equals `0`
- Read the installed payload and durable lock record
   - Expected: payload equals `LIBRARY_PAYLOAD`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PKG-MANUAL-003
val root = match prepare_package_fixture("installation"):
    case Ok(path): path
    case Err(message):
        fail(message)
        return
step("Install a package")
val status = do_install("{root}/consumer", false, false, false)
expect(status).to_equal(0)
if status != 0:
    return
step("Read the installed payload and durable lock record")
val payload = match read_file_text_result("{root}/consumer/packages/manual-greeting/src/greeting.spl"):
    case Ok(content): content
    case Err(message):
        fail(message)
        return
expect(payload).to_equal(LIBRARY_PAYLOAD)
expect(file_exists("{root}/consumer/package.lock.sdn")).to_be(true)
```

</details>

#### should submit an unverified development registration to an explicit local registry

- Register a package
   - Exec capture: after_step
- Read the submission record without trusting printed success
   - Expected: registration_text(record, "schema") equals `simple-registry-registration/1`
   - Expected: registration_text(record, "request_id") equals `submission.request_id`
   - Expected: registration_text(record, "registry_id") equals `manual.fixture`
   - Expected: registration_text(record, "package_id") equals `@manual/greeting`
   - Expected: registration_text(record, "repository") equals `repository`
   - Expected: registration_text(record, "status") equals `submitted`
   - Expected: registration_text(record, "authority") equals `local_development`
- Retry the same submission without changing its identity
   - Expected: repeated.request_id equals `submission.request_id`
   - Expected: repeated.record_path equals `submission.record_path`
- Read the persisted registration again to verify retry did not change the record
   - Expected: read_file_text_result(repeated.record_path) equals `Ok(bytes)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 55 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PKG-MANUAL-002
val root = match prepare_package_fixture("registration"):
    case Ok(path): path
    case Err(message):
        fail(message)
        return
if not dir_create_all("{root}/registry"):
    fail("Cannot create controlled development registry")
    return
val descriptor = "registry:\n    id: manual.fixture\n    protocol: 1\n    status: development\n"
if not file_write("{root}/registry/registry.sdn", descriptor):
    fail("Cannot write explicit development registry descriptor")
    return
step("Register a package")
val repository = "https://github.com/manual-fixture/greeting"
val submission = match register_local_submission("{root}/registry", "@manual/greeting", repository):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
step("Read the submission record without trusting printed success")
val bytes = match read_file_text_result(submission.record_path):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
val record = match parse(bytes):
    case Ok(value): value
    case Err(_):
        fail("Registration record is not valid SDN")
        return
expect(registration_text(record, "schema")).to_equal("simple-registry-registration/1")
expect(registration_text(record, "request_id")).to_equal(submission.request_id)
expect(registration_text(record, "registry_id")).to_equal("manual.fixture")
expect(registration_text(record, "package_id")).to_equal("@manual/greeting")
expect(registration_text(record, "repository")).to_equal(repository)
expect(registration_text(record, "status")).to_equal("submitted")
expect(registration_text(record, "authority")).to_equal("local_development")
val identity_verified = match record.get("identity_verified"):
    case Some(SdnValue.Bool(value)): value
    case _:
        fail("Missing typed identity_verified field")
        return
expect(identity_verified).to_be(false)
step("Retry the same submission without changing its identity")
val repeated = match register_local_submission("{root}/registry", "@manual/greeting", repository):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(repeated.request_id).to_equal(submission.request_id)
expect(repeated.record_path).to_equal(submission.record_path)
expect(repeated.reused).to_be(true)
step("Read the persisted registration again to verify retry did not change the record")
expect(read_file_text_result(repeated.record_path)).to_equal(Ok(bytes))
```

</details>

<details>
<summary>Advanced: should replay the exact Git commit on cold and warm cache after the publisher branch moves</summary>

#### should replay the exact Git commit on cold and warm cache after the publisher branch moves

- Create a publisher repository
- Move the publisher branch to different source bytes
- Resolve the locked commit with an empty object cache
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: cold.git_commit equals `locked_commit`
   - Expected: cold_code equals `0`
   - Expected: cold_error equals ``
   - Expected: cold_head.trim() equals `locked_commit`
   - Expected: cold_payload equals `LIBRARY_PAYLOAD`
- Resolve again from the warm cache without following the moved branch
   - Expected: warm.git_commit equals `locked_commit`
   - Expected: warm.cache_path equals `cold.cache_path`
   - Expected: warm_code equals `0`
   - Expected: warm_error equals ``
   - Expected: warm_payload equals `LIBRARY_PAYLOAD`
- Refuse a cached checkout with locally modified bytes


<details>
<summary>Executable SSpec</summary>

Runnable source: 83 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req LOCK-01
val workspace = cwd().replace("\\", "/")
val configured_store = env_get("SIMPLE_USER_STORAGE_ROOT")
if configured_store == nil or configured_store == "":
    fail("Set SIMPLE_USER_STORAGE_ROOT to an isolated path below the package manual artifact root before running Git replay")
    return
val isolated_store = configured_store.replace("\\", "/")
if not isolated_store.starts_with("{workspace}/{MANUAL_ARTIFACT_ROOT}/"):
    fail("Git replay requires owned isolated package storage, never an ambient user cache")
    return
val root = match prepare_package_fixture("git-replay"):
    case Ok(path): path
    case Err(message):
        fail(message)
        return
step("Create a publisher repository")
val locked_commit = match create_publisher_repository(root):
    case Ok(identity): identity
    case Err(message):
        fail(message)
        return
step("Move the publisher branch to different source bytes")
if not file_write("{root}/publisher/src/greeting.spl", "fn greeting() -> text:\n    \"Changed after locking\"\n"):
    fail("Cannot move publisher payload")
    return
val moved_commit = match create_publisher_repository(root):
    case Ok(identity): identity
    case Err(message):
        fail(message)
        return
expect(moved_commit == locked_commit).to_be(false)
val dependency = Dependency(name: "manual-greeting", version_constraint: "*",
    git_url: "{root}/publisher", git_branch: "main", git_tag: "", git_rev: "", path: "")
val entry = LockEntry(name: "manual-greeting", version: "1.0.0", source_type: "git",
    git_url: dependency.git_url, git_commit: locked_commit, path: "")
val pinned = match locked_git_dependency(dependency, entry):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
val selected = match resolve_package_storage(pinned.cache_key()):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(file_exists("{selected.path.value}/.git")).to_be(false)
if file_exists("{selected.path.value}/.git"):
    fail("Unique cold-cache fixture unexpectedly exists")
    return
step("Resolve the locked commit with an empty object cache")
val cold = match resolve_dep(dependency, isolated_store, Some(entry)):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(cold.git_commit).to_equal(locked_commit)
val (cold_head, cold_error, cold_code) = process_run("git", ["-C", cold.cache_path, "rev-parse", "HEAD"])
expect(cold_code).to_equal(0)
expect(cold_error).to_equal("")
expect(cold_head.trim()).to_equal(locked_commit)
val cold_payload = match read_file_text_result("{cold.cache_path}/src/greeting.spl"):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(cold_payload).to_equal(LIBRARY_PAYLOAD)
step("Resolve again from the warm cache without following the moved branch")
val warm = match resolve_dep(dependency, isolated_store, Some(entry)):
    case Ok(value): value
    case Err(message):
        fail(message)
        return
expect(warm.git_commit).to_equal(locked_commit)
expect(warm.cache_path).to_equal(cold.cache_path)
val (warm_payload, warm_error, warm_code) = process_run("git", ["-C", warm.cache_path, "show", "HEAD:src/greeting.spl"])
expect(warm_code).to_equal(0)
expect(warm_error).to_equal("")
expect(warm_payload).to_equal(LIBRARY_PAYLOAD)
step("Refuse a cached checkout with locally modified bytes")
if not file_write("{warm.cache_path}/src/greeting.spl", "# changed after checkout\n"):
    fail("Could not modify the owned cache fixture")
    return
expect(resolve_dep(dependency, isolated_store, Some(entry)).is_err()).to_be(true)
```

</details>


</details>

<details>
<summary>Advanced: should refuse unsupported registry installation without fabricating package files</summary>

#### should refuse unsupported registry installation without fabricating package files

- Refuse an unsupported registry dependency
   - Expected: do_install("{root}/consumer", false, false, false) equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PKG-MANUAL-003
val root = match prepare_package_fixture("unsupported-registry"):
    case Ok(path): path
    case Err(message):
        fail(message)
        return
val manifest = "name: manual-consumer\nversion: 0.1.0\ndependencies:\n    unavailable-manual-package: \"1.0.0\"\n"
if not file_write("{root}/consumer/package.sdn", manifest):
    fail("Cannot write registry-refusal fixture")
    return
step("Refuse an unsupported registry dependency")
expect(do_install("{root}/consumer", false, false, false)).to_equal(1)
expect(file_exists("{root}/consumer/packages/unavailable-manual-package/src/main.spl")).to_be(false)
expect(file_exists("{root}/consumer/package.lock.sdn")).to_be(false)
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/03_plan/sys_test/package_manager_manual.md`
- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/simple_registry_package_distribution.md`


</details>
