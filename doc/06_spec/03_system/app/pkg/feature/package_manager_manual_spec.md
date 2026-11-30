# Create, register, and install a Simple package

The SSpec runs have yet to produce a passing scenario receipt. See
[execution blockers](../../../../../bug_report/package_manager_candidate_execution_2026_11_30.md).
The native pack and inspection smoke is documented below.

**Evidence status ? execution attempted, scenario qualification pending.**
This authored companion to [the executable SSpec](../../../../../../test/03_system/app/pkg/feature/package_manager_manual_spec.spl)
includes shell commands and independently checked archive bytes. The SSpec
interpreter child exited with status 1 and the result database lane also
failed. Passing scenario receipts, generated output, and capture remain
pending.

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
No captures have been produced yet. The mirrored generated executable block
will be supplied by `spipe-docgen` after qualified execution becomes available.

</details>

See [the test plan](../../../../../03_plan/sys_test/package_manager_manual.md)
for traceability, fixture settings, execution commands, and remaining gates.
