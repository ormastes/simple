# Packaging, Installation, and Deployment Guide

Covers building distribution packages, installing/publishing Simple packages, GitHub registry setup, and deployment.

## Official Developer SDK

For the official online Developer SDK route, `spm simple list --profile=sdk`
and `spm simple install --profile=sdk` use public HTTPS through the system
`curl` executable. The official route requires no GitHub CLI or account.
Pass `--github-cli=<path>` to select an explicit GitHub CLI, for example for
an authenticated release provider. The manifest binds the archive length
and digest checked before extraction. Local archive and manifest inputs
can be used without a network connection.

To fetch the SDK of every platform, use `--platform=all`:

```text
spm install sdk --channel=rc --platform=all --cache-dir=/srv/simple-sdk
```

`spm sdk install --platform=all` and
`spm simple install --profile=sdk --platform=all` are equivalent. Each archive
passes the same length, SHA-256, tar listing and inventory checks as an install
and is kept at `<cache-dir>/<release tag>/<asset name>`. Nothing is installed,
so the active SDK is unchanged; a later install with the same `--cache-dir`
reuses the archive for its platform. Supported platforms that the release does
not publish are listed under `Not downloaded` with their manifest state. The
command stops and exits 1 at the first published platform that fails a check,
keeping the archives already verified, and also exits 1 if the release
publishes no SDK. `--dry-run` shows the plan. `--abi`, `--archive` and
`--install-dir` are refused with `--platform=all`.

An install with `--platform=<other platform>` is refused when the default
directory already holds an SDK for a different platform. Pass a separate
`--install-dir` when installing for another machine.

## Registry implementation status

The current contract is [Simple Registry, Package Manager, and Release
Distribution](../../../05_design/infra/simple_registry_package_distribution.md).
The guide below covers the available package commands. Distribution
`.spk` means real tar/gzip with canonical SDN metadata; native loader SPK1 is a
separate format. The pinned `registry/` submodule is optional development input,
not a deployed or implicitly trusted public registry.

The package-manager manual is maintained with
`test/03_system/app/pkg/feature/package_manager_manual_spec.spl` and its
[manual companion](../../../06_spec/03_system/app/pkg/feature/package_manager_manual_spec.md).
Read its evidence status before treating any scenario as qualified.
For a signed local snapshot, see the
[signed offline install manual](../../../06_spec/03_system/app/pkg/feature/fixtures/package_manager_signed_offline_manual_spec.md).
The native Windows client passed a 17 MiB signed offline install, a warm
no-op while the archive was unavailable, and SHA-256 refusal of a corrupted
copy before activation.

Development registration explicitly selects an absolute registry path whose
`registry.sdn` declares protocol 1 and `status: development`:

```text
simple pkg register --repository https://github.com/alice/editor --registry-path <absolute-development-registry>
```

The publisher's `package.sdn` supplies a scoped name such as `@alice/editor`.
This command writes a deterministic SDN record under `submissions/`, returns
`submitted`, and preserves identical retries. Records explicitly carry
`authority: local_development` and `identity_verified: false`. They neither
verify GitHub ownership nor admit a package for installation. Production
registration, signed discovery, and release publication remain separate gates.
Default output uses SDN; `--json` is explicit interoperability output.

Use `simple pkg inspect --archive <file.spk>` to list members, byte lengths,
and modes in a local tar/gzip archive. Add `--json` for JSON output. Inspection
limits input to 16 MiB compressed, 64 MiB expanded, and 8,194 members. The
report marks trust as `unchecked`. The operation leaves the archive and
installation state untouched.

Frozen installs require matching manifest/dev inputs and an exact lock even in
structured dry-run mode. Existing schema-1 locked commits are preserved during
normal migration; frozen use requires a refreshed input-bound lock. Current
binding uses exact manifest bytes, so formatting changes require refresh.
New lock writes replace the file atomically and store Git URLs and commit IDs
in separate SDN fields. The reader accepts the older combined source field
and refuses duplicate package entries or unsupported schema versions.

Use `simple pkg list` to inspect dependencies declared by the workspace
manifest and their lock and view state. Add `--dev` to include development
dependencies. `simple pkg verify NAME` checks a workspace Git view against
its locked source and commit and observes Git's clean-tree status.
For a path dependency it verifies the view target, whose contents can change.

Use `simple pkg verify @scope/name --registry=ID --generation-parent=DIR` to
stream and check the files listed in an active managed registry receipt.
Supply the absolute path to the owned installed package slot. A graph check
covers the receipt-listed files of each node. The command checks exact
lengths and SHA-256 without fetching anything. It reports byte integrity for
listed members under the managed-store ownership model. Policy freshness,
file modes and extra files are outside this check. Older receipts remain
readable for activation and need a new generation for per-member proof.
The Windows native regression verified a four-file package and a
four-package graph. It rejected a same-size payload change in each case.
Workspace verification also selected one locked dependency by name and
reported its dirty Git view without rewriting the lock.

To search an imported registry snapshot, use its trusted binding and metadata
directory. Search checks signed metadata and moderation before reporting matches.

```text
simple pkg search greeting --registry=simple.fixture --registry-binding=/absolute/binding.sdn --registry-snapshot-dir=/absolute/snapshot --kind=library
```

The result lists matching allowed versions. A missing referenced object fails
the search. See the [offline search profile](../../../05_design/infra/package_registry_offline_search_v1.md)
for its scan limits.

---

## Building Distribution Packages

A registry `.spk` is a tar/gzip archive built from a declared payload. The
packer generates `metadata/package.sdn` and `metadata/integrity.sdn`. Build the
payload first and list its relative paths and modes in `pack.sdn`. This example
packs a Windows library variant containing one Simple source file.

```sdn
schema: simple-package-pack-plan/1
descriptor:
  package:
    schema: simple-package/1
    registry: simple.official
    name: "@alice/greeting"
    version: "1.0.0"
    kind: library
  archive:
    format: simple-spk-archive/1
    container: tar
    compression: gzip
  artifact:
    role: distribution
  platform:
    host: x86_64-pc-windows-msvc
    profile: release
  compatibility:
    package_epoch: 3
  dependencies: []
entries:
  - path: lib/greeting/greeting.spl
    mode: 420
```

Place the file in `payload/lib/greeting/greeting.spl`, then pass absolute paths to the packer and
inspect the result. Set the variant to the host and ABI the payload was built
for. A pack receipt records the archive digest and size. `--release-sidecar`
prints metadata for a separate admission step and requires the explicit dependency array shown above.

```powershell
$project = (Get-Location).Path
simple pkg pack "--plan=$project/pack.sdn" "--payload-root=$project/payload" "--output=$project/greeting.spk" --target=x86_64-pc-windows-msvc
simple pkg inspect --archive "$project/greeting.spk"
```

The standalone release packager also delegates to this packer. It consumes an
explicitly built payload, and release admission checks version and qualification
against their existing authorities. Large compiler and SDK archives still need
streaming decompression and installation qualification.

## Installing Packages

### Project dependencies

From a project with `package.sdn`, run `simple pkg install` to install declared
Git and path dependencies. Add `--dev` to include development dependencies.
Use `--frozen` to require an exact matching `package.lock.sdn` and keep it
unchanged. `--dry-run --json` validates the same inputs without creating a view
or writing a lockfile.

```text
simple pkg install --dev
simple pkg install --dev --frozen
simple pkg install --dev --frozen --dry-run --json
```

The top-level `simple install` command uses `package.sdn` when present and accepts
an existing `simple.sdn` project as well. It includes development dependencies
and preserves `simple.lock`. It writes real package views to `packages/` for
`package.sdn` or `simple_modules/` for `simple.sdn`.

The `spm install` compatibility command uses `spl_modules/` for project
views and shares `package.lock.sdn`. Its direct registry selectors use
`@scope/name`. `spm pack` takes the same explicit pack plan and payload root
as `pkg pack`. See the [manual and test evidence](../../../03_plan/agent_tasks/simple_registry_package_distribution.md)
for the qualification status of each entrypoint.

### Signed registry packages

Select an explicit trusted binding and install the package by scoped name.
The following command uses a locally created signed fixture. The paths refer
to an expected binding, an existing release version manifest, and the fixture
snapshot. [Fixture setup](../../../../test/fixtures/pkg/README.md).

```text
simple pkg install @ormastes/greeting@1.0.0 --kind=library --registry=simple.fixture --registry-binding=<binding.sdn> --registry-snapshot-dir=<snapshot> --toolchain-version=<version.sdn>
```

The client verifies the signed metadata and policy, chooses the exact host
variant, and checks the archive digest before making an installation active.
It reports `activated` for a new generation and `already_active` when the same
verified generation is current. The managed store holds an `active.sdn`
receipt and the payload it references. The development `registry/` submodule
holds catalog source and is optional at install time.

## Registering a Publisher Repository

Put the scoped package name in the publisher project's `package.sdn`. For a
personal GitHub account, use the lowercase repository owner login as the
namespace. The GitHub registration preparer reads the authenticated user and
public repository through an operator-selected GitHub CLI. It requires that
user to own the repository and have administrator access.

```sdn
name: "@alice/greeting"
version: "1.0.0"
```

Clone the registry separately for authoring and point the command to that
absolute checkout. Use your installed GitHub CLI's absolute executable path.

```text
git clone https://github.com/ormastes/simple_registry.git
simple pkg register --repository=https://github.com/alice/greeting --registry-path=<absolute-registry-checkout> --github-cli=<absolute-gh-executable>
```

From the publisher project, this writes `submissions/<request-id>.sdn` in the
registry checkout and returns `prepared`. Submit that data record through a
registry pull request. The registry's review verifies the repository binding
and controls admission. The sample namespace `@ormastes/greeting` was admitted
through data-only review. [Registry admission example](https://github.com/ormastes/simple_registry/pull/4).

## GitHub Registry and Release Status

The `registry/` submodule pins the registry development snapshot to an exact
commit. Ordinary installed clients use an explicit trusted binding and signed
metadata. The upstream development descriptor leaves public installation and
signed publication disabled. [Registry configuration](https://github.com/ormastes/simple_registry/blob/9650bee0cbcec6cf58dac4002a6b0a506a3ed7d7/registry.sdn).

For a qualified release, the publisher builds the declared payload, packs it,
and records the exact archive digest and target. Review then admits the
immutable identity and bytes. A published signed snapshot makes the accepted
release discoverable. Live signed publication, administrator enforcement across
live clients, and large official release downloads remain rollout work.

The Simple release version and support requirements live in `release/version.sdn`
and `release/support.sdn`. Run `simple release products` to project the current
product inventory and required evidence. Its output describes requirements.
Use admitted candidate receipts for support and availability claims. The
[release and registry implementation plan](../../../03_plan/agent_tasks/simple_registry_package_distribution.md)
tracks the candidate-to-promotion cutover and platform verification.

## Local publication preflight

Validate an already-built archive and its canonical release sidecar before a
future submission. Supply the intended identity explicitly:

```bash
simple pkg publish --dry-run --archive=greeting.spk --sidecar=greeting-release.sdn --registry=simple.fixture --package=@fixture/greeting --version=1.2.3 --kind=library
```

The command reads bounded regular files without following the final symlink. It
checks exact archive length/SHA-256, descriptor identity and variant, payload
integrity, safe archive paths, and agreement of embedded/sidecar dependencies.
SDN output reports `status: validated` and readiness
`local_only_not_submitted_or_admitted`; `--json` requests JSON output. The local
buffered limits still apply. Cross-target archives can be checked on the publisher
host without claiming runtime qualification for that target.

The filesystem operations are read-only. The report proves consistency of the
local inputs. Registry submission and admission are separate operations. Keep
the exact validated files for submission. `simple publish` and
`simple spm publish` accept the same options and require `--dry-run`.

## Troubleshooting

| Symptom | Check |
| --- | --- |
| Frozen install refuses the inputs | Check that the selected dev dependency mode and manifest bytes match `package.lock.sdn`. |
| Registration reports a repository mismatch | Use the exact canonical URL of the authenticated personal user's public repository. |
| Archive verification fails | Check the signed artifact variant and expected digest against the bytes supplied. |
| Signed fixture is expired | Generate a fresh fixture before the test and use an isolated store for the new snapshot. |

## Related Files

- Package script: `scripts/package-dist.spl`
- Distribution config: `simple.sdn`
- Release workflow: `.github/workflows/release.yml`
- Publish workflow: `.github/workflows/publish.yml`

## Pack a larger declared payload

```text
simple pkg pack --streaming-stored --plan=/absolute/pack-plan.sdn --payload-root=/absolute/payload --output=/absolute/output/tool.spk --target=x86_64-pc-windows-msvc --release-sidecar
```

The stored gzip profile uses bounded chunks and deterministic gzip framing.
Stored blocks add a small framing overhead to the USTAR payload. The profile
caps output at 512 MiB and expanded archive input at 1 GiB. Supply a stable,
owned payload root and destination parent. The input reader opens each planned
file beneath that root and refuses symlinks or reparse points in the path.

Select `--streaming-fixed` to use deterministic 32 KiB DEFLATE blocks. Each
block uses fixed Huffman compression when it takes fewer bytes and stored
encoding otherwise. Both options produce the same tar/gzip package format.
The packer reports the exact compressed length and digest for either option.
The native Windows fixture checked deterministic output, independently decoded
the gzip and tar, and installed the mixed fixed/stored archive from a signed
local snapshot. Its 1,048,605-byte fixture payload produced a 550,728-byte
archive. That ratio is specific to the fixture.

The packer hashes the planned files before building the integrity table. It
checks the hashes again while writing the archive to a private stage. It then
syncs and independently reads back the staged bytes before publishing the
`.spk` with no replacement. `--release-sidecar` emits the canonical sidecar for
the exact file published. Native Windows qualification passed a 17 MiB payload
and an exact sidecar check for the greeting package.

## Prepare a publisher release request

After packing and locally validating exact archive/sidecar bytes, prepare a
bounded data-only proposal for registry review:

```text
simple pkg publish --prepare-submission --archive=greeting.spk --sidecar=greeting-release.sdn --registry=simple.fixture --package=@ormastes/greeting --version=1.0.0 --kind=library --repository=https://github.com/ormastes/greeting --tag=v1.0.0 --asset-url=https://github.com/ormastes/greeting/releases/download/v1.0.0/greeting.spk --proposal-output=/absolute/owned/output/request.sdn
```

Use an actual canonical publisher repository and an independently frozen release
tag. The asset URL must identify the exact same owner/repository/tag. The shared
GitHub Releases URL validator checks syntax locally. Registry review still needs
to verify repository ownership, the tag, and the remote asset bytes.
The prepared proposal contains the complete locally validated release sidecar,
selected archive digest/length/location, raw sidecar digest/length, repository and
tag. Its request ID is SHA-256 of canonical proposal bytes. It is explicitly
`prepared` with `local_unverified` authority. The current local validator accepts
archives up to 16 MiB compressed.

The absolute output must have an existing real non-root parent whose ancestors
remain owned/stable during the operation. Creation is exclusive; an exact retry
returns the same ID without rewriting the file, while a differing existing file
is refused. SDN is the default report, with `--json` available for orchestration.
`--dry-run` remains read-only and cannot be combined with preparation options.
There are no credentials, uploads, GitHub PR writes, install or activation effects.

The native Windows regression passed request creation, exact retry and mtime
preservation, foreign origin rejection and conflicting output refusal.

```text
python test/fixtures/pkg/verify_windows_package_cli.py /absolute/native-simple publish
```

## Review prepared submission inputs

```text
simple pkg review-submission --request=/absolute/request.sdn --namespace=/absolute/reviewed-ledger/namespaces/ormastes.sdn --github-cli=/absolute/trusted/gh --json
```

Supply the reviewed official namespace file and a trusted GitHub CLI executable.
The command validates the request against the ledger before it asks GitHub for
the approved repository's stable owner and repository IDs. The selected ledger
path supplies local review authority and must come from the reviewed revision.

A successful `review_inputs_valid` report includes the request and package
identity, the observed `github_owner_id` and `github_repository_id`, and the
outstanding publication evidence. Publisher authorship,
archive qualification, moderation, and admission require their own evidence.
The command performs a bounded repository GET and leaves the reviewed inputs
and GitHub state intact.

The native POSIX mock fixture covers invalid input before the GET, exact
arguments, stable-owner transfer refusal and unchanged input bytes. Windows
execution needs an equivalent executable mock or an approved live repository
read. The Windows client passed the live repository lookup for the official
greeting request and rejected a changed owner ID. POSIX mock and SSpec runs
remain pending.

### Match immutable remote metadata

Add `--approved-source-commit=<full-lowercase-Git-object-ID>` to the review
command to compare GitHub's release, selected asset and exact tag against an
independently approved source commit. The collector uses one repository GET,
one release GET, one tag reference GET and up to eight same-repository tag
object GETs. Each response is bounded to 256 KiB and 15 seconds.

A matched report includes `remote_metadata_matched`, the release and asset
IDs, and the approved commit. Archive and sidecar byte verification, runtime
qualification, moderation, and admission remain required. The controlled
mock fixture checks accepted metadata and refuses mutable releases, drafts,
wrong digests and moved tags. This fixture passed with the native Windows
client and scoped mock launcher. Live release-asset verification is pending.
The same native client reported the expected stable owner and repository IDs
for the registered greeting package in a live GitHub repository lookup.

The RC.71 interpreter SSpec run stopped in `test_db_lane_main.spl` before
executing the assertions, with `invalid operands for <=`. The native mock
qualification is the separate runtime check for this operation.

```text
python test/fixtures/pkg/verify_review_remote.py /absolute/native-simple --request=/absolute/request.sdn --namespace=/absolute/ormastes.sdn --observations-dir=/absolute/owned/rest-fixtures --approved-source-commit=cccccccccccccccccccccccccccccccccccccccc
```

On Windows, pass `--mock-launcher` with the executable built from
`test/fixtures/pkg/review_mock_launcher_windows.c`. The launcher smoke test
verified exact argument handling and exit propagation through the Python mock.

---

## Native Executable, Library, and Self-Installing SPK Workflows (All Platforms + SimpleOS)

Alongside canonical distribution `.spk` (`simple-spk-archive/1` tar/gzip), the package manager and `src/app/spk_stub/` support native SPK1 containers across Linux (GNU/musl), Windows (MSVC/GNU), macOS, FreeBSD, Wasm, and SimpleOS (`x86_64/aarch64/riscv64/riscv32-unknown-simpleos`):

1. **Pack a standalone executable (`spk-executable/1`) or stubless library (`spk-library/1`):**

```text
simple pkg pack --format=executable --target=aarch64-unknown-linux-gnu --stub=/path/to/spk_stub --resource=app/program=/path/to/my_app --output=/tmp/my_app.spk
simple pkg pack --format=library --target=aarch64-unknown-simpleos --resource=lib/core.smf=/path/to/core.smf --output=/tmp/my_lib.spk
```

2. **Pack a WP6 offline self-installer (`spk-installer/1`):**
   Embeds the canonical `.spk` with RLE compression disabled (`installer/package.spk`) plus any offline closure dependencies (`installer/closure/<sha512>.spk`):

```text
simple pkg pack --format=installer --target=aarch64-unknown-linux-gnu --stub=/path/to/spk_stub --archive=/tmp/sdk.spk --output=/tmp/simple_setup
```

3. **Inspect any container without launching:**

```text
simple pkg inspect --archive /tmp/simple_setup
```

4. **Install from an authenticated archive or standalone setup (`SHA-512` + `ML-DSA-87` / dual `Ed25519+ML-DSA-87`):**

```text
simple pkg install --archive=/tmp/sdk.spk --detached-manifest=/tmp/sdk.v2.sdn --trust-root=/tmp/root.sdn --prefix=/opt/simple
/tmp/simple_setup --inspect
/tmp/simple_setup --unattended --prefix=/opt/simple --detached-manifest=/tmp/setup.v2.sdn --trust-root=/tmp/root.sdn
simple pkg rollback --prefix=/opt/simple --package=@alice/sdk --generation=<gen-id>
simple pkg uninstall --prefix=/opt/simple --package=@alice/sdk
```

Loose unauthenticated `--archive` installs are refused fail-closed (`unauthenticated_loose_archive`). On SimpleOS, `pkg inspect` and `spk_simpleos_adapter` target `/usr/bin`, `/bin`, `/sys/apps`, and `/SYS/SIMPLETOOL.SDN`. See [Secure Coding Guide — SPK release signing and first install](../../crypto/secure_coding.md#11-spk-release-signing-and-first-install).
