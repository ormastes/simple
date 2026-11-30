# Signed registry fixture

## Native HTTPS streaming regression above 3 MiB

`verify_https_stream_install.py` generates a deterministic 4,198,743-byte canonical
stored-gzip USTAR package and independently signed metadata through the existing
fixture owner. Supply an owned loopback certificate/key with IP SAN `127.0.0.1`.
For native execution its issuer must already be trusted by the selected native
TLS provider. The driver never imports certificates, changes OS trust, disables
TLS verification, or selects an insecure fallback. Provision that trust outside
this test in a disposable owned runner; do not use a production certificate/key.

```text
python test/fixtures/pkg/verify_https_stream_install.py /absolute/native-simple --target x86_64-pc-windows-msvc --tls-cert /absolute/owned-loopback-cert.pem --tls-key /absolute/owned-loopback-key.pem
```

The actual native client uses direct HTTPS signed discovery and artifact routes,
an explicit binding, and a fresh isolated store. Assertions check installed binary
payload bytes, activation-pointer bytes/mtime, zero additional artifact requests
on warm no-op, and refusal without activation for short, oversized and wrong bodies.
The wrong body has the expected length but differs from the signed archive digest.
Logs and the archive are retained under the printed fixture directory; ephemeral
registry signing keys are removed. No offline import substitutes for HTTPS.

Add `--self-check` for a fixture-only run using Python's isolated certificate input.
This compares the exact TLS route bytes, including the generated detached
signature bytes. Native installation and system trust are covered by the full
fixture above. The binary
argument is only existence-checked in this mode. Fixture-only check passed with
archive SHA-256 `1f8609417f88858139349af3fa2127f759960beb94314ea15b5b44634a010127`;
native execution remains pending the qualified TLS/provider binary and trust setup.

`signed_registry.py` is an independent test oracle for the package manager.
Use an archive whose descriptor names registry `simple.fixture` and package
`@ormastes/greeting@1.0.0` with kind `library`. Specify the same target
triple that the archive declares.

```text
python test/fixtures/pkg/signed_registry.py path/to/greeting.spk --target x86_64-unknown-linux-gnu
```

The fixture binds to loopback, generates ephemeral Ed25519 keys and a local
TLS certificate, and prints the absolute client binding and certificate
paths. Use a fresh `SIMPLE_USER_STORAGE_ROOT` for each fixture run. Select
the emitted certificate through the test client's isolated trust inputs and
keep the server running during the client command.

```text
simple pkg install @ormastes/greeting@1.0.0 --kind=library --registry=simple.fixture --registry-binding=/absolute/binding.sdn --toolchain-version=/absolute/version.sdn
```

`--self-check` verifies the signatures with OpenSSL and fetches all published
responses over certificate-verified loopback TLS from an independent Python
client. This checks the fixture protocol bytes. The actual CLI run supplies
the installation evidence.

## Signed offline snapshot import

The production offline provider uses an explicit `--registry-snapshot-dir=DIR`
alongside the existing trusted binding and toolchain version inputs. It reads
only the fixed `snapshot.sdn` and `snapshot.ed25519` names and authenticated
`objects/sha256/<digest>.sdn` / `.ed25519` metadata. Place each archive at
`objects/sha256/<archive-sha256>.spk`; signed HTTPS locations are never treated
as local filenames. Export the independently signed fixture into a new
directory with this command.

```text
python test/fixtures/pkg/signed_registry.py /absolute/greeting.spk --target x86_64-pc-windows-msvc --offline-dir /absolute/snapshot
```

The output supplies the absolute binding and snapshot paths. The fixture
uses ephemeral keys and signs a 15-minute lease. Use a fresh package store
when regenerating a fixture at the same generation.
Add `--deny-package` to sign a policy that refuses the greeting package.

```text
simple pkg install @ormastes/greeting@1.0.0 --kind=library --registry=simple.fixture --registry-binding=/absolute/binding.sdn --toolchain-version=/absolute/version.sdn --registry-snapshot-dir=/absolute/snapshot
```

No server or OS certificate change is needed for this command. Signature,
digest, compatibility, expiry, persistent rollback floor, policy and atomic
activation checks remain enabled. Missing or expired offline inputs fail;
there is no network fallback or claim of live knowledge of newly issued bans.

`test/diagnostic/package_registry_local_fixture_probe.spl` accepts an absolute
fixture directory through `SIMPLE_PKG_SIGNED_FIXTURE_ROOT`. Pass the
directory exported by `--offline-dir`. It calls production
offline planning/apply, checks real installed payload bytes and the unchanged
active generation on repeat, and refuses snapshot/archive tampering and expiry.
The diagnostic's explicit fixture platform is not host qualification. Authored
checks require execution evidence before any pass claim.

## Signed dependency graph regression

Run the independent graph fixture with a native package client, Python and
OpenSSL. The target must match the host where the client executes.

```text
python test/fixtures/pkg/verify_graph_install.py /absolute/path/simple --target x86_64-pc-windows-msvc
```

The fixture signs a dependency diamond across four release shards and creates
deterministic package bytes with the Python tar and gzip libraries. It verifies
leaf-to-graph and graph-to-leaf transitions through one activation pointer, an
unchanged repeat, refusal of a corrupt dependency without changing the active
pointer, and selection of an older dependency after the newer release is denied.
The script prints the retained fixture path. Its temporary signing keys are
removed after the run.

Run the exact-lock contract separately by adding `--frozen-contract`. It
records a lock, replays it into a fresh store under a newer signed snapshot,
and checks the installed dependency bytes. The newer, unlocked release has
no sidecar object in that snapshot. The fixture also checks an unchanged
repeat, a missing lock, edited dependency edges, mismatched request inputs
and a current denial of the locked version.
