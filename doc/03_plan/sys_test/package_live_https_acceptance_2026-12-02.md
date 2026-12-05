# Live signed registry read-only installation acceptance

Status, 2026-12-02: authored and unexecuted. No live publication, approved
catalog origin, or qualified native runner was available for this work.
This acceptance suite is separate from the local HTTPS loopback and
signed offline fixtures. It covers PKG-02 and INSTALL-01 for a real
operator-approved, published, dependency-free library.

## Independent prerequisites

- Admitted, source-matched Windows FullCLI and native AOT SSpec runner with
  the explicit child environment provider and HTTPS transport provider.
- Public read-only HTTPS origin already provisioned and independently
  approved by the operator, using the real catalog and role keys. The native
  HTTPS provider must already trust its certificate. This suite makes no
  changes to trust or remote state. The fixture requires a dotted origin
  hostname or canonical IPv4 literal and rejects loopback or unspecified dial
  addresses and local host aliases. Use the separate loopback HTTPS fixture
  for local transport checks.
- One admitted release with a known Windows-compatible distribution variant,
  no dependencies, and a small nonempty original publisher library payload.
- Independently expected snapshot and archive SHA-256, approved client
  binding, and matching installed toolchain version bytes. Neither the
  successful CLI response nor its installed files may supply the oracle.

## Fixture directory and exact CLI invocation

Prepare a fresh, absolute real fixture directory containing these four files:

| File | Contents |
| --- | --- |
| `binding.sdn` | The exact bounded registry client binding approved by the operator for the live HTTPS endpoint. Use the existing `simple-registry-client-binding/1` format and actual public role keys and endpoint address. |
| `toolchain-version.sdn` | The independently selected exact admitted toolchain version manifest, at most 64 KiB. |
| `expected-payload.bin` | The original publisher bytes of a known nonempty library member, at most 64 KiB, obtained independently of the tested install. |
| `expected.sdn` | Bounded text record with the fields below. |

The `expected.sdn` record uses schema `simple-package-live-https-fixture/1`
and these exact text fields:

- `registry`, `package`, `version`: approved registry ID, explicit
  `@namespace/package` and exact semantic version.
- `archive_sha256`, `snapshot_sha256`: independently verified archive
  digest and currently expected signed snapshot digest from the approved
  publication record. A changed live snapshot makes this exact-snapshot
  qualification fail and requires a newly reviewed fixture.
- `binding_sha256`, `toolchain_sha256`, `payload_sha256`: lowercase
  SHA-256 of the three independent fixture files.
- `payload_relative_path`: the known archive member under `lib/`.
- `generation_slot`: independently expected lowercase SHA-256 of the
  exact canonical SDN generation-slot record. For a library that record is
  ordered as host, package, phase (null), profile (release), registry, role
  (distribution), using the independently known selected host. The existing
  [offline manual test plan](package_manager_manual.md) describes the
  corresponding independent slot oracle. Do not derive this value from the
  installation being tested.

Set `SIMPLE_PKG_LIVE_FIXTURE_ROOT` to the exact absolute fixture directory,
`SIMPLE_PKG_LIVE_EXPECTED_SHA256` to the independently operator-approved
SHA-256 of exact `expected.sdn` bytes, and `SIMPLE_PACKAGE_CLI` to the
exact source-matched admitted native package CLI image. Retain the expected
record pin independently of the directory supplied to the test; do not
generate it after receiving that directory. The existing qualification
procedure must establish the selected image digest and producer separately.

Select only this opt-in suite, from the source checkout. The runner's shared
`fixture_discovery.spl` excludes the complete `fixtures/` path segment from
ordinary directory discovery; both filesystem and manifest routes preserve
explicit selection. The `# @platform: windows` marker records the native
child-environment provider's host applicability.

```text
simple test test/03_system/app/pkg/feature/fixtures/package_manager_live_https_manual_spec.spl --native-backend=llvm --assert-ran --no-cache --no-db --no-session-daemon --sequential --keep-artifacts
```

The scenario fails if an explicit fixture, independent expected-record pin,
or admitted CLI selection is missing. It copies the independently checked binding and toolchain bytes into
fresh owned local stores, using no remote write operations or package code
execution. Both CLI install invocations use normal production HTTPS lookup
and exact version selection with bounded process execution, with no offline
snapshot argument. A success requires the actual JSON status and archive
digest, the verified local active pointer and receipt member bytes, original
expected payload bytes, and an exact unchanged pointer on the repeat.

The runner retains bounded first and repeat stdout/stderr files and the local
stores at its unique `build/test-artifacts/03_system/app/pkg/feature/live-https-*`
directory. Collect actual case counts, exit codes, snapshot and archive
identities, source/producer/provider bindings and the SSpec maintenance scan.
This test establishes live read-only installation acceptance for that exact
approved fixture only. It does not qualify publication, moderation,
publisher admission, or network transfer counters.
