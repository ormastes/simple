# Install and repeat an exact signed offline package

**Status: Windows package activation and no-op verified independently.** The
compiled scenario activated the signed package with the `515ecb333b3` client.
Its recursive lookup failed to find the committed receipt on the long path.
A separate direct check confirmed the exact installed bytes and that a second
install preserved the bytes and modification time of the 288-character
`active.sdn` path. The fixture now declares the independently calculated
generation slot for root-relative reads. It uses the Windows file timestamp
to check that the pointer remains untouched. The updated scenario still
requires a native run.

Scenario source
[`package_manager_signed_offline_manual_spec.spl`](../../../../../../test/03_system/app/pkg/feature/package_manager_signed_offline_manual_spec.spl).

Select this suite by its exact path after preparing a fresh fixture. It requires
an absolute `SIMPLE_PKG_SIGNED_FIXTURE_ROOT`; absent configuration fails rather
than skips or passes. The earlier seven-case manual suite is unchanged.
The [shared test plan](../../../../../03_plan/sys_test/package_manager_manual.md#signed-offline-fixture-opt-in)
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
The scenario checks those bytes and the exact archive object before installing.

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

After waiting 1.1 seconds to cross the shared stat owner's whole-second
precision boundary, run the exact same install again. Require `already_active`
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
One discovery walk searches only the freshly created small store and requires
exactly one activation pointer. It never scans an ambient user store. The active
reader verifies the committed generation receipt hash before exposing payloads.

The source has normal BDD `step(...)` labels and typed exec captures. Missing
fixtures, unsupported runtime/provider, stale signatures, bad bytes, and command
failures remain explicit failures. Docgen, native execution, and maintenance
review are pending; no capture or generated receipt is fabricated here.

</details>
