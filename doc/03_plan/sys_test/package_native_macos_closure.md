# Native Apple Silicon macOS compiler package closure acceptance

## Qualification scope

The exact opt-in spec extends the existing native compiler closure oracle to
`aarch64-apple-darwin`. It requires native Apple Silicon arm64 macOS, not
Rosetta, and thin little-endian Mach-O 64-bit ARM64 executable headers for
both the approved package client and compiler. A fat/universal binary or
a Mach-O library is intentionally outside this fixture contract.
The package host selector knows this target spelling, but no macOS channel
support is established by this test design; release support remains governed
by the existing release policy and actual receipts.

## Independently admitted fixture

Provision a stable absolute operator-controlled fixture directory containing:

- `client`: independently approved native package manager client.
- `compiler`: exact approved Phase 4 Apple Silicon compiler executable.
- `legacy-bootstrap.tar.gz`: independently approved original distribution notice archive.
- `toolchain-version.sdn`: approved toolchain compatibility manifest.
- `expected.sdn`: reviewed record binding all four inputs.

Use schema `simple-package-native-macos-closure-fixture/1`, the exact lowercase
SHA-256 text fields `client_sha256`, `compiler_sha256`,
`legacy_archive_sha256`, `toolchain_sha256`, the text field `version`,
and integer fields `compiler_abi` and `package_epoch`.
Keep the approved expected-record digest independently outside the fixture.
Audit source, producer, signing and compatibility evidence before accepting
the record. Keep inputs unchanged during qualification.

Set `SIMPLE_PKG_NATIVE_MACOS_CLOSURE_FIXTURE_ROOT` to the absolute fixture
directory, `SIMPLE_PKG_NATIVE_MACOS_CLOSURE_EXPECTED_SHA256` to the independent
record hash, and `SIMPLE_PKG_NATIVE_MACOS_CLOSURE_PYTHON` to an explicit absolute
trusted Python 3.11+ executable. Provision Git, OpenSSL and Apple's local
`/usr/bin/codesign` on the trusted host. The native observed-process provider
inherits the trusted parent environment. The oracle creates an isolated HOME
and explicit user/worktree storage roots for package and Git subprocesses.

Select the exact fixture path from the repository root using the approved
macOS FullCLI with a working native observed-process provider:

```text
simple test test/03_system/app/pkg/feature/fixtures/package_native_macos_closure_spec.spl --native-backend=llvm --assert-ran --no-cache --no-db --no-session-daemon --sequential --keep-artifacts
```

The oracle performs real local pack and signed offline installation, verifies
the active pointer selects the expected exact archive and snapshot and the
adjacent generation receipt has its bound digest. It compares every installed
file with the five expected archive members, rejects extra directories and
nonregular entries, checks installed mode 0755, and invokes
`/usr/bin/codesign --verify --strict` on the installed compiler.
It then invokes the relocated installed compiler version and a fresh
Git-tracked Hello. Require the exact closure, native target/mode and local
signature receipts, bounded successful exit and retained scratch logs.
No remote package origins or publication are used.

The code-signature check validates locally installed exact bytes, not
Developer ID, notarization, Gatekeeper distribution approval, all runtime
dependencies or broader product qualification. A native macOS host is
mandatory; a cross build or synthetic header fixture is not qualification.
The overall deadline is 55 minutes and each command has a five-minute
deadline. On missing prerequisites fail the explicitly selected scenario.
This acceptance is AUTHORED_UNRUN until admitted artifacts execute on macOS.

The cross-platform Python oracle self-check tests the strict native header
predicate against truncated, fat, x86-64, and non-executable Mach-O inputs:

```text
python test/fixtures/pkg/verify_compiler_registry_install.py --self-check
```

This self-check is an independent assertion check, not a package installation
or native macOS receipt.
