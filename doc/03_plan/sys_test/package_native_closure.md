# Native compiler package closure acceptance

## Qualification scope

The opt-in `test/03_system/app/pkg/feature/fixtures/package_native_closure_spec.spl`
qualifies a Windows x86-64 MSVC Phase 4 compiler package using real pack,
signed offline install and installed executable invocations. It uses the
existing independent Python archive/process fixture. It requires an admitted
Windows AOT runner with the explicit child-environment capture provider.
The shared fixture discovery rule excludes the fixtures path from broad suites.
The native fixture does not substitute synthetic host selection for executable
qualification. Additional Linux/macOS/BSD, DLL relocation and other product
dependency closures have separate qualification requirements.

## Independently admitted fixture

Provision a stable operator-owned absolute fixture directory with these fixed names:

- `client.exe`: admitted package manager client.
- `compiler.exe`: exact approved Windows compiler executable.
- `legacy-bootstrap.tar.gz`: independently approved notice source archive.
- `toolchain-version.sdn`: approved installed toolchain compatibility manifest.
- `expected.sdn`: reviewed expected record binding all four input files.

The expected record uses schema `simple-package-native-closure-fixture/1`
and the text fields `client_sha256`, `compiler_sha256`,
`legacy_archive_sha256`, `toolchain_sha256` and `version`.
Set the integer fields `compiler_abi` and `package_epoch` to the admitted
compatibility values. Every SHA-256 value is exactly 64 lowercase hexadecimal
characters calculated independently from the approved bytes. Audit source and
producer receipts before accepting the record, and keep its independent digest
out of the fixture directory. Keep all inputs unchanged until the suite ends.

Configure:

- `SIMPLE_PKG_NATIVE_CLOSURE_FIXTURE_ROOT`: the absolute fixture directory.
- `SIMPLE_PKG_NATIVE_CLOSURE_EXPECTED_SHA256`: independently approved
  expected-record hash.
- `SIMPLE_PKG_NATIVE_CLOSURE_PYTHON`: explicit absolute trusted Python
  executable; provision the existing Git and signing-fixture tools locally.

Select the exact spec with the admitted FullCLI, using the native Windows
backend and real execution:

```text
simple test test/03_system/app/pkg/feature/fixtures/package_native_closure_spec.spl --native-backend=llvm --assert-ran --no-cache --no-db --no-session-daemon --sequential --keep-artifacts
```

The SSpec creates a unique scratch root. The oracle pins the input hashes
before executing them, builds a signed local fixture, and uses separate
user/worktree stores. Require the exact five regular archive members in the
installed generation, with independently streamed packed member lengths and
SHA-256 digests checked against every installed file, including both metadata
members. The original compiler and notice digests are also checked. The
installed compiler must report the exact approved version and execute a
fresh Git-tracked Hello which emits the expected complete output line.
The SSpec checks the retained process exit, bounds, and exact success line.
Keep the scratch root and oracle logs for review. Missing prerequisites or
wrong identities fail the selected test.

The total capture deadline is 55 minutes; strict oracle command timeouts are
five minutes. The fixture uses no remote package origin and makes no release
or publication changes. Report actual pass/fail/skip counts after execution.

The independent oracle can be checked without a native executable:

```text
python test/fixtures/pkg/verify_compiler_registry_install.py --self-check
```

Require exact bytes to pass and same-length corruption/deletion of each
metadata member, changed/deleted notice and additional members to fail.
