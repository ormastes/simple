# Native Linux GNU compiler package closure acceptance

## Qualification scope

The opt-in `test/03_system/app/pkg/feature/fixtures/package_native_linux_closure_spec.spl`
extends the existing Windows closure oracle to the supported
`x86_64-unknown-linux-gnu` target. The host must be native Linux x86-64
with GNU libc and both executable inputs must be little-endian x86-64 ELF64.
Host detection and actual installed execution, not a synthetic target selection,
establish the package result. This is package qualification only; it does not
replace full bootstrap or whole-test channel admission requirements.

## Independently admitted fixture

Provision an absolute operator-owned stable fixture directory:

- `client`: approved Linux native package manager client.
- `compiler`: approved Phase 4 Linux GNU compiler executable.
- `legacy-bootstrap.tar.gz`: approved original distribution notice archive.
- `toolchain-version.sdn`: approved installed compatibility manifest.
- `expected.sdn`: reviewed expected record binding all four files.

Use schema `simple-package-native-linux-closure-fixture/1`, text fields
`client_sha256`, `compiler_sha256`, `legacy_archive_sha256`,
`toolchain_sha256`, `version`, and integer fields `compiler_abi` and
`package_epoch`. All hashes are exact lowercase SHA-256; keep the expected
record hash independently outside the fixture. Audit producer receipts before
approval and leave approved inputs unchanged throughout the test.

Set `SIMPLE_PKG_NATIVE_LINUX_CLOSURE_FIXTURE_ROOT` to the absolute fixture
directory, `SIMPLE_PKG_NATIVE_LINUX_CLOSURE_EXPECTED_SHA256` to the independent
record hash, and `SIMPLE_PKG_NATIVE_LINUX_CLOSURE_PYTHON` to an absolute trusted
Python 3.11+ executable. Provision Git and OpenSSL from the trusted operator
PATH; do not set Python optimization or injection environment variables. This
native observed-process provider inherits the trusted parent environment;
the oracle itself gives package and Git subprocesses an isolated HOME and
explicit user/worktree store roots.

Select the exact opt-in spec from the repository root on admitted Linux
FullCLI (native observed-process provider required):

```text
simple test test/03_system/app/pkg/feature/fixtures/package_native_linux_closure_spec.spl --native-backend=llvm --assert-ran --no-cache --no-db --no-session-daemon --sequential --keep-artifacts
```

The independent oracle compares the exact five archive members with all
installed files, including lengths and SHA-256 of metadata and notices;
requires exact compiler digest and executable mode 0755; then executes
the installed compiler version and a fresh Git-tracked Hello. It performs
a signed offline install, with no remote package origin or publication.
Require exact closure and Linux target/mode success lines and successful
bounded exit. Keep the unique scratch root and logs. Missing prerequisites
fail the selected suite. Capture deadline: 55 minutes. Per-command deadline:
five minutes. This acceptance scenario is AUTHORED_UNRUN until an admitted
Linux runner and approved fixture execute it.

Run the existing independent oracle self-check separately:

```text
python test/fixtures/pkg/verify_compiler_registry_install.py --self-check
```

On POSIX its mode negative check changes the executable mode to 0644 and
requires refusal. This oracle check is not a package installation receipt.
