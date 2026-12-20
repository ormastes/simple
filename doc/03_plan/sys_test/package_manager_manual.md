# Package manager installation and registration manual tests

Latest runtime attempt: the documented fresh-inventory unit-directory route
timed out at 180 seconds before any spec verdict, after five inventory decode
pass starts. Sources remained frozen. See
[the diagnostic record](../../bug_report/package_manager_candidate_execution_2026_11_30.md).
The manual was not rerun against the same unchanged startup path.
Discovery and routing supplied no execution, capture, maintenance, or coverage
verdict.

Status, 2026-12-01. The standalone native docgen rendered seven regular and one
signed offline scenario with zero stubs. The mirrored manuals combine the
operator procedures and the generated steps and expected results. Passing
SSpec receipts, runtime captures, and `sspec-maintain scan` remain outstanding.
The standalone native generator and the older full-CLI docgen attempt have
separate evidence.

Acceptance audit, 2026-12-02, release source `879f159a34a`. The same eight
scenarios remain present. The RC.72 Windows GNU interpreter attempt reached
its 120-second outer timeout without a scenario verdict. The canonical
FullCLI slot and current pointer are still absent. The installed standalone
test runner has Stage 2 candidate lineage; it does not independently qualify
the source-matched native producer. Keep executable acceptance deferred until
a qualified producer and runner are available.

## Candidate diagnostic and concrete startup defect

One invocation used
`D:/t/p4-msvc-rc/release/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe spipe-docgen --help`
from the isolated package-registry worktree, with `SIMPLE_LIB` pointing to its
`src` and `SIMPLE_CACHE_DIR` pointing to
`build/package-manual-diagnostic/cache`. The parent checked SHA-256
`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`
against the adjacent `PROVENANCE.sdn` (Phase 4 full CLI, source `8d226d6a95b`).
No separate admission was established; this is candidate diagnostic evidence.

Concrete defect/todo: `spipe-docgen --help` triggers broad source loading rather
than bounded help startup. Observed closure: 2,069 files; loaded source count:
2,844; parse progress still 328/2,069 at 34,311 ms. The owned diagnostic process
was stopped after this bounded observation, exit 1. No help text, generated
manual, spec execution, or maintenance verdict was produced. Repair native
cached docgen/help dispatch before treating this as a normal manual-generation
path. Do not repeat this unchanged diagnostic. This is not an SSpec failure.

Executable owner: `test/03_system/app/pkg/feature/package_manager_manual_spec.spl`.
Manual mirror: `doc/06_spec/03_system/app/pkg/feature/package_manager_manual_spec.md`.
Captures/retained owned fixtures:
`build/test-artifacts/03_system/app/pkg/feature/package_manager_manual/`.

| Requirement | Contract | Scenario | Current coverage boundary |
|---|---|---|---|
| REQ-PKG-MANUAL-001 | Create publisher repository with real package content | Create repository, commit, independently read committed source with Git | Local host Git fixture; no remote GitHub creation claim |
| REQ-PKG-MANUAL-002 | Submit unverified local development registration and retain request identity | Production `register_local_submission`, independently parse persisted SDN, assert identity/status/authority, retry idempotently | No publisher authentication, namespace admission, or public registration claim |
| REQ-PKG-MANUAL-003 | Install actual payload, fail without fabricated success | Production `do_install`, read installed file/lock; unsupported registry refusal; missing archive exits nonzero | Local development path installs only; no authenticated archive claim |
| LOCK-01 | Replay exact Git commit on cold and warm cache after branch movement | Real two-commit Git fixture, production resolver, independent Git HEAD and payload checks | Authored host fixture, execution pending; requires isolated explicit storage |
| INSTALL-01 / PERF-01 | Activate a signed offline release and repeat without rewriting its active pointer | Dedicated `package_manager_signed_offline_manual_spec.spl`; native production CLI in unique child stores; independent archive/payload SHA-256 and bytes; validated generation reader; pointer bytes/hash/root and modification time unchanged | Separate explicitly selected authored suite; external fixture and Windows AOT child-environment provider required; no execution claim |

Run on a qualified self-hosted runtime with Git installed. Set `SIMPLE_BINARY`
to that executable for the command-status scenario. Production installation
currently invokes `ln`, `cp`, and `rm` directly with argument arrays, so
hosts need those tools on `PATH`. Cross-platform success must be
measured rather than inferred. Fixtures use unique directories under the owned
artifact root and remain for diagnosis; no global cache or user directory is
deleted. Git fixture commits disable signing and override author identity only
for that invocation. They never alter user Git configuration.

Registration creates its own local `registry.sdn` with `id: manual.fixture`,
`protocol: 1`, and `status: development`, then calls the production registration
function. Its independent SDN read checks `simple-registry-registration/1`,
request/package/registry/repository identity, `status: submitted`,
`authority: local_development`, and typed `identity_verified: false`. It retries
the same request and checks stable record path/ID plus `reused: true`. No live
registry or GitHub token is used; a declarative repository URL proves no remote
ownership. A submission record does not prove admission or installability.

For Git replay set `SIMPLE_USER_STORAGE_ROOT` to an absolute isolated path
strictly below `build/test-artifacts/03_system/app/pkg/feature/package_manager_manual/`.
The scenario refuses an ambient user cache and does not change process
environment or delete objects. A unique source repository supplies commit A,
then main moves to B. The cold cache must check out A; the warm replay must
retain the same path, HEAD, and source. This calls the resolver, not the full
frozen installer; frozen-input behavior remains in the correctness lane.

The seven regular scenarios cover CLI usage and missing arguments, pack/inspect
and overwrite refusal, repository creation, local installation, local
development registration, cold/warm Git replay with dirty-cache refusal, and
unconfigured registry dependency refusal. Scenarios are independent and do
not share fixture state. Registry installation with an explicit trusted
binding is covered by the separate signed-offline suite. The unconfigured
fixture continues to require failure without fabricated package or lock files.

Primary three flows are visible; refusal detail is folded. Exec capture is
explicit and does not substitute for status/payload assertions. Once an admitted
runtime is available, run native execution once, then:

```text
simple test test/03_system/app/pkg/feature/package_manager_manual_spec.spl --native-backend=llvm --assert-ran --no-cache --no-db --no-session-daemon --sequential --keep-artifacts
simple spipe-docgen test/03_system/app/pkg/feature/package_manager_manual_spec.spl --output doc/06_spec --no-index
simple sspec-maintain scan test/03_system/app/pkg/feature/package_manager_manual_spec.spl
```

Inspect the generated manual for readable steps, folded implementation, correct
captures, zero stubs, and all seven maintenance scores. Retain executed case
counts and failures; loading or listing the source is not SSpec execution.

Missing work: qualified runner, dynamic evidence/captures,
authenticated registration/admission test provider, remote repository creation
authorization tests, and broader happy/edge/error case coverage. The authored
local registration and cold/warm Git fixtures are not execution receipts.

## Linux package filesystem qualification

The protected `rust-bootstrap-multiplatform.yml` workflow has an opt-in
`qualify_package_fs` input for the `linux-llvm` lane. Run it on the exact
`release/1.0.0` revision after the FullCLI producer is admitted, with
`defer_portability_verdict=false`. It identifies the produced FullCLI
artifact and compiler digest, checks that its bytes match the installed
compiler, and runs the following isolated specification paths:

- `test/01_unit/app/pkg/git_update_transaction_spec.spl` with
  `--mode=interpreter --assert-ran`, four authored cases.
- `test/01_unit/app/pkg/registry_local_publication_spec.spl` with
  `--mode=interpreter --assert-ran`, five authored cases, including
  provisioned but expired and not-yet-valid operator approval receipts.

For each path, the existing workflow has a 480-second command deadline and
retains an independent log and exit code. Retrieve the
`linux-package-fs-<source-sha>-attempt-<attempt>` qualification artifact.
The acceptance decision requires actual reported case counts, zero failures,
zero skips, both exit codes zero, and the source, workflow, artifact and
compiler identities present in `qualification.sdn`. The local publication
window case requires exact preserved approval receipt bytes, an absent
snapshot and activation receipt, and no immutable objects written on either
refusal. An inventory count or a generated manual cannot qualify the runtime.

## Signed offline fixture opt-in

The dedicated executable is
`test/03_system/app/pkg/feature/fixtures/package_manager_signed_offline_manual_spec.spl`;
its authored manual mirror is
`doc/06_spec/03_system/app/pkg/feature/fixtures/package_manager_signed_offline_manual_spec.md`.
Select this exact path to opt in; the original seven-case manual spec is
unchanged. Missing `SIMPLE_PKG_SIGNED_FIXTURE_ROOT` fails the dedicated suite.
Missing files, invalid paths, expired signatures, wrong bytes, unavailable
native provider, and command failures also fail. There are no skip or inferred
passing paths and no scenario/tag filter assumptions. A broad parent-directory
run includes this fixture-dependent suite and therefore needs its setup.

This separation avoids a real framework ambiguity: canonical `spec.spl` tracks
in-case skips, while `spec/__init__.spl` still exposes a print-only `skip`
shim. Without executed routing evidence, that helper could report an absent
fixture as a passing case. This spec does not rely on it or repair the framework.

The variable must be an absolute, explicitly selected fixture directory:

```text
<fixture-root>/
    expected.sdn
    expected-payload.bin
    toolchain-version.sdn
    fixture-export.json
    snapshot/
        binding.sdn
        snapshot.sdn
        snapshot.ed25519
        objects/sha256/<metadata>.sdn
        objects/sha256/<shard>.ed25519
        objects/sha256/<archive>.spk
```

`expected.sdn` has schema `simple-package-signed-manual-fixture/1` and quoted
text fields `archive_sha256`, `payload_sha256`, `payload_relative_path`, `generation_slot`,
`snapshot_sha256`, `binding_sha256`, and `toolchain_sha256`.
The expected payload is the original publisher file, not extracted or read
back from the installation. `fixture-export.json` is the existing Python
fixture tool's explicit interoperability receipt; the SSpec does not trust
printed success to establish installation.

Prepare after building the test binary, immediately before execution: fixture
signatures expire after 900 seconds. Run the following from the repository root
in PowerShell, replacing the three absolute input/output paths:

```powershell
@'
import hashlib, json, shutil, subprocess, sys
from pathlib import Path
archive, payload, root = map(lambda value: Path(value).resolve(), sys.argv[1:4])
root.mkdir(parents=True, exist_ok=False)
export = subprocess.run([sys.executable, "test/fixtures/pkg/signed_registry.py",
    str(archive), "--target", "x86_64-pc-windows-msvc",
    "--offline-dir", str(root / "snapshot")], check=True,
    capture_output=True, text=True, timeout=45)
info = json.loads(export.stdout)
archive_hash = hashlib.sha256(archive.read_bytes()).hexdigest()
assert info["archive_sha256"] == archive_hash
payload_hash = hashlib.sha256(payload.read_bytes()).hexdigest()
slot_source = ('{host: x86_64-pc-windows-msvc, package: "@ormastes/greeting", phase: null, '
               'profile: release, registry: simple.fixture, role: distribution}')
generation_slot = hashlib.sha256(slot_source.encode("ascii")).hexdigest()
(root / "fixture-export.json").write_text(export.stdout, encoding="utf-8")
shutil.copyfile(payload, root / "expected-payload.bin")
shutil.copyfile("release/version.sdn", root / "toolchain-version.sdn")
(root / "expected.sdn").write_text(
    'schema: simple-package-signed-manual-fixture/1\n'
    f'archive_sha256: "{archive_hash}"\n'
    f'payload_sha256: "{payload_hash}"\n'
    f'generation_slot: "{generation_slot}"\n'
    f'snapshot_sha256: "{hashlib.sha256((root / "snapshot/snapshot.sdn").read_bytes()).hexdigest()}"\n'
    f'binding_sha256: "{hashlib.sha256((root / "snapshot/binding.sdn").read_bytes()).hexdigest()}"\n'
    f'toolchain_sha256: "{hashlib.sha256((root / "toolchain-version.sdn").read_bytes()).hexdigest()}"\n'
    'payload_relative_path: "lib/greeting/greeting.spl"\n', encoding="utf-8")
print(root)
'@ | python - C:/absolute/greeting.spk C:/absolute/publisher/payload/lib/greeting/greeting.spl C:/absolute/fresh-signed-fixture
$env:SIMPLE_PKG_SIGNED_FIXTURE_ROOT = 'C:/absolute/fresh-signed-fixture'
$env:SIMPLE_PKG_SIGNED_EXPECTED_SHA256 = (Get-FileHash -Algorithm SHA256 -LiteralPath "$env:SIMPLE_PKG_SIGNED_FIXTURE_ROOT/expected.sdn").Hash.ToLowerInvariant()
```

Select only this suite with a source-matched qualified native producer and the
existing package-client selector, for example:

```text
simple test test/03_system/app/pkg/feature/fixtures/package_manager_signed_offline_manual_spec.spl --native-backend=llvm --assert-ran --no-cache --no-db --no-session-daemon --sequential --keep-artifacts
```

`SIMPLE_PACKAGE_CLI` selects the absolute package client; otherwise the existing
`package_manual_cli` convention uses `SIMPLE_BINARY`. The standalone suite keeps
the same tiny selector locally so importing another executable spec cannot
register its cases. Use the native test guide's receipt-bound producer/runtime
settings. An older candidate rejecting current AOT flags is a blocked test
route, not authorization to silently downgrade the execution mode.

The archive must declare `simple.fixture`, `@ormastes/greeting`, `1.0.0`, kind
`library`, the actual Windows/MSVC target, and package epoch 3, matching the
existing signing fixture. OpenSSL and Python are independent fixture/test
oracles; neither is a production package algorithm dependency. Production
installation receives the explicit `snapshot/binding.sdn`, snapshot directory,
and copied toolchain version manifest. The test's fresh user/worktree stores
are unique children of the manual artifact root and are passed only to the
native child, without changing the runner's environment.

`process_run_bounded_environment_v1` currently supports Windows AOT execution
only. The installed package CLI is selected by the existing `package_manual_cli`
helper and must be absolute. Each invocation has a 45-second/64-KiB capture cap.
The active state is read through `read_active_package_generation`, including
its receipt hash check. One discovery walk is limited to the newly created
small fixture store; no shared cache scan occurs. After initial activation,
the scenario reads the pointer write time through the Windows
`Get-Item -LiteralPath` timestamp oracle in UTC ticks and waits 1.1 seconds
before the repeat. It then requires `already_active`, identical pointer
bytes/hash, timestamp, generation payload root, and payload bytes. This proves
the tested pointer did not change; it does not measure all decompression,
network, allocation, or filesystem work counters.

Both command outputs remain in the unique fixture directory as
`install-output.sdn` and `repeat-output.sdn`. Their existence is not an
execution verdict. A passing native SSpec receipt and maintenance review for
this scenario remain pending.

### Windows native source-authority diagnostic

The RC.71 test runner retained the generated signed-offline SSpec entry with
SHA-256
`5d9e855b9fa7f071e23b850689b2af3a0ddd632df5ebb723781b728b04a90065`.
The compiler invocation refused `--refresh-source-authority`. Separate strict
diagnostics tried the checkout-local generated entry and a byte-identical
staged fixture at a recognized test path. Both initial inventories completed
and both builds reported `SCV-E-ENTRY` before compiling an executable.
Zero SSpec assertions ran across these diagnostics. The raw logs and exact
invocations are retained under `D:/t/simple-pkg-preview-20261130/` in
`signed-manual-canonical-source-generation.log`,
`signed-manual-direct-20261130/`, and
`signed-manual-tracked-native-20261130/`.

Follow-up: retain the expected.sdn digest independently after fixture preparation. The suite now lives below the explicit fixtures exclusion and verifies the bound archive, binding, snapshot and toolchain plus committed snapshot digest. The standard manual additionally reads back exact pack bytes after overwrite refusal and registration bytes after retry. Native verdicts remain deferred.
