# Packaging, Installation, and Deployment Guide

Covers building distribution packages, installing/publishing Simple packages, GitHub registry setup, and deployment.

## Registry implementation status

The current contract is [Simple Registry, Package Manager, and Release
Distribution](../../../05_design/infra/simple_registry_package_distribution.md).
It supersedes conflicting legacy commands and format claims below. Distribution
`.spk` means real tar/gzip with canonical SDN metadata; native loader SPK1 is a
separate format. The pinned `registry/` submodule is optional development input,
not a deployed or implicitly trusted public registry.

The package-manager manual is maintained with
`test/03_system/app/pkg/feature/package_manager_manual_spec.spl` and its
[manual companion](../../../06_spec/03_system/app/pkg/feature/package_manager_manual_spec.md).
Read its evidence status before treating any scenario as qualified.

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

---

## Package Types

| Type | Size | Contents | Use Case |
|------|------|----------|----------|
| **Bootstrap** | ~10MB | Runtime + stdlib + examples | End users |
| **Full** | ~50MB | Runtime + all Simple source + docs | Developers |
| **Source** | ~20MB | All source (including Rust) | Contributors |

Distribution packages contain **zero Rust files** -- only pre-compiled binaries and Simple source code.

---

## Building Distribution Packages

### Quick Start

```bash
# Build all package types for current platform
simple scripts/package-dist.spl

# Build bootstrap only, with compression
simple scripts/package-dist.spl --bootstrap-only --compress

# Build for specific platform
simple scripts/package-dist.spl --platform=linux-x86_64
```

### Build Options

```bash
simple scripts/package-dist.spl [OPTIONS]

Options:
  --version=VERSION        Package version (default: from simple.sdn)
  --platform=PLATFORM      Target platform (linux-x86_64, darwin-arm64, etc.)
  --bootstrap-only         Build only bootstrap packages
  --compress               Compress with UPX (~50% size reduction)
```

### Cross-Compilation

**Linux ARM64 (from x86_64):**

```bash
sudo apt-get install gcc-aarch64-linux-gnu g++-aarch64-linux-gnu
rustup target add aarch64-unknown-linux-gnu
simple scripts/package-dist.spl --platform=linux-aarch64
```

**Windows (from Linux/macOS):**

```bash
sudo apt-get install mingw-w64     # Linux
brew install mingw-w64              # macOS
rustup target add x86_64-pc-windows-gnu
simple scripts/package-dist.spl --platform=windows-x86_64
```

### Size Optimization

| Profile | Size | Techniques |
|---------|------|------------|
| Debug | 423 MB | No optimization |
| Release | 40 MB | Opt-level 3, strip |
| Bootstrap | 10 MB | Opt-level z, LTO, strip |
| Bootstrap + UPX | ~5 MB | + UPX compression |

### Package Contents

**Bootstrap package:**

```
simple-bootstrap-0.5.0-linux-x86_64.tar.gz
  bin/simple              # Pre-compiled runtime (stripped)
  lib/std/                # Standard library (.spl source)
  examples/               # Example programs
```

**Full package** additionally includes `src/` (compiler, apps, libraries) and `doc/`.

**Excluded from all packages:** `rust/`, `build/`, `target/`, `test/`, `.git/`.

---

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

The `snpm install` compatibility command uses `spl_modules/` for project
views and shares `package.lock.sdn`. Its direct registry selectors use
`@scope/name`. `snpm pack` takes the same explicit pack plan and payload root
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

## Publishing Packages

### Quick Start

```bash
# 1. Authenticate
export SIMPLE_TOKEN=ghp_your_token

# 2. Create package
simple init my-package && cd my-package

# 3. Write code in src/

# 4. Preview and publish
simple publish --dry-run    # Preview
simple publish              # Publish to registry
```

### Package Manifest (simple.sdn)

```sdn
package:
  name: my-package
  version: 1.0.0
  license: MIT
  description: A useful library
  homepage: https://github.com/you/my-package

dependencies:
  json: ^1.0
```

### Pre-publish Checklist

- Tests pass: `simple test`
- Version bumped in `simple.sdn`
- No sensitive files (`.env`, credentials)
- README is up to date

### Publishing Process

`simple publish` will:

1. Read `simple.sdn` for name and version
2. Build a `.spk` tarball (excludes `.jj/`, `target/`, etc.)
3. Compute SHA-256 checksum
4. Push to `ghcr.io/simple-lang/<name>:<version>`

### Yanking a Version

```bash
simple yank my-package 1.0.0          # Mark as yanked
simple yank my-package 1.0.0 --undo   # Undo yank
```

Yanked versions remain downloadable but are not selected by default.

### CI/CD Publishing

Tag a release to trigger the publish workflow:

```bash
jj bookmark set v1.0.0 -r @
jj git push --bookmark v1.0.0
```

---

## GitHub Registry Setup

### 1. Create the Registry Index Repository

```bash
gh repo create simple-lang/registry --public --description "Simple package registry index"
git clone https://github.com/simple-lang/registry.git && cd registry
mkdir -p index
git add . && git commit -m "Initial registry structure" && git push
```

### 2. Configure GHCR Access

1. Enable GitHub Packages in Organization Settings
2. Create a Personal Access Token with scopes: `read:packages`, `write:packages`, `repo`
3. Configure credentials:

```bash
# Option 1: Environment variable
export SIMPLE_TOKEN=ghp_your_token_here

# Option 2: Credentials file
mkdir -p ~/.simple
cat > ~/.simple/credentials.sdn << EOF
registry:
  token: ghp_your_token_here
  type: github_pat
EOF
chmod 600 ~/.simple/credentials.sdn
```

### 3. Set Up Repository Secrets

For each package repository: add `REGISTRY_TOKEN` secret in Repository Settings > Secrets and variables > Actions.

### 4. Test the Setup

```bash
oras login ghcr.io --username YOUR_USERNAME --password $SIMPLE_TOKEN
simple init test-pkg && cd test-pkg
simple publish --dry-run && simple publish
simple install test-pkg
```

---

## CI/CD Release Workflow

The release workflow (`.github/workflows/release.yml`) builds packages for all platforms automatically.

**Trigger:** Tag push (`git tag vX.Y.Z && git push --tags`) or manual dispatch.

**Build matrix:**

| Platform | Target | Runner |
|----------|--------|--------|
| linux-x86_64 | x86_64-unknown-linux-gnu | ubuntu-latest |
| linux-aarch64 | aarch64-unknown-linux-gnu | ubuntu-latest (cross) |
| darwin-arm64 | aarch64-apple-darwin | macos-latest |
| darwin-x86_64 | x86_64-apple-darwin | macos-15 |
| windows-x86_64 | x86_64-pc-windows-msvc | windows-latest |
| windows-aarch64 | aarch64-pc-windows-msvc | windows-latest (cross) |

**Release artifacts** include platform-specific `.tar.gz` packages plus `.sha256` checksums.

### Verification

```bash
# Verify download checksum
sha256sum -c simple-bootstrap-0.5.0-linux-x86_64.tar.gz.sha256

# Verify no Rust files in package
tar -tzf simple-bootstrap-0.5.0-linux-x86_64.tar.gz | grep -E '\.(rs|toml)$'
# Should return nothing
```

---

## Distribution Configuration (simple.sdn)

```sdn
distribution:
  include:
    - bin/simple
    - lib/std/**/*.spl
    - src/**/*.spl
    - examples/**/*.spl

  exclude:
    - rust/**
    - build/**
    - test/**

  binaries:
    simple_runtime:
      platforms: [linux-x86_64, darwin-arm64, windows-x86_64]
      strip: true
      compress: upx

  formats:
    bootstrap:
      type: tar.gz
      includes: [bin, lib, examples]
    full:
      type: tar.gz
      includes: [bin, lib, src, examples, doc]
```

---

## Troubleshooting

| Issue | Solution |
|-------|----------|
| `GLIBC_2.XX not found` | Build on older Linux or use MUSL target |
| Cross-compilation linker not found | Install cross-compiler (clang + lld; on Windows the llvm-mingw UCRT toolchain, never GCC) |
| UPX compression fails | Skip with `--no-compress` or update UPX |
| `Permission denied` | `chmod +x bin/simple` |
| Package not found | Check spelling, run `simple search <name>` |
| Checksum mismatch | Clear cache (`rm -rf ~/.simple/cache/registry`) and retry |
| `401 Unauthorized` (GHCR) | Check token scopes and expiration |
| `oras: command not found` | Install oras CLI |

---

## Related Files

- Package script: `scripts/package-dist.spl`
- Distribution config: `simple.sdn`
- Release workflow: `.github/workflows/release.yml`
- Publish workflow: `.github/workflows/publish.yml`
