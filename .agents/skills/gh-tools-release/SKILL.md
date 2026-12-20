---
name: gh-tools-release
description: Build, qualify, publish, and install Simple CLI, caret/devhub, and MCP tool bundles via GitHub RC prereleases.
---

# GH Tools Release

Runbook for shipping Simple tools to GitHub RC prereleases (`tools-*` / `tools-v*`) and installing them locally.

## 1. Local Offline Self-Tests

Verify both local release and fetch scripts before running live builds or publishes:

```sh
sh scripts/release/publish-local-tools-rc.shs --selftest
sh scripts/release/fetch-gh-tools-rc.shs --selftest
```

## 2. Local RC Publishing (`publish-local-tools-rc.shs`)

### Wave 1 (`caret_devhub`: `caret`, `cs`, `devhub`)

```sh
# Preview resolved target, tools, archive names, and immutable tag
sh scripts/release/publish-local-tools-rc.shs --tools caret_devhub --dry-run

# Build with an explicit Simple compiler binary and publish prerelease
sh scripts/release/publish-local-tools-rc.shs \
  --tools caret_devhub \
  --compiler bin/release/simple \
  --simple-rc-tag rc-1.0.0-rc.1 \
  --tag tools-1.0.0-rc.1

# Or auto-download matching SPK compiler from a GitHub Simple RC tag
sh scripts/release/publish-local-tools-rc.shs \
  --tools caret_devhub \
  --simple-rc-tag rc-1.0.0-rc.1
```

### Wave 2 (`all` / `core` / `mcp`)

```sh
sh scripts/release/publish-local-tools-rc.shs \
  --tools all \
  --simple-rc-tag rc-1.0.0-rc.1 \
  --threads 1
```

Key options:
- `--tools <spec>`: `caret_devhub` (default), `all`, `core`, `mcp`, `caret`, `macos_sandbox`, or CSV
- `--platform <auto|...>`: `auto` (host) or explicit platform (`linux-x86_64`, `darwin-arm64`, `windows-x86_64`, `windows-x86_64-msvc`, etc.)
- `--compiler <path>`: optional; if omitted in live mode, downloads matching `simple-bootstrap-*.spk` from `--simple-rc-tag`
- `--variant <release|debug>`: `release` (default) or `debug`
- `--threads <N>`: worker threads (default `1`)
- `--out-dir <dir>`: build/package/manifest output directory

## 3. CI Workflow Release (`platform-wide-tools-rc.yml`)

Run Wave 1 first to unblock `caret` / `cs` / `devhub`, then Wave 2 for the full matrix:

```sh
# Wave 1 (priority caret_devhub)
gh workflow run platform-wide-tools-rc.yml --ref release/1.0.0 \
  -f tools=caret_devhub -f platforms=stable -f variant=release -f publish=true

# Wave 2 (all tools & MCP across all platforms)
gh workflow run platform-wide-tools-rc.yml --ref release/1.0.0 \
  -f tools=all -f platforms=all -f variant=release -f publish=true

# Inspect latest run status
gh run list --workflow platform-wide-tools-rc.yml --limit 5
```

## 4. Consuming & Installing Published Tools Locally

### Via `simple pkg` and `simple spm`

```sh
simple pkg tools list
simple pkg tools install caret_devhub
simple pkg tools status

simple spm install devhub caret-suite mcp plugin
```

### Fast Local Compiler + Build/Test Runner Deploy (`deploy-gh-rc-local.shs`)

```sh
# Offline self-test, candidate list, dry-run, and local install to bin/release/<triple>/
sh scripts/release/deploy-gh-rc-local.shs --selftest
sh scripts/release/deploy-gh-rc-local.shs --list
sh scripts/release/deploy-gh-rc-local.shs
```

### Via `fetch-gh-tools-rc.shs`

```sh
# List available tools-* / tools-v* releases
sh scripts/release/fetch-gh-tools-rc.shs --list

# Preview download & extraction plan
sh scripts/release/fetch-gh-tools-rc.shs --dry-run --include-mcp

# Download, verify SHA-256, and extract tools (+ MCP) into bin/
sh scripts/release/fetch-gh-tools-rc.shs --include-mcp --dest bin/

# Fetch a specific tag or bundle
sh scripts/release/fetch-gh-tools-rc.shs --tag tools-1.0.0-rc.1 --bundle tools --dest bin/
sh scripts/release/fetch-gh-tools-rc.shs --tag tools-1.0.0-rc.1 --bundle mcp --dest bin/
sh scripts/release/fetch-gh-tools-rc.shs --bundle backends --dest lib/backends/
```

## 5. Integrity & Qualification Gates

- Every archive is verified with `scripts/check_release_payload.shs` (`--dir` and `--tar`) before publishing.
- Every release generates `platform-wide-tools-rc-manifest.sdn` via `scripts/release/platform-wide-tools-manifest.shs`.
- `fetch-gh-tools-rc.shs` verifies `.sha256` digests via `host_sha256_file` and checks archive paths/symlinks before extracting into `--dest`.
