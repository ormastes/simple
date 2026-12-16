# GH Tools Release Agent - GitHub RC Tooling & Distribution

**Use when:** Building, qualifying, publishing, or consuming Simple CLI, suite, and MCP tool binaries via GitHub RC releases.
**Skills:** `/gh-tools-release`, `/release`

## Priority Waves

Tool releases ship in two waves using published pure-Simple compiler binaries (zero Rust seed):

### Wave 1 (`caret_devhub` — Priority Suite)
- **`caret`** (`src/app/llm_caret/main.spl`) — LLM Caret CLI
- **`cs`** (`src/app/llm_caret/cs_main.spl`) — Caret Suite dashboard
- **`devhub`** (`src/app/devhub/main.spl`) — DevHub unified Jira / Confluence / GitHub / mail CLI

### Wave 2 (`all` / `core` / `mcp` / Extended Tools)
- **MCP & LSP-MCP servers (`mcp`):** `simple_mcp_server`, `simple_lsp_mcp_server`, `serial_mcp`, `t32_mcp`, `t32_lsp_mcp`
- **Core CLI (`core`):** `simple_mcp_server`, `simple_lsp_mcp_server`, `simple_test_runner`, `simple_build_runner`, `simple_interpreter`
- **Extended (`all`):** `core` + `serial_mcp`, `sj`, `cmm_lsp`, `t32_mcp`, `t32_lsp_mcp`, `t32_cli`

## Local Build & Publish

Use `scripts/release/publish-local-tools-rc.shs` to build tools locally with `scripts/release/cross-compile-platform-tools.shs`, package `simple-tools-<ver>-<platform>[-debug].tar.gz` (and `simple-mcp-<ver>-<platform>[-debug].tar.gz` when MCP binaries are built), validate payloads with `scripts/check_release_payload.shs`, qualify the manifest with `scripts/release/platform-wide-tools-manifest.shs`, and publish an immutable GitHub prerelease (`tools-<ver>` / `tools-v<ver>`).

```sh
# Dry-run Wave 1 plan for host platform
sh scripts/release/publish-local-tools-rc.shs --tools caret_devhub --dry-run

# Build & publish Wave 1 using a local or downloaded Simple RC compiler
sh scripts/release/publish-local-tools-rc.shs --tools caret_devhub --simple-rc-tag rc-1.0.0-rc.1

# Build & publish Wave 2 (all tools + MCP)
sh scripts/release/publish-local-tools-rc.shs --tools all --simple-rc-tag rc-1.0.0-rc.1
```

## CI Workflow Release

Dispatch `.github/workflows/platform-wide-tools-rc.yml` on `release/1.0.0` (Wave 1 first, then Wave 2):

```sh
# Wave 1: caret_devhub across stable platforms
gh workflow run platform-wide-tools-rc.yml --ref release/1.0.0 \
  -f tools=caret_devhub -f platforms=stable -f variant=release -f publish=true

# Wave 2: all tools & MCP across all platforms
gh workflow run platform-wide-tools-rc.yml --ref release/1.0.0 \
  -f tools=all -f platforms=all -f variant=release -f publish=true
```

## Consuming & Installing Locally

### Simple CLI Package & Tool Commands
```sh
simple pkg tools list
simple pkg tools install caret_devhub
simple pkg tools status

simple spm install devhub caret-suite mcp plugin
```

### Local Performance Deploy (`deploy-gh-rc-local.shs`, Agent `/gh-rc-local-deploy`)
Deploy prebuilt pure-Simple `simple`, `simple_build_runner`, and `simple_test_runner` from GitHub RC releases (`rc-*` + `tools-*`) into `bin/release/<triple>/` with SHA-256 + Stage-4 full-CLI verification:
```sh
sh scripts/release/deploy-gh-rc-local.shs --selftest
sh scripts/release/deploy-gh-rc-local.shs --dry-run
sh scripts/release/deploy-gh-rc-local.shs
```

### Direct GitHub RC Fetch (`fetch-gh-tools-rc.shs`)
```sh
# Fetch newest tools bundle for current host into bin/
sh scripts/release/fetch-gh-tools-rc.shs --dest bin/

# Include MCP servers or fetch specific bundles
sh scripts/release/fetch-gh-tools-rc.shs --include-mcp --dest bin/
sh scripts/release/fetch-gh-tools-rc.shs --bundle mcp --dest bin/
sh scripts/release/fetch-gh-tools-rc.shs --bundle backends --dest lib/backends/
```

## Archive & Manifest Contract

- **Tools archive:** `simple-tools-<ver>-<platform>[-debug].tar.gz` + `.sha256`
- **MCP archive:** `simple-mcp-<ver>-<platform>[-debug].tar.gz` + `.sha256`
- **Backends archive (from `rc-*` / `compiler-v*`):** `simple-backends-<ver>-<platform>.tar.gz` + `.sha256`
- **Qualification:** `scripts/check_release_payload.shs` + `scripts/release/platform-wide-tools-manifest.shs` -> `platform-wide-tools-rc-manifest.sdn`

## See Also

- `/gh-tools-release` — Step-by-step release & consumption runbook
- `/release` — Protected Simple compiler release policy
- `scripts/release/cross-compile-platform-tools.shs` — Cross-platform tool builder
- `.github/workflows/platform-wide-tools-rc.yml` — Platform-wide CI release workflow
