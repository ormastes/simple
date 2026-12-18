# Carbon Parallel Plan — Full SPM Downloadability (`release/1.0.0`)

**Date:** 2026-12-18 (KST)
**Baseline:** `origin/release/1.0.0` (`eece8fe81ef` / verified head)
**Goal:** Close every remaining client, CI packaging, split-repo release, and registry/catalog gap so that the Simple bootstrap compiler, Developer SDK, tools, MCP, `libs`/`backends`, all 8 split ecosystem repos, and `@scope/pkg` packages are cleanly downloadable via `simple spm` once release tags are cut.

---

## 1. Current Baseline (Verified 2026-12-18)

| Surface | Downloadable via SPM today? | Root Cause / Gap |
|---|---|---|
| Bootstrap compiler (`simple`, `compiler`) | Yes (`v0.9.5`, `rc-1.0.0-rc.76`, `rc.74`/`rc.75`) | Published `.spk` archives exist on `ormastes/simple` |
| Tools & MCP (`tools`, `mcp`) | `windows-x86_64-msvc` only (`tools-1.0.0-rc.76.1`) | `platform-wide-tools-rc.yml` failed on `linux-*` / `darwin-*` / `windows-x86_64` |
| Prebuilt `libs` / `stdlib` / `backends` | No | `simple-libs-*-noarch.tar.gz` and `simple-backends-*` are not yet built/uploaded by `platform-wide-tools-rc.yml` |
| Developer SDK (`spm simple --profile=sdk`) | No | `sdk-release.yml` fails in `Assemble SDK (linux-x86_64)` with `missing capability cap_build_runner` when `tools_rc_tag` lacks a Linux `simple-tools-*` archive |
| 8 Split Ecosystem Repos (Git source) | Yes (`spm install <name>`) | `ecosystem_repos.spl` clones `ormastes/<repo>` `main` cleanly |
| 8 Split Ecosystem Repos (Binary / `.spk` releases) | No | Zero `.github/workflows/release.yml` / GitHub Releases on the 8 split repos, and `cmd_install.spl` did not route `--binary-only` / split release lookups to `ormastes/<repo>` |
| `@scope/pkg` Public Registry | No | `ormastes/simple_registry` `registry.sdn` is `status: development`, `public_install_enabled: false`, `signed_snapshot: false` |
| `spm update` | No | Stubbed in `src/app/spm/cmd_update.spl` even though `src/app/pkg/git_update_transaction.spl` exists |

---

## 2. Disjoint Parallel Carbon Lanes (5 Agents)

| Lane | Repo(s) & Branch | Owned Paths (Strict Non-Overlap) | Deliverables |
|---|---|---|---|
| **C1** | `ormastes/simple` (`work/carbon-spm-client-downloads-20261218`) | `src/app/spm/{ecosystem_repos,cmd_install,cmd_update,main}.spl`, `src/app/pkg/tools_gh*.spl`, `test/01_unit/app/spm/*` | Route split-repo binary/`noarch.spk` lookups to `ormastes/<repo>`; fail closed on `--binary-only`; wire `spm update` & `--recover` to `git_update_transaction.spl`; unit tests & typecheck pass |
| **C2** | `ormastes/simple` (`work/carbon-ci-tools-libs-backends-sdk-20261218`) | `.github/workflows/{platform-wide-tools-rc,sdk-release}.yml`, `scripts/release/{cross-compile-platform-tools,platform-wide-tools-manifest,assemble-sdk-spk}.shs` | Decouple moved split-repo tools from `tools: all`; build/upload `simple-libs-*-noarch.tar.gz` & `simple-backends-*` when built; fallback-build mandatory SDK binaries (`simple_build_runner`, `simple_test_runner`, `spm`, `scv`) in `sdk-release.yml` |
| **C3a** | `simple-payment`, `simple-restaurant`, `simple.nvim`, `simple-erp` (`main` via PR) | `package.sdn`, `.github/workflows/release.yml` | Package & checksum-verify `<repo>-<ver>-noarch.spk` (+ `release-manifest.sdn`) on `v*` tag push or `workflow_dispatch(publish=true)` |
| **C3b** | `simple-browser`, `simple-caret-suite`, `simple-ide`, `simple-os` (`main` via PR) | `package.sdn`, `packages/*/package.sdn`, `.github/workflows/release.yml` | Package canonical `<repo>-<ver>-noarch.spk` + native `<repo>-<ver>-<platform>.tar.gz` / OS target-kit archives on `v*` tag push or `workflow_dispatch(publish=true)` |
| **C4** | `ormastes/simple_registry`, `ormastes/simply` (`main` via PR) | `docs/`, intake validation scripts/docs, `data/projects.sdn`, site scripts | Pre-admission schema/checklist for `@ormastes/*` split packages (keeping `public_install_enabled: false` until signing root); sync Simply project catalog install status honestly |

---

## 3. Release-Owner Approval Gate (No Unapproved Publication)

All PRs keep `publish: false` / `public_install_enabled: false` by default and do **not** push `v*` / `sdk-*` / `tools-*` tags. After all 5 lanes land and verify cleanly, release-owner approval executes:
1. Run `platform-wide-tools-rc.yml` (`publish=true`, `platforms=stable`) on `ormastes/simple`.
2. Run `sdk-release.yml` (`publish=true`, `advance_index=true`, `platforms=linux-x86_64`) on `ormastes/simple` and rebuild `ormastes/simply` Pages.
3. Push `v1.0.0-rc.1` tags (or dispatch `release.yml` with `publish=true`) on the 8 split repos.
4. Configure offline signing root & flip `public_install_enabled: true` in `ormastes/simple_registry` after native Linux `simple pkg` qualification.
