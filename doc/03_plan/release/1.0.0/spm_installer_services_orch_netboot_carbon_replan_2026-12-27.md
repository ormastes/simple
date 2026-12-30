# Carbon Master Replan — Universal Installer, SPM Store/Servers/Apps/Libs & Orchestrator Net Booting (2026-12-27)

- **Branch:** `release/1.0.0`
- **Baseline SHA:** `64ae04f2f57` (PR `#21502`)
- **Host Environment:** `linux-aarch64` (`thor`, pure-Simple `rc-1.0.0-rc.87` / `tools-1.0.0-rc.86` deployed locally via `scripts/release/deploy-gh-rc-local.shs`)
- **Companion Plan Docs (Wave 0 / PR 0):**
  - [Plan 1 — Simple Universal Installer and Deployment Lifecycle](simple_universal_installer_plan.md) *(verbatim)*
  - [Plan 2 — SPM, Universal Installer, Ecosystem Distribution and App/Store Cooperation](simple_spm_installer_marketplace_cooperation_plan.md) *(reconstructed from repo authorities; CLI input truncated at 192 KiB)*
  - [Plan 3 — Simple Orchestrator: Network Boot, Host OS Provisioning and SSD Boot/Cache Fleet](simple_orchestrator_network_boot_and_host_provisioning_plan.md) *(verbatim)*
- **Canonical Build Rule:** Default `file -> obj` (`--compile-mode=file` via `simple_build_runner`). Never use `--build-mode=phased` / `--compile-mode=shard` / `--parse-sharding`.

---

## 1. Frozen-Source & Ownership Audit

The following paths are `phase1_frozen` in `config/check/frozen_migrated_sources.sdn` and MUST NOT be modified in any PR of this wave:

- `src/app/orchestrator/` -> `https://github.com/ormastes/simple-caret-suite`
- `src/app/dev_server/`, `src/app/devhub/`, `src/app/llm_caret/`, `src/app/scv/` -> `https://github.com/ormastes/simple-caret-suite`
- `src/app/browser/` -> `https://github.com/ormastes/simple-browser`
- `src/app/ide/`, `src/app/office/`, `src/app/office_cli/` -> `https://github.com/ormastes/simple-ide`
- `src/os/`, `examples/09_embedded/simple_os/` -> `https://github.com/ormastes/simple-os`
- `src/lib/nogc_async_mut/payment/` -> `https://github.com/ormastes/simple-payment`
- `examples/06_io/restaurant_webapp/` -> `https://github.com/ormastes/simple-restaurant`
- `examples/12_business/simple_erp/` -> `https://github.com/ormastes/simple-erp`
- `src/app/nvim_plugin/` -> `https://github.com/ormastes/simple.nvim`

**Carbon Routing Decision:**
- All **Plan 1** shared contracts & providers live in new non-frozen namespaces `src/lib/common/install/` and `src/lib/nogc_sync_mut/install/`, plus updating the existing non-frozen `src/lib/nogc_sync_mut/desktop/updater.spl`.
- All **Plan 2** SPM store, ecosystem catalog, `SV-01..SV-91` inventory ledger, daemon/web-mount installers, portal AppStore/management console routes, and non-frozen per-app/server `package.sdn` manifests live in `src/app/spm/`, `src/app/install/`, `src/app/simple_web_server/`, `src/app/portal/`, `config/spm/`, and non-frozen server/app dirs.
- All **Plan 3** orchestrator net-booting contracts, DHCPv4/PXE/TFTP/iPXE/HTTP-206 codecs, durable store/fencing/cache engine, live loopback UDP server, and CLI handler live in **non-frozen** `src/lib/common/contracts/orchestration/` and `src/lib/nogc_sync_mut/orchestration/`, dispatched cleanly from **non-frozen** `src/app/cli/orchestrator_entry_v1.spl` before falling through to frozen `orchestrator_command_v1`.

---

## 2. Parallel Execution Topology (Zero File Overlap)

| Wave | Lane | Branch | Owned Code & Docs | Integration Order |
|---|---|---|---|---|
| **Wave 0** | Foundation | `work/rel100-installer-spm-netboot-plans-20261227` | Save Plan 1 (verbatim), Plan 2 (reconstructed), Plan 3 (verbatim), this Carbon replan | PR 0 — **First** |
| **Wave 1** | **Lane A** (`universal_installer_service_lifecycle`) | `work/rel100-universal-installer-service-updater-20261227` | `src/lib/common/install/*`, `src/lib/nogc_sync_mut/install/*`, `src/lib/nogc_sync_mut/desktop/updater.spl`, SPipe docs, unit/IT/system specs + `doc/06_spec` manual | PR A — **3rd** |
| **Wave 1** | **Lane B** (`spm_store_and_ecosystem_install`) | `work/rel100-spm-store-apps-servers-appstore-20261227` | `src/app/spm/*`, `src/app/install/main.spl`, `src/app/simple_web_server/{sites_loader,config}.spl`, `src/app/portal/{controllers/packages_controller,controllers/management_controller,routes.sdn}`, `config/spm/*`, non-frozen app/server `package.sdn`, SPipe docs, unit/IT/system specs + `doc/06_spec` manual | PR B — **2nd** (zero `src/lib/` edits) |
| **Wave 1** | **Lane C** (`orchestrator_netboot`) | `work/rel100-orch-netboot-provisioning-20261227` | `src/lib/common/contracts/orchestration/netboot_*.spl`, `src/lib/nogc_sync_mut/orchestration/netboot_*.spl`, `src/app/cli/orchestrator_entry_v1.spl`, SPipe docs, unit/IT/system specs + `doc/06_spec` manual | PR C — **4th** |
| **Wave 2** | Serialized Integration | Coordinator | Rebase each lane on `origin/release/1.0.0`; run `check-lib-unit-graph.shs` + `gen-lib-unit-manifests.shs` + `build-carbon-libs.shs --check-versions` + core lib/MCP checks for Lanes A & C; run all repo guards; open, review, and merge PRs sequentially | B -> A -> C |

> **Shared-file protection rule:** Wave 1 parallel subagents MUST NOT touch `src/lib/unit_manifests/**`, `scripts/check/lib_unit_graph/unit_map.txt`, or `config/build/carbon_lib_packs.sdn`. Wave 2 handles unit-graph regeneration and Carbon pack checks cleanly per PR right before merge.

---

## 3. Host Reality & Honest Qualification Boundaries

- **Verified locally on this host (`linux-aarch64`):** Pure-Simple contract/codec validation, strict SDN encode/decode, durable store commit/rollback/GC/recovery, portal/management HTTP controller logic, live loopback UDP (`127.0.0.1:0`) TFTP + ProxyDHCP exchange, SemVer update coordinator, `spipe-docgen` manuals, lint, frozen-source guard, and direct-env-runtime guard.
- **External / Hardware-gated (kept explicitly honest — never fabricated):** Physical board flashing, NVMe firmware updates, real bare-metal PXE/Redfish BMC reboots, Windows Authenticode MSI/WinPE/SCM execution, macOS Developer ID notarization/`SMAppService`, FreeBSD VM `rc.d`/`bsdinstall`, Android/iOS physical device & store tracks, and live public `simple_registry` publication.

---

## 4. Mandatory Quality Gates per PR

1. `sh scripts/check/check-frozen-migrated-sources.shs --working` -> PASS (exit 0)
2. `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` -> PASS (exit 0)
3. `find doc/06_spec -name '*_spec.spl' | wc -l` -> `0`
4. `bin/simple spipe-docgen <system_spec> --output doc/06_spec --no-index` -> `0 stubs`
5. `bin/simple lint <changed .spl files>` -> PASS
6. `sh scripts/check/check-vacuous-specs.shs` on changed specs -> PASS
7. `sh scripts/check/check-primitive-api-added.shs` (when applicable) -> PASS
8. For Lanes A & C (`src/lib/**` changes): `check-lib-unit-graph.shs`, `build-carbon-libs.shs --check-versions`, `bin/simple check src/lib`, `bin/simple check src/app/cli` (Lane C), `bin/simple check src/app/mcp`, `bin/simple check src/app/simple_lsp_mcp`, `SIMPLE_LIB=src bin/simple test test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter`.
9. Exact-head PR diff review (`0 P0 / 0 P1`), review comment posted, merged via `gh pr merge <n> --admin --merge`, remote branch & local worktree cleaned up.
