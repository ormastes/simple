# config/ Manifest

Configuration files for build, test, packaging, and tooling.

## Allowed Entries

| Entry | Description |
|---|---|
| `api` | API group registry (`api_registry.sdn`) — one schema for every callable API surface; capability-owner registry (`capability_owners.sdn`, WP-00 universal platform plan) |
| `bootstrap.sdn` | Bootstrap configuration |
| `browser_verify` | Simple browser verification manifests (`golden60_manifest.sdn`) |
| `ci` | CI registries: `components.sdn` (separately built kernels/plugins/SIMD variants, read by scripts/ci/plan-components.shs); `round_robin.sdn` (branch-tip round-robin CI, read by scripts/ci/rr/rr.shs) |
| `ci_platform_tiers.sdn` | Whole-platform CI tier classification across GitHub Actions RC, Tools & MCP, and Release workflows |
| `cef` | CEF (Chromium Embedded Framework) binary-distribution pin (`cef_pin.sdn`) — version + per-platform archive digests for the Chrome render dynlib |
| `container` | Container images for tooling (`caret_agent.Containerfile`: caret-suite agent image for `cs --container`) |
| `dev_server` | Simple Developer Server canonical policy and qualification thresholds (`developer_server_policy_v1.sdn`) |
| `critical_files.sdn` | Critical file guard configuration |
| `critical_mode.sdn` | Mission-critical mode: dynamic-acquire lint severity + gpu.backend manifest pin |
| `crypto` | Cryptographic algorithm and PQC policy registry (`policy_registry_v1.sdn`) |
| `di.sdn` | Dependency injection configuration |
| `dl.config.sdn` | Deep learning configuration |
| `doc_coverage.sdn` | Documentation coverage configuration |
| `host` | Host config: versioned key schema `host_config.sdn` (values commented; users override in `~/.config/simple/host.sdn`) + legacy per-host `<hostname>.sdn` |
| `interface` | Conceptual Interface Definition (`CID`) pilot contracts, concrete CLI/UI/config surface overlays, and SSpec help manifests |
| `docker-compose.test.yml` | Docker test compose |
| `docker-compose.yml` | Docker compose |
| `log_opt` | Toolchain build-log optimizer plugin descriptors |
| `mcp` | MCP server configurations |
| `media` | Media codec and container format policy (`format_policy.sdn`) |
| `packaging` | Packaging configurations |
| `perf` | Entry-point import-closure baselines (`entry_closure_baselines.sdn`) frozen by check-entry-closure-ratchet.shs |
| `policy` | Policy tables: `unsafe_region_owners.sdn` (E-MC-REP-001 owner/reviewers by path area), `diagnostic_policy.sdn` (scheduled per-rule diagnostic severity, DiagnosticRulePolicy), `host_access_policy.sdn` (reviewed SoSIX/HAL host-access grants and safe replacements), `runtime_owner_policy_v1.sdn` (family-granular pure-Simple runtime owner & ABI transition policy) |
| `process.sdn` | Process configuration |
| `release` | Release qualification claims: `maturity_claims.sdn` (D0..D6 per product x platform, checked by check-maturity-claims.shs) |
| `providers` | STile and backend provider descriptors (`provider_descriptor_v1` SDN manifests) |
| `README_DOCKER.md` | Docker readme |
| `resources` | Resource files |
| `script_compile.sdn` | Background script compilation and packed library cache configuration |
| `sdoctest.sdn` | Documentation test configuration |
| `simple.intensive.sdn` | Intensive test configuration |
| `simple.test.sdn` | Test configuration |
| `spipe` | SPipe file-tool and skill enforcement policy registry (`file_tool_policy.sdn`) |
| `spm` | First-party SPM install catalog (`install_catalog.sdn`) and Plan 1 §4.1 service inventory ledger (`service_inventory_v1.sdn`) |
| `t32` | TRACE32 configurations |
| `t32_stm_linux_hidden.t32` | TRACE32 STM configuration |
| `themes` | Theme definitions |
| `traceability` | Traceability enforcement policies, namespace registry, and legacy baseline (`policy.sdn`, `namespaces.sdn`, `legacy_baseline.sdn`) |
| `traceability.sdn` | Traceability configuration |
| `tools` | Product/source/version/evidence inventory; see [tools/FILE.md](tools/FILE.md) |
| `workspace` | Workspace lifecycle, protection profiles, and bounded exceptions; see [workspace/FILE.md](workspace/FILE.md) |
| `FILE.md` | This manifest |
