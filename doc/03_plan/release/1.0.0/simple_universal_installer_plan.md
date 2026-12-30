# Plan 1 — Simple Universal Installer and Deployment Lifecycle

**Design and audit** · 2026-12-27 (KST)  
**Target** · Simple ecosystem, release/1.0.0 integration. Native SimpleOS and hosted operating systems.  
**Related plans** · [Plan 2 — SPM cooperation and stores](simple_spm_installer_marketplace_cooperation_plan.md) · [Plan 3 — Orchestrator boot and storage](simple_orchestrator_network_boot_and_host_provisioning_plan.md).  
**Goal** · Every shipped Simple server/daemon, application, library, plugin, runtime, driver or permitted firmware has a documented, discoverable, repeatable installation, upgrade, rollback/recovery (where supported), repair and removal path. One installation contract, existing platform ownership, multiple backends. No new general package manager, standalone orchestration scheduler, script language, or privileged monolith.

## Implementation guide

| Engineering question | Start here |
|---|---|
| Which server roles exist and which deserve a web UI? | §4.1 lists 91 roles and related candidates by pinned source. §4.2 defines the release inventory gate. |
| How can every product use the same register and deregister operation? | §§4.3–4.4 define the common interface, state transitions and platform adapters. |
| How does SPM provision a web host and deploy a site? | §§4.5–4.7 define the existing code owners, service composition, admin console and pilot. |
| What happens after the first frame or program initialization? | §§6.1–6.2 define the deferred update check, text notice, dialog and launch timing tests. |

All new interfaces, aliases and command sequences are proposed. Native authorization and qualification remain separate from this design.

## 1. Evidence and current feature status

Audit method: inspected selected files via GitHub Contents API on `ormastes/simple:release/1.0.0`, selected split repositories on main, and saved plans. GitHub code-search results (main snapshot 618a4fe0f87656663c2206926590f6336f946b6f) were used for discovery, not as proof of release functionality. Source blob prefixes below identify inspected versions. Only bounded source ranges were read. No checkout/build/install/flash/live daemon tests performed. Existing receipts are historical and target-specific. Status: **S** = source seen, **P** = previous plan or partial implementation, **R** = historical reported test (not repeated), **U** = unverified or no proof found, **N** = proposed new integration. A 404 for an old documented path is not proof no alternative exists.

| Feature | Current evidence | Status | Required work |
|---|---|---|---|
| Native package generation | [installer types](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_sync_mut/package/installer/types.spl) blob 4dc7e3b, [staging](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_sync_mut/package/installer/staging.spl) 9a2ccb9 | S | Generalize from compiler-centric copy layout to manifest-defined artifact ownership. Staging currently removes prior staging path and copies source-tree assets. Bound it to a transaction-owned root, require checked copies, use installed artifacts, not checkout. |
| Early cross-platform packaging | [2026-03 installer research](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/doc/01_research/app/tools/installer_packaging.md) b87741c proposed FPM/NSIS, .shs wrapper. Old scripts/packaging/build-installers.shs not found on requested ref | P/U | Locate actual active release invocation, preserve legacy inputs, retire only proven obsolete path. Prefer existing native MSI/deb/pkg adapters from December plan. |
| SDK host install | [app/release/install.spl](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/release/install.spl) 6fe7e27, user/system prefix, [qualify-sdk-install.shs](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/scripts/release/qualify-sdk-install.shs) 632e402 has six clean-install checks | S | SDK and standalone SPM owner integration, native packaging and six shipped gates, not merely a staged tree. |
| SPK1 executable and self-installer | [delivery ledger](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/doc/03_plan/agent_tasks/spk_executable_and_self_installer.md) e52e1c9 reports Linux ARM64 clean-host offline install, rollback and uninstall. Other native lanes pending in that ledger | R | Reuse existing verified transaction and identity checks. Requalify exact current releases on each host. Keep tar/gzip distribution SPK distinct from SPK1 native payload. |
| Daemon runtime | [daemon_base.spl](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_sync_mut/service/daemon_base.spl) 1ee3e55. Daemon SDK guide/design/specs searched. Saved [shared daemon plan](https://chatgpt.com/library?file_id=libfile_fde3_f-51685c5606f88191b5b48dc43ce62837_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) | S/P | Reuse exact process ownership, readiness, local IPC, journal, bounded worker dispatch. Native service manager integration for every daemon, eliminate unsafe PID assumptions. |
| Orchestrator service enrollment | [host_linux_service_install_v3.spl](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_sync_mut/orchestration/host_linux_service_install_v3.spl) 0e9f983, signed enrollment, protected-root writer | S | Adapter only: no duplicate enrollment writer or launch authority. Verify OS registration and shutdown separately. |
| Package installation | [registry_install_cli.spl](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/pkg/registry_install_cli.spl) 280191a includes authenticated graph/resolution/activation/rollback. Legacy [app/spm/installer.spl](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/spm/installer.spl) 8183687 creates placeholder src/mod.spl and manifest | S | Check remaining callers. The active install dispatch has separate routes, detailed in Plan 2 §3.1. Require actual payload evidence through app/pkg. Resolve in SPM, mutate in target owner. Plan 2. |
| SimpleOS image + install | [core USB installer](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/installer/usb_installer.spl) 06250da, [split SimpleOS USB installer](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/installer/usb_installer.spl) d1bc71d | S/partial | Early detect_disks returns sample disks. Apply_partition_plan writes a plan file, not proof of disk mutation. Reuse later transaction/cut-point APIs where available. Live inventory, binary-safe writes, boot/restore evidence in Plan 3. |
| SimpleOS pkg/store | pkg service, package manager and store bridge discovered, [P0/P1 plan](https://chatgpt.com/library?file_id=libfile_fde3_f-76533fddf7048191b84b86efbdf2d7e3_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) | S/P | Make OS package service own active set, converge store, CLI, launcher, file associations, persistent data and services. |
| Firmware | [firmware_update_service.spl](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/firmware/firmware_update_service.spl) 3c63b6b, hardware/health/package/power/state models, [provision-xc-firmware.shs](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/scripts/setup/provision-xc-firmware.shs) b10f089 stages emulator firmware | S/P | Actual signature verifier + vendor/board-specific flash transport and recovery lane. No generic flash or claim of reversible firmware. Simulator downloads separate. |
| Mobile | [mobile_cli.spl](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/package/mobile_cli.spl) 01c90b2 supports target, GUI, GPU, release, dry-run, [mobile completion plan](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/doc/03_plan/platform/mobile/simple_gui_android_ios_completion_plan.md) documents APK/emulator and iOS simulator history, incomplete signed device paths | S/R/P | Native install/remove, store distribution and onboarding in Plan 2. Reuse two renderers and AOT in-process runtime. |
| Uniform install/uninstall for every deliverable | Initial source inventory in §4.1. Full release artifact closure and lifecycle CI remain unverified | N/U | Generate install coverage ledger from repo/product manifests and check native install + useful behavior + uninstall on fresh targets. |

Existing December [distribution plan](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/doc/03_plan/release/1.0.0/simple_spm_distribution_completion_2026-12-20.md) supersedes older Linux-only cross-packaging assumptions for production signing. Continue its exact SDK/SPM support matrix and [SPK/registry contract](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/doc/05_design/infra/simple_registry_package_distribution.md). No generic installer can pretend a third-party native package, mobile storefront or device firmware is a directory of files to delete.

## 2. Architecture and repository ownership

```mermaid
flowchart TD
  U["CLI / SHS / GUI / TUI / remote job"] --> C["One InstallIntentV1 + strict SDN decoder"]
  C --> P["Plan / inspect / capability checks"]
  R["SPM app/pkg resolver + trusted artifacts"] --> P
  P --> A["Authorization + protected-root transaction"]
  A --> X["InstallProviderV1 dispatch"]
  X --> H["Hosted user / OS native package"]
  X --> D["Daemon service manager / enrollment"]
  X --> O["SimpleOS package / image owner"]
  X --> M["Android / iOS owner handoff"]
  X --> F["Firmware vendor / board provider"]
  H & D & O & M & F --> J["Owner-specific receipts + audit projection"]
```

- **Core ormastes/simple:** shared typed contracts, strict canonical SDN, plan compiler, artifact validation, bounded file APIs, lifecycle coordinator and compatibility CLI. Keep existing `app/pkg`, SPK and release owners. Proposed shared namespaces `common.install`, `nogc_sync_mut.install` (review nearest existing package module first). No import cycles with compiler/loader. Reuse nogc and SOSIX rather than raw runtime calls. No new POSIX layer. Minimal bootstrap distribution must run without interpreter or SPM installed. Thin `.shs`, PowerShell/CMD shims only discover host and call pinned executable via argv.
- **SimpleOS split repo:** canonical installer image, disk/volume/catalog, exokernel device grants, OS package/process services and launcher. Until migration cutover, pin compatible SDK and retain compatibility path in core. No dual writers.
- **Each split app/daemon/library:** owns declarative install manifest, product build, config schema, application health check, migrations and tests. Avoid independent installer implementation per product.
- **simply:** catalog and readiness projection across repos and targets. Not install authority.
- **simple_registry:** admission/trust of artifacts only. **SPM:** resolve graph and verified bytes. **Orchestrator:** schedule remote install via typed owner entrypoint. Not file writer. Native OS and mobile stores remain native ownership authorities.

### 2.1 Common contracts (proposed, names not current syntax guarantees)

```text
InstallIntentV1 = { operationId, operation: Install|Upgrade|Repair|Remove|Rollback|Inspect,
  componentId, exactVersion, target: HostTarget|DeviceTarget|FirmwareTarget,
  scope: Project|User|Machine|Image|Device, channel, configRef, retentionPolicy }
InstallPlanV1 = { intentDigest, releaseDigest, owner, platform, preconditions[],
  orderedSteps[], expectedEffects[], requiredCapabilities[], planDigest }
InstallReceiptV1 = { operationId, planDigest, artifactDigests[], owner,
  targetIdentity, previousGeneration, activeGeneration, status,
  ownedFiles[], nativePackageIds[], serviceIds[], retainedData[], healthEvidence[], rollbackClass }
InstallProviderV1: capabilities(target) -> CapabilitySet
  inspect(intent) -> ObservedState
  plan(intent, verifiedArtifact, observed) -> InstallPlan
  apply(authorizedPlan, ownerTransaction) -> Result<Receipt, InstallError>
  verify(receipt) -> Verification
  recover(transactionId) -> RecoveryVerdict
  remove(authorizedPlan, receipt) -> Receipt
```

Use typed target triples/ABI and enums, exact version + digest, error union (unsupported target, stale plan, denied, incompatible ABI, path escape, signature failure, conflict, incomplete recovery, reboot-required, external-action-required). SDN parser is existing, schema strict, canonical hash domain-separated. Authority is a runtime capability not serialized in SDN. A receipt is evidence, never permission. Static interface dispatch by provider enum for common/embedded paths. Use existing plugin composition for host optional providers with version and permission descriptor. Sequential data-plane operations with bounded buffers. Async only at I/O/scheduler boundaries. No dynamic loader in minimal firmware profiles unless independently admitted.

### 2.2 Example deliverable descriptor (illustrative SDN, validate against existing syntax before freezing)

```sdn
apiVersion: install.simple/v1
kind: Component
metadata:
  id: simple.demo-service
spec:
  role: daemon
  version: "0.1.0"
  scopes: [user, machine]
  artifacts:
    - target: x86_64-unknown-linux-gnu
      format: spk-executable
      release_ref: "approved-release-record"
  service:
    executable: bin/demo-service
    args: ["serve"]
    start_policy: manual
    health: local-ipc-ready
    stop_timeout_ms: 10000
    config_schema: config.schema.sdn
    secret_refs: ["demo-service-credential"]
    state_policy: retain
  requires: []
```

Real manifest references an immutable admission record, actual digest, expected length, permissions, service name, relative payload path, ABI, state migration IDs and health timeout. No secret values, environment-expanded strings interpreted as shell, unbounded glob deletion, or arbitrary privileged hooks. Privileged operations are typed primitives. Optional unprivileged build/setup scripts run in a bounded sandbox with explicit inputs. No surprise network listeners, firewall rules, boot autostart or data deletion.

## 3. Feature matrix and target native adapters

| Target | Apps / libraries | Daemon registration and removal | Firmware / devices | Qualification |
|---|---|---|---|---|
| Ubuntu LTS x64/ARM64, Debian | .deb via dpkg/APT, user prefix/SPK. ELF ABI, loader path and SONAME rules | systemd system/user units, daemon-reload, exact owned service, stop/disable before remove. No forced login linger | vendor-approved fwupd/LVFS or vendor tools. Linux device safety admission | clean native install, reboot, update, uninstall |
| Fedora/RHEL family, others | RPM / DNF when qualified. Portable SPK fallback | systemd. Non-systemd OpenRC distinct optional provider | same capability approach | per distro/ABI, not assumed from Ubuntu |
| Windows x64/ARM64 | Authenticode MSI for SDK/SPM/apps. Optional winget, MSIX if suited. GNU/MSVC ABI distinct. Per-user MSI or machine product scope | Service Control Manager (SCM) with restricted account, install/stop/start/reconfigure/remove. Per-user startup opt-in if needed, not fake service | vendor-approved driver/firmware signed tools, WinPE separate | fresh VM, UAC, reboot, locked binaries, PATH and registry owner |
| macOS arm64/x64 | Signed notarized .pkg or .app/.dmg. Developer ID. Homebrew optional. Dylib rpaths and codesign | launchd LaunchDaemon / LaunchAgent, plist ownership and scope, unload/bootout | vendor OS-supported updater only. No generic Mac system flash | native Mac. Gatekeeper. New shell. Clean remove |
| FreeBSD amd64/aarch64 | native pkg repository. User-local portable payload | rc.d/service/sysrc controlled keys and exact jail/host scope | approved device provider | native BSD VM/host, boot after install |
| Other BSDs | OpenBSD/NetBSD are distinct targets. Native package tools and rc policies per OS | corresponding native service controller | capability-gated | no FreeBSD evidence reused blindly |
| SimpleOS | built-in package service, image base, SPK, launcher and associations | existing Simple Process Manager (not Package Manager) and OS service registry. Device grants separate | strict signed driver/firmware and live device identity | QEMU + physical lane |
| Android arm64 | signed APK internal/direct, AAB Play | Android process/background service lifecycle, foreground-service permission, WorkManager. No desktop daemon promise | OEM-managed OTA only unless separately authorized dedicated board | real device + Play internal track |
| iOS/iPadOS arm64 | App Store/TestFlight, permitted development/managed distribution | iOS lifecycle/background tasks. No arbitrary persistent daemon | Apple-authorized OS update only | real device + TestFlight, App Store if published |
| Bare metal/embedded/SSD/FPGA | signed target firmware/bitstream/boot kit, board tool. Host tools packaged normally | no host daemon on MCU. Runtime services as firmware features | vendor-approved loader, JTAG/SWD or NVMe updater when permitted. Simulation independent | sacrificial board/media, post-boot and recovery |

Native OS package managers own their files. The universal installer may call them with admitted local package handles and read their state. It must not independently delete owned files or simulate success by changing a private JSON/SDN record. For portable packages, existing generation owner is authoritative. Never use global library search paths as dependency resolution. Relocatable SDK, lockfile, ABI-specific side-by-side compiled libs, RPATH/loader mapping. No install-time rebuild if admitted compiled variant exists. Relate to [compiled-library and JIT cache plan](https://chatgpt.com/library?file_id=libfile_fde3_f-e261d3f487c081918ab9c9701f7d35af_d42b59d4f8f08191864ae013c9e4242e&account_id=personal).

## 4. Server inventory, web management and daemon lifecycle

Start by packaging Simple Web Server as an ordinary foreground binary. Register it with one native supervisor and verify a page from a clean install. Then give the Caret Developer Server a persistent deployment adapter and deploy a small web app to that host. The two operations require different owners. A host can serve many apps without a new OS daemon for each route.

### 4.1 What is in the repositories

The following **91 audit rows** cover 20 web or HTTP candidates (H), 27 candidates for the shared administration console (G), 24 session or job endpoints (S) and 20 exclusions or pending cases (X). These are source roles and implementation destinations. They include variants, libraries, examples and overlaps. They cannot be counted as 91 shipping servers. None received a new runtime qualification here.

| Route | Deployment and web design |
|---|---|
| H | Web data plane, API or hosted web component. Preserve its protocol and give the owner a console page. A handler without a listener becomes a hosted route. Exposure requires separate approval. |
| G | Project its typed status and permitted actions through the shared console. Keep the native protocol private to its authorized clients. One service can supply several rows. A model must acquire a working runtime first. |
| S | Launch with the user, client, VM or job. Provide a session view from the parent if useful. No boot registration or standalone web management port. |
| X | Keep excluded pending explicit evidence or treat as fixture/library. Do not expose as a network service. |

**Coverage.** The audit checked the complete recursive path listings of [core app](https://github.com/ormastes/simple/tree/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app), [lib](https://github.com/ormastes/simple/tree/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib) and [OS](https://github.com/ormastes/simple/tree/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os), and the 26 other distinct project repositories in [Simply's 28 records](https://github.com/ormastes/simply/blob/e84b0b8231f38856cbbd565d683c7542ceb5c118/data/projects.sdn). The core app tree has 313 immediate directories. The review included the first up to 185 lines of all 256 non-generated `src/app/**/main.spl` entries outside `_cg`, selected deeper implementations, split owners, scripts, examples and manifests. Links below identify the file at the inspected commit. Some rows are inferred from filenames and interfaces. An unlisted private repository, generated product, indirect flag, function outside the inspected ranges or unpublished binary can escape this audit. Re-run the inventory at release time using §4.2. Plan 2 accounts for each catalog project including those without an identifiable server.

Use [the freeze notice](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/dev_server/README.md), the [Carbon design](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/doc/05_design/simple_developer_server_carbon_design_2026-12-09.md) and [implementation plan](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/doc/03_plan/release/1.0.0/simple_developer_server_plan_2026-12-09.md) as migration context. Change the split [Caret Suite](https://github.com/ormastes/simple-caret-suite/tree/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app) implementation for moved applications. Verify each release lock before switching the source of a shipped binary.

#### 4.1.1 Web hosts, applications and web-facing backends

| ID | Source and role | Web | Existing evidence, missing step or acceptance check |
|---|---|---|---|
| SV-01 | [Simple Web Server](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/simple_web_server/main.spl) | H | HTTP and SSR host. Loopback 8080 by default. Validate an actual page and a bad config. Test the optional vector ingest mode separately. |
| SV-02 | [Developer Server](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/dev_server/main.spl) | H | Caret Suite development host on loopback 8780. Prove an admitted SWA route, one service action and a restart. The demo state is in memory. |
| SV-03 | [CS Server](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/cs_server/main.spl) | H | Independent Caret package on loopback 8317. Require private state, consent and setup. Test unauthorized rejection and authorized session creation. |
| SV-04 | [Caret provider proxy](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/llm_caret/server.spl) | H | Optional server mode. Check OpenAI and Anthropic compatibility with a fixture provider. Never route credentials to the console. |
| SV-05 | [Caret messaging](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/llm_caret/messaging/adapter/server/http_server.spl) | H | HTTP and SSE plus worker. Verify stream, reconnect and bounded queues. One worker owner. |
| SV-06 | [Caret Slang](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/llm_caret/slang_llm_server_main.spl) | H | Model endpoint on 8721. Check actual output and abort. Resolve the collision with core Slang before activation. |
| SV-07 | [Core Slang](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/slang_server/main.spl) | H | Compare with the [standalone Slang entry](https://github.com/ormastes/slang/blob/f2852b5ab2c197b6b22cebbcd7d9c49546adfd82/src/bin/slang.spl). Admit one owner for 8721. Test real GGUF or supported Llama generation and cancel. Listing a model does not establish it can run. |
| SV-08 | [SCV gateway](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/scv/gateway_commands_v1.spl) | H | Development gateway. Keep production blocked until authenticated transport and policy pass. Exercise draft lookup with no publication. |
| SV-09 | [ERP](https://github.com/ormastes/simple-erp/blob/b6268a1347832aa22be298e2818612adee78cd42/src/server/main.spl) | H | HTTP on loopback 8080 behind a protected ingress. Reserve a distinct backend port from the web host, test login and tenant isolation. |
| SV-10 | [Restaurant](https://github.com/ormastes/simple-restaurant/blob/52abed4fae8a3346ed0ae91d63761f18c4632e9e/main.spl) | H | Startup requests port 3001. Prove a socket and real order round trip first. The framework start and wait path alone cannot prove it. |
| SV-11 | [Simple Portal](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/simple_portal/main.spl) | H | Portal start path on 4040. Require external HTTP readback, including assets. Early readiness output cannot certify service. |
| SV-12 | [Portal legacy](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/portal/server.spl) | H | Separate TCP implementation. Trace CLI startup to accept loop. Resolve alias or migrate content before enabling either portal. |
| SV-13 | [DevHub](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/devhub/gui_server.spl) | H | Loopback GUI. Check authenticated project list. Prefer foreground until persistent state and lifecycle are declared. |
| SV-14 | [IDE dashboard](https://github.com/ormastes/simple-ide/blob/92d78d7338a9083712a79366d830f4b1f30478d3/src/dashboard/main.spl) | H | Serve path. Prove rendering and a live read-only measurement. Keep development scope by default. |
| SV-15 | [LLM dashboard](https://github.com/ormastes/simple-ide/blob/92d78d7338a9083712a79366d830f4b1f30478d3/src/llm_dashboard/main.spl) | H | Web mode. Validate real session data and logout. Exclude the login-only test helper. |
| SV-16 | [Web dashboard](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/web_dashboard/server.spl) | H | Terminal-facing dashboard. Require per-session authorization and disconnect cleanup. No public PTY. |
| SV-17 | [Simple Lab](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/simple_lab/lab_server.spl) | H | HTTP and WebSocket lab. Isolate kernels, bound cell data and cancel one run. Scope to user. |
| SV-18 | [Enterprise Store](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/enterprise_store_app/main.spl) | H | HTTP handler and domain logic. Supply a hosted component with request tests before treating it as a listener. |
| SV-19 | [Simple UI web](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/ui.web/server.spl) | S | HTTP and WebSocket renderer scoped to the launching app. Check refresh and close. Treat async file watching separately. |
| SV-20 | [TUI web](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/ui.tui_web/server.spl) | S | Browser session around a TUI. Check resize, stream and revocation. Terminate on session expiry. |
| SV-21 | [Sheets UI access](https://github.com/ormastes/simple-ide/blob/92d78d7338a9083712a79366d830f4b1f30478d3/src/office/sheets/access_server.spl) | X | Opt-in test surface. Keep disabled in production. Confirm test route is absent in release. |

#### 4.1.2 Network protocols, orchestration and local infrastructure

| ID | Source and role | Web | Existing evidence, missing step or acceptance check |
|---|---|---|---|
| SV-22 | [Orchestrator controller](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/orchestrator/controller_service_command_v3.spl) | G | Controller service commands. Show fleet and jobs. Require an authenticated enroll, schedule, cancel and drain round trip. |
| SV-23 | [Orchestrator host](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/orchestrator/host_authenticated_service_v6.spl) | G | Run as a signed host enrollment with a single privileged owner. Check post-reboot identity and lease release. |
| SV-24 | [Orchestrator SSH and stdio](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/orchestrator/server_command_v1.spl) | S | Transport mode for a session. Check peer binding and terminal status. No additional boot service. |
| SV-25 | [SCV publish worker](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/scv/gateway_publish_queue_worker_v1.spl) | G | Background role of the gateway. Show queue depth, fail closed on absent grant. No publish action from health UI. |
| SV-26 | [Hosted SSH daemon](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/hosted/sshd/main.spl) | G | Protocol server. Show session counts and host key fingerprint. Check authorized fixture login and clean logout. |
| SV-27 | [FTP daemon](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/ftpd/main.spl) | G | Legacy protocol. Bind only to an approved isolated profile. Test passive transfer under confined root. No default external exposure. |
| SV-28 | [SSO daemon](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/ssod/main.spl) | G | Restricted identity service. Verify grant and denial with test principals. Display only readiness and policy revision. |
| SV-29 | [Security daemon](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/ssecd/main.spl) | X | Status path, active IPC unproven. Keep private pending owner, authentication and live request tests. |
| SV-30 | [Redis compatible server](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/redis_server/main.spl) | G | RESP endpoint on loopback 6399. Verify PING, bounded SET and GET, retention policy and restart. |
| SV-31 | [Postgres mimic](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/postgres_mimic_server/main.spl) | G | Line and PostgreSQL wire modes. Check real client handshake and query. Bind mode in service identity. |
| SV-32 | [Mail spool](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/mail_server/spool_admission_v1.spl) | X | Admission logic. No SMTP claim. Add a transport, queue recovery, sender policy and delivery fixtures before promotion. |
| SV-33 | [Semantic cache](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/cache_daemon/main.spl) | G | Per-user cache authority. Prove miss, build, cross-process hit, invalidation and eviction. Report only aggregates. |
| SV-34 | [Compiler cache entry](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/compiler/80.driver/cache/daemon/cache_daemon_main.spl) | G | Map to the same authority when ownership keys coincide. Prove no second writer. Expose hit counts through the owner. |
| SV-35 | [Cache gateway](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/cache_gateway/main.spl) | X | Audit and metrics commands. Route read-only summaries through cache UI after verification. Do not invent a gateway listener. |
| SV-36 | [SJ daemon](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/sj_daemon/main.spl) | G | Repository scope and lock. Demonstrate sustained request loop after launch and clean stop. Start followed by immediate shutdown is a failed gate. |
| SV-37 | [Task daemon](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/task_daemon/main.spl) | G | Background task controls. Verify a task moves to terminal state across restart and no unrelated task is killed. |
| SV-38 | [Test daemon](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/test_daemon/main.spl) | G | User or project owner. Exercise file protocol, SSpec run and cancellation. Distinguish generic and lightweight variants in receipts. |
| SV-39 | [Watcher](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/watch/watcher_daemon.spl) | G | Project helper. Prove debounced edit, rebuild and watcher teardown. Disable autostart by default. |
| SV-40 | [Debug broker](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/debug_broker/owner_loop.spl) | G | User owner loop. Show counts only. Prove session detach and reject cross-user operations. |
| SV-41 | [BuildRunner](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/buildrunner/main.spl) | S | Manager and per-attempt children. Show job state through the controller. No additional long-lived server without a launch manifest. |
| SV-42 | [Distributed build worker](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/build/scheduler/worker_main.spl) | S | One leased attempt. Check result and cancellation, release sandbox, retain signed evidence. |
| SV-43 | [SimpleOS GPU host](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/simpleos_gpu_host/main.spl) | G | Host bridge for a VM. Show adapter availability and bounded queue status. Bind to the correct VM lease and release on shutdown. |
| SV-44 | [SimpleOS audio host](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/simpleos_audio_host/main.spl) | G | VM audio bridge. Check stream negotiation, stop and guest isolation. No audio samples in console. |
| SV-45 | [Simple Process Manager](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/simple_process_manager/main.spl) | G | Process IPC, separate from SPM. Verify child supervision and status. Never expose arbitrary spawn in web UI. |

#### 4.1.3 IDE, protocol, rendering and session endpoints

| ID | Source and role | Web | Existing evidence, missing step or acceptance check |
|---|---|---|---|
| SV-46 | [Simple LSP](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/lsp/main.spl) | S | Editor child. Initialize, check diagnostics and shut down on EOF. |
| SV-47 | [Markdown LSP](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/md_lsp/md_lsp_main.spl) | S | Markdown-specific child. Check a reference and shutdown. |
| SV-48 | [DAP](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/dap/nogc_sync_mut/main.spl) | S | Select the supported variant explicitly. Check initialize and disconnect. A generic launcher error is a blocked variant. |
| SV-49 | [MCP](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/mcp/main.spl) | S | Launcher family with bootstrap, sync, async, file and JJ variants. Test handshake, tools list and one scoped read per emitted variant. |
| SV-50 | [LSP MCP](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/lsp_mcp/main.spl) | S | Editor protocol bridge. Check one symbol lookup. |
| SV-51 | [Simple LSP MCP](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/simple_lsp_mcp/main.spl) | S | Separate wrapper. Deduplicate only after entrypoint and transport parity. |
| SV-52 | [Serial MCP](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/serial_mcp/main.spl) | S | Session-scoped device grant. Test loopback fixture then release the device. |
| SV-53 | [MCP GDB](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/mcpgdb/main.spl) | S | Debugger child. Fixture attach and detach. No background remote command surface. |
| SV-54 | [SPipe MCP](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/spipe_mcp/main.spl) | S | One read-only fixture request, deny unapproved paths. |
| SV-55 | [TRACE32 MCP](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/t32_mcp_server/main.spl) | S | Help-only lightweight entry requires a real transport selection. Prove fixture handshake before hardware testing. |
| SV-56 | [Caret messaging MCP](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/llm_caret/messaging/mcp/server.spl) | S | Session-bound tool endpoint. Check workspace scope and cancellation. |
| SV-57 | [Obsidian MCP](https://github.com/ormastes/simple_obsidian_tools/blob/59d70ac57fbe890d463b4e1ec1a22580e38f18fb/src/mcp/server.spl) | S | Plugin or editor lifetime. Check scoped vault read and close. |
| SV-58 | [Jupyter kernel](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/jupyter_kernel/main.spl) | S | Parent bridge uses line messages. Test notebook evaluation and interrupt through the actual client. |
| SV-59 | [CLI socket](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/ui.cli/socket_server.spl) | S | Local line-delimited JSON. Require peer scope, bounded frames and shutdown. |
| SV-60 | [Play window manager](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/play/wm_daemon.spl) | S | Owned by play session. Check close and resource release. |
| SV-61 | [IDE frame daemon](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/tools/electron-shell/ide_frame_daemon.spl) | S | Shell helper. Check first frame and child teardown. |
| SV-62 | [Pure browser daemon](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/tools/electron-shell/pure_simple_browser_daemon.spl) | S | Shell helper. Verify navigation and process exit. |

#### 4.1.4 SimpleOS native roles

| ID | Source and role | Web | Existing evidence, missing step or acceptance check |
|---|---|---|---|
| SV-63 | [Combined user server](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/apps/servers_user/main.spl) | H | Separate HTTP, WebSocket and database capabilities within one owner. Test each enabled mode and release on stop. |
| SV-64 | [Native SSH](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/apps/sshd/sshd.spl) | G | Guest-side endpoint distinct from hosted SSH. Check permitted key, denied key and jailed access. |
| SV-65 | [DB daemon](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/apps/dbd/dbd.spl) | G | Guest database. Check authenticated DBFS transaction, crash recovery and close. |
| SV-66 | [OS registry server](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/apps/registry/registry_server.spl) | H | Guest HTTP registry. Keep trust domain distinct from public Simple registry admission. Check catalog and unauthorized write. |
| SV-67 | [smux](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/apps/smux/server.spl) | S | User session multiplexer. Test attach, detach, reconnect and shutdown under the same identity. |
| SV-68 | [OS MCP](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/services/llm/mcp_os_server.spl) | S | Capability-scoped OS tooling. Test denied action and client disconnect. |
| SV-69 | [OS HTTP service](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/services/web/http_service_main.spl) | G | Native IPC service. Verify a real network request separately from IPC readiness. |
| SV-70 | [Network service](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/services/netstack/net_service_main.spl) | G | Guest stack. Surface aggregate link state. Exercise DHCP and DNS in isolated virtual network. |
| SV-71 | [Service manager](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/services/init/service_manager_main.spl) | G | Boot service inventory and dependency order. Read-only recovery view. Protect PID 1 from removal. |
| SV-72 | [Fleet administration](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/server/fleet_admin_service.spl) | G | Service model. Expose read-only fleet status once wired. Require a real guest operation. |
| SV-73 | [Enterprise operations](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/server/enterprise_ops_service.spl) | G | Role model. Bind allowed operations to policy and journal, test denial. |
| SV-74 | [Reverse proxy](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/web/reverse_proxy_service.spl) | G | Routing model. Require real data forwarding, isolation and drain evidence. |
| SV-75 | [Storage gateway](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/storage/object_file_gateway.spl) | G | Model for file and object operations. Require live I/O and quota proof before enabling a remote data path. |

#### 4.1.5 Planning, samples and retired aliases

| ID | Source and role | Web | Existing evidence, missing step or acceptance check |
|---|---|---|---|
| SV-76 | [Toolingd](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/toolingd/main.spl) | X | Protocol and readiness output. Require a long-lived bounded worker before registration. |
| SV-77 | [LMS](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/lms/main.spl) | X | Prove a listening server and useful action before shipping a daemon. Track lms_simple independently. |
| SV-78 | [LMS simple](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/lms_simple/main.spl) | X | Separate entrypoint. Readiness alone is insufficient. |
| SV-79 | [LLM Runtime](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/llm_runtime/serve_plan.spl) | X | Serve planner. The selected backend owns the endpoint. No new process from planning. |
| SV-80 | [Web wrapper](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/web/main.spl) | X | CLI adapter. Identify actual backend and lifetime before promotion. |
| SV-81 | [Web stack example](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/web_stack_sample/app.spl) | X | Use as an HTTP acceptance fixture only. |
| SV-82 | [Login-only helper](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/llm_dashboard/login_only_server.spl) | X | Test or setup scope. No production login-only listener. |
| SV-83 | [PostgreSQL project](https://github.com/ormastes/simple-spostgre/blob/9907310d564407f3ee947fcc70a0e6f6bd755496/src/tool/main.spl) | X | CLI and engine evidence. Require a proven persistent server before admission. Keep separate from PG mimic. |
| SV-84 | [Payment local gateway](https://github.com/ormastes/simple-payment/blob/5a15ac1c2085696818ca29c60ee583517c9addcc/src/gateway/local_gateway.spl) | X | Library integration. Do not turn payment handling into an exposed web service by default. |
| SV-85 | [LLM CLI server library](https://github.com/ormastes/simple-llm-cli-tools/blob/402e93c1e16ed06367297b3f1968ec609e4d7aba/src/lib/nogc_async_mut/llm/server.spl) | X | Library, bind to an actual executable owner first. |
| SV-86 | [svllm](https://github.com/ormastes/slang/blob/ff98a6c9be0c02ef50dde06176efcf210d9cd005/README.md) | X | Historic alias only. The [rename and unification](https://github.com/ormastes/slang/blob/f2852b5ab2c197b6b22cebbcd7d9c49546adfd82/doc/STATUS.md) route it to Slang. Never register a second service from this name. |
| SV-87 | [CMM LSP example](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/examples/10_tooling/trace32_tools/cmm_lsp/lsp_server.spl) | X | Development example. Keep parent-owned if promoted. |
| SV-88 | [CMM MCP daemon example](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/examples/10_tooling/trace32_tools/cmm_lsp/mcp_daemon.spl) | X | Development example. Prove fixture lifecycle first. |
| SV-89 | [TRACE32 LSP MCP tooling](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/examples/10_tooling/trace32_tools/t32_lsp_mcp/tool_daemon.spl) | X | Example tool helper. Require explicit debug device grants. |
| SV-90 | [Korean stock MCP example](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/examples/10_tooling/korean_stock_mcp/main.spl) | X | Example only. No permanent service registration. |
| SV-91 | [Minimal MCP sample](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/examples/10_tooling/minimal_mcp/minimal_mcp.spl) | X | Keep as a protocol smoke test. |

### 4.2 How to keep every service accounted for

Add a CI inventory target to the existing release pipeline. Derive the executable set from graph roots, alias tables, native package file lists, launchers, daemon manifests, image service catalogs, desktop helpers, plugin declarations and final artifacts. Scan reachable code and generated shims for listener creation, IPC servers, `serve` flags, foreground loops, queue consumers and background activation. Record conditional build flags. Reconcile dynamic evidence by capturing process trees, opened sockets and activation records on a fixture host. A file named `server.spl` and an externally managed child both require classification.

- Key the product by publisher, canonical component and variant. Key its instance by target, scope, principal and instance name. Keep migration aliases in a separate unique index. Derive supervisor IDs from stable keys, independently of the binary version. Compare the desired dependency DAG with native dependencies and reject cycles.
- Store repository, commit, entrypoint, image/package path, actual launch argv, OS and ABI, roles, owner, service capability, web policy, protocol, data owner, default scope/start, sample request, test IDs and evidence date. Exclusions carry a reason and owner. Fail a release when any emitted executable lacks a disposition, two providers claim the same instance, or an approved instance has an undeclared listener.
- Expand [SimpleOS service manifests](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/service_manifest.spl) against [the init manager](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/services/init/service_manager_main.spl) and the actual image. Reconcile process, scheduler, reincarnation, device registry, supervisor, drivers, VFS, DBFS, block, filesystem, storage, database, cluster, containers, virtualization, workload, netstack, wireless, firewall, pkg, launcher, update, power, firmware, print, input, display, audio, media, desktop, WM, theme, LLM, telemetry and server profiles. These are OS components. A library or capability endpoint is a child of the owning service until proved independently launchable.
- Publish counts by unique service owner and by release target. Coverage = classified emitted entrypoints / emitted entrypoints. Web coverage = eligible owners with a tested console view / eligible owners. Require 100% classification and tested management views for every promoted H/G owner. Report blocked and excluded owners alongside the denominator. A port opened by a UI test fails the production image gate.

### 4.3 Common registration and deregistration contract

Keep [`simple daemon list|use`](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/daemon/main.spl) for debug broker selection. Add the following proposed `simple service` commands and a single provider interface. Use the same code from SPM, a native setup program, SHS, GUI, web and Orchestrator. Production code accepts typed records. The command examples describe the intended end state.

```text
simple service list --scope user
simple service plan register <component> --instance default --start manual
simple service register --plan <file> --approve <digest>
simple service enable <instance>                 # future automatic start
simple service start <instance>                  # current process
simple service status <instance> --format sdn
simple service stop <instance> --drain
simple service disable <instance>
simple service plan deregister <instance> --keep-data
simple service deregister --plan <file> --approve <digest>
spm uninstall <component> --keep-data            # also removes owned package if unused
```

```text
ServiceKey       = target + scope + principal + component + instance
ServiceBindingV1 = key, ownerPackage, ownerReceipt, supervisor, binaryDigest,
                   executableRelativePath, argv[], workingDirectory, accountRef,
                   configRef, stateRootRef, secretRefs[], allowedCapabilities[],
                   dependsOn[], listenClaims[], startMode, restartBudget,
                   readinessProbe, functionalProbe, drainDeadline, webPolicy
ServiceViewV1    = registered, enabled, desired, observed, effectiveAccount,
                   nativeId, revision, generation, processIdentity, listeners[],
                   health, pendingReason, lastOperation
ServiceProviderV1
  observe(key) -> ServiceViewV1
  reconcile(binding, expectedRevision, authorizedOperation) -> NativeReceipt
  setEnabled(key, flag, expectedRevision) -> NativeReceipt
  start(key, generation) -> ProcessIdentity
  drainStop(key, generation, deadline) -> DrainResult
  deregister(key, expectedRevision, ownerReceipt) -> RemovalResult
  recover(operationId) -> Observed | NeedsOperator
```

**Reuse.** The [daemon SDK](https://github.com/ormastes/simple/tree/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_sync_mut/daemon_sdk) owns locks, protocol and framed local gateway operations. Keep the [async variant](https://github.com/ormastes/simple/tree/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_async_mut/daemon_sdk) on the same wire contract. Adapt [DaemonBase](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_sync_mut/service/daemon_base.spl) and the [network service pump](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_async_mut/net_service/program.spl) to forward readiness, quiesce, stop and exit reason. The [container service registry](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_async_mut/container/network/service_registry_v1.spl) is discovery. Publish a renewable endpoint lease after verification and withdraw it before drain. The [signed Linux host design](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/doc/05_design/host_linux_service_install_v3.md) retains its own enrollment checks. Avoid two restart loops. Spawn in foreground under one supervisor.

**Registration procedure**

1. Resolve the admitted package, inspect its installed owner and request a per-key lock. Verify target, effective principal, manifest version, release digest and state revision again. Foreign name, account, path or endpoint claims fail with a conflict. A matching registration converges without overwriting unrelated overrides.
2. Create service-specific least-privileged identity or use the current user. Separate read-only binary, approved writable state, configuration, transient IPC and logs. Store references to credentials. Validate binary, args and dependencies offline under the runtime identity. The broker accepts only a known manifest and operation, never a shell command.
3. Persist previous manager configuration, enable flag, ownership fingerprint, binary and migration checkpoint. Install the new definition with launch suppressed where supported. A manager that activates upon registration must be declared in the preview. Do not create a manual registration through such a backend until authorized.
4. Set the requested enable policy independently of immediate start. Capture supervisor identity, process start token and generation. Verify actual principal, process, owned socket, readiness and a domain-specific operation. Capture logs with redaction. Only then publish discovery and web routes. A disabled, intentionally stopped registration reports `RegisteredStopped`.
5. If an upgrade requires exclusivity, drain, checkpoint, stop the old generation and perform the switch with recorded downtime. Multi-instance-safe web apps may overlap generations. On failed readiness restore the previous binding and enable/start state where migration permits. A one-way migration requires an approved restore path or a blocked upgrade.

**Deregistration procedure.** Check reverse dependencies and last remaining users of shared binaries. Remove ingress, withdraw leases, suppress automatic restart and drain. Stop just the verified instance, then remove owned registration, activation entries, discovery records and default route. Query the manager again and verify that a reboot or login cannot recreate it. Return `PendingRemoval` for live handles or deferred native cleanup. Leave package and state intact for `deregister`. For `uninstall` release package references after deregistration and remove only the last owned payload. Keep data and service account ACLs needed for restoration. A separate purge previews data paths, backup and retention obligations. A second removal is a no-op only after checking that the key is absent and has not been reassigned.

### 4.4 Native providers

| Owner | Register and activate | Stop, deregister and prove |
|---|---|---|
| Linux systemd | For portable installs write an owned unit in the applicable user or system unit root. A native package uses the distribution's unit path. Use an absolute foreground executable, escaped arguments, `Type=exec` on supporting systems, or `Type=notify` only after implementing readiness notification. Configure process limits, `Restart=on-failure` with bounded starts and a stop timeout. Use `RuntimeDirectory`, `StateDirectory` and tested hardening controls. Reload the correct manager. Enable only when selected. | With the same optional `--user` scope, inspect `systemctl show` fields `FragmentPath`, `MainPID`, `ActiveState` and `UnitFileState`. Disable and stop owned socket/timer activators before the service. Remove only owned definitions via their owner, run `daemon-reload` and inspect again. A static unit might still be activated by dependencies. Never silently enable linger. |
| Windows SCM | A machine service needs the SCM dispatcher, control handler and status reporting or a signed service host with a fixed child contract. Use `CreateServiceW` and controlled updates with quoted absolute image path, minimum service rights and a restricted account. Use MSI ServiceInstall and ServiceControl when MSI owns it. Ordinary portable user apps remain manual unless a distinct login provider is selected. | Query config, service status and process identity. Signal stop, wait for stopped, request `DeleteService` via the owner, close all handles, poll until the entry disappears. Deletion can stay pending. Do not recreate that name while marked for delete. Verify SCM state and MSI repair/uninstall behavior. |
| macOS | Use `SMAppService` for eligible signed bundled login items, agents or daemons. Record helper identity and authorization status. For managed non-bundled jobs use an owned launchd definition with `ProgramArguments` and the explicit system or GUI domain. Handle login and approval requirements. | Use the matching unregister API or bootout in the original domain, then remove only the owned job file. Query status after login/reboot. Report `RequiresApproval` when system settings block enablement. Never mix both owners for the same helper. |
| FreeBSD | Install an owned `rc.d` script via pkg or authorized portable owner. Set PROVIDE, REQUIRE, `rcvar`, account and command. Use `rc.subr` and a supervised foreground or correctly tracked daemon PID. Record original rc.conf value and jail. Set enabled via `sysrc` when requested. | Use the correct jail's `service` control. For a disabled definition use the appropriate one-time action. Restore the owned enable key only if unchanged. Remove via pkg or file owner and check boot state, process and listener. Test rc ordering in a FreeBSD VM. |
| SimpleOS | Submit package and service metadata to the package owner. Have init validate dependency order and grant handles for required network, storage and devices. Emit a binding to an image generation or a removable package. | Drain capabilities, stop the process, revoke handles, remove the launch catalog entry and verify against the next boot. Refuse removal of boot-critical or depended-on entries. Replacing an image component goes through Plan 3. |

Implementation references for the adapters include [systemctl](https://man7.org/linux/man-pages/man1/systemctl.1.html), [systemd.service](https://man7.org/linux/man-pages/man5/systemd.service.5.html), [systemd.exec](https://www.freedesktop.org/software/systemd/man/latest/systemd.exec.html), [SCM create](https://learn.microsoft.com/en-us/windows/win32/api/winsvc/nf-winsvc-createservicew), [SCM delete](https://learn.microsoft.com/en-us/windows/win32/api/winsvc/nf-winsvc-deleteservice), [MSI install](https://learn.microsoft.com/en-us/windows/win32/msi/serviceinstall-table), [MSI control](https://learn.microsoft.com/en-us/windows/win32/msi/servicecontrol-table), [SMAppService](https://developer.apple.com/documentation/servicemanagement/smappservice), [launchd jobs](https://developer.apple.com/library/archive/documentation/MacOSX/Conceptual/BPSystemStartup/Chapters/CreatingLaunchdJobs.html), [FreeBSD rc scripting](https://docs.freebsd.org/en/articles/rc-scripting/) and [FreeBSD configuration](https://docs.freebsd.org/en/books/handbook/config/).

### 4.5 Install a web server with SPM, then deploy to it

**Two targets.** Installing `simple-web-server` provisions an executable and optional OS binding. Deploying an application to a web host provisions a site, hosted component or service behind an existing listener. A static site needs no daemon. A web service with a separate binary uses §4.3. A scheduled job gets neither a site nor an HTTP listener unless its manifest also declares a site. The names below are proposed aliases. Plan 2 defines resolution and the archive rules.

```text
spm install simple-web-server --scope user --service manual --plan
spm install apply --plan <host-plan> --approve <digest>
simple service start <web-instance>
spm install simple-dev-server --scope user --service manual --plan
spm host inspect workstation --capabilities
spm deploy @team/portal --host workstation --site docs --plan
spm deploy apply --plan <deployment-plan> --approve <digest>
spm deploy status --host workstation --site docs
spm deploy rollback --host workstation --site docs --generation <previous> --plan
spm undeploy --host workstation --site docs --keep-data --plan
```

An initial setup transaction may include both host and deployment controller. Otherwise apply the developer server plan, start its instance and pair it before calling inspect. An HTTP-only host which lacks managed deployment may accept a local static content provider if explicitly advertised. Bare HTTP credentials confer no authority to deploy. A remote target uses the authenticated Orchestrator agent or a paired host adapter. Bind approval to its verified identity, including the selected tenant.

```mermaid
flowchart LR
  CLI["SPM CLI or setup UI"] --> Resolve["Resolve and verify"]
  Resolve --> Plan["Target plan and approval"]
  Plan --> Installer["Native installer"]
  Installer --> Supervisor["Service manager"]
  Plan --> Controller["Developer Server adapter"]
  Controller --> Catalog["Durable generations and routes"]
  Controller --> Installer
  Catalog --> Edge["Simple Web Server"]
  Edge --> Site["Read-only static or SWA content"]
  Edge --> Backend["Private HTTP or IPC backend"]
  Admin["Shared admin console"] --> Broker["Scoped management broker"]
  Broker --> Controller
  Broker --> Supervisor
```

**Existing composition points**

| Source | Reuse and implementation gap |
|---|---|
| [Web host config](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/simple_web_server/config.spl), [CLI](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/simple_web_server/cli.spl), [serving](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/simple_web_server/serve.spl) | Inspected defaults include loopback 8080, one worker, 10,000 connection limit, 1 MiB body, 15 s read/write, 60 s idle and 10 s drain. Review capacity per target. The root guard and config check are useful preflight checks. `--check` does not start a server. `/health` and `/ingest` on the single-owner vector path cannot stand in for a generic SSR probe. |
| [HTTP library](https://github.com/ormastes/simple/tree/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_sync_mut/http_server) and [shared HTTP core](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/common/net/http_core.spl) | Keep HTTP parsing, TLS, router and proxy in the web stack. Use a read-only generation snapshot for route lookup. Keep administration in a separate origin and process. Add a conformance test for every enabled proxy and upgrade feature. |
| [Developer Server main](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/dev_server/main.spl) and [managed host](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/dev_server/managed_service_server_v1.spl) | Extend `ManagedServiceHostV1`, `ServiceManifestV1` and `ComponentDescriptorV1`. The development path includes demo sessions and a sample tracker action. Health can return HTTP 200 with a report that needs inspection. Current map updates and generation rollback cannot restore external state. Persist decisions, stage real artifacts, eliminate test principals and verify effective actions. |
| [SWA host](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/dev_server/swa_archive_host_v1.spl) and [SPK service loader](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/dev_server/spk_service_package_v1.spl) | Retain archive validation and the hosted router. Require a trusted outer descriptor, nested digest and format discrimination from Plan 2 before registration. No bootstrap script in the public upload path. |
| [Developer server policy](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/config/dev_server/developer_server_policy_v1.sdn) | Keep `local_dev`, `single_team`, `team_ha` and `large_collab_1m2` as named policy profiles. A name provides no scale guarantee. Preserve auth/admission → concurrency budget → transaction boundary → domain handler → commit/outbox → audit/result. Apply policy to management mutations too. |
| [CS setup console](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/cs_server/web_console_v1.spl) and [CS main](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/cs_server/main.spl) | Integrate existing overview, accounts, usage, approvals, servers, API and config views with a link or scoped adapter. Keep CS session authority, tokens and account setup within CS. Its explicit plaintext development mode remains local. Never use it as the production remotely accessible control plane. |
| [Restaurant framework start](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_async_mut/web_framework/app.spl#L253-L304) | Running flags, prints and a wait loop do not demonstrate request handling. Trace to a working HTTP backend or adapt the handler to the hosted router. Exercise a real request in CI. |

**Target transaction.** Add `WebDeploymentV1` with host ID, tenant, site, release lock, generation, expected route revision, normalized hostname, path prefix, component kind, backend handle, identity policy, secret references, health request, migration class and retention. Stage beneath a private transaction-owned generation root. Use a verified local handle or target-initiated pull from an allowed origin by digest with bounded resume. For disconnected sites import the signed bundle from Plan 2. The admin API has no arbitrary file path or source URL parameter.

1. Probe host capabilities, available space, policy and existing bindings. Reject an unsupported kind, unsafe path, wrong identity, duplicate normalized host/prefix or unowned port. Host name aliases, wildcards and trailing separators must resolve deterministically. Reserve administration and boot paths. A public route requires an approved domain, TLS certificate reference and reachability policy.
2. Build the dependency DAG for web assets, services and optional CLI components. Validate full composition before any effect. Separate read-only assets and writable state. For stateless workers permit parallel staging. Partition sessions need affinity and reconnect or drain. Singletons require a fenced epoch. Message-driven jobs require idempotent work IDs. Scheduled jobs require one scheduler lease. External processes delegate to the service owner.
3. Persist a pending operation, stage and verify a hidden generation. Run the offline config check and a tenant-scoped request through a private test route. Provision a backend on an assigned private socket or port. Avoid the shared 8080 default. Reject a pre-existing foreign process even when it responds successfully.
4. Commit one route snapshot with a compare-and-swap on the previous revision, persist its generation and activation intent, then wait for a matching data-plane acknowledgement. Existing requests pin their old snapshots. Probe the exact external origin with the expected content digest or API result and tenant. Record traffic switch and service version independently.
5. Drain old requests to a declared deadline. Gracefully close or reconnect long-lived sessions. Retain prior files and compatible schema until the rollback window ends. On failed activation repoint to the previous healthy snapshot only if the observed revision is still ours. Otherwise replan. No automatic reverse migration for incompatible data.
6. On crash, compare journal, route revision, actual serving generation, supervisor identity and backend state. A lost acknowledgement cannot justify a second deployment. Undeploy unbinds the site first and releases only its own references. Retain shared server, independent sites, credentials and application data by default.

### 4.6 Give most servers a web interface

Use one administration origin per trust scope. Serve static UI assets with the existing web stack. Start with a local loopback console on demand. Machine-wide mutations go through a separate authenticated local broker with native peer checks and typed operations. On remote hosts use authenticated Orchestrator transport or an explicitly paired TLS endpoint. Keep the administration server independent of the public site it manages so that an invalid site config is recoverable from CLI. Applications may link to their own richer interfaces on separate origins.

| View | Actions and limits |
|---|---|
| Servers | Filter by host, type, package, scope and health. Show desired and observed status, version, owner, endpoint visibility, final probe and latest failure. Disabled features explain the missing permission or provider. |
| Instance | Start, drain, stop, restart, enable, disable, view dependencies, configure, compare update, roll back, deregister, uninstall. Display the exact impact, current site users and retained paths first. |
| Web sites | Hostnames, TLS expiry, root/route conflicts, last probe, backend revision, request count, latency, errors, active sessions and drain status. Restrict logs to redacted metadata. |
| Specialized views | Cache hits and eviction, queue depth, model readiness, active job IDs, backup age, storage headroom and boot profile status. CS handles account grants. No arbitrary shell, SQL, raw debugger, firmware flash or disk-write endpoint. |

```text
GET  /management/v1/capabilities
GET  /management/v1/services?cursor=...&limit=...
GET  /management/v1/services/{key}                 -> ETag
GET  /management/v1/services/{key}/events?after=...   (bounded SSE)
POST /management/v1/plans                          (typed action, expected revision)
POST /management/v1/operations                     (plan digest and approval handle)
GET  /management/v1/operations/{id}
GET  /management/v1/sites/{id}/generations
```

Use a scoped opaque identifier for each service. Require `If-Match` against the observed resource revision when planning a mutation, then recheck that revision at apply. Operation submission includes an idempotency key. Same principal, target, key and body returns the same operation. Reuse with a different body yields 409. Return 202 plus operation location while work runs. Report unsupported actions, denied rights, stale revision, body too large and throttling distinctly. Use [HTTP semantics](https://www.rfc-editor.org/rfc/rfc9110.html), [framing](https://www.rfc-editor.org/rfc/rfc9112.html) and [problem details](https://www.rfc-editor.org/rfc/rfc9457.html). Runtime success requires the owner receipt.

- Local startup pairs a short-lived one-use proof via trusted CLI or native UI. Never put secrets into a query string. Validate Host and Origin, prevent DNS rebinding, restrict CORS, use an authenticated session and CSRF protection, expire grants on logout and recheck authority for each operation. Separate read-only viewer, operator, deployer and host administrator permissions. Use HttpOnly and SameSite cookies with Secure on HTTPS. No public token in static assets.
- Enforce strict header and path parsing at ingress and backend. Reject ambiguous framing, repeated conflicting lengths, path traversal and encoded separators. Drop incoming identity and forwarded headers, construct trusted replacements, forbid arbitrary upstreams. Separate application scripts from admin origin. Follow [OWASP CSRF](https://cheatsheetseries.owasp.org/cheatsheets/Cross-Site_Request_Forgery_Prevention_Cheat_Sheet.html) and [WebSocket guidance](https://cheatsheetseries.owasp.org/cheatsheets/WebSocket_Security_Cheat_Sheet.html).
- Initial proposed budgets per console are 100 records per page, 64 KiB control payload, 1 MiB per event subscriber and at most 32 live subscriptions. Truncate/redact before buffering, disconnect slow readers with a resume cursor, and set timeouts for every broker call. A down service must not block inventory. Fetch package bytes out of band. Never log prompts, bearer tokens, key files or user data.
- Expose process liveness, readiness, degraded reason and a useful operation independently. Every status has an observation time. An unreachable broker makes the view stale. Health checks cannot trigger writes or fetch external content supplied by a client.

### 4.7 Implementation sequence and release evidence

| Work item | First change and proof |
|---|---|
| UI-00A | Regenerate the source ledger, identify aliases and exempt session workers. Verify manifest closure against the final image and split releases. |
| UI-03A | Implement ServiceBinding and a fake provider followed by systemd user mode. Install the web server from a signed fixture on a clean VM, start, GET known bytes, reboot or log in as appropriate, upgrade, deregister twice, reinstall and uninstall. A foreign unit of the same name must survive. |
| UI-03B | Implement read-only console and then typed actions. Pilot Redis, cache and controller. Test a genuine request on each, wrong principal, stale ETag, CSRF, forged endpoint, stalled stream and redaction. No new per-service web listeners. |
| UI-04A | Stage SWA and a service composition behind the same host. Exercise route collision, broken archive, dependency failure, old in-flight request, crash before and after switch, failed health, incompatible migration, rollback and removal of one of two tenants. Extend [the existing live HTTP spec](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/test/03_system/app/dev_server/feature/simple_developer_server_live_http_spec.spl). |
| UI-04B | Migrate the remaining H/G owners in cohorts. Run native equivalents on Windows, macOS, FreeBSD and SimpleOS. A blocked candidate stays visible with its specific failure. Require owner-attested registration, restart, domain probe, preserved data and absence of orphan listeners after removal. |

## 5. Transaction / security and firmware

State machine: DISCOVERED → RESOLVED → VERIFIED → PLANNED → AUTHORIZED → STAGED → COMMITTING → HEALTHCHECK → COMMITTED. Failure before commit → ABORTED. During reversible commit → RECOVERING → ROLLED_BACK. Ambiguous irreversible effect → NEEDS_OPERATOR. Native package/flash/store statuses may be external pending. Inspect and reconcile, never blindly retry. Use owner-specific journals with op id, generation and fencing CAS, fsync + rename or OS transaction, file/disk identity and checksums, bounded locks. No cross-host atomic guarantee. Orchestrator composes compensating steps. Separate credential manager, protected-root writer and untrusted manifest. Use existing crypto purpose tags, signed version floor, archive limits, no symlink/reparse escapes, no TOCTOU and no path outside allowed root. Revalidate all authorizations immediately before effects.

**Firmware install is unlike apps:** Stage vendor/board-qualified artifact under read-only verification. Confirm exact device serial/model/revision, firmware compat, transport, signed vendor manifest (not boolean "signature_valid" from caller), stable power, backup/recovery procedure, anti-rollback and slot capability. Require exact human-authorized plan for physical flash. Quiesce I/O, verify current generation immediately before commit, apply through authorized provider, read health/version/boot evidence after restart. Only if device explicitly supports approved revert/dual slot expose rollback. Otherwise removal = remove host-side tooling/staging, not erase running firmware. FPGA/JTAG/SSD controller FW update on lab hardware gated by equipment owner, fixture and vendor approval. simulator-only fault injection. Do not intentionally interrupt physical flash. Separate install of OVMF/OpenSBI QEMU artifacts from programming hardware. NVMe firmware workflow supports permitted lab SSDs only. Firmware activation/recovery receipts independent of host OS image. No generic raw flash script.

## 6. Proposed CLI, scripts and setup

```text
simple install plan <component> --target <host> --scope user
simple install apply --plan <file> --approve <plan-digest>
simple install status <component> --format sdn
simple install repair <component> --dry-run
simple install remove <component> --keep-data
simple install rollback <component> --generation <id>
simple install doctor --target <host>
simple service status|start|stop|restart <id>
simple install fw plan <artifact> --device <inventory-id>
spm install <package>   # existing compatibility path; Plan 2
```

Spellings above are design candidates. Exact command router audit first to avoid collisions with existing `simple install` or `simple package`. `install.shs` and native installer GUI/TUI call same typed plan and apply, with structured status and actionable error. No arbitrary scripts embedded in manifests. Keep no-admin user default and portable offline bundle. Bootstrap installer obtains verified native binary with approved trust pin, does not require preexisting Simple. Native installer UI and silent mode share the same product state. Setup wizard: host detect → scope → preview components/dependencies/permissions → verify → apply → health → receipt. Support unattended configs with explicit policies, no invisible destructive defaults.

### 6.1 Background checks and next-startup suggestions

**Default behavior.** Render the app first. After the first usable screen or command initialization, read the previous launch's cached result and schedule a low-priority metadata check. A new result is eligible only on a later launch. Never display a dialog when a fresh result arrives mid-session. The background check cannot install anything or accept terms on the user's behalf. An explicit **Check for updates** action may show the current result immediately. Plan 2 §3.4 defines the authoritative comparison and upgrade route. Plan 3 §7.4 defines fleet exceptions.

**Existing implementation to change.** [Desktop updater](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_sync_mut/desktop/updater.spl) parses a line-based feed using a synchronous curl process, compares strings for inequality, downloads to a path and calls chmod in `apply_update`. An older version can therefore look new. Changing execute permissions does not install a release. The [async module](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_async_mut/desktop/updater.spl) re-exports this implementation. It does not schedule work. Preserve source compatibility where feasible, deprecate path-only apply, and introduce typed check, suggest and owner handoff APIs. An old caller without admitted identity or signer evidence must fail safely. Wire the [SimpleOS upgrade UI](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/apps/installer_gui/upgrade_gui.spl) to the same state projection.

```text
Launch A   init → interactive → no previous candidate → user continues
                      └─ idle worker verifies metadata → saves candidate → exits
Launch B   init → interactive → claim prior candidate → show once
                      ├─ Later → persist reminder deadline
                      ├─ Skip version → suppress exact release identity
                      └─ Update → revalidate → owner preview → consent → handoff
Launch C   observe actual installed version → verify health → clear or report pending
```

**Integration hooks**

| Surface | When and what the user sees |
|---|---|
| CLI | After argument/config initialization and once the normal output is safe, write one short line to **interactive stderr** from a valid previous result. Never change stdout, blocking time, return code or pipe behavior. Suppress notices and automatic checks for batch, CI, quiet, JSON/SDN, completion, editor protocol, embedded and offline invocations unless explicitly requested. |
| TUI | After the first full frame, show a dismissible notice in the status area. An action opens details with keyboard and mouse support. Preserve focus and running sessions. |
| Desktop GUI | After first usable frame, restoration and any first-run flow, show one accessible dialog owned by the active window. Defer when modal, fullscreen, presenting, editing critical state or shutting down. Background checks never hold the UI event loop. |
| Android or iOS | Use a foreground scene and native dialog for the next eligible cold launch. Rotation, activity recreation, return from the store and foreground resume do not count as another launch. Schedule a bounded asynchronous task after readiness. No persistent mobile daemon. Resume only an already authorized native update flow when the platform requires it. |
| Daemon and shared web console | Service startup and health never wait for internet access. Aggregate candidates under the host owner. On the next authenticated console session show operator-only suggestions. A machine service emits no desktop dialog. Never mix a notice into a service protocol or log every request. |

**Text example for an SPM-owned installation**

```text
Simple Notes 1.5.0 is available (installed 1.4.2).
Review the update with spm upgrade @example/notes --dry-run
```

**GUI example**

```text
Update Simple Notes?
Version 1.5.0 is available. You have 1.4.2.
Installed through SPM. Updating requires a restart.
[Release notes]     [Skip this version] [Remind me later] [Review update]
```

The final action becomes **Update with Google Play**, **View in App Store**, **Open Software Update**, **Open native installer**, or **Request administrator update** as appropriate. Display a download size and affected services only if verified. A release-note link opens a trusted origin without credentials. Treat all remote text as untrusted, strip terminal controls and render plain text. Preserve unsaved work. Offer restart after saving, or complete on a user-approved exit. Show progress, cancellation boundaries and failure recovery. Never force a restart based on a field in a feed.

### 6.2 Scheduling, cache and prompt invariants

- Add one shared `UpdateCoordinatorV1` in the common application startup path. The UI receives immutable notices and sends typed choices. No renderer, plugin or library starts its own polling loop. A short desktop CLI may enqueue a one-shot, low-priority check through the user's existing broker or a restricted helper with closed inherited standard streams. Do not keep the application alive for this. When no safely detached worker is available, record that a check is due and retry on the next capable session.
- Proposed defaults are one successful check per 24 hours with jitter, a 5 s network deadline, a 256 KiB decoded metadata limit and a 7-day reminder snooze. Use a shorter signed validity window if specified. On transient failure back off with jitter to a daily cap. Honor provider throttling and network policy. Disable all automatic network activity in offline installations. Support an application preference and proposed `SIMPLE_NO_UPDATE_NOTIFIER=1`. The [GitHub CLI notifier](https://cli.github.com/manual/gh_help_environment) is a useful precedent for daily checks and opt-out.
- At **process entry** capture a launch ID and a bounded local cache snapshot or committed revision watermark. Do not block rendering on network or lock contention. At readiness only a candidate committed before that launch may be shown. If no reliable snapshot is available, skip the automatic prompt for this run. Assign a generation to each write and use a per-user, per-installation check lease with expiry. A delayed task from A completing after B starts must wait for C. Use compare-and-swap for notice claims, snoozes and completion. An expired prompt claim can be reclaimed after a crash.
- Key by installation ID, user, owner, package, channel, target and architecture. Store installed identity at check, candidate build and digest, signed metadata reference and expiry, producing session, observation time, last successful check, next check, retry count, seen/skip key, snooze deadline and handoff state. Keep machine facts separately from per-user preferences. Use app-private storage, atomic replacement and schema validation. Corrupt or expired cache means no suggestion. Revalidate metadata trust from signed bytes or the trusted owner. A cached URL or command is never authority.
- Coalesce multiple windows and processes. Persist the choice before dispatch. Closing the dialog behaves like Later. Skip applies only to this version, build and channel. If the user upgraded elsewhere, changed channels, lost eligibility or the release was withdrawn, clear the suggestion. Show at most one unsolicited suggestion per app per launch. A mandatory security policy must come from a separately authenticated administrator policy. Do not silently change the requested advisory behavior.
- Acceptance gates include zero network waits before readiness, zero generated stdout bytes, no new general-purpose persistent checker process, one background lookup per due installation and zero repeated prompts in the same launch. Measure cold-start p50/p95 against disabled mode, mobile energy, check bytes and foreground time. Test updates with an artificially slow server, parallel windows, stale locks, disabled checks, clocks moving backward, cache corruption, redirection, offline launches and installer cancellation.

## 7. Work packages and acceptance (P0–P3)

| ID | Phase / owner | Deliverable / acceptance |
|---|---|---|
| UI-00 | P0 core + Simply | inventory and route audit. Every entrypoint/module mapped to actual owner or explicit unsupported. Blob/commit pins + baseline native receipts |
| UI-01 | P0 package/release | freeze schema, typed error/plan/receipt and common bounded staging, thin SHS wrapper. Unit/fuzz tests reject corrupt, traversal, stale plan, scopes and ownership conflicts |
| UI-02 | P0 release | reuse native SDK+SPM routes. Qualified standalone offline Linux x64/ARM64 first, repeat Windows MSI, FreeBSD, macOS. Prior installed state rolls back |
| UI-03 | P1 daemon SDK | use existing ownership and native service adapters. Representative controller, build/test daemon and cache service clean install/reboot/stop/uninstall. No orphan/PID reuse |
| UI-03C | P1 application runtime | Integrate the deferred check after the first frame or CLI initialization. Exercise two launches, one-shot workers, snooze, opt-out, safe native handoff and protocol silence. |
| UI-04 | P1 ecosystem owners | manifest every app/library/plugin/server. User/system ownership, native registration & app import/launch. Dependency blocker/keep-data paths in CI |
| UI-05 | P1 SimpleOS | OS package/store lifecycle and service launch. Integrate existing installer, no fake disk list. Boot-critical remove blocked |
| UI-06 | P2 mobile | share app target manifest / Plan 2 publishing. Signed app build + real device install/upgrade/remove per renderer. Account-ready and store-tested distinguished |
| UI-07 | P2 fw | emulator firmware fixture and signed simulation update. Physical target provider pilot only after recovery and approval |
| UI-08 | P2 orchestrator | remote job executes typed install with receipt. Interruption, stale generation, authorization tests. Plan 3 provisioning |
| UI-09 | P3 release | all target matrix, catalog support + upgrade from prior versions. Independent verification and docs generated from SSpec. No unqualified lane advertised. |

Testing: unit, integration with fake providers (never counted native), SSpec system native final artifacts, fault injection at every cut point, concurrent install/remove, corrupt stage, path traversal, long/non-ASCII paths, permission denied, offline, reboot-required, OS manager fail, missing toolchains, config migration/restore, shared dependency and service name collision. Fresh VM before/after file/process/service/registry snapshot + useful app action/import/service request. Disk/firmware tests only disposable VM/lab media. Separate evidence for platform, ABI, scope, version, renderer and provider. Use existing SPipe/SCV and qualification harness. Pin exact compiler, target tools, release manifest and artifact digests. No native pass if only cross-built, source scripts executed, generated docs or emulator simulated effect.

Proposed NFR budgets (measure on declared hardware. Targets, not observations): plan of local cached 20 components p95 ≤ 250 ms. Cold help ≤ 100 ms, plan peak RSS ≤ 64 MiB excluding compiler/toolchain. Streaming hash buffer 64 KiB–1 MiB with bounded decompression. Commit no redundant writes on equal generation. Daemon overhead measured per process, no always-running central installer mandatory. Capture p50/p95 latency, RSS, I/O bytes, cache hits, failure/recovery results. Security acceptance mandatory irrespective of speed. Lean4/TLA+ optional state-machine proof for owner generation, no-double-commit, dependency activation and no unauthorized path. SSpec fault injection proves concrete adapters.

## 8. Integration order / completion definition
Plan 1 contract first → Plan 2 resolver/canonical artifact → Plan 1 local native deploy and services → Plan 3 remote OS provisioning and fleet install. Mobile store & firmware providers parallel after contract. Maintain compatibility and two-phase repo split. Publish manifests and compatibility comments before retiring legacy wrappers. Record work using stable requirement IDs UI-00–09 in bug/todo DB. Map to existing issues instead of duplicate tickets. Done means every cataloged deliverable has its install owner and support matrix. All promoted rows have clean-host lifecycle receipts. Blocked targets explicitly show reason, owner and next gate. This document is an implementation plan, not new implementation or permission for actual deployment.
