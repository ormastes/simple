# Simple and SPM distribution completion plan

**Design date** December 20, 2026 (KST)

**Release line** `release/1.0.0`

A clean host can install Simple directly with native setup that includes SPM, or install standalone native SPM and use it to acquire the matching Simple Developer SDK. Both routes lead to a usable compiler, runtime, and package manager. Users can install every supported official module through its owning package and verify its main behavior. Admitted third-party packages follow the registry route. SimpleOS provides SPM in the base image. App authors can package Simple desktop and mobile apps through SPM for Tauri 2 or the Pure Simple web renderer on qualified targets.

## Local execution on Windows and WSL

Use the Windows host and its Ubuntu 24.04 x86-64 WSL distro to run the following slices. Record a fixture pass against the tested stage and retain a separate pending row for the shipped candidate. This pass requires no remote runner. Hand off only the lanes whose tools, target, credentials or release payloads are unavailable locally.

| Surface | Run on this host | Remaining target evidence |
|---|---|---|
| Windows x64 MSI | Use WiX and administrative extraction to check standalone SPM and GNU/MSVC SDK payloads. Exercise the machine install, PATH, repair, upgrade and removal sequence on an elevated disposable Windows instance when available. | Signed release MSI and a clean disposable Windows lifecycle receipt. |
| Ubuntu x86-64 `.deb` | Run package creation and both install orders, upgrade, provider fallback and removal inside an isolated Ubuntu root. Check local APT with downloads disabled when a complete dependency root is available. | Repeat with actual SDK/SPM bytes. ARM64 needs its own execution environment. |
| macOS and FreeBSD | Run portable staging from WSL or Git Bash. Check payload identity, owner paths and rejected variants. | FreeBSD `pkg` install and lifecycle on a guest or host. macOS signed installer, notarization, launch and update on a Mac. |
| SimpleOS x86-64 image | Run payload admission in WSL. Compile the native C writer and exercise FAT32 readback on both Windows and WSL, including the missing-SPM case and directory refusal. | Boot the final image with admitted guest SPM, install offline/from the network and replay after reboot. |
| SDK and SPM | Run the qualification harness and catalog self-tests with fixtures. Test online acquisition and the SPipe scenarios when a current self-hosted runtime is available. The published Windows MSVC tools RC.76.1 archive has no `spm.exe`. | Qualified SDK and standalone client, complete release matrix, native HTTPS transport and admitted official/registry packages. |
| App packaging | Run the shared planner cases with a current runtime. Check that Tauri and the Android toolchain can initialize locally. | Android SDK and device tests, Apple tooling and signing, desktop variants and both production renderer paths. |

Use the existing SoSIX-backed Simple process and filesystem facades for shared host access. SDK archive selection, installation and evidence checks keep the same contract across hosts. The platform adapter owns native installer format, OS-owned registration and lifecycle, signing, and target execution. SoSIX does not provide a public HTTPS client, so replacing the system downloader belongs at the shared network transport boundary. The standalone C image writer is a bootstrap host tool. Its file-admission check uses the existing POSIX no-follow rule and the Windows reparse-point equivalent.

## 1. Starting evidence

| Surface | Observed evidence and remaining work |
|---|---|
| Bootstrap and SDK | RC.77 admits Phase 1 Linux x86-64 and FreeBSD x86-64 bootstrap SPKs. The supplied Simply audit observed RC.76 and zero qualified SDK targets. The Linux SDK run failed at `cap_build_runner`. The branch now has an SDK tools fallback build. Qualify the assembled SDK with local SCV and the installed SPM binary. [RC.77](https://github.com/ormastes/simple/releases/tag/rc-1.0.0-rc.77) · [SDK failure](https://github.com/ormastes/simple/actions/runs/49994644385/job/154123396875) · [Simply downloads](https://ormastes.github.io/simply/downloads/) |
| Ecosystem | Simply tracks 24 project rows and eight split-package source routes. Rotating source retrieval passed across the eight projects. The inspected aggregate run ended after repository and manifest checks, and the audit found zero qualified split binary releases. The release branch now routes split binary lookups and transactional updates through SPM. Keep source, build, install and primitive evidence individually visible. [Catalog](https://github.com/ormastes/simply/blob/main/data/projects.sdn) · [Split routes](https://github.com/ormastes/simply/blob/main/data/split_packages.sdn) · [Inspected run](https://github.com/ormastes/simply/actions/runs/50561621049) |
| Tools and libraries | Windows MSVC tools RC.76.1 ships selected tools and records Caret Suite, build-runner and interpreter defects. The audit found no published standalone library archive. Qualify the announced tool and library packs through downstream consumers. [Tools RC](https://github.com/ormastes/simple/releases/tag/tools-1.0.0-rc.76.1) |
| Registry and SimpleOS | Public install was disabled in the supplied audit. The WP0–WP8 ledger owns the native client, store, resolver, admission and publication. Existing SPK1 self-installer evidence includes offline Linux AArch64. SimpleOS already has an OS package command. Qualify the final host installers and image-owned guest path. [WP ledger](../../agent_tasks/simple_registry_package_distribution.md) · [Registry enablement](https://github.com/ormastes/simple_registry/blob/main/docs/public_registry_enablement.md) |
| App packaging | Existing work includes Tauri 2 Android and Apple projects, a shared web render API, Android Vulkan and iOS Metal shells, and `simple package` mobile planning. Earlier Android APK and iOS simulator evidence gives development coverage. Qualify native desktop installers and signed physical-device and store artifacts independently. [Mobile GUI plan](../../platform/mobile/simple_gui_android_ios_completion_plan.md) · [Tauri mobile plan](../../platform/mobile/tauri2_mobile_production_plan.md) |

Keep `release/version.sdn`, `release/support.sdn` and `src/app/release` as release authorities. Record implementation and receipts in the existing WP ledger and coordinate the [downloadability work](../../tooling/spm_full_downloadability_carbon_plan_2026-12-18.md). Qualify canonical split repositories while existing legacy routes remain in service, then retire compatibility paths after their cutover tests pass.

## 2. Inventory, catalog and acquisition

Generate the official inventory from release manifests, Simply, package manifests and declared exports and executable entry points across apps, libraries, SDK, tools, backends, plugins and split repositories. Map every public import, command, plugin and target kit to exactly one package for its supported version and context. Group tightly coupled compiler/runtime modules. Allow independently upgradeable packs where needed. Record internal reachable modules, examples, development-only, retired, private and hardware-specific rows with their actual ownership, access and support status.

Each package declares the canonical ID, repository and revision, package kind, exports or commands, named owner, build and primitive test plan, dependencies, license, host and target/architecture/ABI/variant, compatibility, install route and provider. Published records include artifact size, digest, origin, version, release tag, evidence and qualification. Compare with the preceding release and record moved, renamed and withdrawn entries. CI rejects missing or duplicate export owners, undocumented target gaps, and required dependencies unavailable from the selected channels.

Reuse the existing SDK download manifest and channel index for official candidates and derive the module projection from the same package records and receipts. Ensure SPM and Simply agree on version, target, identity and asset digest. Publish the exact qualified bytes and re-download the asset before advancing a channel. Retain the previous qualified entry and describe unavailable rows with their specific reason. Keep canonical tar/gzip `.spk`, typed native SPK1 executable/library/installer payloads, and OS-native package artifacts separately identified. Prebuilt libraries bind exact ABI and provider. Source distributions declare and test their build contexts.

| User route | Required behavior |
|---|---|
| Direct Simple setup | Download a host-native Simple Developer SDK installer that includes a matching standalone `spm`, install offline from the downloaded artifact and open a new shell. |
| Standalone SPM | Download and install `spm` alone, then use `spm simple list/install/status --profile=bootstrap\|sdk`. Selection binds exact version, target and ABI. SDK generations can be pinned per project. |
| Official module | `spm search` and `spm info` consult verified catalog data. Proposed `spm module info <import>` resolves an export owner and `spm fetch <package>` stages verified offline inputs. Installation uses the owning package ID. |
| Legacy and independent packages | Preserve `spm install simple-browser`, `simple.nvim`, existing aliases and their documented source behavior. Identify the actual provider. Explicit binary-only and scoped version requests require the corresponding admitted artifact or the explicitly admitted source distribution. Keep `--git=<url>` and retain exact commits in the lock. Branch repinning is explicit. |
| Optional packs | Keep `spm libs`, `spm tools` and `spm plugins` backed by catalog data. SDK-embedded imports share the SDK lock identity. Optional tool, library, IDE, backend and target kits carry compatibility ranges and provider/ABI identity. |
| Applications | Proposed `spm app pack` plans and packages target/renderer/format variants. `spm info` reports the actual downloadable asset or store route. |

Use distinct ownership for project, store, standalone app, SDK and OS installer state. Reuse `app.pkg.install`, `app.pkg.registry_install_cli`, `app.pkg.publish_cli` and the SDK transaction. Record registry/origin, ID, exact version or Git commit, digest, target and ABI, SDK/runtime, export mapping and transitive graph in the lock with explicit migration. Stage a fully resolved graph before activation. Reject incompatible ABI, conflicts and disallowed cycles. Frozen offline install restores the same graph from verified cache and preserves previous locks and generations on failure. Audit search and compatibility routes for claims unsupported by current catalog data.

## 3. Direct Simple setup, standalone SPM and SimpleOS

The [December 7 original packaging plan](complete_executable_and_self_installing_spk_2026-12-07.md) already calls for a host-native first-install download that works offline and produces a managed SDK. It also defines a separate portable application executable and canonical archive. Carry that WP6 design forward. Offer **Download Simple** with a native SDK installer bundling `simple`, standalone `spm`, compiler/interpreter/loader, approved backend and runtime/stdlib, build runner with local SCV, test runner/SSpec, and baseline check/fmt/lint/doc/doctor. Offer **Download SPM** for the independently versioned native client. Keep the bootstrap SPK and archive routes for their existing workflows.

Wrap the exact qualified SDK payload. Preserve inner payload identity across direct setup and package-manager acquisition and qualify the wrapper independently. The existing SPK1 offline setup uses the shared managed transaction and its existing rollback rules. An OS installer owns files it places in protected paths and records its scope, launcher paths, payload provenance, ABI and SPM version. SDK/SPM status should report that owner. OS-owned update and repair follow the installer or OS package manager. SPM-managed user-local generations coexist in a separate prefix, with explicit activation and discoverable command resolution. Qualify both install orders, upgrades and uninstall, preserving user state and the other route’s files. Any OS-managed transition between SPM-only and bundled Simple must establish file ownership and command resolution before activation.

| Host | Simple SDK setup and standalone SPM installers |
|---|---|
| Windows | Authenticode-signed x64 MSI with stable upgrade identity, scope-aware command discovery, repair and uninstall. Declare SDK GNU and MSVC variants separately and qualify Windows ARM64 separately. Add WinGet after direct MSI qualification. |
| Ubuntu | Native `.deb` on qualified x86-64 and ARM64 LTS baselines, proposed 24.04. Install the downloaded package through APT, record the libc and dependency baseline and test package upgrades/removal. Qualify an APT repository as a separate channel. |
| FreeBSD | Native pkg for qualified amd64 OS major/ABI with `pkg add`; qualify arm64 and repository updates separately. |
| macOS | Apple Silicon first, Developer ID–signed payload and Installer-signed notarized/stapled `.pkg`. Test new-shell command resolution and ownership-aware uninstall. Qualify Intel and minimum versions separately. |
| SimpleOS | Released x86-64 image owns the default SPM command, retaining `pkg`. Provision writable per-user storage and trust data. Test an offline-media install and a network fixture separately, and verify the receipt and installed behavior after reboot. |

The first official download from standalone SPM uses system libraries only and requires no checkout, Simple runtime, compiler, Git or `gh`. Reuse the native SPM entry point for CLI parity with `simple spm`. Proposed `spm self status` reports owner, artifact and generation. A user-local `spm self update` would stage a verified generation under a per-installation lock, activate atomically, retain explicit rollback and use a verified Windows helper after the running process exits. Preserve projects, lockfiles and caches through upgrades or removal.

The direct installer gate starts offline on a clean host with the exact final artifact. Verify platform signing, run setup, open a new shell, check both command identities and SDK ownership, build and run an external two-module app, exercise cold/warm/edited SCV, and run SSpec. Reconnect and install a verified official package with bundled `spm`; repeat from cache offline. Exercise repair/upgrade or equivalent platform lifecycle, both installation orders, and partial failure and concurrent attempts. Prove separately that standalone SPM on a clean host can acquire the matching SDK. Record wrapper and payload digests, source, signer, install owner, host/ABI, selected executable and primitive result. Keep SPK1 setup and OS installer rows distinct. [Packaging guide](../../../07_guide/platform/misc/packaging.md)

## 4. Applications and renderer variants

Share app logic, resource paths, UI IDs/actions, storage schema and form-factor behavior. Tauri 2 presents packaged HTML/CSS/JS using the host WebView and a narrow capability bridge to Simple. Pure Simple consumes the same UI contract through the `pure_simple` web renderer and Engine2D on a qualified native surface. Preserve existing `simple package --gui` and `spm pack --plan=…` behavior. Production mobile uses an embedded AOT target runtime and offline assets. Verify actual native layout-to-surface activity or WebView bridge results. Pin native toolchains and invoke them with structured arguments across host platforms.

Proposed `spm app pack` reuses the `simple package` planner and SPM lock. Extend `mobile.sdn` with desktop fields for app ID, entry, UI bundle, assets, target, renderer, GPU, runtime mode, minimum OS/API, permissions, format, channel and signing profile reference. Use version metadata for user and platform build versions. Explicit dry-run reports output, ABI, tools and missing capabilities. Real builds stage a frozen graph, produce target runtime/UI content, build/sign the selected format, and inspect the actual file and installed payload before success. Example routes include `--target=android --renderer=tauri --format=aab --release` and `--target=ios --renderer=pure_simple --gpu=metal --format=xcarchive --release`.

| Target | First qualified packages and execution |
|---|---|
| Windows desktop | x64 signed MSI, Tauri WebView2 or Pure Simple native surface. ARM64 separate. |
| Ubuntu desktop | LTS x86-64 and ARM64 `.deb`, Tauri WebKitGTK or Pure Simple native surface. |
| FreeBSD desktop | amd64 native pkg and Pure Simple window adapter. Track a Tauri port separately. |
| macOS desktop | Apple Silicon native runner, Tauri WKWebView or Pure Simple Metal, notarized/stapled DMG with signed `.app`. Qualify native `.pkg` as an independent route. |
| Android | Ubuntu builder first, pinned JDK/SDK/NDK/Gradle and physical ARM64. Tauri Android WebView or Pure Simple Vulkan. Signed APK plus Play upload AAB, target API and 16 KB alignment checked, with a Play internal test install. |
| iOS/iPadOS | macOS/Xcode builder, signed archive/TestFlight and authorized IPA where offered. Tauri WKWebView or UIKit/Metal Pure Simple. Physical iPhone and distinct tablet lane for iPad claims. Simulator is separate. |
| SimpleOS desktop | Pure Simple compositor route, OS package installed via image-owned SPM and launched from the guest application surface. |

Record app version, bundle ID, platform build, renderer, actual graphics provider, format/channel, minimum OS, signer, lock and artifact/upload digest. Store receipts include listing, channel, installed build and test identity. Updates follow the owning channel. Check Android signing lineage before cross-channel update claims, give co-installable editions distinct IDs, and test application-data migration for shared IDs. Package executable logic and UI scripts at signing time and keep signing credentials outside public metadata.

## 5. Public and independent publishers

Qualify the official path first. Preserve repository and namespace authority bindings and `@ormastes/greeting`. Review per-repository provider IDs, organization delegation and transfers. Proposed scoped ID `@ormastes/simple-nvim` retains `simple.nvim` as source and display alias. Qualify the native review CLI and pinned GitHub CLI, use data-only intake from the trusted registry base, isolate publisher execution, and reuse established snapshot verification and governance. Admit a `@ormastes/simple-payment` pilot then the remaining seven split packages. Demonstrate a separate independent publisher, downstream app and transitive constraint, plus authorized private access and access denial. Document preflight, upload, review, admission, search, update, yank, revocation, older clients and offline policy. Publication belongs to the reviewed release rollout.

## 6. Build repair and CI

| Work | Closure |
|---|---|
| Linux SDK runner and SCV | Trace producer pin, tools layout, fallback and capability inventory. Verify the packaged runner from a clean SDK prefix with cold build, warm/no-op and edited-input SCV rebuild. |
| Windows MSVC runner/interpreter | Reproduce the MIR borrow failure around `lib.common.cache_host_authority_v1` and `PRECLOSED_ALIAS_IMPORT_MISSING` in backend registry closure. Verify real SCV and installed source execution. Qualify Windows GNU separately. |
| Caret Suite and tool bundle | Resolve missing Engine2D/provider linkage, verify live PTY and selected native graphics independently, and check every advertised binary including `svim` where planned. |
| App/lib and renderer closure | Build canonical repos in dependency order and run downstream import/link consumers. Repair resources, missing providers, ABI and layout. Requalify previously reported mobile parser, blank screen and absent simulator runtime cases through the actual installed target. |
| Flaky source campaign | Preserve the first failure, distinguish interruption from functional failure and allow bounded infrastructure retries. Exercise all eight split cases with actual routes in the same campaign. Git fallback counts as Git coverage. |

Use the Phase Ladder, platform tools RC, SDK release workflow and Simply precheck. Keep compiler/tool/installed SDK gates independent. Build common artifacts once per complete source, phase, target, ABI, variant, options and provider key. Cross-build candidates and qualify on the declared host/guest/device. PRs run inventory and impacted builds/primitive specs; scheduled CI exercises all lanes; candidates run the full expected matrix; post-publish probes use the public or authorized private route and restore the previous qualified pointer or pause store rollout on regression. Give every regression or unavailable provider a stage, owner, first diagnostic, evidence, target and tracked blocker. Close on a fresh assembled candidate passing the originating and dependent lanes.

## 7. Primitive SPipe tests and receipts

**REQ-SPM-SDK-001.** SDK qualification checks installed fixture bytes and the artifact digest from SPM's own receipt. Process exit alone cannot satisfy the gate. [SPipe regression](../../../../test/03_system/app/spm/feature/spm_sdk_install_evidence_spec.spl)

Start with a clean environment and acquire the exact shipped installer, package or image. Run the real entry point or import from a fresh consumer. Assert output, state, event or persisted data. SDK coverage includes native compiler/link/run and invalid diagnostic, installed interpreter, typed loader call and invalid ABI, each backend, local SCV cold/warm/edit, positive passing/failing SSpec counts, and meaningful check/fmt/lint/doc/doctor actions. Runtime and library coverage includes public imports for each profile, native ABI/link/load where declared, collections, text, I/O, process, async, time and math. Hardware rows compare fixture output and record the actual device or simulator.

| Catalog entry | Installed primitive |
|---|---|
| `simple` | Install SDK and run compiler, interpreter, loader and local SCV. |
| `simple_registry` | Admit/install a fixture; reject mismatched authority or artifact digest. |
| `simple-browser` | Render localhost CSS/JS, interact, observe DOM/render change and exercise one deterministic Ego operation. |
| `simple-caret-suite` | PTY session switch/output, SCV snapshot/diff, orchestrator registration/job and DevHub or Dev Server request per entry point. |
| `simple-ide` | Edit/save, observe and clear LSP diagnostic, build/run. |
| `simple-os` | Boot, input, file persistence and SPM package usable after reboot. |
| `simple-restaurant` | List menu, order from cart and reopen persisted order. |
| `simple-erp` | Create inventory and order/invoice; reopen records. |
| `simple-payment` | Downstream create/refund, error and idempotency with test provider. |
| `simple.nvim` | Headless Neovim loads plugin and gets a language-tool result. |
| `simple_obsidian_tools` | Change a disposable vault note and preserve metadata. |
| `simple-llm-cli-tools` | Authorized mock CLI verifies request, output, exit and timeout. |
| `simple-baremetal` | Cross-build, boot and assert serial marker/termination. |
| `simple-qemu` | Packaged runner produces expected guest boot marker/exit. |
| `simple-riscv` | ISA/testbench signature; separate supported board lanes. |
| `simple-mllvm-qemu-rtl` | Build advertised backend and run pinned compiler/simulator result. |
| `simple_cuda_example` | Declared GPU kernel result equals CPU reference. |
| `simple_game` | Packaged scene has deterministic interaction on supported engine/target. |
| `simple-ubs` | Record and replay balanced ledger state. |
| `simple-spostgre` | Authorized public interface creates, queries and reopens data when available. |
| `svllm` | Shipped wrapper runs deterministic tiny-model inference when available. |
| `simple_deeplearning_study` | Deterministic training/evaluation result on pinned fixture. |
| `simple_cmake_tutorial` | Configure, build and run pinned sample. |
| `simple-package-greeting` | Install scoped package, import from separate project and assert greeting and lock identity. |

Use a shared list/form/save app across renderer variants. Desktop runs input, scaling, persistence and upgrade from OS registration. Mobile runs offline launch, gestures and soft keyboard, viewport/rotation, back, background/restart, persisted values and upgrade on physical devices or the exact declared channel. Assert renderer/provider and semantic action IDs, changed rendered state, native frame or WebView bridge, signed payload identity, and time to interaction, input latency, size and standby memory budgets.

Generate expected rows by component/package × host/target/ABI × primitive × install route, adding renderer × format/channel where advertised. A receipt binds source revision, exact outer and inner asset or image digests, lock, SDK/provider, target, host, execution mode, scenario and test revision, positive executed count, outcome and evidence location. Keep pass, fail, blocked and declared unsupported explicit. Separate signed native installers, OS guest, Windows ABIs, Android emulator/device and iOS simulator/device/store evidence. Exercise offline replay, wrong architecture, digest failure, unavailable metadata and failed activation. Promotion requires every advertised required row to pass, with drill-down to each tracked gap.

## 8. Delivery waves and completion

| Wave | Ownership and exit evidence |
|---|---|
| A. Inventory and reproduce | Release CI, Simply and SPM generate inventory and expected rows. Compiler/runtime and product owners reproduce current failures. Host leads provision clean target lanes. |
| B. First clean install | Release CI and SPM qualify Linux x86-64 SDK and standalone client. Qualify direct offline Simple setup bundled with SPM and the standalone SPM-to-SDK path. Exercise SCV, SSpec, Payment and Restaurant. |
| C. First-party coverage | Product and host owners qualify every supported official artifact, native installers for the declared hosts and SimpleOS image-owned SPM. Simply and SPM ingest the same records. |
| C2. Desktop and mobile | SPM, GUI and release owners share the planner and qualify both renderers with macOS/Android pilot and physical iOS, then remaining desktop and delivery variants. |
| D. Public ecosystem | Registry/SPM owners qualify reviewed first-party and independent publisher admission, transitive graph, host/guest upgrade, rollback and public discovery. |

Completion requires working direct Simple setup with bundled SPM and standalone SPM acquisition on the required qualified hosts, image-owned SPM on SimpleOS, every supported official module mapped to an installable owning package, and passing primitive tests for every advertised product and target. Qualified app rows support both proposed renderer routes where declared and prove installed behavior, persistence and lifecycle on the advertised channel. An independent publisher can publish and a separate user can discover, pin, install and use the package. The release dashboard has zero unexplained inventory gaps and zero failed or blocked required rows.
