# Simple 1.x Compatibility, Exceptions, and Maintenance Policy

**Release Line:** `release/1.0.0` (1.x series; current authority `1.0.0-rc.1`)  
**Version Authority:** [release/version.sdn](../../../release/version.sdn)  
**Channel Support Policy:** [release/support.sdn](../../../release/support.sdn)  
**CI Platform Tiers:** [config/ci_platform_tiers.sdn](../../../config/ci_platform_tiers.sdn)  
**Diagnostic Edition Policy:** [config/policy/diagnostic_policy.sdn](../../../config/policy/diagnostic_policy.sdn)  
**Runtime Family Matrix:** [runtime_family_support_matrix.md](../../04_architecture/runtime/runtime_family_support_matrix.md)  
**Install & Operations Guide:** [simple_1_0_install.md](../install/simple_1_0_install.md)  
**Production Readiness Plan:** [simple_1_0_production_readiness_2026-12-06.md](../../03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md)

---

## 1. Compatibility Promise (Simple 1.x)

Inspired by the Go 1 compatibility model and grounded in Simple's version authority (`release/version.sdn`), Simple 1.x gives application teams an explicit, verifiable contract across minor (`1.y.0`) and patch (`1.y.z`) releases within the `public_api_major: 1` line.

### 1.1 1.x Source Packages
- Valid Simple source packages written against a released `1.x` language edition and targeting a qualified `hosted_sdk` row will continue to compile and preserve documented observable behavior on all subsequent `1.y` (`y >= x`) releases of the same edition, subject to the explicit exceptions in Section 2.
- Observable language contracts—including value vs. reference semantics, dictionary insertion/overwrite/remove/reinsert order, numeric overflow/narrowing modes, non-ASCII text indexing, and builtin vs. user `Option` matching—are tested via independent expected-result fixtures without silent engine fallback.
- Exhaustive public enums in guaranteed APIs are not broken in place: when richer error/result states are needed (for example, `CheckedSendError<T>` alongside legacy `SendError<T>`), Simple introduces a new checked operation or gates changes behind an explicit language edition transition.

### 1.2 Standard Library Guaranteed Modules & Runtime Families
- **Public runtime families** (documented in `doc/04_architecture/runtime/runtime_family_support_matrix.md`) carry the 1.x compatibility promise for their exported public modules:
  - `common` (pure shared types, `sdn`, `json`, `text`, `math`, `encoding`, `crypto`, `regex`, `iterator`)
  - `nogc_sync_mut` (primary hosted systems family: `io`, `fs`, `net`, `concurrent`, `db_atomic`, `allocator`, `ffi`)
  - `nogc_async_mut` (hosted async/actor concurrency family)
  - `gc_async_mut` (GC-managed hosted/GPU async family)
  - `nogc_async_mut_noalloc` (baremetal/no-alloc stack-only family under target-strict rules)
- **API surface guard:** Public exported symbols in covered root modules are tracked in `doc/08_tracking/api_surface/baseline.sdn` and enforced by `sh scripts/check/check-api-arch-guard.shs` so public names are never silently removed or renamed.
- **Allowed runtime families & error outcomes:** Hosted SDK profiles allow `common`, `nogc_sync_mut`, `nogc_async_mut`, and `gc_async_mut` with boundary diagnostics; restricted baremetal/SimpleOS target presets enforce `allowed_families` (`nogc_async_mut_noalloc` + `common`) fail-closed.

### 1.3 Language Editions
- Diagnostic promotion and language tightening are strictly a pure function of `(language_edition, safety_profile, policy_digest)` as encoded in `config/policy/diagnostic_policy.sdn` — never the host wall clock.
- Edition `2026.11` preserves warning-level defaults for newly introduced hygiene/boundary rules (`SPL-UNIT-001`, `SPL-TYPE-001`, `SPL-BOUND-001..003`, `SPL-UNIT-003..004`, `SPL-BUILD-SRC-001`, `SPL-BUILD-ROLE-001`, `SPL-MATCH-001`), while `robust`/`critical`/`verified` profiles may enforce `deny` immediately.
- Opting into a newer edition (such as `2027.2`) is always explicit in the package manifest (`simple.sdn`); older editions remain accepted across the 1.x line.

### 1.4 Plugin, SMF, and Compiler ABI (`release/version.sdn`)
All wire, binary, and schema compatibility numbers are owned authoritatively by `release/version.sdn` (`schema: simple-release-version/1`):

| Authority Field | 1.0 Value | Compatibility Rule |
|---|---|---|
| `public_api_major` | `1` | Constant across all 1.x releases; breaking public language/stdlib changes require major `2`. |
| `compiler_abi` | `7` | Governs SMF module/plugin binary ABI and compiled object interoperability. Incompatible versions receive a fail-closed diagnostic before activation. |
| `bootstrap_protocol` | `4` | Governs Phase 3 -> Phase 4 bootstrap handoff and producer/SUT verification. |
| `package_format` | `3` | Governs `.spk` package archive and package manifest schema. |
| `scv_store_schema` / `scv_wire_protocol` | `2` / `1` | Governs SCV artifact store and wire exchange compatibility. |
| `devhub_provider_api` / `spipe_skill_api` | `1` / `1` | Governs DevHub provider and SPipe skill adapter contracts. |
| `release_manifest_schema` / `bootstrap_receipt_schema` | `1` / `1` | Governs release manifests and qualification/bootstrap SDN receipts (`simple-qualification-receipt/2` extends candidate receipts with producer/SUT separation). |

- Binary SMF objects and native plugins are compatible only within matching `compiler_abi` versions. Loader admission checks the ABI header before loading and rejects mismatched versions with an actionable diagnostic rather than undefined execution.
- Source-level compilation remains portable across 1.x releases even if an internal `compiler_abi` revision requires recompiling cached `.smf` artifacts.

### 1.5 Package Lock Format & Offline Frozen-Graph Replay
- The package lock format (`package_format: 3`) is backward-compatible across 1.x releases: a lockfile frozen by `1.x` resolves and replays deterministically on `1.y` (`y >= x`).
- Offline frozen-graph replay (`src/app/pkg/registry_offline.spl`, `src/app/pkg/registry_graph_replay.spl`) enforces fail-closed validation: non-absolute roots, path-traversal segments (`..`), missing `snapshot.sdn`, lock drift, and expired snapshot metadata are rejected before modifying any active prefix.
- **Air-gapped refresh procedure:** On a connected staging host, resolve and freeze dependencies, export the signed offline registry snapshot bundle with updated expiry metadata, verify SHA-256 digests out-of-band, transfer the bundle to the air-gapped site, and stage into a new prefix with `--frozen --offline` while keeping the prior generation intact until verification succeeds.

### 1.6 Developer Tool Protocols (LSP, DAP, MCP)
- **Independent product versioning:** `developer_tools` releases carry independent tool tags pinned to an exact compiler digest or tested compatibility range (`tools_compiler_compat` in `simple-qualification-receipt/2`).
- **LSP (`simple lsp`):** JSON-RPC 2.0 over stdio; capability negotiation reflects the shipped build's actual handlers (initialize, open/edit, diagnostics, navigation, Unicode UTF-16/UTF-8 positions, shutdown) and preserves backward-compatible message shapes across 1.x.
- **DAP (`simple dap`):** Capabilities advertised during `initialize` strictly match implemented adapter support (e.g., `LocalAdapter` disables unimplemented reverse-step, watchpoint, and address-breakpoint flags rather than failing unexpectedly at runtime).
- **MCP (`simple mcp`, `simple_lsp_mcp`, `@simple-lang/mcp-server`):** Tool names, structured schemas, and stdio lifecycle guarantees (including child process cleanup on client disconnect and nonzero exit propagation on build/test failure) remain backward-compatible within 1.x.

---

## 2. Explicit Exceptions & Deprecation/Migration Windows

### 2.1 Explicit Exceptions to the 1.x Promise
Compatibility does **not** guarantee preservation of behavior in the following cases:

1. **Security fixes:** Fixes for memory safety, sandbox/path-traversal escapes, supply-chain/provenance bypasses, SFFI/provider ABI soundness (`SPL-SFFI-ABI-001`, `SPL-SFFI-RANGE-001`, `SPL-PROVIDER-ABI-001`), or cryptographic/validation vulnerabilities may tighten validation even if invalid legacy inputs previously succeeded.
2. **Unspecified or undocumented behavior:** Code relying on undocumented evaluation order, internal diagnostic wording, unguaranteed map/set hash codes, or historical engine discrepancies (such as interpreter-vs-AOT value/alias drift that contradicted the specification) may change when conformance bugs are fixed.
3. **Experimental targets, optional products, and advanced-scoped runtime families:**
   - Experimental CI targets (`darwin-x86_64`, `windows-aarch64`, `linux-riscv64`, `freebsd-x86_64`, `freebsd-aarch64`, `freebsd-riscv64`, `simpleos-x86_64` per `config/ci_platform_tiers.sdn`).
   - Optional products (`optional_product`: JIT, additional backends, embedded/RTOS, web, GUI, XRay/Spy, hardware/Trace32 plugins) which publish narrower per-product receipts.
   - Advanced-scoped runtime families (`nogc_async_immut`, `gc_sync_mut`, `gc_async_immut`, `gc_sync_immut`, `nogc_sync_immut`) until formally promoted to `public`.
4. **Internal modules and raw runtime hooks:** Unexported symbols, compiler internal passes (`src/compiler/**`), `test/**` helpers, and direct `extern fn rt_*` hooks outside designated runtime owner modules (enforced by `scripts/audit/direct-env-runtime-guard.shs`) are unsupported private implementation details and may change in any release.
5. **Specification bug fixes:** If the compiler or runtime erroneously accepted ill-typed code or silently fell back on unsupported parameters (e.g., unsupported serial baud rates on POSIX/macOS), restoring fail-closed spec conformance is permitted.

### 2.2 Deprecation Windows, Change Classification, and Migration Commands
- **Three-way change classification:** Release qualification checks **additive**, **breaking**, and **deliberately deprecated** changes separately:
  - *Additive changes* (new stdlib functions, new checked APIs, new optional flags) are permitted in minor `1.y.0` releases.
  - *Deliberately deprecated APIs* must emit an edition-tracked warning for at least **one full minor release** (and never less than one language edition cycle) before becoming `deny` in a new edition. Deprecated items are not removed in `1.x`.
  - *Breaking changes* to guaranteed 1.x surfaces are forbidden outside Section 2.1 exceptions and require a new major version (`2.0.0`) or explicit opt-in language edition.
- **Migration tooling:**
  - `simple check` reports edition-scheduled diagnostics with rule IDs (e.g., `SPL-UNIT-001`) and replacements.
  - `simple fix` and `simple migrate` provide automated source migrations where mechanical rewrites exist.
  - `sh scripts/check/check-api-arch-guard.shs` verifies public symbol stability prior to merge and release.
- **Previous-version consumer corpus:** Before promoting any `1.y` SDK candidate, release qualification builds and tests a frozen previous-version consumer corpus—including multi-package hosted CLI applications (`test/fixtures/release_1_0/two_pkg_cli/`) and a library exercising C callbacks over SFFI (`test/fixtures/release_1_0/c_callback_consumer/`)—against the new SDK candidate.

---

## 3. Maintenance Policy & Operations

### 3.1 Per-Row Accountability & Owners

| Product / Platform Row | Classification | Accountable Owner Role | Qualification Evidence |
|---|---|---|---|
| `bootstrap_compiler` (Stage 3 producer) | Release Role | Release Engineering & Bootstrap Maintainers | `simple-qualification-receipt/2` with producer phase >= 3, next-stage build + hello sanity |
| `hosted_sdk` — `x86_64-unknown-linux-gnu` | CI-Stable / Primary Qualifying Host | Language, Compiler & Stdlib Maintainers | Clean install, Phase 4 whole tests, native compile/link/run, offline rebuild |
| `hosted_sdk` — `aarch64-unknown-linux-gnu` | CI-Stable | Linux ARM64 Platform Maintainers | Native ARM64 execution with admitted LLVM/toolchain, checksums & RSS |
| `hosted_sdk` — `aarch64-apple-darwin` | CI-Stable | macOS Platform Maintainers | Relocated dynamic-library closure, serial guard verification, editor/debug launch |
| `hosted_sdk` — `x86_64-pc-windows-gnu` | CI-Stable | Windows MinGW Platform Maintainers | MinGW DLL closure, paths with spaces & Unicode, debugger config |
| `hosted_sdk` — `x86_64-pc-windows-msvc` | CI-Stable (RC1 required) | Windows MSVC Platform Maintainers | Strict bootstrap with admitted backend, SDK/CRT build, standalone launch outside build shell |
| `developer_tools` (`cli`, `test`, `fmt`, `lsp`, `dap`, `mcp`, `repl`) | Release Role (Independent Tag) | Developer Tools Maintainers | Packaged stdio LSP/DAP/MCP sessions, idempotent `fmt`, compiler digest match |
| `optional_product` & Experimental Triples (`freebsd-*`, `riscv64`, `simpleos-*`, embedded/web/GUI/JIT) | Experimental / Optional | Respective Subsystem Maintainers | Separate per-product receipts labeled cross-build / emulator / hardware |

### 3.2 Patch Cadence & Support Lifecycle
- **Minor releases (`1.y.0`):** Planned quarterly feature/compatibility releases on the `1.x` line, carrying additive improvements and updated tool bundles.
- **Scheduled patch releases (`1.y.z`):** Issued every 4–6 weeks (or as needed) for verified bug fixes, stability regressions, and non-breaking platform updates on active minor lines.
- **Out-of-band emergency patches:** Issued within 72 hours of confirmed fix for critical security vulnerabilities (CVSS High/Critical), wrong-code generation, or defective-patch regressions.

### 3.3 Issue Intake & Private Security-Reporting Route
- **General bugs & regressions:** File via the public repository issue tracker (`https://github.com/ormastes/simple/issues`) with `simple --version`, target triple, build profile, minimal reproducer, and diagnostic bundle.
- **Private security-reporting route:** Do **not** disclose unpatched security vulnerabilities in public issues, discussions, or pull requests. Report privately via **GitHub Private Vulnerability Reporting / Security Advisories** on `ormastes/simple` (`https://github.com/ormastes/simple/security/advisories/new`).
  - **Acknowledgment SLA:** Security maintainers acknowledge receipt within 2 business days and provide initial severity triage within 5 business days.
  - **Coordinated disclosure:** Fixes are developed in a private advisory fork, verified against the candidate qualification pipeline, and released as an immutable security patch with CVE/advisory notes and redacted reproduction details upon publication.

### 3.4 Minimum Platform Versions & Host Prerequisites

| Stable Target Triple | Minimum Supported OS / Runtime Baseline | Required Host Toolchain |
|---|---|---|
| `x86_64-unknown-linux-gnu` | Linux x86-64 with glibc >= 2.31 (e.g., Ubuntu 20.04 LTS / Debian 11 equivalent) | Admitted LLVM/Clang + linker (`lld`/`mold`), POSIX `sh`, `sha256sum` |
| `aarch64-unknown-linux-gnu` | Linux ARM64 with glibc >= 2.31 | Admitted ARM64 LLVM/Clang + linker (`lld`/`mold`), POSIX `sh`, `sha256sum` |
| `aarch64-apple-darwin` | macOS 13 (Ventura) on Apple Silicon | Xcode Command Line Tools (`clang`, `ld`) |
| `x86_64-pc-windows-gnu` | Windows 10 (1903+) / Windows Server 2019 x86-64 | Repo-managed `llvm-mingw` UCRT toolchain |
| `x86_64-pc-windows-msvc` | Windows 10 (1903+) / Windows Server 2019 x86-64 | Visual Studio 2022 Build Tools / Windows 10+ SDK + LLVM `clang-cl` |

### 3.5 End-of-Support (EOS) Policy
- Simple maintains the **current minor release (`1.N`)** for full bug-fix and security patches, plus the **immediately preceding minor release (`1.(N-1)`)** for critical security and regression patches for at least **6 months** after `1.N.0` ships (minimum 12 months total lifetime per minor line).
- End-of-support dates for each `1.y` line are published in the release notes when `1.y.0` is promoted, with at least **90 days** advance warning before a minor line transitions to `end-of-support`.
- Security backports land on `release/1.y` maintenance branches without changing `public_api_major` or introducing unannounced breaking changes.

### 3.6 Dependency, License, and Provenance Inventory
- **Owned Simple source license:** Apache License, Version 2.0 (`LICENSE`).
- **Owned-code vs. third-party boundary:** Release audits and SBOM/license inventories distinguish owned Simple source from vendored third-party runtime dependencies (`src/compiler_rust/vendor/**`, `src/runtime/vendor/**`, `src/runtime/miniaudio.h`, `src/runtime/stb_image.h`, `src/runtime/stb_truetype.h`) and record third-party licenses in the published release dependency manifest.
- **Artifact provenance verification at install:** Every published archive (`.spk`/tarball) is staged once and paired with its SHA-256 digest and `simple-qualification-receipt/2` SDN record (`source_commit`, `product_role`, `producer_phase`, `producer_digest`, `compiler_under_test_digest`, `artifact_digest`, target/ABI/backend/runtime family, and exact executed/passed counts). Operators verify `sha256sum` and receipt digests before activating any installed prefix.

---

## 4. Defective-Patch Rollback Runbook

This runbook governs both local operator prefix upgrades and release-channel rollbacks when a newly staged generation `B` fails health checks or exhibits a post-release defect.

### 4.1 Invariants
1. **Immutable generation directories:** Never overwrite an active versioned prefix (`$PREFIX/generations/<gen-A>`) in place. Stage every upgrade into a new isolated directory (`$PREFIX/generations/<gen-B>`).
2. **Atomic activation pointer:** Active tooling resolves through a single generation pointer (`$PREFIX/active` symlink or `active_generation.sdn` selector) flipped only after `gen-B` passes pre-activation checks.
3. **Never rebuild under the same digest:** A corrected fix is always published as a new patch version (`gen-C`) with a new immutable `artifact_digest` and fresh qualification receipts.

### 4.2 Operator Prefix Rollback Procedure
1. **Detect failure:** Run the post-stage health check against `gen-B` (artifact SHA-256 verification, `simple --version`, and reference CLI smoke test against a known fixture input). If exit code != `0`, output checksum mismatches, or offline snapshot validation fails, mark `gen-B` **defective**.
2. **Preserve previous generation:** Confirm `$PREFIX/generations/<gen-A>` is untouched and its manifest digest matches the last-known-good receipt.
3. **Revert active pointer:** Atomically repoint `$PREFIX/active` (and update `active_generation.sdn` status to `rolled_back` with `active_generation: "<gen-A>"` and `rejected_generation: "<gen-B>"`) back to `<gen-A>`.
4. **Verify generation A launchability:** Invoke the active CLI through `$PREFIX/active` on the verification fixture and confirm exit code `0` and exact expected output checksum.
5. **Quarantine defective generation:** Move or tag `$PREFIX/generations/<gen-B>` as `quarantined` (retaining failure logs and receipt metadata for triage) so it cannot be re-activated automatically.

### 4.3 Release-Channel Rollback & Corrected Patch Procedure
1. **Halt promotion:** Freeze channel promotion jobs immediately so no additional hosts adopt defective patch `1.y.z`.
2. **Publish channel rollback advisory:** Update the channel index and release notes to point consumers back to the last-known-good immutable artifact digest (`1.y.(z-1)`), leaving historical `1.y.z` tags marked `recalled / defective` rather than silently overwriting tags.
3. **Reproduce & add regression:** Capture the failing fixture and add a deterministic SSpec/SPipe regression test under `test/`.
4. **Cut corrected patch (`1.y.(z+1)`):** Run full candidate qualification (including the new regression, previous-version consumer corpus, and rollback drill), verify `STATUS: PASS` across all required targets, and promote the newly staged immutable `1.y.(z+1)` digest.
