# Simple Downloads Manifest & Rollout Contract (`simple-downloads-v1`)

**Status:** Proposed / Phase A contract (2026-12-16)  
**Scope:** `ormastes/simple` release CI + SPM, `ormastes/simply` `/downloads/` static pages, and boundary with `ormastes/simple_registry`.

---

## 1. Purpose

Provide one canonical, SHA-256-bound download contract shared by:
1. `ormastes/simple` CI (`scripts/release/assemble-sdk-spk.shs`, `qualify-sdk-install.shs`, `write-downloads-manifest.shs`, `.github/workflows/sdk-release.yml`)
2. `simple spm` toolchain installer (`src/app/pkg/downloads_manifest.spl`, `src/app/pkg/sdk_install.spl`, `--profile=bootstrap|sdk`)
3. `ormastes/simply` `/downloads/` generator (`scripts/downloads_page.sh`, `docs/downloads/index.html`)

Producer manifests (`phase-ladder-release.sdn` and `platform-wide-tools-rc-manifest.sdn`) remain producer/evidence inputs and are **never** treated as proof of an installed Developer SDK.

---

## 2. Package Profiles & Boundaries

| Profile ID | Meaning | Rule |
|---|---|---|
| `bootstrap` | Phase Ladder compiler rebuild artifact (`simple-bootstrap-*`) | Never branded as Developer SDK; displays actual phase & missing essentials. |
| `sdk` | Developer SDK (`simple-sdk-*`) | Qualified only when all 10 required capabilities exist inside the archive AND all 6 clean-install gates pass against that exact archive SHA-256 on the stated target OS/ABI with no source checkout, seed, or gateway. |
| `optional-tools` | LSP/MCP, SPipe adapters, T32/extended tools (`simple-tools-*`, `simple-mcp-*`) | Separate versioned artifacts with explicit SDK compatibility range; SSpec does not require SPipe plugin. |

### Required SDK Capabilities (all 10 mandatory for `profile: sdk`)

- `cap_compiler`: packaged native/self-hosted compiler entrypoint
- `cap_interpreter`: packaged interpreter execution route
- `cap_loader`: packaged object/module loader & linker capability
- `cap_runtime_stdlib`: matched runtime & core stdlib (`lib/`, `src/lib/`)
- `cap_build_runner`: packaged `simple_build_runner`
- `cap_test_runner`: packaged `simple_test_runner` / SSpec execution
- `cap_spm`: packaged `spm` toolchain & dependency client
- `cap_scv_local`: **required local SCV source inventory & snapshot client** (embedded in buildrunner/compiler or sibling client — gateway server is optional and MUST NOT be required)
- `cap_check_fmt_lint_doc`: `check`, `fmt`, baseline `lint`, baseline `doc`
- `cap_doctor`: `doctor` / environment inspection diagnostic

None of these fields may be `none`, `missing`, or empty on a `state: qualified` row with `profile: sdk`.

### SDK capability inventory

**REQ-SPM-SDK-002.** The SDK download manifest supplies one inventory owner
per capability, platform, ABI and variant. Unqualified entries have no download target.

`sh scripts/release/validate-downloads-manifest.shs <manifest.sdn> --sdk-capabilities`
validates the manifest and emits `simple-sdk-capability-inventory/1` SDN on standard output.
Each entry binds a required capability to its `simple-sdk` owner and manifest row,
preserving the release, platform, ABI, variant and qualification state. Qualified
entries carry the provider, exact asset URL, digest and byte length from that row.
Missing, unqualified and withdrawn entries expose their state, with a reason on
withdrawal. A manifest without SDK rows yields an empty SDK capability inventory.
Invalid inputs fail before the command emits any inventory.

The inventory covers the SDK capability rows declared in the input. It can
feed a package catalog alongside separately sourced export owners and installer
records. Consumers should use the authenticated manifest for artifact acquisition.

---

## 3. Clean-Install Qualification Gates (6 Mandatory Criteria)

Every `qualified` `sdk` row requires 6 `pass` receipts bound to its exact `(archive_sha256, platform, abi)` and the manifest header `source_revision`:

1. `identity_cli`: installed version, producer, host target/ABI, phase (not `seed` and not `none`), `SDK_INVENTORY.sdn`, `check`, `fmt` idempotence, `lint` diagnostic, `doc` smoke, `doctor` smoke, wrapper resolves packaged handler.
2. `spm_install`: pinned fixture package install, digest & lockfile verification, offline rebuild from cache with fetching disabled, plus explicit failure on checksum mismatch & missing package.
3. `scv_build_runner`: local SCV inventory open/init with **no gateway**, cold build, warm snapshot repeat, source edit invalidation + changed output, new input admission/rejection without stale reuse, preserved snapshot/receipt identity.
4. `native_interp_loader`: compile/link & execute Hello + imported module natively; run interpreter route explicitly; load & call exported symbol in packaged native module + reject incompatible/missing module with diagnostic.
5. `test_runner_sspec`: discover & run 1 passing spec and 1 intentionally failing spec (positive executed counts, exit codes, valid failure output, no seed, no SPipe plugin).
6. `artifact_compat`: runtime ABI, loader artifacts, target/variant consistency, exact component paths, archive SHA-256, host signing/launch checks where applicable.

---

## 4. Platform & ABI Matrix (Stable vs Experimental)

Derived from `config/ci_platform_tiers.sdn`. Windows GNU and Windows MSVC are separate rows with separate `abi` values and separate receipts:

| Platform | Triple | ABI | Tier |
|---|---|---|---|
| `linux-x86_64` | `x86_64-unknown-linux-gnu` | `gnu` | `stable` |
| `linux-aarch64` | `aarch64-unknown-linux-gnu` | `gnu` | `stable` |
| `darwin-arm64` | `aarch64-apple-darwin` | `macho` | `stable` |
| `windows-x86_64` | `x86_64-pc-windows-gnu` | `gnu` | `stable` |
| `windows-x86_64-msvc` | `x86_64-pc-windows-msvc` | `msvc` | `stable` |
| `darwin-x86_64` | `x86_64-apple-darwin` | `macho` | `experimental` |
| `windows-aarch64` | `aarch64-pc-windows-gnu` | `gnu` | `experimental` |
| `linux-riscv64` | `riscv64gc-unknown-linux-gnu` | `gnu` | `experimental` |
| `freebsd-x86_64` | `x86_64-unknown-freebsd` | `elf` | `experimental` |
| `freebsd-aarch64` | `aarch64-unknown-freebsd` | `elf` | `experimental` |
| `freebsd-riscv64` | `riscv64gc-unknown-freebsd` | `elf` | `experimental` |

Consumers select on the 5-tuple `(product_id, profile, platform, abi, variant)` and MUST refuse silent cross-ABI (`gnu` <-> `msvc`), cross-profile (`bootstrap` <-> `sdk`), or cross-variant (`release` <-> `debug`) fallback.

---

## 5. Manifest & Channel Index Schema

- **Manifest (`simple-downloads-v1`):** immutable per release tag. Top-level keys (`schema`, `release_tag`, `version`, `channel`, `source_revision`, `release_status`, `generated_at`, `provenance`), followed by `rows:` (each item starting with `  - id: ...`) and `receipts:` (each item starting with `  - archive_sha256: ...`).
- **Channel Index (`simple-downloads-index-v1`):** small channel pointer (`schema`, `channel`, `release_tag`, `version`, `source_revision`, `generated_at`, `manifest_asset`, `manifest_url`, `manifest_sha256`, `entries:`). Advanced **last**, only after uploaded release assets are read back and verified against `manifest_sha256`.
- **States:** `qualified`, `unqualified`, `missing`, `withdrawn`.
  - `withdrawn` requires non-empty `withdrawn_reason` (`!= none`), must never be installed by default in SPM, and must never show a green install control on Simply.
  - Rollback keeps bytes at existing immutable release tags untouched, marks the candidate `withdrawn`, and reverts the channel index pointer to the previous qualified immutable release.
