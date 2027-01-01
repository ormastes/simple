# Unified Cross-Platform Phase 3 & Phase 4 Build Guide

> [!WARNING]
> Default build everywhere (pure-Simple and Rust seed) is `file -> obj` (`--compile-mode=file`, `SIMPLE_FILE_WORKERS=1`). Phased HIR/MIR/OBJ builds are disabled by default and MUST NEVER be used unless the user explicitly allows `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`.

> **2026-12-03 update (7-phase bootstrap):** Top-level bootstrap orchestration now lives in
> `scripts/bootstrap/bootstrap.shs` (with thin `.sh`/`.ps1`/`.cmd` launchers) driving
> `phase1.shs`..`phase7.shs`. `phase3.shs` and `phase4.shs` wrap
> `scripts/bootstrap/build-phase3-phase4.shs` (defaulting to `--build-mode=file`, with
> P4a dynload registry gate and content-keyed debug skip), while `phase5.shs` owns Stage-5
> tools + base essential apps + `<output>/essentials/STATUS`. See **§8** below for the
> landed 7-phase integration; §§0–7 preserve the `build-phase3-phase4.{shs,sh,bat}` details.

All desktop, server, and guest hosts (**Linux**, **macOS**, **FreeBSD**, **Windows (Git-Bash/MSYS2)**, and **SimpleOS**) use the **same shared script** for Phase 3 and Phase 4 self-hosted builds:

- **Shared script:** `scripts/bootstrap/build-phase3-phase4.sh`
- **Windows batch launcher (2 configs delegating to the same `.sh` script — `mingw` DEFAULT, `msvc` optional):** `scripts/bootstrap/build-phase3-phase4.bat`
- **Platform/CPU link policy + `native_host_match` check:** `scripts/bootstrap/stage3-native-host-link-policy.sdn` & `scripts/bootstrap/stage3-native-host-link-policy.shs`

Every core bootstrap script carries the top-of-file `PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER` banner guarded by `sh scripts/check/fast-verify-bootstrap-scripts.shs`.

---

## 0. Default Bootstrap Skips Phase 1 & Phase 2 Once Phase 3+ Exists

In `scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt>`, when a working native pure-Simple Phase 3+ host compiler already exists (`bin/release/<triple>/simple` or `bin/simple` without the Rust-seed banner), **default bootstrap skips Phase 1 (Cargo Rust seed) and Phase 2 (`seed -> stage2`)** and delegates directly to `scripts/bootstrap/build-phase3-phase4.sh` (`P3 -> P4`). Note that `sh scripts/bootstrap/build-phase3-phase4.sh` is the direct interactive/CLI phased entrypoint for Stage 3 & Stage 4, while multi-stage `bootstrap-from-scratch.sh` builds require `--bootstrap-receipt=<receipt>`:

```bash
# Default planner-admitted bootstrap: skips Phase 1 & Phase 2 when Phase 3+ exists, running P3 -> P4 directly
sh scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt>

# Require an existing Phase 3+ compiler without seed fallback
sh scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt> --skip-seed

# Cold rebuild from Phase 1 (Cargo Rust seed) + Phase 2 ONLY when intentionally requested
sh scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt> --from-seed
sh scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt> --cold-bootstrap
# (CI cold-seed matrix uses --full-bootstrap --bootstrap-receipt=<receipt>, or --stop-after-stage2 --produce-stage3-receipt=<reason>)
```

---

## 1. Interactive Phased Build Menu

Running `sh scripts/bootstrap/build-phase3-phase4.sh --menu` (or running interactively in a terminal without `--phase=...`) displays the phased build menu; non-interactive automation passes `--phase=p3a|p3|p4|all`:

```text
============================================================
  Simple Self-Hosted Phased Build (Phase 3 / Phase 4)
  Host: darwin-aarch64 | Target: aarch64-apple-darwin [native_host_match=PASS]
  Windows Config: n/a | P3 Compile: shard
============================================================
  1) Phase 3a only          (P2 -> P3a, shard compile + dynlib/static-primitive link)
  2) Phase 3a + 3b verify   (P2 -> P3a -> P3b + internal linker gate)
  3) Phase 4 only           (P3b -> P4 release + debug-xray + Stage 5 essentials)
  4) Full Phase 3 + Phase 4 (P2 -> P3a -> P3b -> P4 all)
  5) Phase 3 (file-based parallel option: --compile-mode=file)
  6) Phase 3 (phased HIR/MIR shard option: --compile-mode=shard)
  0) Exit
============================================================
```

---

## 2. Shared CLI Options Across Linux, macOS, FreeBSD, Windows, and SimpleOS

```bash
# Phase 3a only (P2/P3 -> P3a, shard compile + dynlib/static-primitive link)
sh scripts/bootstrap/build-phase3-phase4.sh --phase=p3a --compile-mode=file

# Default Phase 3 (file -> obj is DEFAULT everywhere: SIMPLE_FILE_WORKERS=1)
sh scripts/bootstrap/build-phase3-phase4.sh --phase=p3 --compile-mode=file

# Optional Phase 3 parallel per-file worker pool (--compile-mode=file: SIMPLE_FILE_WORKERS=1)
sh scripts/bootstrap/build-phase3-phase4.sh --phase=p3 --compile-mode=file

# Phase 4 dual-mode build (release `simple` AND debug+XRay `simple-debug` + 4 Stage 5 tools)
sh scripts/bootstrap/build-phase3-phase4.sh --phase=p4

# Full Phase 3a -> Phase 3b -> Phase 4 pipeline
sh scripts/bootstrap/build-phase3-phase4.sh --phase=all --threads=10
```

### Windows Batch Wrapper (`mingw` Default, `msvc` Optional)

`scripts\bootstrap\build-phase3-phase4.bat` locates Git-Bash or MSYS2 `bash.exe` (rejecting the WSL `System32\bash.exe` stub) and forwards all arguments to `scripts/bootstrap/build-phase3-phase4.sh`:

```bat
rem Config 1 (DEFAULT): --win-config=mingw (llvm-mingw clang + ld.lld)
scripts\bootstrap\build-phase3-phase4.bat --phase=p3 --compile-mode=file

rem Config 2 (Optional): --win-config=msvc (clang-cl)
scripts\bootstrap\build-phase3-phase4.bat --win-config=msvc --phase=p3 --compile-mode=file

rem Interactive menu on Windows:
scripts\bootstrap\build-phase3-phase4.bat --menu
```

---

## 3. Platform/CPU Link Policy & Mandatory `native_host_match` Tag Check

`scripts/bootstrap/stage3-native-host-link-policy.sdn` (`schema: "simple-stage3-native-host-link-policy-v1"`) and `scripts/bootstrap/stage3-native-host-link-policy.shs` define per-`(platform, cpu)` link profiles (`darwin-aarch64`, `darwin-x86_64`, `linux-x86_64`, `linux-aarch64`, `linux-riscv64`, `freebsd-x86_64`, `freebsd-aarch64`, `windows-x86_64`, `windows-aarch64`, `simpleos-x86_64`, `simpleos-aarch64`, `simpleos-riscv64`):

1. **Mandatory `native_host_match` Tag Check:** Verifies `native_host_match: true` in the SDN profile AND checks `target (platform, cpu) == host (os, arch)`. Any cross-host mismatch fails closed with `STAGE3-E-NATIVE-HOST-MISMATCH`.
2. **Minimal Static Primitive + Shared Unit Link:** Minimizes the `simple` binary to link **only** thin entry + `(platform, cpu)` static primitive archive (`libsimple-primitive-<platform>-<cpu>.a`, `SIMPLE_STAGE3_MINIMAL_STATIC_PRIMITIVES=1`) + dead-stripped primitive C core statically, while linking `lib/libsimple-{std,compiler-common,compiler,app}.dylib` (`.so` / `.dll`) dynamically.
3. **Native-Host-Only Phase 3 Targets (Existing `.dylib` Plugins Still Loadable):** Phase 3 omits `src/plugins` and sets `SIMPLE_STAGE3_BUILD_EXTRA_DYNLIBS=0` so non-native backends (other CPUs, VHDL, GPU/CUDA/Vulkan, Wasm) are **NOT** built during Phase 3 — **but if a `.dylib` already exists on disk, `simple` can load and use it** (`--backend-plugin <existing.dylib>`, `SIMPLE_STAGE3_ALLOW_EXISTING_DYNLIBS=1`).

---

## 4. Phase 4 Dual-Mode Build (`--xray` + Optimized Release) & Stage 5 Essentials

Running `--phase=p4` (or `--phase=all`) builds **both** Phase 4 full-CLI variants in isolated profile namespaces plus the four Stage 5 essential tools:

- **Optimized production binary (`simple`):** `--profile=prod --release --strip`
- **XRay-instrumented debug binary (`simple-debug`):** `--profile=dev --debug --no-strip --xray`
- **Stage 5 essentials:** `simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, and `simple_lsp_mcp_server`

---

## 5. Zero-Compile `--path-check` Alive Verification & Protected Script Guard

Every core bootstrap script carries a top-of-file `PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER` banner. Run the sub-second verifier to check sealed `.sdn` SHA-256 digests, protected banners, shell syntax, and `check-bootstrap-path-matrix-all.shs` across Unix, Windows, and SimpleOS without running actual compilation:

```bash
# Sub-second verification of sealed SHA-256 digests, protected banners, syntax, and alive path matrix
sh scripts/check/fast-verify-bootstrap-scripts.shs

# Direct alive path probes (no compilation)
sh scripts/bootstrap/build-phase3-phase4.sh --path-check
sh scripts/bootstrap/build-phase3-phase4.sh --path-check --simulate-host=linux-x86_64 --phase=p3 --compile-mode=file
sh scripts/bootstrap/build-phase3-phase4.sh --path-check --simulate-host=windows-x86_64 --win-config=mingw --phase=all
```

Each active phase emits extensible `PATH_ACTION|...|status=ALIVE` superset records so newly added steps remain forward-compatible with contract tests.

---

## 6. Deprecated Standalone Scripts

Legacy standalone Phase 3/4 scripts (`p3-selfbuild-stage3.shs`, `p3-manual-link-stage3.shs`, `p3-smoke-stage3.shs`, `p3-targeted-stage2-build.shs`, `p3-entry-groups.shs`, etc.) remain in `scripts/bootstrap/` for historical reference, but invoking them directly pauses with migration instructions showing how to run `build-phase3-phase4.sh` (including `--compile-mode=shard` and `--compile-mode=file`) and returns without building.

---

## 7. 2026-11-29 Owner Target Architecture (Landed Baseline & Rollout Tiers)

**Landed baseline (`work/macos-spy-dynlib-unified-shs-ci-20261129`) & continuity rule:** Sections 0–6 retain historical context for `build-phase3-phase4.sh`. As of 2026-11-29, `scripts/bootstrap/build-phase3-phase4.shs` (`#!/bin/sh`, `set -eu`, top-12 `PROTECTED BOOTSTRAP SCRIPT` banner) is the canonical entrypoint, with thin `.sh`/`.bat` forwarding wrappers resealed in `config/check/bootstrap_protected_scripts.sdn` and guarded in CI by `scripts/check/check-protected-bootstrap-user-permission.shs`. **Continuity rule:** any already-started bootstrap (e.g., active `mac_rc` Stage-4 build) finishes undisturbed first; Tier 1 changes apply when each platform begins its **next new bootstrap**.

1. **Unified `.shs` Cross-Platform Entrypoint (`scripts/bootstrap/build-phase3-phase4.shs`) & CI Permission Guard:**
   - Single portable POSIX `#!/bin/sh` (`set -eu`) `.shs` script across **Windows (`mingw` default / `msvc` optional, `x86_64` & `aarch64`), macOS (`arm64` & `x86_64`), Linux (`x86_64`, `aarch64`, `riscv64`, `gnu`/`musl`), BSD (`FreeBSD`, `OpenBSD`, `NetBSD`), and SimpleOS (`x86_64`, `aarch64`, `riscv64`)**; `--path-check --phase=all` emits `actions=17` (non-Darwin) / `actions=19` (Darwin).
   - `scripts/check/check-protected-bootstrap-user-permission.shs` (wired into `.github/workflows/required-gates.yml` and `.github/workflows/bootstrap-scripts-contract.yml`) blocks any PR modifying `build-phase3-phase4.shs`, wrappers, or `stage3-native-host-link-policy.*` without `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`.
2. **Phase 3 (`P3a -> P3b`) — `one-binary` Default + Spy-vs-Plain Debug (`G-P3-HOST-SPY`):**
   - `LINK_MODE` defaults to `one-binary` (`libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero optional `src/plugins`).
   - Builds in **spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) on spy-capable hosts (`darwin-{aarch64,x86_64}`, `linux-{x86_64,aarch64}-gnu`, `windows-x86_64`), and in **plain debug** (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`) on platforms without spy yet.
3. **Phase 4a (`P4a`, FIRST in Phase 4, blocks `P4b`, `G-P4A-DYN-SPY-SANITY`):**
   - Builds **static-linked (`--p4-link-mode=one-binary` default)** `simple-debug` (`backends_host_only` static host backend) + **needed debug backend `dynlib`s** (`--needed-backends=auto` default, excluding already-static `llvm_lib`/`native` and non-providers) in order `cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity` with `--xray` when spy-capable else plain debug (`--profile=dev --debug --no-strip`). Any mandatory failure blocks `P4b`.
4. **Phase 4b (`P4b`, SECOND in Phase 4, gated on `P4a` PASS, `G-P4B-RELEASE-DYN`):**
   - Builds **static-linked (`one-binary`)** `simple` Release + **needed release backend `dynlib`s** + Stage-5 essentials (`cli-release` -> `dynlib-backends-release` -> Stage-5 tools, `--profile=prod --release --strip`, zero `--xray`).
   - Override backend dynlib selection via `--needed-backends=<auto|all|none|csv>` (`darwin`: `c,wasm,vulkan,opencl,metal,lean,lua,vhdl`; `linux|windows`: `c,wasm,vulkan,cuda,hip,opencl,lean,lua,vhdl`; `bsd`: `c,wasm,vulkan,opencl,lean,lua,vhdl`; `simpleos`: `c,wasm,vulkan,lean,lua,vhdl`).
5. **Shipped macOS Spy+Dylib & Priority Tiers 1–2:**
   - **Shipped (macOS):** `DarwinLlvmFlagGuardCandidate`, `driver_xray_policy.spl` admission, `driver_xray_llvm_link.spl` + `driver_aot_native_output.spl` shared `.dylib` `--xray` linking, `xray_llvm_runtime_darwin.c` append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*`.
   - **Priority Tier 1 (on next new bootstrap):** (1) Linux `x86_64`/`aarch64` `gnu` `dynlib` plugins + `dl_iterate_phdr` DSO spy; (2) Windows `aarch64` `gnu` (`llvm-mingw` UCRT) + `x86_64` `gnu` (plain debug on `windows-aarch64` until ARM64 spy); (3) SimpleOS complete `P3 -> P4` using **SMF role-2 `dynload`** (`simpleos_smf_dynload.spl`, `loader_api.spl` `loader_dynopen_smf_library_bytes_for_arch`, `dynsmf_session.spl`, `dynsmf_component_bridge.spl`, `smf_enums.spl`) in plain debug until `bm_spy_emitter` lowering lands.
   - **Priority Tier 2 (deferred after Tier 1):** Linux `musl`, Windows `aarch64` `msvc`, BSD (`FreeBSD`/`OpenBSD`/`NetBSD`), `linux-riscv64` in plain debug (`--profile=dev --debug --no-strip`).
6. **Cross-References & SSpec Gates:**
   - Detail design: `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10)
   - Master plan: `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21)
   - System test plan: `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`
   - System specs: `test/03_system/app/compiler/feature/backend_host_static_dynlib_{common,linux,windows,macos,bsd,simpleos}_spec.spl`

---

## 8. 2026-12-03 7-Phase Bootstrap Integration (`bootstrap.shs` + `phase1.shs`..`phase7.shs`)

Plan: `doc/03_plan/infra/bootstrap/bootstrap_7phase_redesign_2026-12-01.md`.
The landed 7-phase layout layers clean phase scripts on top of `build-phase3-phase4.shs`
and `bootstrap-from-scratch.sh` without breaking existing hash-sealed contracts:

- **Main entry & launchers:** `scripts/bootstrap/bootstrap.shs` (+ thin `bootstrap.sh`,
  `bootstrap.ps1`, `bootstrap.cmd` launchers). Default range is **P4→P5** (`--from=4 --to=5`);
  `--full` runs **P1→P5**; `--from=N --to=N`, `--dry-run`, `--path-check`, and optional
  `--with-p6` / `--with-p7` control execution and write `<output>/summary.sdn`.
- **Phase 1 & Phase 2 (`phase1.shs`, `phase2.shs`):** Receipt-free Rust seed + runtime
  build (`phase1.shs`, Windows GNU `--mingw` default vs `--msvc` opt-in) and Stage-2 trust
  root + Stage-2 compiler tests + optional P2-tail Stage-3 self-host check when
  `--produce-receipt=<typed-reason>` (`//bootstrap:stage3`) is requested. Both still
  delegate to the hash-sealed `scripts/bootstrap/bootstrap-from-scratch.sh` during the
  migration period.
- **Phase 3 (`phase3.shs`, protected):** Thin wrapper calling `phase4.shs --debug-only`
  with `SIMPLE_PHASE4_FROM_P3=1`.
- **Phase 4 (`phase4.shs`, protected):** Wraps `build-phase3-phase4.shs` (`--phase=p4a`,
  `--phase=p4b`, `--phase=p4`) with:
  - **`--build-mode=file|phased`** (**`file` is DEFAULT**, translating to
    `--compile-mode=file|shard`; standalone `build-phase3-phase4.shs` still defaults to
    `--compile-mode=file` for direct callers; phased HIR/MIR/OBJ requires explicit `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`).
  - **Fixed CLI link mode (`--link-mode=one-binary`)** over `src/compositions/backends_host_only`
    plus real backend dynlib builds controlled by `--needed-backends=auto|all|none|csv`.
  - **P4a GPU provider dynload registry gate:** executes
    `scripts/check/check-gpu-provider-dynload-registry.shs` inside `G-P4A-DYN-SPY-SANITY`
    (runs on Linux when `cc` + `src/runtime/runtime_native.c` exist or
    `SIMPLE_P4_FORCE_GPU_DYNLOAD_CHECK=1`; logs `SKIP` otherwise). Failure blocks P4b.
  - **Content-keyed debug-build skip:** when not invoked from P3 (`from_p3=0`), skips
    rebuilding P4a if `simple-phase4-debug-cache-v1` matches the source-tree content digest
    and producer compiler SHA-256. Clear with `--invalidate=stage4|p4|debug|all` or
    `--fresh-cache`.
  - **P4b verification:** checks `simple_test_runner` and runs in-CLI `simple lint`
    against `src/app/cli/lint_entry.spl`. Preserves `//bootstrap:stage4` receipt validation.
- **Phase 5 (`phase5.shs`, protected):** Verifies the 4 mandatory Stage-5 tools
  (`simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`,
  no opt-out) and builds/checks the 4 base essential apps (`devhub`, `caret`,
  `postgres_mimic_server`, `simple_web_server`; filterable with `--only=<csv>` or skipped
  via `--skip-apps` when not under `--full`; `t32`/`spipe`/`obsidian` MCP servers excluded).
  Holds the authoritative per-host backend dynlib table (`--list-backends`) and writes
  `<output>/essentials/STATUS` (`<name>: ok|failed|not-built: <reason>`).
- **Optional Phase 6 & Phase 7 (`phase6.shs`, `phase7.shs`):** Advisory lanes that exit
  `75` with a `SKIP: <reason>` line recorded in `summary.sdn` when prerequisites are absent.
  `phase6.shs` (`--with-p6`) runs `scripts/check/check-cranelift-aot-aggregates.shs` against
  the P4 release compiler; `phase7.shs` (`--with-p7`) prints
  `SKIP: <reason>` without a phase-4 compiler (todo 804: the full relink has no live receipt yet).
- **Protected script policy:** `phase3.shs`, `phase4.shs`, and `phase5.shs` all carry the
  top-12 `PROTECTED BOOTSTRAP SCRIPT` banner and are guarded in CI by
  `scripts/check/check-protected-bootstrap-user-permission.shs` (`allow-protected-bootstrap-change`).
  `build-phase3-phase4.{shs,sh,bat}` and `bootstrap-from-scratch.sh` remain sealed in
  `config/check/bootstrap_protected_scripts.sdn` (`fast-verify-bootstrap-scripts.shs --hashes-only`).

```bash
# Default 7-phase run (P4 -> P5, file build mode, auto backend dynlibs):
sh scripts/bootstrap/bootstrap.shs

# Full 7-phase bootstrap from Rust seed (P1 -> P5):
sh scripts/bootstrap/bootstrap.shs --full

# Explicit range, dry-run, and zero-compile path-check:
sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --dry-run
sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --path-check
# Phased HIR/MIR/OBJ is disabled unless explicitly allowed by user:
# SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1 sh scripts/bootstrap/bootstrap.shs --build-mode=phased --needed-backends=auto --invalidate=p4

# Windows launchers (GNU/llvm-mingw UCRT DEFAULT; --msvc opt-in):
scripts\bootstrap\bootstrap.cmd --dry-run
pwsh -File scripts\bootstrap\bootstrap.ps1 --msvc --dry-run
```

See also [bootstrap_options.md](bootstrap_options.md), [build.md](../compiler/build.md), and [release_full_bootstrap.md](../infra/release_full_bootstrap.md).
