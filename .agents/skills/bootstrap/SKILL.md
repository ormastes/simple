---
name: bootstrap
description: Build and advance Simple compiler generations across LLVM or Cranelift with real Hello execution, immutable lineage, isolated caches and honest provisional qualification.
---

# Bootstrap

For release compiler selection, apply the
[phase ladder producer-selection policy](../../../doc/07_guide/infra/toolchain/phase_ladder_ci.md#release-producer-selection)
before starting or resuming a phase build.

For a bounded manual phase-ladder advance, use `max_rung=1`, `fresh=false`, and
`publish=false` on the isolated work branch. Resume the highest retained
handoff; inspect real compiler/Hello evidence before the next phase. Repair a
failed input before redispatching, and never treat wrapper mocks as admission.

Read the [bootstrap rules](../../../.claude/rules/bootstrap.md) and the
[shared collection policy](../../../doc/07_guide/tooling/bootstrap_failure_collection.md).
Use [parallel handoff](../../../doc/07_guide/app/llm/bootstrap_parallel_handoff.md)
for required evidence and formal promotion boundaries.
For tagged source workarounds, failed-file retries, independent object collection
and early manual linking, apply the shared
[cached object continuation workflow](../../../doc/07_guide/tooling/bootstrap_failure_collection.md#cached-object-continuation-and-early-linking).

- Identify which compiler builds each phase and bind its actual bytes, source,
  runtime and tools. The Rust seed is bootstrap-only; do not substitute it for
  claimed self-hosted executable behavior.
- Keep LLVM/Cranelift and independent module/test rows running in parallel when
  requested. Collect failures to the end of the finite runnable graph, then
  delegate separate causes to repair agents with private writable caches.
- Require the exact new compiler to compile Hello World and require that output
  executable to run correctly before starting a dependent provisional phase.
  Full qualification may continue concurrently; label descendants unadmitted.
- For a requested four-binary Hello linkage sanity, use the campaign runner
  and verify direct source, two-object, static-library and shared-library
  executables. Run independent jobs in parallel when requested, with distinct
  outputs and logs and writer-safe caches. Phase 1 requires interpreter and
  skips BuildRunner; phase 2 skips interpreter and requires BuildRunner; phase 3
  requires both. See [parallel handoff](../../../doc/07_guide/app/llm/bootstrap_parallel_handoff.md#four-executable-hello-linkage-sanity).
- Record user-authorized diagnostic checker bypasses and retain resource/progress
  monitoring, failed receipts and actual identities. Missing artifacts, invalid
  inputs and zero executed tests never become PASS. Restore normal gates before
  admission, deployment or release.
- Preserve live frozen builds. At the next actual restart, fetch requested
  release and integrate reviewed applicable unmerged fixes; reuse compatible
  frontend/HIR/native caches with explicit invalidation where required.
- Build each requested producer's full CLI and test runner before claiming
  suite execution. Report executable output and positive assertion counts,
  not merely successful linking. Reuse unchanged green evidence and respect
  finite per-cause repair budgets and recorded user exceptions.

## Native staging and finality

For serialized crash diagnosis, host CUDA policy, RAM cache-parent staging and
terminal consumer authority, apply [native staging and terminal evidence](../../../doc/07_guide/tooling/bootstrap_native_staging.md).
Keep campaign Phase 3 priority and full-CLI test ownership explicit; source review
and a linked bootstrap binary do not admit suite execution.

## Unified Phase 3 / Phase 4 Architecture (2026-11-22)

See [shared Phase 3/4 build](../../../doc/07_guide/tooling/phase3_phase4_shared_build.md)
and [bootstrap options](../../../doc/07_guide/tooling/bootstrap_options.md) for the
canonical cross-platform workflow:

- **Shared cross-platform phased script:** `scripts/bootstrap/build-phase3-phase4.sh`
  drives Phase 3 and Phase 4 across **Linux, macOS, FreeBSD, Windows (Git-Bash/MSYS2),
  and SimpleOS**. Running interactively without `--phase=...` (or with `--menu`) opens
  the **interactive Phased Build Menu**; non-interactive automation uses
  `--phase=p3a|p3|p4|all`. On Windows, `scripts/bootstrap/build-phase3-phase4.bat`
  delegates to the same `.sh` script with 2 configs: **`mingw` is DEFAULT**
  (`--win-config=mingw`, `llvm-mingw` clang + `ld.lld`) and **`msvc` is optional**
  (`--win-config=msvc`, `clang-cl`). Legacy standalone scripts
  (`p3-selfbuild-stage3.shs`, `p3-manual-link-stage3.shs`, `p3-smoke-stage3.shs`,
  `p3-targeted-stage2-build.shs`, `p3-entry-groups.shs`, etc.) are deprecated —
  direct invocation pauses with migration instructions for `build-phase3-phase4.sh`
  (including phased/shard mode) and returns without building.
- **Default bootstrap skips Phase 1 & Phase 2 when Phase 3+ exists:** In
  `scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt>`,
  when a working native pure-Simple Phase 3+ host compiler already exists
  (`bin/release/<triple>/simple` or `bin/simple` without the Rust-seed banner),
  default bootstrap skips Phase 1 (Cargo Rust seed) and Phase 2 (`seed -> stage2`)
  and delegates directly to `scripts/bootstrap/build-phase3-phase4.sh` (`P3 -> P4`;
  `sh scripts/bootstrap/build-phase3-phase4.sh` is the direct interactive/CLI phased
  entrypoint for Stage 3 & Stage 4). Pass `--from-seed` / `--cold-bootstrap` (or
  `--full-bootstrap` in CI) ONLY when intentionally rebuilding Phase 1 & Phase 2
  from the Rust seed; pass `--skip-seed` to require an existing Phase 3+ compiler
  without seed fallback.
- **Compile mode (`file` default via `simple_build_runner`, `shard` debug-only):**
  `--compile-mode=file` (`file -> obj` via `simple_build_runner`, `SIMPLE_FILE_WORKERS=1`) is **DEFAULT** in `bootstrap.shs`, `phase4.shs`, `build-phase3-phase4.shs`, and CI (`build-next-phase-ci.shs`, `phase-ladder-step.shs`).
  Never use `--compile-mode=shard`, `--build-mode=phased`, `--parse-sharding`, `--hir-shards`, `--mir-parallel`, `--no-file-workers`, `SIMPLE_FILE_WORKERS=0`, `SIMPLE_HIR_SHARDING=1`, `SIMPLE_MIR_SHARDING=1`, or non-boolean `SIMPLE_FILE_WORKERS` (like `=2`) unless the user explicitly allows it (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`; non-boolean `SIMPLE_FILE_WORKERS` is always rejected).
  `SIMPLE_PARSE_SHARDING` env control was removed (`--parse-sharding=1` is deprecated CLI-only).
  To install prebuilt pure-Simple `simple`, `simple_build_runner`, and `simple_test_runner` from GH RC into `bin/release/<triple>/` without rebuilding from scratch, run `sh scripts/release/deploy-gh-rc-local.shs` (see `/gh-rc-local-deploy`).
  `scripts/bootstrap/stage3-native-host-link-policy.{sdn,shs}` enforces the mandatory
  **`native_host_match` tag check** (`target (platform, cpu) == host (os, arch)`),
  minimizing `simple` to link **only** thin entry + `(platform, cpu)` static primitive
  archive (`libsimple-primitive-<platform>-<cpu>.a`) + dead-stripped primitive C core
  statically while linking `lib/libsimple-{std,compiler-common,compiler,app}.dylib`
  (`.so`) dynamically. **Phase 3 builds ONLY native host targets** — non-native
  backends (other CPUs, VHDL, GPU/CUDA/Vulkan, Wasm) are NOT built during Phase 3,
  but if a `.dylib` already exists on disk `simple` can load and use it
  (`--backend-plugin <existing.dylib>`).
- **Phase 4 dual-mode build:** Phase 4 builds **both** the optimized production
  binary (`simple`: `--profile=prod --release --strip`) AND the XRay-instrumented
  debug binary (`simple-debug`: `--profile=dev --debug --no-strip --xray`), plus
  Stage 5 essentials (`simple_test_runner`, `simple_build_runner`,
  `simple_mcp_server`, `simple_lsp_mcp_server`).
- **Protected script guard & zero-compile `--path-check`:** Every core bootstrap
  script carries a top-of-file
  `PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER`
  banner. Run `sh scripts/check/fast-verify-bootstrap-scripts.shs` for a sub-second
  check of sealed `.sdn` SHA-256 digests, protected banners, syntax, and
  `check-bootstrap-path-matrix-all.shs` across Unix/Windows/SimpleOS using extensible
  `PATH_ACTION|...|status=ALIVE` superset records without running compilation.

## 2026-11-29 Owner Target Architecture (Landed Baseline & Rollout Tiers)

**Landed on `work/macos-spy-dynlib-unified-shs-ci-20261129`:** `scripts/bootstrap/build-phase3-phase4.shs` (canonical POSIX `#!/bin/sh`, `set -eu`, top-12 `PROTECTED BOOTSTRAP SCRIPT` banner), thin `.sh`/`.bat` forwarding wrappers resealed in `config/check/bootstrap_protected_scripts.sdn`, CI user-permission guard `scripts/check/check-protected-bootstrap-user-permission.shs` (`.github/workflows/{required-gates,bootstrap-scripts-contract}.yml`), and full macOS spy + `.dylib`. **Bootstrap continuity rule:** any already-started bootstrap (e.g., active `mac_rc` Stage-4) finishes undisturbed first; Tier 1 changes apply when each platform begins its **next new bootstrap**.

1. **Unified `.shs` & CI User-Permission Guard (`scripts/bootstrap/build-phase3-phase4.shs`):**
   - Single POSIX `#!/bin/sh` entrypoint across Windows (`mingw` default / `msvc` optional, `x86_64` & `aarch64`), macOS (`arm64` & `x86_64`), Linux (`x86_64`, `aarch64`, `riscv64`, `gnu`/`musl`), BSD (`FreeBSD`, `OpenBSD`, `NetBSD`), and SimpleOS (`x86_64`, `aarch64`, `riscv64`); `build-phase3-phase4.sh` and `.bat` are thin forwarding shims.
   - `scripts/check/check-protected-bootstrap-user-permission.shs` blocks any PR modifying `build-phase3-phase4.shs`, wrappers, or `stage3-native-host-link-policy.*` without `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`.
2. **Phase 3 (`P3a -> P3b`, `G-P3-HOST-SPY`) — `one-binary` Default + Spy-vs-Plain Debug:**
   - `LINK_MODE` defaults to `one-binary` (`libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero `src/plugins`). Builds in **spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) on spy-capable hosts (`darwin-{aarch64,x86_64}`, `linux-{x86_64,aarch64}-gnu`, `windows-x86_64`), and **plain debug** (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`) on platforms without spy yet.
3. **Phase 4a (`P4a`, FIRST in Phase 4, blocks `P4b`, `G-P4A-DYN-SPY-SANITY`):**
   - Runs **static-linked (`--p4-link-mode=one-binary` default)** `cli-debug-xray` (`simple-debug`, `backends_host_only`) -> **needed debug backend dynlibs** (`--needed-backends=auto` default, excluding already-static `llvm_lib`/`native` and non-providers) `dynlib-backends-debug` -> `dynlib-backends-sanity` with `--xray` on spy-capable hosts else plain debug (`--profile=dev --debug --no-strip`); any mandatory failure blocks `P4b`.
4. **Phase 4b (`P4b`, SECOND, gated on `P4a` PASS, `G-P4B-RELEASE-DYN`):**
   - Runs **static-linked (`one-binary`)** `cli-release` (`simple`) -> **needed release backend dynlibs** `dynlib-backends-release` -> Stage-5 essentials (`--profile=prod --release --strip`, zero `--xray`). `--path-check --phase=all` emits `actions=17` (non-Darwin) / `actions=19` (Darwin).
5. **Shipped macOS Spy+Dylib & Priority Tiers 1–2:**
   - **Shipped (macOS):** `DarwinLlvmFlagGuardCandidate`, `driver_xray_policy.spl` admission, `driver_xray_llvm_link.spl` + `driver_aot_native_output.spl` shared `.dylib` `--xray` linking, `xray_llvm_runtime_darwin.c` append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*`.
   - **Tier 1 (next new bootstrap):** (1) Linux `x86_64`/`aarch64` `gnu` `dynlib` plugins + `dl_iterate_phdr` DSO spy; (2) Windows `aarch64` `gnu` + `x86_64` `gnu` (plain debug on `windows-aarch64` until ARM64 spy); (3) SimpleOS complete `P3 -> P4` using **SMF role-2 `dynload`** (`simpleos_smf_dynload.spl`, `loader_api.spl` `loader_dynopen_smf_library_bytes_for_arch`, `dynsmf_session.spl`, `dynsmf_component_bridge.spl`, `smf_enums.spl`) in plain debug until `bm_spy_emitter` lowering lands.
   - **Tier 2 (deferred after Tier 1):** Linux `musl`, Windows `aarch64` `msvc`, BSD (`FreeBSD`/`OpenBSD`/`NetBSD`), `linux-riscv64` in plain debug (`--profile=dev --debug --no-strip`).
6. **Cross-References & SSpec Gates:**
   - Detail design: `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10)
   - Master plan: `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21)
   - System test plan: `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`
   - System specs: `test/03_system/app/compiler/feature/backend_host_static_dynlib_{common,linux,windows,macos,bsd,simpleos}_spec.spl`

## Historical note (2026-10-25; reconciled 2026-12-27: `file -> obj` is DEFAULT everywhere)

Shard knobs, frozen-Stage-2 Stage 3, `.spab`/DigestV1 cache protocol and Lean
cache gates: [bootstrap options](../../../doc/07_guide/tooling/bootstrap_options.md).
*(Reconciled 2026-12-27: **`file -> obj` (`--compile-mode=file`, `SIMPLE_FILE_WORKERS=1`) is DEFAULT everywhere — both pure-Simple AND Rust seed.** Phased HIR/MIR/OBJ builds are disabled and MUST NEVER be used unless the user explicitly allows `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`. `SIMPLE_FILE_WORKERS` is a boolean flag; use `--threads` / `SIMPLE_NATIVE_BUILD_THREADS` for worker count.)*
Per-file src to obj in standalone `native-build` (#4525 compiler, #4542 guide, scripts PR 2026-10-25): each module lowers to its own `aot-<hash>.o` in the per-module object cache under `SIMPLE_NATIVE_BUILD_CACHE_DIR`, codegen fans out over `SIMPLE_NATIVE_BUILD_THREADS` (scripts: host.sdn `max_build_jobs`), then all objects link into one binary. Stage 3 scripts pass `SIMPLE_BOOTSTRAP=` empty so the bootstrap_fixed shortcut is not forced; `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` opts back into the whole-program lane (hashed into the Stage 3 args). First-object proof: 9-module closure, 9 objects, first at 160 s, last at 174 s, binary runs. Never `git stash`.
