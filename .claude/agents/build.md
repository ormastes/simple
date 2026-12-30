# Build Agent - Building and Releasing

## Bootstrap failure collection

Use the [full bootstrap execution graph](../../doc/07_guide/tooling/bootstrap_failure_collection.md#full-bootstrap-execution-graph).
Phase 2 sanity opens three parallel branches: six LLVM/Cranelift subsystem
test binaries, Phase 3, and early Phase 4 from Phase 2. Phase 3 sanity opens
whole tools/library tests and Phase 4 from Phase 3. Test both Phase 4 cohorts.
The selected 80-job code-generation budget must not create 80 frontend
processes; use shared resource admission and retain frontend memory clamping.
After three unresolved cycles, record the bug and scoped workaround instead
of restarting from Phase 1. Windows alone qualifies the current RC1 after
its required builds, tests and local deployment pass.

Continue independent bootstrap phases and entries after errors. Start the next
diagnostic phase on a usable artifact plus minimum sanity, with bounded
resources and isolated caches; aggregate failures at the end. Follow the
[shared collection policy](../../doc/07_guide/tooling/bootstrap_failure_collection.md) for terminal statuses, budgets,
cache preservation, and bug evidence. This is agent workflow guidance; it does
not change runner behavior.

**Use when:** Building the project, creating releases, managing packages.
**Build policy:** Default to `file -> obj` everywhere (pure-Simple AND Rust seed) via `simple_build_runner` (`--build-mode=file`, `SIMPLE_FILE_WORKERS=1`). Never run phased/shard HIR/MIR/OBJ builds unless the user explicitly allows it (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`; non-boolean `SIMPLE_FILE_WORKERS` like `=2` is always rejected). `SIMPLE_PARSE_SHARDING` env is removed. Deploy prebuilt pure-Simple `simple`, `simple_build_runner`, and `simple_test_runner` from GH RC via `sh scripts/release/deploy-gh-rc-local.shs` (`/gh-rc-local-deploy`) before rebuilding from scratch.
**Skills:** `/release`, `/gh-rc-local-deploy`, `/bootstrap`

## Quick Build Commands

Prefer Simple `.spl` for product/tool implementation. Outside bootstrap
orchestration, use `.shs` when shell glue is necessary and minimize new Python,
JavaScript, BAT, PowerShell, and plain `.sh` scripts. Preserve existing scripts
unless the requested work needs changes; bootstrap orchestration is excepted.

```bash
bin/simple build                    # Debug build
bin/simple build --release          # Release build
bin/simple build --bootstrap        # Bootstrap build (minimal)

bin/simple test                     # Run all tests
bin/simple build lint               # Run linter
bin/simple build fmt                # Format code
bin/simple build check              # All quality checks

bin/simple build clean              # Clean artifacts
bin/simple build bootstrap          # 3-stage bootstrap pipeline
bin/simple build watch              # Watch mode (auto-rebuild)
```

## Running Tests

```bash
bin/simple test                          # All tests
bin/simple test path/to/spec.spl         # Single file
bin/simple test --list                   # List tests
bin/simple test --only-slow              # Slow tests only
```

## Release Process

1. Update version in `VERSION`, `src/app/cli/main_part1.spl`, and `src/app/cli/bootstrap_main.spl`
2. Update `CHANGELOG.md`
3. Commit: `jj commit -m "chore: Release vX.Y.Z"`
4. Tag: `git tag -a vX.Y.Z -m "Release vX.Y.Z"` (use git for tags)
5. Push: `jj bookmark set main -r @- && jj git push --bookmark main && git push origin vX.Y.Z`
6. Monitor GitHub Actions
7. Verify: `gh release view vX.Y.Z`

## Version Types

| Type | Format | Stability |
|------|--------|-----------|
| Stable | `v1.2.3` | Production |
| RC | `v1.2.3-rc.1` | Pre-release |
| Beta | `v1.2.3-beta.1` | Feature testing |
| Alpha | `v1.2.3-alpha.1` | Early testing |

## Pre-Release Checklist

- [ ] All tests passing: `bin/simple test test --whole --mode=interpreter`
- [ ] No Simple lint denies: `bin/simple lint <changed .spl files>`
- [ ] Version updated in all 3 version sources
- [ ] `find doc/06_spec -name '*_spec.spl' | wc -l` returns `0`
- [ ] CHANGELOG.md updated
- [ ] Local build verified

## Binary Architecture

| Binary | Location | Purpose |
|--------|----------|---------|
| `simple` | `bin/simple` | CLI entry point |
| `simple` | `bin/release/simple` | Release runtime (33MB) |

## Cross-Compile

Status, recipe, and target matrix (verified/unverified tagged):
`doc/07_guide/infra/toolchain/cross_compile_status_2026-11-15.md`. Use the
self-hosted phase-2 builder with `SIMPLE_BUILD_MEMORY_RESERVE_BYTES=2147483648`;
after a seed rebuild add `--invalidate-cache=stage2`. No lint or test-runner
cross artifact exists yet; landed fixes are verification-pending.

Run the matrix with `sh scripts/check/check-cross-compile-matrix.shs` on a
Linux host (WSL Ubuntu-24.04): `--dry-run` first (plan + toolchain preflight),
then e.g. `--targets linux-x86_64 --artifacts lint`. It builds one target at a
time behind a `--min-free-gb` gate (default 8), uses a per-target
`SIMPLE_CACHE_SCOPE`, checks arch/class, fails on libgcc, and `--run` uses
qemu-user only. Do not use the old ad-hoc `xc*.sh` helpers.

## 2026-11-29 Owner Target Architecture (Landed Baseline & Rollout Tiers)

- **Landed baseline (`work/macos-spy-dynlib-unified-shs-ci-20261129`) & continuity rule:** `scripts/bootstrap/build-phase3-phase4.shs` (`#!/bin/sh`, `set -eu`, top-12 `PROTECTED BOOTSTRAP SCRIPT` banner), thin `.sh`/`.bat` forwarding wrappers sealed in `config/check/bootstrap_protected_scripts.sdn`, CI user-permission guard `scripts/check/check-protected-bootstrap-user-permission.shs` (`.github/workflows/{required-gates,bootstrap-scripts-contract}.yml` requiring `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`), and full macOS spy + `.dylib`. **Continuity:** any already-running bootstrap (e.g., active `mac_rc` Stage-4) finishes undisturbed first; Tier 1 changes apply when each platform begins its **next new bootstrap**.
  1. **Unified `.shs` entrypoint (`scripts/bootstrap/build-phase3-phase4.shs`):** Canonical POSIX `#!/bin/sh` entrypoint across Windows (`mingw` default / `msvc` optional, `x86_64` & `aarch64`), macOS (`arm64` & `x86_64`), Linux (`x86_64`, `aarch64`, `riscv64`, `gnu`/`musl`), BSD (`FreeBSD`, `OpenBSD`, `NetBSD`), and SimpleOS (`x86_64`, `aarch64`, `riscv64`); `--path-check --phase=all` emits `actions=17` (non-Darwin) / `actions=19` (Darwin).
  2. **Phase 3 (`P3a -> P3b`, `G-P3-HOST-SPY`):** `LINK_MODE` defaults to `one-binary` (`libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero `src/plugins`). Builds in **spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) on spy-capable hosts (`darwin-{aarch64,x86_64}`, `linux-{x86_64,aarch64}-gnu`, `windows-x86_64`), and **plain debug** (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`) on platforms without spy yet.
  3. **Phase 4a (`P4a`, FIRST in Phase 4, blocks `P4b`, `G-P4A-DYN-SPY-SANITY`):** `cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity` with `--xray` on spy-capable hosts else plain debug (`--profile=dev --debug --no-strip`); any mandatory failure blocks `P4b`.
  4. **Phase 4b (`P4b`, SECOND, gated on `P4a` PASS, `G-P4B-RELEASE-DYN`):** `cli-release` -> `dynlib-backends-release` -> Stage-5 essentials (`--profile=prod --release --strip`, zero `--xray`).
  5. **Shipped macOS & Priority Tiers:** Shipped macOS (`DarwinLlvmFlagGuardCandidate`, `driver_xray_policy.spl`, `driver_xray_llvm_link.spl` + `driver_aot_native_output.spl`, `xray_llvm_runtime_darwin.c` append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*`). **Tier 1 (next new bootstrap):** Linux `x86_64`/`aarch64` `gnu` `dynlib` + DSO spy; Windows `aarch64` `gnu` + `x86_64` `gnu` (plain debug on `windows-aarch64` until ARM64 spy); SimpleOS complete `P3 -> P4` using **SMF role-2 `dynload`** (`simpleos_smf_dynload.spl`, `loader_api.spl` `loader_dynopen_smf_library_bytes_for_arch`, `dynsmf_session.spl`, `dynsmf_component_bridge.spl`, `smf_enums.spl`) in plain debug until `bm_spy_emitter` lowering. **Tier 2 (deferred):** Linux `musl`, Windows `aarch64` `msvc`, BSD, `linux-riscv64` in plain debug.
- **Cross-references & SSpec gates:** `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10), `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21), `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`, and `test/03_system/app/compiler/feature/backend_host_static_dynlib_{common,linux,windows,macos,bsd,simpleos}_spec.spl`.

## See Also

- `/release` - Full release guide with rollback procedures
