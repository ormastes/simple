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
**Skills:** `/release`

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

## 2026-11-29 Owner Target Architecture (Shipped Today vs. Active Target Plan)

- **Shipped today:** `scripts/bootstrap/build-phase3-phase4.sh` (bash), `build-phase3-phase4.bat`, `stage3-native-host-link-policy.{sdn,shs}`, and `src/compositions/backends_host_only` (note: today's `build-phase3-phase4.sh` still defaults P3 to `dynlib` without `--xray` and runs P4 Release before Debug with `--source src/plugins`).
- **Active 2026-11-29 target plan (not yet fully implemented/verified):**
  1. **Unified `.shs` entrypoint (`scripts/bootstrap/build-phase3-phase4.shs`):** Migrates `build-phase3-phase4.sh` + `.bat` to one portable POSIX `#!/bin/sh` `.shs` script across **Windows (`mingw` default / `msvc` optional, `x86_64` & `aarch64`), macOS (`arm64` & `x86_64`), Linux (`x86_64`, `aarch64`, `riscv64`, `gnu`/`musl`), BSD (`FreeBSD`, `OpenBSD`, `NetBSD`), and SimpleOS (`x86_64`, `aarch64`, `riscv64`)**, keeping thin `.sh`/`.bat` shims sealed in `config/check/bootstrap_protected_scripts.sdn`.
  2. **Phase 3 (`P3a -> P3b`, `G-P3-HOST-SPY`):** Links ONLY the host's main static-lib CPU backend (`native_host_match = true`, `--mode one-binary`, `libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero optional `src/plugins`) in **spy debug mode** (`--profile=dev --debug --no-strip --xray` via `XraySpyV1` / `BmSpyDrainV1`); gated on host `Hello` + spy edge smoke (`TraceEventKindV1.Entry`/`Exit` > 0).
  3. **Phase 4a (`P4a`, FIRST in Phase 4, `G-P4A-DYN-SPY-SANITY`):** Uses admitted `P3b` to build `simple-debug` + core `dynlib`s (`--profile=dev --debug --no-strip --xray --mode dynload --source src/compositions/backends_host_only`) + all supported non-host CPU & optional backend `dynlib`s (`--emit-shared --profile=dev --debug --no-strip --xray`), then runs per-backend `--backend-plugin` load + compile + `XraySpyV1`/`BmSpyDrainV1` trace sanity tests BEFORE Release; any mandatory failure blocks `P4b`.
  4. **Phase 4b (`P4b`, SECOND in Phase 4, gated on `P4a` PASS, `G-P4B-RELEASE-DYN`):** Builds `simple` release binary + release core `dynlib`s + Stage-5 essentials (`--profile=prod --release --strip --mode dynload --source src/compositions/backends_host_only`, zero `--xray` sleds) + all release backend `dynlib`s (`--emit-shared --profile=prod --release --strip`).
- **Cross-references & SSpec gates:** `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§9), `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§20), `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`, and `test/03_system/app/compiler/feature/backend_host_static_dynlib_{common,linux,windows,macos,bsd,simpleos}_spec.spl`.

## See Also

- `/release` - Full release guide with rollback procedures
