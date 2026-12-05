# Build System

This guide covers the Simple build system, project configuration, build commands, and the bootstrap process for building Simple from source.

For native output, Simple uses external mold/LLD or the admitted platform
linker route while its mold-like internal Simple linker is being stabilized.
See [linker selection and cutover](linker_selection.md) for target boundaries,
`SIMPLE_LINKER` overrides and the evidence required before changing defaults.

---

## Overview

Automatic Windows hosted C compiler discovery compiles a probe that includes
`<stdlib.h>` before accepting a candidate. A headerless object is insufficient:
`clang-cl` can emit one without the C SDK that runtime compilation needs. A
rejected candidate permits discovery to try the next configured candidate;
the probe does not replace target, linker-library or bootstrap admission checks.

The Simple language build system is fully self-hosted, written in Simple and configured with SDN (Simple Data Notation).

> **Default toolchain = pure-Simple, not the Rust seed.** All tooling
> (`test`, `lint`, `fmt`, `check`, `build`, `run`, `-c`, the MCP/LSP servers,
> doc-coverage) is expected to run on the **self-hosted** binary
> `bin/release/<triple>/simple` (what `bin/simple` should point at), produced
> by bootstrap. The Rust seed at `src/compiler_rust/target/bootstrap/simple`
> is **bootstrap-only**. If the self-hosted binary is slow or unstable, fix the
> problem in pure-Simple (`src/compiler`, `src/lib`, `src/app`) and re-deploy —
> don't make the seed the default. See `.claude/rules/bootstrap.md`.

On Windows, `bin/simple.cmd lint` selects the deployed runtime from
`bin/release`, even when a bootstrap seed is present. If no nonempty deployed
runtime exists, lint fails with a deployment diagnostic instead of using the
seed. An explicit `SIMPLE_BINARY` still takes precedence for operator-selected
diagnostics. This selection rule does not itself establish runtime admission;
use the bootstrap provenance checks before accepting compiler evidence.
The wrapper contract can be checked without a compiler bootstrap using
`powershell -NoProfile -File scripts/check/check-simple-cmd-lint-routing.ps1
-OutputDirectory <fresh-directory>`.

| Command | Description |
|---------|-------------|
| `bin/simple build` | Build the project |
| `bin/simple build --release` | Optimized release build |
| `bin/simple task <task>` | Run development tasks |
| `bin/simple watch` | Watch for file changes and rebuild |

---

## Project Configuration: `simple.sdn`

All project configuration uses SDN format:

```sdn
project:
    name: Simple
    version: 0.1.0

targets:
    formatter:
        source: src/app/formatter/main.spl
        output: bin/simple_fmt
        build_dir: build/formatter

    linter:
        source: src/app/lint/main.spl
        output: bin/simple_lint
        build_dir: build/lint
```

---

## Build Commands

```bash
# Build all targets
bin/simple build

# Build specific target
bin/simple build --target=formatter

# Release build (uses LLVM when available, otherwise Cranelift)
bin/simple build --release

# Clean build artifacts
bin/simple build --clean

# Verbose output
bin/simple build --verbose
```

Native builds delete private crash/failure staging files by default while
preserving reusable incremental cache objects. Old staging siblings for the
same output are reclaimed at the next build after 24 hours. Use
`--keep-intermediates` (or `SIMPLE_KEEP_BUILD_INTERMEDIATES=1`) to retain
diagnostic scratch. Use `--print-intermediates` (or
`SIMPLE_PRINT_BUILD_INTERMEDIATES=1`) to retain and print each exact path.
The legacy `SIMPLE_KEEP_LLVM_IR=1` remains supported for LLVM IR only.

For an exact Linux LLD native-link input capture, set `SIMPLE_LINKER=lld` and
`SIMPLE_NATIVE_LINK_REPRODUCE_PATH` to a new absolute `.tar` path for one
native output. LLD writes the input bytes and response file into the archive;
the linker writes `<archive>.receipt` with SHA-256 hashes of the archive,
output, and linker. A requested capture fails if the route uses another
linker, a cross compiler, SMF inputs, or a compiler-driver fallback. The
capture is opt-in because it copies every link input and can be large. The
archive records the Simple link; a matched C size claim also needs a C build
using the same startup and required runtime/link inputs.
For the Linux one-source hello gate, run
`scripts/check/check-runtime-binary-size-matched-link.py` with the archive,
its receipt, both unstripped and stripped outputs, the one-function C source,
expected stdout bytes, and the exact Clang, LLD, and strip tools. It replays
the Simple link byte for
byte, replaces only the program object for C, and checks the 15 KiB and 1.05x
limits. The full BS7 cohort still requires its separate admission, provider,
NoGC, startup, and RSS evidence.
On Linux, the BS7 producer and checker require the unstripped Simple and C
outputs, captured archive and receipt, C source, and the Clang, LLD, and strip
tools through their `--matched-*` options. The C entry calls `puts` and both
outputs must match `--matched-expected-stdout`. They bind all input hashes in the
cohort receipt and rerun the exact replay; `matched-startup-v1` by itself is
not size evidence. Pass the NoGC hello as `--simple-binary`, the startup
executable as `--interpreter-binary`, and Python as `--python-binary`. The
receipt binds all three hashes; each startup sample row must name its
interpreter or Python executable hash.

For the bootstrap-only Rust tool, an existing directory in
`SIMPLE_RUNTIME_PATH` supplies native link archives and leaves interpreter
symbols on the static provider by default. An explicit runtime library file
path still selects dynamic loading. `SIMPLE_RUNTIME_LOAD` can select a
different interpreter mode when the path is a directory.

### Quality Commands

```bash
bin/simple build fmt            # Format all .spl files
bin/simple build lint           # Run linter
bin/simple build check          # Format + lint + test
```

---

## Task Runner

Run common development tasks with dependency resolution:

```bash
bin/simple task --list          # List all tasks
bin/simple task build           # Build all tools
bin/simple task test            # Run all tests
bin/simple task dev             # Build + unit tests
bin/simple task ci              # Format + lint + test + coverage
```

| Task | Description | Dependencies |
|------|-------------|--------------|
| `build` | Build all tools | -- |
| `test` | Run all tests | -- |
| `test-unit` | Unit tests only | -- |
| `test-system` | System tests only | -- |
| `fmt` | Format all .spl files | build |
| `lint` | Lint all .spl files | build |
| `check` | Format + lint + test | fmt, lint, test |
| `clean` | Clean build artifacts | -- |
| `dev` | Quick dev build | build, test-unit |
| `ci` | Full CI check | fmt, lint, test, coverage |

---

## Watch Mode

Automatically rebuild on file changes:

```bash
bin/simple watch                    # Watch and build
bin/simple watch --task=test        # Watch and run tests
bin/simple watch --debounce=1000    # Custom debounce (ms)
```

---

## Backend Selection

The compiler supports multiple code generation backends:

| Mode | Default Backend | Rationale |
|------|----------------|-----------|
| Interpreter / Loader | Cranelift | Fast JIT compilation for running and loading code |
| Compiler (`build`, `native-build`) | LLVM | Optimized native binary output |
| Explicit (`--backend=X`) | User choice | No auto-selection |

**Fallback chain for compiler builds:** `llvm-lib` (if `libLLVM` available) -> `llvm` (if `llc` available) -> `cranelift`.

### Platform Notes

- **Linux:** LLVM most commonly available. Install `libllvm-18-dev` for `llvm-lib` backend. Preferred linker: `mold`.
- **macOS:** Needs Homebrew LLVM (`brew install llvm`) for LLVM backend. Without it, all builds use Cranelift. Linker: system `ld` (ld64).
- **Windows MSVC C builds:** configure a validated LLVM 23.1.x driver from `C:/dev/tool/clang+llvm-23.1.1-x86_64-pc-windows-msvc`; use `clang-cl.exe` for MSVC C (or the validated `clang.exe` C driver where required), and leave `CXX` unset. `cl.exe`, GCC, G++, MinGW, and `clang++` are not admitted C compiler selections. Cargo may use `link.exe` only as its MSVC Rust linker. Static lint rule `W-WIN-CC-001` checks Windows-specific compiler selection files.
  When sourcing `scripts/setup/windows-msvc-bootstrap-env.shs`, an explicit
  `LLVM_SYS_231_PREFIX` takes precedence over `SIMPLE_LLVM_WIN_ROOT_23`. A selected
  prefix without `bin/clang-cl.exe` fails setup; discovery from the local toolchain
  store runs only when neither prefix was supplied. This prevents a missing or
  mistyped pin from silently selecting another compiler. The toolchain contract
  runs `scripts/check/check-windows-msvc-prefix-selection.shs` to cover both
  explicit selection and unpinned discovery.

For a pinned macOS bootstrap, Stage 2 forwards `CC`, `CXX`, `AR`, `LD`,
`LLVM_CONFIG`, and `SIMPLE_LLVM_REQUIRED_VERSION` through its scrubbed child
environment with either the Cranelift or LLVM backend. These exact values are
also bound into the admission digest and reconstructed from the transcript by
Stage 3 resume. Validate this boundary without compiling using
`sh scripts/check/check-stage2-macos-toolchain-env.shs`; it exercises the real
argument builder and checks execution/admission/replay agreement, including
tool paths containing spaces and absence of macOS pins on Linux.

The macOS bootstrap authority also freezes `libsimple_runtime.dylib`: Cocoa
functions belong to this dynamic provider. Canonical generation and legacy
migration pass the target explicitly, so a macOS tuple missing the dylib is
refused. Phase 2/3 runtime capsules preserve its bytes, record
`dynamic_runtime_sha256`, and include that digest in capsule identity. Existing
capsules without that optional field retain their original identity format;
they cannot silently carry an unbound dylib. Projection copies use the existing
bounded streaming path, so provider size does not become a new peak RSS cost.
Before Stage 2 compilation, macOS audits the frozen dylib/native-all pair with
the pinned LLVM `nm` and a real offscreen Cocoa probe under a 60-second process
deadline. See the retained `macos-cocoa-owner.log`; missing or duplicate Cocoa
providers stop the bootstrap before compilation.

### SimpleOS Multi-Platform Binaries

SimpleOS target metadata is centralized in `src/os/port/simpleos_multiplatform_build.spl`. The catalog lists the Simple entrypoint, linker script, QEMU binary, freestanding C flags, assembly flags, and boot support sources for each OS target.

```bash
# Build all first-class SimpleOS QEMU targets
bin/simple run examples/09_embedded/simple_os/build.spl

# Build 32-bit x86 explicitly
bin/simple run examples/09_embedded/simple_os/build.spl -- --arch=x86_32
bin/simple run examples/09_embedded/simple_os/build.spl -- --arch=i686
```

The 32-bit x86 lane is `i686-simpleos`: C boot support is compiled with `--target=i686-unknown-none-elf -m32`, assembly boot support uses the same i686 freestanding target, QEMU runs with `qemu-system-i386`, and the SimpleOS runner defaults that lane to LLVM because Cranelift does not expose an i686 freestanding target here. Build the selected compiler binary with the Rust `llvm` feature and LLVM 18 available through `LLVM_SYS_180_PREFIX` or system discovery before using this lane.

---

## Bootstrap from Source

The Simple compiler is self-hosted. To build from scratch, a bootstrap process produces the first binary, which then compiles itself.

### Bootstrap Stages

```
Stage 1: Rust Seed Binary
  cargo build --profile bootstrap -p simple-driver
  -> src/compiler_rust/target/bootstrap/simple
  -> Rust bootstrap authority (bootstrap-only; never a production tool default)

Stage 2: Canonical pure-Simple bootstrap compiler (compiled by Rust seed)
  seed native-build --entry src/app/cli/bootstrap_main.spl
  -> build/bootstrap/stage2/<triple>/simple
  -> Backend: selected K1 host backend (`llvm` or `cranelift` per platform policy, not `llvm-lib` P-static plugin)

Stage 3 (Phase 3): Host-only self-hosted debug compiler (compiled by admitted Stage 2)
  stage2 native-build --entry src/app/cli/bootstrap_main.spl \
    --managed-build-phase=phase3 --profile=dev
  -> build/bootstrap/stage3/<triple>/simple
  -> Backend & closure: proven host K1 baseline (`SIMPLE_BACKEND_COMPOSITION=host-only` / K1 kernel or `backends_host_only` overlay; optional GPU/VHDL/Wasm backends excluded)

Stage 4 (Phase 4): Full CLI & provider distribution (compiled by verified pure-Simple stage)
  stage3 native-build --entry src/app/cli/main.spl \
    --managed-build-phase=phase4 --profile=prod|dev
  -> build/bootstrap/full/<triple>/simple (Release `prod` default; Diagnosis `dev` in isolated `-dev` namespace)
  -> Backend: selected K1 host core + explicitly built/admitted static or `simple_backend_plugin_v1` dynlib providers
```

### Managed Bootstrap Phases, Host-Only Closure, and Phase-4 Profiles

Managed bootstrap builds separate **phase**, **profile**, **backend composition/linkage**, and **host ABI vs emitted target** (see `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md`):

- **Phase 3 (`--managed-build-phase=phase3`):**
  - Strictly `dev`-only (`--profile=dev`, unstripped debug/diagnosis symbols; `--profile=prod` or `--release` is rejected with `TARGET-PROFILE-E-CONFLICT`).
  - Uses `--stop-after-stage3` on `scripts/bootstrap/bootstrap-from-scratch.sh` (delegated through `scripts/bootstrap/run-managed-from-admitted.shs`) to qualify the host self-hosted compiler (`G-P3-HOST`) without implying Phase-4 completion or release deployment.
  - Defaults to **host-only composition** (`SIMPLE_BACKEND_COMPOSITION=host-only` when `SIMPLE_BOOTSTRAP_STAGE3=1`, or `--source src/compositions/backends_host_only` / `src/compositions/kernel_llvm{,_cranelift}`), excluding optional GPU/VHDL/Wasm static backend closures while preserving explicit `--backend-plugin=PATH` dynamic provider qualification (`G-DYN-ONE`).
  - While Bug `#8504` native overlap qualification (`G-FILE`) remains open, `config/bootstrap.sdn` scopes `stage3_file_workers: 0` specifically to Stage 3 even though the general compiler default is per-file `src → obj` (`NATIVE_PER_FILE_PIPELINE_DEFAULT_V1 = "1"`).
- **Phase 4 (`--managed-build-phase=phase4`):**
  - Supports orthogonal `--profile=prod` (Release, default when `--profile` is omitted) and `--profile=dev` (Diagnosis unstripped full CLI, selectable via `PHASE4_PROFILE=dev` in `scripts/bootstrap/build-phase4-direct-product.shs` and `scripts/bootstrap/bootstrap-phase4-grouped.shs`).
  - `phase4` `dev` and `prod` use isolated cache, `ConfigVariantKeyV1`, and receipt namespaces (`focused_native_build_profile_cache_dir_v1`, `focused_native_build_profile_receipt_namespace_v1`) so Debug and Release builds never cross-contaminate.
  - Optional and mandatory `simple_backend_plugin_v1` dynlib providers record separate auditable statuses (`built`, `loaded`, `emitted`, `linked`, `executed`, `unavailable`, `not_run`); `--mode=dynload` SMF packaging alone is never treated as proof that a dynamic codegen provider was built or executed.

### Unified Cross-Platform Phase 3 & Phase 4 Build (`build-phase3-phase4.sh` & `.bat`)

All hosts (**Linux, macOS, FreeBSD, Windows (Git-Bash/MSYS2), and SimpleOS**) share one phased build script for Phase 3 and Phase 4 (see [phase3_phase4_shared_build.md](../tooling/phase3_phase4_shared_build.md) and [bootstrap_options.md](../tooling/bootstrap_options.md)):

1. **Shared Cross-Platform Script & Interactive Menu:**
   - `scripts/bootstrap/build-phase3-phase4.sh` opens an **interactive Phased Build Menu** when invoked interactively without `--phase=...` (or with `--menu`), and accepts non-interactive `--phase=p3a|p3|p4|all`.
   - On Windows, `scripts/bootstrap/build-phase3-phase4.bat` delegates to the same `.sh` script with 2 configs: **`mingw` is DEFAULT** (`--win-config=mingw`, `llvm-mingw` clang + `ld.lld`), and **`msvc` is optional** (`--win-config=msvc`, `clang-cl`).
   - Old standalone Phase 3/4 scripts (`p3-selfbuild-stage3.shs`, `p3-manual-link-stage3.shs`, `p3-smoke-stage3.shs`, `p3-targeted-stage2-build.shs`, `p3-entry-groups.shs`, etc.) are deprecated — invoking them directly pauses with migration instructions for `build-phase3-phase4.sh` (including phased/shard mode) and returns without building.
2. **Default Bootstrap Skips Phase 1 & Phase 2 Once Phase 3+ Exists:**
   - In `scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt>`, when a working native pure-Simple Phase 3+ host compiler already exists (`bin/release/<triple>/simple` or `bin/simple` without the Rust-seed banner), **default bootstrap skips Phase 1 (Cargo Rust seed) and Phase 2 (`seed -> stage2`)** and delegates directly to `scripts/bootstrap/build-phase3-phase4.sh` (`P3 -> P4`; `sh scripts/bootstrap/build-phase3-phase4.sh` is the direct interactive/CLI phased entrypoint for Stage 3 & Stage 4).
   - Pass `--from-seed` / `--cold-bootstrap` (or `--full-bootstrap` in CI) ONLY when intentionally rebuilding Phase 1 & Phase 2 from the Rust seed; pass `--skip-seed` to require an existing Phase 3+ compiler without seed fallback.
3. **Compile Mode (`shard` Default, `file` Optional) & `native_host_match` Unit Link:**
   - **`--compile-mode=shard` is DEFAULT** in `build-phase3-phase4.sh` (phase-based HIR/MIR shard build: `SIMPLE_FILE_WORKERS=0`, `SIMPLE_HIR_SHARDING=1`, `SIMPLE_MIR_SHARDING=1`); **`--compile-mode=file` is optional** (parallel per-file worker pool: `SIMPLE_FILE_WORKERS=1`).
   - **Platform & CPU Link Policy (`scripts/bootstrap/stage3-native-host-link-policy.{sdn,shs}`):** Enforces mandatory **`native_host_match` tag check** (`target (platform, cpu) == host (os, arch)`), minimizing `simple` to link **only** thin entry + `(platform, cpu)` static primitive archive (`libsimple-primitive-<platform>-<cpu>.a`) + dead-stripped primitive C core statically, while linking `lib/libsimple-{std,compiler-common,compiler,app}.dylib` (`.so`) dynamically.
   - **Phase 3 builds ONLY native host targets** — non-native backends (other CPUs, VHDL, GPU/CUDA/Vulkan, Wasm) are NOT built during Phase 3, **but if a `.dylib` already exists on disk, `simple` can load and use it** (`--backend-plugin <existing.dylib>`).
4. **Phase 4 Dual-Mode Build (`--xray` + Optimized Release):**
   - Phase 4 builds **both** the optimized production binary (`simple`: `--profile=prod --release --strip`) AND the XRay-instrumented debug binary (`simple-debug`: `--profile=dev --debug --no-strip --xray`), plus Stage 5 essentials (`simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`).
5. **Zero-Compile `--path-check` Alive Verification & Protected Script Guard:**
   - Every core bootstrap script carries a top-of-file `PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER` banner.
   - Run `sh scripts/check/fast-verify-bootstrap-scripts.shs` for a sub-second check of sealed `.sdn` SHA-256 digests, protected banners, syntax, and `check-bootstrap-path-matrix-all.shs` across Unix/Windows/SimpleOS using extensible `PATH_ACTION|...|status=ALIVE` superset records without running actual compilation.

#### 2026-11-29 Owner Target Architecture (Landed Baseline & Rollout Tiers)

**Landed baseline (`work/macos-spy-dynlib-unified-shs-ci-20261129`) & continuity rule:** `scripts/bootstrap/build-phase3-phase4.shs` (`#!/bin/sh`, `set -eu`, top-12 `PROTECTED BOOTSTRAP SCRIPT` banner), thin `.sh`/`.bat` forwarding wrappers sealed in `config/check/bootstrap_protected_scripts.sdn`, CI user-permission guard `scripts/check/check-protected-bootstrap-user-permission.shs` (`.github/workflows/{required-gates,bootstrap-scripts-contract}.yml` requiring `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`), and full macOS spy + `.dylib`. **Continuity:** any already-running bootstrap (e.g., active `mac_rc` Stage-4 build) finishes undisturbed first; Tier 1 changes apply when each platform begins its **next new bootstrap**.

1. **Unified `.shs` Cross-Platform Entrypoint (`scripts/bootstrap/build-phase3-phase4.shs`):**
   - Portable POSIX `#!/bin/sh` (`set -eu`) script across **Windows (`mingw` default / `msvc` optional, `x86_64` & `aarch64`), macOS (`arm64` & `x86_64`), Linux (`x86_64`, `aarch64`, `riscv64`, `gnu`/`musl`), BSD (`FreeBSD`, `OpenBSD`, `NetBSD`), and SimpleOS (`x86_64`, `aarch64`, `riscv64`)**; `--path-check --phase=all` emits `actions=17` (non-Darwin) / `actions=19` (Darwin).
2. **Phase 3 (`P3a -> P3b`) — `one-binary` Default + Spy-vs-Plain Debug (`G-P3-HOST-SPY`):**
   - `LINK_MODE` defaults to `one-binary` (`libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero optional `src/plugins` backends). Builds in **spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) on spy-capable hosts (`darwin-{aarch64,x86_64}`, `linux-{x86_64,aarch64}-gnu`, `windows-x86_64`), and **plain debug** (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`) on platforms without spy yet.
3. **Phase 4a (`P4a`, FIRST in Phase 4, blocks `P4b`, `G-P4A-DYN-SPY-SANITY`):**
   - Runs `cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity` with `--xray` when spy-capable else plain debug (`--profile=dev --debug --no-strip`); any mandatory failure blocks `P4b`.
4. **Phase 4b (`P4b`, SECOND in Phase 4, Gated on `P4a` PASS, `G-P4B-RELEASE-DYN`):**
   - Runs `cli-release` -> `dynlib-backends-release` -> Stage-5 essentials (`--profile=prod --release --strip`, zero `--xray`).
5. **Shipped macOS & Priority Tiers:**
   - **Shipped (macOS):** `DarwinLlvmFlagGuardCandidate`, `driver_xray_policy.spl` admission, `driver_xray_llvm_link.spl` + `driver_aot_native_output.spl` shared `.dylib` `--xray` linking, `xray_llvm_runtime_darwin.c` append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*`.
   - **Priority Tier 1 (next new bootstrap):** Linux `x86_64`/`aarch64` `gnu` `dynlib` + DSO spy; Windows `aarch64` `gnu` + `x86_64` `gnu` (plain debug on `windows-aarch64` until ARM64 spy); SimpleOS complete `P3 -> P4` using **SMF role-2 `dynload`** (`simpleos_smf_dynload.spl`, `loader_api.spl` `loader_dynopen_smf_library_bytes_for_arch`, `dynsmf_session.spl`, `dynsmf_component_bridge.spl`, `smf_enums.spl`) in plain debug until `bm_spy_emitter` lowering lands.
   - **Priority Tier 2 (deferred after Tier 1):** Linux `musl`, Windows `aarch64` `msvc`, BSD (`FreeBSD`/`OpenBSD`/`NetBSD`), `linux-riscv64` in plain debug (`--profile=dev --debug --no-strip`).
6. **Cross-References & SSpec Gates:**
   - Detail design: `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10)
   - Master plan: `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21)
   - System test plan: `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`
   - System specs: `test/03_system/app/compiler/feature/backend_host_static_dynlib_{common,linux,windows,macos,bsd,simpleos}_spec.spl`

After the fresh Stage 4 full CLI passes candidate admission, bootstrap runs
`scripts/check/check-bootstrap-essential-tools-smoke.shs` against that exact
absolute binary before continuing. The bounded gate calibrates the test runner
with green, red, and empty specs; calibrates focused lint with clean and
`STUB003` fixtures; and requires duplicate-check to distinguish a clean file
from one exact clone pair. Any wrong exit or missing marker stops bootstrap.
This is a post-bootstrap sanity gate, not a substitute for release `--whole`
tests or repository-wide lint and duplication policy.

Before Stage 2 is used to build Stage 3, and before Stage 3 is accepted, the
wrapper runs the shared bootstrap compiler sanity: exact bootstrap version,
fail-closed rejection of unsupported `run`, then strict native-build and
execution of the canonical `p2_add.spl` fixture. A failed sanity removes that
stage from consideration on Linux, macOS, Windows/POSIX-shell, and FreeBSD.

Windows frontend sanity uses the host-only
`scripts/bootstrap/run-process-group-bounded-log-windows.py` adapter through
the shared frontend capture facade. Native Windows Python is required for this
verification helper; it is not linked into Simple or required by its runtime.
The adapter assigns a suspended child to a kill-on-close Job Object before
resuming it, bounds the combined output stream, and publishes logs and receipts
to real files without replacing existing evidence. Native descendants remain
contained after their parent exits. Timeout and overflow terminate the job
immediately; the configured POSIX signal grace period does not delay that
Windows termination. Each receipt records the helper SHA-256 and the exact
Windows exit status alongside the portable shell status. The Linux descriptor
collector remains the Linux path; its `renameat2` syscall is not used on Windows.

Run `python test/01_unit/scripts/process_group_bounded_log_windows_test.py` on
Windows to verify native descendant cleanup, output bounds, status preservation,
publication collisions, assignment failure, and helper mutation. Evidence is
retained under `build/native_probe/stage2-sanity-windows/collector-regression-*`.

Phase 1 Cargo builds use the same native Windows collector through
`scripts/bootstrap/bootstrap-logged-process.shs`. It launches the absolute Cargo
binary with the existing `env -i` environment directly, without an MSYS
`env.exe` intermediary. The build log names a retained `.process.*` directory
whose receipt contains the native exit code, shell status, and helper/log/environment
hashes. An ordinary native exit 0 is required even when Cargo prints `Finished`.
Cargo capture has a two-hour deadline and a 64 MiB combined output limit; build
artifacts are unaffected by the stream limit. Other hosts retain their existing
Cargo launch route.

The `Rust Bootstrap Multiplatform` workflow runs this canonical stage path with
LLVM on Linux x86_64 and macOS AArch64, and with explicit Cranelift on macOS
x86_64 and Windows x86_64. It uploads Stage 2/Stage 3 pure-Simple artifacts,
never the Rust seed as the platform result.

The Linux Stage 3 artifact then runs
`scripts/check/check-llvm-simd-row-native-arch.shs`: native x86_64 plus QEMU
AArch64 and RISC-V exact-output execution, with target-specific SIMD/RVV
instruction checks. This is the hosted Engine2D native-row architecture gate;
it does not introduce a parallel WebIR, Draw IR, or rendering path.

Current implementation note: Stage 2/Stage 3 are fail-closed while
`bootstrap_main.spl` self-host lowering is still being repaired. When Stage 3
is unavailable, the wrapper reports incomplete pure-Simple evidence and exits
before producing a Stage 4 full CLI; it does not publish a seed fallback as a
self-hosted result.

As of 2026-08-14, do not infer Stage 3 admission from the historical LIM-010
duplicate-LLVM-constructor repair. The tracked `bootstrap/stage{1,2,3}` files
are byte-identical and the Stage 3 file has no canonical provenance receipt;
it also retains independently tracked tagged-value/list and direct-call-zero
crashes. See
`../../08_tracking/bug/stage3_native_build_segv_two_distinct_faults_tagged_value_seam_2026-08-11.md`
and
`../../08_tracking/bug/stage3_selfhost_segv_in_flat_ast_to_module_2026-08-09.md`.
A current PASS requires the exact candidate, manifest, sanity evidence, source
snapshot, command transcript, build log, and stable hashes emitted by the
canonical bootstrap transaction. A live process is pending evidence, not PASS.

### Standalone target builds (Office and similar products)

A target product is not a compiler rebuild. Reuse the last **admitted Phase 3
compiler** when it is suitable, and keep product outputs and incremental cache
outside `build/bootstrap/`. The target wrapper verifies the compiler's Phase 3
provenance before it invokes `native-build`; a stale, symlinked, seed, or
unreceipted binary fails closed. It never starts Stage 1, Stage 2, or Stage 3.

For Office, set the explicit compiler path and run the target-only wrapper:

```bash
SIMPLE_TARGET_PHASE3="$PWD/build/bootstrap/stage3/<triple>/simple" \
  sh scripts/check/build-office-standalone-target.shs
```

The default product output is
`build/standalone/office/<triple>/simple-office`, with a stable cache under
`build/standalone/cache/office/<triple>`. This produces a native product
artifact, not a Stage 4 deploy, SPipe runner, or release admission. When no
admitted Phase 3 receipt exists, record the compiler-admission blocker; do not
fall back to the Rust seed or launch a fresh bootstrap automatically.

| Surface | Classification | Current target-only status |
|---|---|---|
| `src/app/office` | Standalone product | Wired through `build-office-standalone-target.shs` |
| `src/app/devhub`, `src/app/play` | Separate applications | Need their own explicit target wrappers; do not use bootstrap by default |
| `src/app/cli`, `src/compiler`, `src/app/mcp`, `src/app/simple_lsp_mcp` | Compiler/toolchain-owned | Remain compiler/deploy lanes, not standalone-product wrappers |

### Quick Bootstrap

The canonical entrypoint in the current tree is the Rust driver command:

```bash
# Use the default seed compiler discovered by the driver
bin/simple build bootstrap

# Use an explicit seed and output directory
bin/simple build bootstrap --seed=src/compiler_rust/target/debug/simple --output=build/bootstrap
```

On Windows, pass the `.exe` seed path:

```powershell
.\src\compiler_rust\target\debug\simple.exe build bootstrap --seed=src\compiler_rust\target\debug\simple.exe --output=build\bootstrap
```

Windows stage outputs are executable paths (`simple_stage1.exe`,
`simple_stage2.exe`, `simple_stage3.exe`). The Rust-driver bootstrap lane
builds those stages with `native-build --strip --threads 1 --timeout 180` so the
verification step compares release-like binaries and avoids uncontrolled worker
fan-out during bootstrap.

On Windows, stripped native links normalize volatile PE metadata after the
hosted linker returns. The normalizer zeroes the COFF `TimeDateStamp` and PE
optional-header `CheckSum` fields so repeated stripped native-build and
bootstrap outputs can be compared by SHA256.

Use `scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt>`
for planner-admitted host bootstrap wrapper runs, or use
`sh scripts/bootstrap/build-phase3-phase4.sh` as the direct interactive/CLI
phased entrypoint for Stage 3 & Stage 4. When a working native pure-Simple
Phase 3+ host compiler already exists (`bin/release/<triple>/simple` or
`bin/simple` without the Rust-seed banner), normal runs skip Phase 1 (Cargo Rust
seed) and Phase 2 (`seed -> stage2`) and delegate directly to
`scripts/bootstrap/build-phase3-phase4.sh` (`P3 -> P4`). Pass `--from-seed` /
`--cold-bootstrap` (or `--full-bootstrap` in CI) only when intentionally
rebuilding Phase 1 & Phase 2 from the Rust seed; pass `--skip-seed` to require
an existing Phase 3+ compiler without seed fallback.

```bash
scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt>
scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt> --skip-seed
scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt> --from-seed
scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt> --mode=dynload
scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt> --mode=one-binary
scripts/bootstrap/bootstrap-from-scratch.sh --bootstrap-receipt=<receipt> --full-bootstrap
sh scripts/bootstrap/build-phase3-phase4.sh --menu
sh scripts/bootstrap/build-phase3-phase4.sh --phase=all --compile-mode=shard
sh scripts/check/fast-verify-bootstrap-scripts.shs
```

`dynload` is the default fast-iteration mode. It preserves compiler-owned
per-module cache entries and skips Stage 4. `--full-cli`, `--deploy`,
and `one-binary` request the monolithic native executable. `--full-bootstrap`
alone refreshes Rust inputs but keeps the dynload-only output boundary.

Bootstrap output uses `<arch>-<vendor>-<os>-<abi>` target triples:

```
build/bootstrap/stage2/<triple>/simple
build/bootstrap/stage3/<triple>/simple
build/bootstrap/full/<triple>/simple

# Examples:
#   x86_64-unknown-linux-gnu
#   aarch64-apple-darwin-macho
#   x86_64-pc-windows-msvc
```

### Bootstrap Flags

| Flag | Description |
|------|-------------|
| `--backend=X` | Override bootstrap backend (`auto` by default) |
| `--output=DIR` | Write stage outputs to a custom directory |
| `--seed=PATH` | Seed compiler binary. Use `.exe` on Windows. |

### Bootstrap Support Files

| Path | Purpose |
|------|---------|
| `src/compiler_rust/driver/src/cli/commands/misc_commands.rs` | Implements `simple build bootstrap` |
| `src/compiler_rust/native_all/` | Rust static archive used when the Simple compiler links hosted compiler/runtime symbols |
| `src/runtime/runtime_native.c` | C runtime lane used by native bootstrap builds |

---

## Building from Source (Prerequisites)

### Required Tools

- **Rust** 1.75+ (for Stage 1 seed) -- install from [rustup.rs](https://rustup.rs)
- **clang** 14+ (C11 support)
- **cmake** 3.20+
- **Git**

Platform-specific build tools:
- **Linux:** `build-essential` (Ubuntu/Debian) or `base-devel` (Arch)
- **macOS:** Xcode Command Line Tools (`xcode-select --install`)
- **Windows:** Visual Studio Build Tools

### Verify Tools

```bash
clang --version     # 14+
cmake --version     # 3.20+
rustc --version     # 1.75+
```

---

## Build Output

| Artifact | Path | Description |
|----------|------|-------------|
| Entry point | `bin/simple` | Symlink → `release/<triple>/simple` |
| Platform binary | `bin/release/<triple>/simple` | Self-sufficient compiler/interpreter |
| Build artifacts | `build/` | Intermediate files (safe to delete) |

The platform binary is fully self-sufficient. All compilation, interpretation, and test running happens in-process. The only external tool calls are to system compilers and linkers (`clang`, `gcc`, `mold`/`lld`/`ld`, `llc`). The `scripts/setup/setup.shs` script creates the `bin/simple` symlink pointing to the correct platform binary.

---

## Example Workflows

### Daily Development

```bash
bin/simple watch                # Auto-rebuild on changes
bin/simple test                 # Run tests in another terminal
```

### Before Commit

```bash
bin/simple task check           # Format + lint + test
```

### CI Pipeline

```bash
bin/simple task ci              # Full CI check
```

---

## See Also

- [CLI Reference](cli.md) -- command-line arguments and subcommands
- [Getting Started](getting_started.md) -- installation and first program
# Bootstrap diagnostic sweep

When a staged bootstrap stops at the first broken module, run the check-only
diagnostic mode to discover independent errors in one pass:

```sh
sh scripts/bootstrap/bootstrap-from-scratch.sh --diagnostic-sweep \
  --diagnostic-root=src/compiler --jobs=4
```

The mode invokes `check` in an isolated process for every selected `.spl` file,
continues after failures, groups captured output by source path, and exits `1`
when any check fails. Each path has a stable private directory below
`<output>/diagnostic-cache`, so incremental state survives later sweeps while
parallel workers never write the same cache. This is intentionally diagnostic
only: combining it with `--deploy`, `--release`, or `--full-cli` is rejected,
and the mode has no artifact admission or deployment path.

The shell mode is appropriate for short probes. For an inventory-to-end run,
use the compiled checker so the manifest and terminal rows survive interruption:

```sh
python3 scripts/check/compiled-check-tree.py \
  --checker=/absolute/path/to/simple-check \
  --root=src/compiler --root=src/app --root=src/lib \
  --output-dir=build/mini_builds/full-tree-check \
  --workers=4 --batch-size=64 --timeout=120
```

The runner freezes `manifest.tsv` and `run.json`, writes a terminal result for
each batch, and isolates members of failed or timed-out batches per file. Resume
only the same checker/manifest with `--resume`; do not treat the shell sweep's
temporary rows as durable inventory evidence.

Choose the recovery mode before starting:

- **Fail-fast** is the default for CI, release, and a hard blocker that prevents
  later compilation.
- **Inventory-to-end** is for many-error incidents. Freeze the source revision,
  compiler/runtime identities, target, roots, and deterministic manifest; let
  every selected task finish or time out before changing source.

For inventory-to-end runs, retain per-task state and expose manifest total,
completed, failed, remaining, throughput, and ETA. Group results by normalized
first real diagnostic after the sweep. Collapse duplicate/cascade failures,
record and claim each unique root-cause category in the bug database, and assign
categories—not individual files—to parallel agents. Agents use isolated caches
and non-overlapping owner files. Each category fix needs an exact reproducer and
adjacent/similar-situation tests.

Rerun only failed shards with their existing caches, then run the main bootstrap
once. If it produces a CLI, sanity-check it and exercise all supported feature
commands available on the host; feed new runtime failures back into the same
categories. A seed/check sweep never proves Stage 4: record the exact executable,
mode, host, target, and manifest for every claim. Stop after three verify/fix
cycles; remaining categories are reported, not hidden by an endless retry loop.

When per-file startup cost makes the manifest impractical, use bounded compiled
checker batches first. Preserve resume state and measured ETA if an even coarser
module/root manifest is required. Do not fall back to repeatedly fixing only the
first reported error.

## Post-bootstrap acceptance

After full Stage 4, the exact candidate runs
`test/03_system/check/post_bootstrap_stage4_acceptance_spec.spl` with its
absolute candidate and adjacent provenance paths. The checker is read-only and
confirms retained smoke before/after; never repeat an unchanged green smoke run.

## Seven-plan implementation diagnostics

The [parallel pure-Simple TDD report](../../03_plan/evidence/seven_plans/parallel_pure_simple_tdd_2026-09-29.md)
records bounded source changes and the exact remaining admission gates. Its
Phase 1 interpreter results are development diagnostics, not proof that the
deployed compiler supports all seven plans. In particular, a candidate SCV
identity map does not settle durable batches, and an explanation of a container
constructor does not prove typed MIR lowering.

Package-index compatibility publication clears prior producer/root/variant
markers when rejecting a graph. Provider admission reserves its metadata writer
before publishing a terminal state; consumers must observe the acquire-based
state API before reading the receipt. Link spill validation rejects overflowing
output extents. These changes still require admitted native/SPipe verification;
the report records the Windows CRT and WSL Stage 4 blockers.

The later builtin Array identity candidate is not merge-ready: expanded
execution checks fail and native/interpreter filter typing is inconsistent.
Its ordinary HIR codec is `spl-hircodec-v3`, canonical codec is
`spl-hircodec-canonical-v2`, and older cache identities are invalidated. See
[the item 3 evidence](../../03_plan/evidence/seven_plans/windows/item3_builtin_identity_2026-09-29.md)
before using this development branch; no optimizer/fusion capability is claimed.

## Native staging and terminal evidence

For the investigated Linux/WSL bootstrap path, see
[native staging and terminal evidence](../tooling/bootstrap_native_staging.md):
one-thread crash diagnosis, host-local CUDA configuration, cache-parent staging,
owned-child cleanup, final receipt publication and full-CLI qualification. These
are scoped workflow lessons, not new compiler defaults or completed build claims.

---

## Native Build Modes (`--profile=dev|debug|release`)

`simple native-build` exposes three public build presets via `--profile=dev|debug|release` (with `--mode=dynload|one-binary` reserved strictly for packaging):

| Preset | Purpose | Backend (default) | Optimization | Debug Info / Storage | Spy | LTO |
|---|---|---|---|---|---|---|
| `dev` | Fast edit, build, and test | `cranelift` (falls back to `llvm` until target qualifies) | `O2` (`standard`) | `line-tables` / `external` | `balanced` | `off` |
| `debug` | Reliable stepping and inspection | `llvm` | `O0` (`none`) | `full` / `external` | `full_functions` | `off` |
| `release` | Deployment binaries | `llvm` | `O3` (`aggressive`) | `none` (`--debug-info=full --debug-storage=external` optional) | `off` | `thin` |

Fine-grained flags remain independently configurable and follow strict precedence `preset -> simple.sdn profiles: -> target -> env (SIMPLE_LINKER) -> cli`:

- `--lto=off|thin|full`
- `--spy=off|balanced|full_functions`
- `--debug-info=none|line-tables|minimal|full`
- `--debug-storage=auto|embedded|external|split-dwarf|pdb`
- `--linker=auto|internal|lld|lld-link|mold|ld|native_prefer_mold`
- `--explain-profile` prints the effective resolution, provenance layer, and any fallback reason as SDN without running a build.
