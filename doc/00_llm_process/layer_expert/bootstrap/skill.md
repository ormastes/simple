# bootstrap Layer Expert

## Unified Cross-Platform Phase 3 / Phase 4 Build, Seed-Skip & Protected Scripts (2026-11-22)

See [`phase3_phase4_shared_build.md`](../../../07_guide/tooling/phase3_phase4_shared_build.md)
and [`bootstrap_options.md`](../../../07_guide/tooling/bootstrap_options.md):

1. **Shared Cross-Platform Phased Build (`scripts/bootstrap/build-phase3-phase4.sh` & `.bat`):**
   One shared script across **Linux, macOS, FreeBSD, Windows (Git-Bash/MSYS2), and SimpleOS**.
   Shows the **interactive Phased Build Menu** when invoked interactively without
   `--phase=...` (or with `--menu`), and accepts non-interactive `--phase=p3a|p3|p4|all`.
   Windows `scripts/bootstrap/build-phase3-phase4.bat` delegates to `.sh` with 2 configs:
   **`mingw` DEFAULT** (`--win-config=mingw`, `llvm-mingw` clang + `ld.lld`) and
   **`msvc` optional** (`--win-config=msvc`, `clang-cl`). Old standalone Phase 3/4 scripts
   (`p3-selfbuild-stage3.shs`, `p3-manual-link-stage3.shs`, `p3-smoke-stage3.shs`,
   `p3-targeted-stage2-build.shs`, `p3-entry-groups.shs`, etc.) are deprecated —
   direct invocation pauses with migration instructions for `build-phase3-phase4.sh`
   (including phased/shard mode) and returns without building.
2. **Default Bootstrap Skips Phase 1 & Phase 2 Once Phase 3+ Exists:**
   In `scripts/bootstrap/bootstrap-from-scratch.sh`, when a working native pure-Simple
   Phase 3+ host compiler already exists (`bin/release/<triple>/simple` or `bin/simple`
   without the Rust-seed banner), **default bootstrap skips Phase 1 (Cargo Rust seed)
   and Phase 2 (`seed -> stage2`)** and delegates directly to
   `scripts/bootstrap/build-phase3-phase4.sh` (`P3 -> P4`). Pass `--from-seed` /
   `--cold-bootstrap` (or `--full-bootstrap` in CI) ONLY when intentionally rebuilding
   Phase 1 & Phase 2 from the Rust seed; pass `--skip-seed` to require an existing
   Phase 3+ compiler without seed fallback.
3. **Compile Mode (`file -> obj` Mandatory Default; Phased/Shard Forbidden Without User Approval) & `native_host_match` Unit Link:**
   `--compile-mode=file` (`src -> obj`, `SIMPLE_FILE_WORKERS=1`) is **DEFAULT and mandatory**
   everywhere (pure-Simple AND Rust seed via `seed_phased_route_debug_gate`).
   Phased HIR/MIR/OBJ (`--build-mode=phased`, `--compile-mode=shard`, `SIMPLE_HIR_SHARDING=1`,
   `SIMPLE_MIR_SHARDING=1`, `SIMPLE_MIR_SHARD_COUNT`, or unguarded `SIMPLE_FILE_WORKERS=0`) is
   **debug-only and refused** unless explicitly approved by the user with
   `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`. Direct single-unit `cc1` compiles require all three
   set explicitly to `0` (`SIMPLE_FILE_WORKERS=0 SIMPLE_HIR_SHARDING=0 SIMPLE_MIR_SHARDING=0`).
   `scripts/bootstrap/stage3-native-host-link-policy.{sdn,shs}` enforces mandatory
   **`native_host_match` tag check** (`target (platform, cpu) == host (os, arch)`),
   minimizing `simple` to link **only** thin entry + `(platform, cpu)` static primitive
   archive (`libsimple-primitive-<platform>-<cpu>.a`) + dead-stripped primitive C core
   statically, while linking `lib/libsimple-{std,compiler-common,compiler,app}.dylib`
   (`.so`) dynamically. **Phase 3 builds ONLY native host targets** — non-native
   backends (other CPUs, VHDL, GPU/CUDA/Vulkan, Wasm) are NOT built during Phase 3,
   **but if a `.dylib` already exists on disk, `simple` can load and use it**
   (`--backend-plugin <existing.dylib>`).
4. **Phase 4 Dual-Mode Build (`--xray` + Optimized Release):**
   Phase 4 builds **both** the optimized production binary
   (`simple`: `--profile=prod --release --strip`) AND the XRay-instrumented debug binary
   (`simple-debug`: `--profile=dev --debug --no-strip --xray`), plus Stage 5 essentials
   (`simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`).
5. **Protected Script Guard & Zero-Compile `--path-check`:**
   Every core bootstrap script carries a top-of-file
   `PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER`
   banner. Run `sh scripts/check/fast-verify-bootstrap-scripts.shs` for a sub-second
   check of sealed `.sdn` SHA-256 digests, protected banners, syntax, and
   `check-bootstrap-path-matrix-all.shs` across Unix/Windows/SimpleOS using extensible
   `PATH_ACTION|...|status=ALIVE` superset records without running actual compilation.

### 2026-11-29 Owner Target Architecture (Landed Baseline & Rollout Tiers)

**Landed baseline (`work/macos-spy-dynlib-unified-shs-ci-20261129`) & continuity rule:** `scripts/bootstrap/build-phase3-phase4.shs` (`#!/bin/sh`, `set -eu`, top-12 `PROTECTED BOOTSTRAP SCRIPT` banner), thin `.sh`/`.bat` forwarding wrappers sealed in `config/check/bootstrap_protected_scripts.sdn`, CI user-permission guard `scripts/check/check-protected-bootstrap-user-permission.shs` (`.github/workflows/{required-gates,bootstrap-scripts-contract}.yml` requiring `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`), and full macOS spy + `.dylib`. **Continuity:** any already-running bootstrap (e.g., active `mac_rc` Stage-4 build) finishes undisturbed first; Tier 1 changes apply when each platform begins its **next new bootstrap**.

1. **Unified `.shs` Cross-Platform Entrypoint (`scripts/bootstrap/build-phase3-phase4.shs`):**
   - One portable POSIX `#!/bin/sh` (`set -eu`) `.shs` script across **Windows (`mingw` default / `msvc` optional, `x86_64` & `aarch64`), macOS (`arm64` & `x86_64`), Linux (`x86_64`, `aarch64`, `riscv64`, `gnu`/`musl`), BSD (`FreeBSD`, `OpenBSD`, `NetBSD`), and SimpleOS (`x86_64`, `aarch64`, `riscv64`)**; `--path-check --phase=all` emits `actions=17` (non-Darwin) / `actions=19` (Darwin).
2. **Phase 3 (`P3a -> P3b`) — `one-binary` Default + Spy-vs-Plain Debug (`G-P3-HOST-SPY`):**
   - `LINK_MODE` defaults to `one-binary` (`libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero optional `src/plugins` backends). Builds in **spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) on spy-capable hosts (`darwin-{aarch64,x86_64}`, `linux-{x86_64,aarch64}-gnu`, `windows-x86_64`), and **plain debug** (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`) on platforms without spy yet.
3. **Phase 4a (`P4a`, FIRST in Phase 4, blocks `P4b`, `G-P4A-DYN-SPY-SANITY`):**
   - Runs `cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity` with `--xray` when spy-capable else plain debug (`--profile=dev --debug --no-strip`); any mandatory failure blocks `P4b`.
4. **Phase 4b (`P4b`, SECOND in Phase 4, Gated on `P4a` PASS, `G-P4B-RELEASE-DYN`):**
   - Runs `cli-release` -> `dynlib-backends-release` -> Stage-5 essentials (`--profile=prod --release --strip`, zero `--xray`).
5. **Shipped macOS & Priority Tiers:**
   - **Shipped (macOS):** `DarwinLlvmFlagGuardCandidate`, `driver_xray_policy.spl` admission, `driver_xray_llvm_link.spl` + `driver_aot_native_output.spl` shared `.dylib` `--xray` linking, `xray_llvm_runtime_darwin.c` append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*`.
   - **Tier 1 (next new bootstrap):** (1) Linux `x86_64`/`aarch64` `gnu` `dynlib` plugins + `dl_iterate_phdr` DSO spy; (2) Windows `aarch64` `gnu` + `x86_64` `gnu` (plain debug on `windows-aarch64` until ARM64 spy); (3) SimpleOS complete `P3 -> P4` using **SMF role-2 `dynload`** (`simpleos_smf_dynload.spl`, `loader_api.spl` `loader_dynopen_smf_library_bytes_for_arch`, `dynsmf_session.spl`, `dynsmf_component_bridge.spl`, `smf_enums.spl`) in plain debug until `bm_spy_emitter` lowering lands.
   - **Tier 2 (deferred after Tier 1):** Linux `musl`, Windows `aarch64` `msvc`, BSD (`FreeBSD`/`OpenBSD`/`NetBSD`), `linux-riscv64` in plain debug (`--profile=dev --debug --no-strip`).
6. **Cross-References & SSpec Gates:**
   - Detail design: `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10)
   - Master plan: `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21)
   - System test plan: `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`
   - System specs: `test/03_system/app/compiler/feature/backend_host_static_dynlib_{common,linux,windows,macos,bsd,simpleos}_spec.spl`

## Host-config bootstrap settings (2026-11-22)

Host tuning (reserve, Stage 3 tree RSS cap, Stage 3 direct threads, Stage 3
file workers) is read from host config keys `mem_reserve_free_mib`,
`stage3_tree_rss_cap_kib`, `stage3_threads`, `stage3_file_workers`, and
(2026-11-23, W27/W32/W36) the Stage 2 matrix / Stage 3 shard keys
`frontend_cache` (on|off), `mir_sharding`, `mir_shard_count`,
`mir_shard_worker_kib`, and `sanity_build_timeout_seconds`
(`COMPILER_BUILD_TIMEOUT_SECONDS` for the sanity probes) (invalid = hard error; test
`scripts/bootstrap/tests/host-config-matrix-shard-knobs-test.shs`)
via `scripts/bootstrap/lib/host-bootstrap-settings.shs` and
`bootstrap-jobs.shs`; env vars still win, absent keys change nothing. Update
with `sh scripts/setup/update-host-config.shs --dry-run`. A user
`~/.config/simple/host.sdn` value shadows `config/host/<hostname>.sdn`.
Table + precedence: `doc/07_guide/tooling/bootstrap_options.md` § Host settings.

## Phase 1 whole-test callback evidence (2026-10-27)

For the configured Phase 1 whole-test callback, use
[`bootstrap_phase1_whole_tests.md`](../../../07_guide/tooling/bootstrap_phase1_whole_tests.md)
as the operator contract. Current callback candidate output is bounded human
text (`--format=text`); an earlier `--json` attempt failed before tests because
that option is retired. The callback remains diagnostic: two distinct public
SDN gates remain open, current providers do not implement the required
`ProcessObservationV4` process-group retirement contract, and aggregate output
is capped at 1 MiB. Do not bypass either guard or claim complete inventory
coverage from result counters. Retain per-file verdicts, dropped counts, all
three test categories, and discovered/excluded/aborted accounting; overall
coverage is NOT PROVEN absent independent reconciliation.

Observed 2026-10-27: five parser checks passed; parser review remains open.
Directory calibration failed before assertions because the old seed lacks
`rt_io_file_open_read` and the structured BDD guard rejects the fixture. A fresh seed route must use the reviewed
`--full-bootstrap --stop-after-seed` command and qualify the complete new
Phase 1 tuple before any build/test PASS claim. The 7200-second canonical
resource guard is this campaign's bound. The nested 20-GiB preflight applies to
the full-bootstrap refresh, not the standalone callback. Do not alter `HOME`
or reintroduce `SIMPLE_TEST_RUNNER_RUST`. Phase 2 starts after Phase 1 cleanup
under this campaign's already-recorded direction.

## Bootstrap failure collection

During diagnosis, a usable phase artifact plus minimum sanity permits the next diagnostic phase without waiting for formal admission or the full suite. Continue independent tool builds and test shards after errors; preserve lineage and strict promotion gates. Follow the
[shared collection policy](../../../07_guide/tooling/bootstrap_failure_collection.md) for terminal statuses, budgets,
cache preservation, and bug evidence. This is agent workflow guidance; it does
not change runner behavior.

## Role

Own layer-specific process knowledge for the 4-stage bootstrap pipeline (see
`doc/07_guide/compiler/build.md` § "Bootstrap Stages" for the authoritative
definition — this doc used to undercount it as "3-stage"):
`src/compiler/80.driver/driver_bootstrap.spl` orchestrates seed (Rust) → stage2
(Simple on Rust, `bootstrap_main.spl` entry) → stage3 (self-hosted Simple
binary — Stage-2's output recompiles itself, still the minimal
`bootstrap_main.spl` entry, NOT the full CLI) → stage4 (the verified Stage-3
binary compiles `main.spl`, producing the actual deployable full-CLI
`bin/simple` with every subcommand). "Self-hosted" (Stage 3) and "full CLI
usable" (Stage 4) are distinct milestones — a Stage-3-only binary answers
`compile`/`native-build` but has no `run`/`test`/`duplicate-check`, by design.
This layer also owns the JIT Cranelift backend stability track (stage2 uses
LLVM llc by default; JIT is opt-in via `SIMPLE_BOOTSTRAP_REAL_LLVM` env var).
Tracks redeploy gate (`scripts/check/cert/redeploy_gate/redeploy_gate.shs`), smoke-matrix
verification, and all bootstrap-blocking regressions.

Bootstrap ledger pushes use a shared Git hook directory across linked
worktrees. The installed hook is `scripts/hooks/pre-push-worktree-launcher`, a
stable launcher that resolves the active worktree before entering its tracked
must-check dispatcher. An absolute dispatcher symlink is invalid across
worktrees and must not be restored during bootstrap setup.

## Pipeline Links

### Windows harness owner contracts (2026-10-11)

Use the [Windows harness prerequisites](../../../07_guide/tooling/bootstrap_failure_collection.md#windows-bootstrap-harness-prerequisites)
when shell discovery or Cargo fixture setup fails before compiler execution.
The PATH fixture discovers Git Bash or accepts `--shell`; it must not assume a
Program Files installation or automatically select Windows ambient Bash.
Cargo environment tests must extract both `run_rust_authority_cargo` and
`run_rust_authority_command`, bind `PLATFORM_RUST_TRIPLE`, and assert the
forwarded target arguments. A fixture PASS qualifies these owner boundaries,
not bootstrap, self-hosting, or Phase4 admission.

SDK discovery also runs under the caller's strict shell options: a trailing
`Include/wdf` without `ucrt` must be skipped with no pipeline failure. Preserve
the explicit missing-SDK diagnostic and real tool failures. The focused
`scripts/check/check-windows-msvc-sdk-discovery.shs` covers both boundaries;
see the [SDK pipefail investigation](../../../08_tracking/bug/windows_msvc_sdk_discovery_pipefail_2026-10-11.md).

### Phase live checks (2026-09-08)

The full SIMD/bootstrap lane requires actual same-phase launches in addition to
source checks and suites. Use `scripts/check/check-bootstrap-phase-live.py` with
the producer's admitted compiler/tool manifest for MCP/LSP, SPipe plugin, Caret,
DevHub and independent GitHub/Jira/Confluence fixture reads. Keep missing phase
tools, provider identity routes, credentials and read scope as explicit blockers;
`auth status` configuration output never earns live access PASS. The controller
cannot create its own admission authority or promote fixture tests to live
evidence. See `doc/07_guide/tooling/bootstrap_phase_live_services.md` for exact argv
and receipt contracts.

Rust seed tool discovery is owned by the shell authority boundary. Normalize
native sysroot/CRLF output before POSIX path validation and bind actual `.exe`
files on Windows; retain strict policy/PATH checks. A successful focused
resolver probe does not admit the seed generation or prove Stage 4 readiness.

## Windows default lane: MinGW clang (2026-10-25)

**Default Windows build = llvm-mingw clang + ld.lld + compiler-rt/libunwind,
Rust `x86_64-pc-windows-gnullvm`. Do not reach for MSVC** unless the user asks
for `--msvc`. Setup and the full command are in
`doc/07_guide/infra/toolchain/windows_install_deploy_antivirus_2026-09-24.md`
§ "Default lane".

- Install: `sh scripts/setup/bootstrap-prereqs.shs install-llvm-mingw`, then
  `rustup set default-host x86_64-pc-windows-gnullvm` and install the pinned
  channel. The bootstrap runs Cargo under `env -i`, so `RUSTUP_TOOLCHAIN` is
  dropped; only rustup's `default_host_tuple` selects the host.
- Entry: `bash scripts/bootstrap/bootstrap-windows.sh --full-bootstrap
  --stop-after-stage2 --backend=cranelift`. Cranelift is needed unless a MinGW
  LLVM 23 prefix with `lib/libLLVM-23.dll.a` exists.
- What each failure means:
  - `unable to find library -lgcc_eh`: the rustup host is still windows-gnu.
  - `unable to find library -lunwind`: llvm-mingw is not installed.
  - `bootstrap-cache-error ... producer_sha256`: the seed changed, so rerun
    with `--invalidate-cache=stage2`.
  - `disk-space(8GiB<20)`: C: is full, so move `SIMPLE_USER_STORAGE_ROOT`,
    `TMPDIR`, `TMP` and `TEMP` to another drive.
- Never fix `-lgcc` by putting a GCC (scoop `mingw-winlibs`) on PATH.

## Windows MSVC host (opt-in `--msvc` lane): install, antivirus, traps (2026-09-24)

The guide is
`doc/07_guide/infra/toolchain/windows_install_deploy_antivirus_2026-09-24.md`.

- **Entry:** in Git Bash, run
  `. scripts/setup/windows-msvc-bootstrap-env.shs`, then
  `sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2`.
  A bare `--full-bootstrap` stops at the receipt gate. The env script pins
  VS `14.44.35207`, SDK `10.0.26100.0`, MSYS2 and LLVM 23.1.1 paths. Only
  `LLVM_SYS_231_PREFIX` can override them. Its header still names
  `bootstrap-windows.sh --msvc`, which is stale.
- **Fixes this path depends on:** #1457 (drive-letter `LLVM_CONFIG`
  canonicalization; without it the fingerprint aborts silently), #1459
  (inkwell 0.9 `.basic()`; without it the seed fails with E0599), #1461
  (`VCToolsInstallDir` export; without it preflight cannot find the Rust
  MSVC-target `link.exe`).
- **Clang-only:** `clang-cl` on Windows. `link.exe` survives only as the Rust
  MSVC-target linker.
- **Dev Drive first:** run `fsutil devdrv query <drive>` (needs admin). A
  trusted Dev Drive with no filter attached is not scanned at all, so
  exclusions for paths on it add nothing. D: on the reference host is such a
  volume. Build there, and exclude only what must live on a normal volume.
- **Diagnose with Defender's profiler:**
  `New-MpPerformanceRecording -RecordTo <etl outside checkout> -Seconds 30`,
  then `Get-MpPerformanceReport -Path <etl> -TopProcesses N -TopFiles N -TopExtensions N`
  (both need admin). Measured 2026-09-24:
  - `grep.exe` accounted for 27.3 s of 30 s of scan time over 2,847 `.spl`
    files in the C: checkout.
  - `git.exe` accounted for 2.5 s over `.idx` pack indexes.

  Recursive grep over sources on a normal volume is the dominant cost. The fix
  is a Dev Drive checkout. Never exclude the sources.
- **Defender:** `sh scripts/setup/windows-defender-exclusions.shs {list|add|remove}`
  excludes generated build output only, never the source tree. #1460 was the
  initial version. #1462 resolves the scope from
  `scripts/lib/storage-roots.shs`. It covers the whole `.simple/storage` and
  `<user storage>/cache/compiler`, and it adds the Stage 2/3 compilers as
  processes at their expected paths. A process exclusion covers the files the
  compiler opens (sources); a path exclusion does not.
- **Defender behaviour:** the script elevates only the Defender call, through
  one UAC prompt. Declining gives `FAIL — add not applied`. It verifies by
  reading `Get-MpPreference` back. The exclusions take effect immediately,
  with no reboot. It is per checkout, because paths come from the script's
  location. Re-run `add` after the first deploy.
- **Defender only:** nothing in the repo detects or configures third-party
  antivirus. ESET, Kaspersky, and Bitdefender GravityZone have CLIs, but each
  needs the owner or admin to enable something first, and ESET and Kaspersky
  import a whole config. V3, ALYac, Norton, and the others are GUI or console
  only. The third-party facts come from search extracts and are unverified.
  `root/SecurityCenter2` detection is not sufficient on its own. It listed
  only Defender on a host with `C:\Program Files\AhnLab\Safe Transaction`
  installed, so also check well-known install directories.
- **Traps:**
  - Never add files to a checkout, or write logs into it, while preflight is
    running. Preflight aborts with `source, Git state, configuration, seed,
    or checker changed during preflight`.
  - Do not run the bootstrap as Administrator.
  - The Stage 2 pre-exec refusal (`log was NEVER CREATED ... wrapper
    PRECONDITION refusal ... UNDIAGNOSABLE`, about 220 s) is **not
    Defender**. It reproduced with every stage compiler process-excluded, and
    again on the unfiltered Dev Drive. Its cause is still open.
- **End users:** an installer must never silently add antivirus exclusions.
  Code signing helps SmartScreen and false positives for downloads but does
  not exempt files from scanning.

## SimpleOS 32-bit cross-target boundary

The shared consumer contract is
`src/os/port/simpleos_32bit_bootstrap_contract.spl`. It keeps host Phase 1/2
lineage distinct from guest execution and permanently refuses to reinterpret
cross-built QEMU evidence as target-native compiler execution. Do not close
Todo 834-836 from source tests, a Rust seed, or synthetic serial markers.

- [verify skill](../../../../.claude/skills/verify.md)
- [impl skill](../../../../.claude/skills/impl.md)

## Layer Links

- Driver: [src/compiler/80.driver/driver_bootstrap.spl](../../../../src/compiler/80.driver/driver_bootstrap.spl)
- Gate: [redeploy_gate.shs](../../../../scripts/check/cert/redeploy_gate/redeploy_gate.shs)
  (smoke-matrix fixture verification before any forward push).
- Bootstrap stages plan:
  [doc/03_plan/compiler/bootstrap/redeploy_stage4_plan_2026-07-09.md](../../../../doc/03_plan/compiler/bootstrap/redeploy_stage4_plan_2026-07-09.md).
- Rust seed: `src/compiler_rust/compiler/src/pipeline/` (stage2 compiler only;
  after stage3 hand-off, seed not executed by default).
- Unit specs: `test/01_unit/compiler/80.driver/` (e.g. `driver_bootstrap_spec.spl`).

## Cranelift Bootstrap Path & LLVM Redeploy Status (2026-07-18)

### Stage-scoped development admission

Focused pure-Simple compiler/interpreter/loader work may use an explicitly
admitted Stage 2 or Stage 3 binary according to
`doc/07_guide/compiler/minimal_bootstrap_configuration_composition.md`. Record
its absolute path, hash, stage, provenance, and supported commands; isolate
output/cache and fail closed. Such evidence proves only the named stage and
command. It is not Stage 4, general SPipe/docgen/test, release, convergence,
DDC, or cross-host evidence, and it must never hide a Rust-seed fallback.

**Cranelift Path Working:** `sh scripts/bootstrap/bootstrap-from-scratch.sh --backend=cranelift` completes stages 2–3 reliably. Full-CLI requires `--full-bootstrap` to avoid driver stale-backfill rejection. See [doc/07_guide/compiler/build.md § Cranelift Bootstrap Path](../../../../doc/07_guide/compiler/build.md).

**LLVM Path Blocked:** Stage 2 link has 62 residual undefined symbols (method lowering gap). See [doc/08_tracking/bug/seed_stage2_llvm_method_symbol_lowering_2026-07-17.md](../../../../doc/08_tracking/bug/seed_stage2_llvm_method_symbol_lowering_2026-07-17.md).

**Stage-4 Caveat:** Hours-long spins observed when stage-3 was built by pre-fix seed. Root: InterpCall handicap in Cranelift (symbol lowering delay). See [doc/08_tracking/bug/s68_cranelift_interpcall_boxed_result_generic_return_gap_2026-07-18.md](../../../../doc/08_tracking/bug/s68_cranelift_interpcall_boxed_result_generic_return_gap_2026-07-18.md).

## WP-3.5 — lint-oracle staleness probe (2026-08-07)

`bin/simple lint` runs `bin/release/x86_64-unknown-linux-gnu/simple`, which is
proven to be a **Rust seed** build (prints the seed WARNING banner), not a
self-hosted binary. It contains `MEXH001` (present in
`src/compiler_rust/compiler/src/lint/types.rs`) but not `MEXH006` or
`W-MC-RES-001` (pure-Simple-only diagnostics in `src/compiler/90.tools/lint`
and `src/compiler/35.semantics/lint`) — those can never appear in a seed
binary regardless of how it's rebuilt; they require a genuine Stage-3
self-host.

Staleness probe: `scripts/check/check-lint-binary-staleness.shs` (grep-only,
no build; `--selftest` proves the PASS branch without a real redeploy).
Process doc:
[doc/07_guide/compiler/lint_binary_redeploy_process.md](../../../../doc/07_guide/compiler/lint_binary_redeploy_process.md).

The historical lane chose T3 because the changed source was under
`src/compiler`; that path-based rule is obsolete. Current work must use
[minimal-bootstrap feature development](../../../07_guide/compiler/minimal_bootstrap_configuration_composition.md)
and escalate only from compatibility evidence or an explicit release/trust
target. The attempted full
`--full-bootstrap --deploy` run reached Stage 3 and SIGSEGV'd during
`phase=monomorphize` / MIR lowering (exit 139, ~394s wall, 10.7 GB peak RSS,
no diagnostic). See
[doc/08_tracking/bug/t3_full_bootstrap_stage3_unresolved_type_byteorder_cache_validator_2026-08-06.md](../../../../doc/08_tracking/bug/t3_full_bootstrap_stage3_unresolved_type_byteorder_cache_validator_2026-08-06.md).
This blocks every Wave-2 WP's ability to observe its own lint-based fix
through the deployed binary, not just WP-3.5.

## Redeploy #79 Status (2026-07-10)

**Wall:** short-circuit `and`/`or` undef dominance (#135, not yet fixed).

**Fixed (landed):**
- **RuntimeDict never grew — THE stage-4 in-process wall (2026-07-11):** compiled-code
  dicts were fixed-capacity (slots inline, `rt_dict_set` → `false` on full, bool
  ignored by compiled code) so the 9th insert into any `{}` silently dropped —
  `SymbolTable.scopes` lost scope 9+ → nil-receiver trap = deployed binary's instant
  `native-build` crash, `check` exit-3, and the reason test/check still delegate.
  Fix: [src/compiler_rust/runtime/src/value/dict.rs](../../../../src/compiler_rust/runtime/src/value/dict.rs)
  (separate slot alloc + ×2 growth at 3/4 load). Reaches `bin/simple` only after
  seed/runtime rebuild + stage-4 redeploy. Companion fix: Cranelift adapter mapped
  `Host` → x86-64 (Linux ELF objects on arm64 macs);
  [cranelift_codegen_adapter.spl](../../../../src/compiler/70.backend/backend/cranelift_codegen_adapter.spl)
  now resolves via `host_arch()`. Debug chain:
  [stage4_compiled_dict_no_growth_2026-07-11.md](../../../../doc/08_tracking/bug/stage4_compiled_dict_no_growth_2026-07-11.md).
- **#131 dup-SSA phi allocation** (var_reassign_ssa.spl): alloca slot reuse
  across distinct SSA values caused phi duplication under Cranelift. Fix:
  [src/compiler/60.mir_opt/mir_opt/var_reassign_ssa.spl](../../../../src/compiler/60.mir_opt/mir_opt/var_reassign_ssa.spl)
  (verify alloca freshness per SSA root).
- **#133 nil-arg-types guarded** (core_codegen.spl): LLVM type-check now guards
  all nil call arguments with `valid_llvm_type()` before marshalling to Cranelift.
  [src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl](../../../../src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl).

**2026-07-11 evening follow-up (redeploy #79 root-cause & perf hardening):**
- **check hang wall:** check worker spawned as the `bin/simple` SYMLINK → argv0-based
  seed-sibling lookup in `_cli_driver_binary()` fails → no delegation → in-process frontend
  grind on full check app + compiler imports → parser gap #2 at mailbox.spl:525 → 300s kill.
  Fix: `resolve_worker_binary()` in
  [src/app/cli/check_entry.spl](../../../../src/app/cli/check_entry.spl) (spawn real
  `bin/release/<triple>/simple`; 300s+ → 2.9s). Debug: [stage4_compiled_dict_no_growth_2026-07-11.md](../../../../doc/08_tracking/bug/stage4_compiled_dict_no_growth_2026-07-11.md) § evening follow-up.
- **print-loss wall ROOT-CAUSED:** seed's bootstrap-MIR/LLVM lane lowers `[text].join(sep)`
  to a SILENT NULL constant (no runtime call emitted, no error) — CLI print builtin joins its
  args, so all in-process prints die; `rt_print_str` (core_string.spl) silently no-ops on the
  degenerate (0x1,0) pair → exit-0 loss. Literals/concat fine; interpolation `"{n}"` prints
  literal braces in the same lane ([bootstrap_mir_interpolation_literal_braces_2026-07-11.md](../../../../doc/08_tracking/bug/bootstrap_mir_interpolation_literal_braces_2026-07-11.md)). Fix pattern = commit `b48d79b8c6`
  (route method through rt_* runtime call).
- **self-hosted parser gaps:** dedent-continuation CLOSED (lexer rule G27,
  [self_hosted_parser_dedent_continuation_2026-07-11.md](../../../../doc/08_tracking/bug/self_hosted_parser_dedent_continuation_2026-07-11.md));
  block-lambda-as-call-arg OPEN ([mailbox.spl:525](../../../../src/app/interpreter/async_runtime/mailbox.spl#L525)).
- **parser hot-path getenv hoist:** per-token `rt_env_get` calls in `par_line_set`/`par_col_set`
  cached to lazy process-lifetime flag (`par_env_save_enabled()`); 5 sites in
  [src/compiler/10.frontend/core/parser.spl](../../../../src/compiler/10.frontend/core/parser.spl).

**Prior fixes (redeploy #79 init):**
- **#128 HIR block tail-drop** (HirBlock.has): expressions weren't recognizing
  tail-drops in single-expr blocks.
- **#130 arg-wipe in seed stage2**: bootstrap_main arg handling.

## Redeploy #79 Operator Notes (2026-07-11)

**Parse-Error Gate False-Positives:** The phase-2 parse-error gate
(`par_had_error` check) is structurally correct but false-positives on
speculative/fragment re-lex errors. Bootstrap gate may spuriously fail during
stage2 diagnosis. Workaround: diff the actual Hir output to confirm semantic
correctness; known bug, fix in flight.

**Driver Import Pattern:** `use lazy` dynload for the compiler driver was
never implemented. `bootstrap_main.spl` now imports `compiler.driver.driver`
directly. Any driver initialization changes must verify this direct import
path still resolves.

**Native-Build Closure Discovery Limitation:** The recursive closure tracer
follows plain `use` imports but does NOT traverse `export use` shims. Only
direct imports trigger cascading collection. If re-exporting driver or
lowering modules, closure must be assembled manually or closure-tracer
extended to handle shims.

**Runtime Library Path:** `SIMPLE_RUNTIME_PATH` env var MUST be set to the
seed target directory for hosted native-build linking. The `--runtime-path`
CLI flag alone does not set the env var. Host-side wrappers must explicitly
pass both: `SIMPLE_RUNTIME_PATH="path/to/seed/target" bin/simple native-build`.
Hosted link will backfill `rt_*` externs from `libsimple_native_all.a` only if
the env var points to the correct seed target.

## Gotchas

1. **JIT path is opt-in:** seed stage2 defaults to LLVM llc (via
   `SIMPLE_BOOTSTRAP=1` without `SIMPLE_BOOTSTRAP_REAL_LLVM`). Cranelift gate
   tests are manual. Do not force JIT as default without smoke-matrix sign-off.
2. **Redeploy gate enforces smoke matrix:** any forward push must pass
   `scripts/check/cert/redeploy_gate/redeploy_gate.shs` (compiler lint/fmt/check + bootstrap
   stage2/stage3 round-trip + test subset). Gate failures are hard stops.
3. **stage2 binary is ephemeral:** only used during bootstrap. After stage3
   succeeds, discard it — no production reliance on stage2 artifacts.
4. **Seed sub-pattern semantics leak into Stage 2 logic (fixed 2026-11-12):**
   the seed used to bind a bare unit variant inside a tuple/array/payload
   sub-pattern (`case (Bool, Bool):`) as a catch-all, so every seed-compiled
   Stage 2 answered `hir_types_equal` true for unrelated types. A Stage 2 vs
   Stage 3 behaviour split in pure-Simple logic can be a SEED lowering bug —
   probe the same source with the seed `run` (JIT, same HIR lowering) and a
   no-`main` copy (tree-walk interpreter). Record:
   `doc/08_tracking/bug/seed_tuple_pattern_bare_fieldless_variant_binds_hir_types_equal_true_2026-11-12.md`.

## Multi-Error Recovery Strategy

Bootstrap recovery has two explicit modes. Use **fail-fast** for normal
CI/release gates or a hard blocker that prevents later diagnostics. Use
**inventory-to-end** when failures appear one at a time, many bugs are likely,
or the task asks for the broadest possible error inventory.

In inventory-to-end mode, freeze the source/compiler/runtime identities and a
deterministic task manifest, then run the whole requested scope with isolated
per-task processes, cache directories, and timeouts. Continue after errors and
persist total/completed/failed/remaining counts plus logs. Do not begin edits
until the manifest reaches its end. If per-file startup makes that impractical,
retain the resumable manifest and switch to coarser module/root tasks that still
cover the complete scope; never repeatedly restart from item zero.

The preferred runner is `scripts/check/compiled-check-tree.py` with a compiled
`src/app/check/main.spl`, bounded batches, and durable `manifest.tsv`, `run.json`,
batch, and isolated-file results. Use `--resume` only when the checker and
manifest identities match. The legacy shell diagnostic sweep is for short
probes; its temporary terminal rows are not resumable inventory evidence.

After the sweep, normalize the first real diagnostic, collapse cascades and
duplicates, and claim each unique category in the bug database. Assign one
root-cause category per agent, not one symptom or file per agent. Agents use
separate caches and must not edit the same compiler/runtime owner. Fix all
affected instances through the smallest shared owner, add an exact reproducer
and similar-situation tests, rerun only failed shards, then run one authoritative
main build. A diagnostic seed/check pass is not Stage-4 authority: every result
must name the executable, mode, target, host, and manifest.

Convergence requires the scoped inventory to be complete, every category fixed
or explicitly recorded as blocked/platform-unavailable, failed shards green,
and the requested CLI plus sanity gates green. Apply the repository's three-cycle
cap and do not rerun already-green criteria.

## Session update 2026-07-18

**Release-mode interpreter stack-overflow guard now default-ON:** interpreter 
detects stack exhaust and returns an error instead of crashing, improving 
robustness in production builds.

**fs_helpers file_exists self-shadow recursion fixed:** file_exists no longer 
calls itself recursively, resolving stack issues in filesystem operations.

**NEW OPEN BUG — implicit-self field assignment (doc/08_tracking/bug/interp_implicit_self_field_assignment_silent_noop_2026-07-17.md):** 
in `me` methods, field assignments without explicit `self.` prefix silently 
no-op, while the lint recommends the implicit form. This is a semantic error 
that needs investigation.

**Canonical redeploy path:** `scripts/bootstrap/bootstrap-from-scratch.sh --backend=cranelift` 
(LLVM feature absent in cargo seed; Cranelift is the canonical JIT target for self-hosted stage3).
See `doc/03_plan/compiler/bootstrap/redeploy_stage4_plan_2026-07-09.md` for blocker tracking.

**f-string interpolation contract (fix 2026-07-17):** unescaped `"` inside `{...}` 
toggles nested string literal; unmatched `{` containment via newline guard for non-triple f-strings 
(parser/src/lexer/strings.rs, regression ca58e1f reverted).

**Stage-3 blocker FIXED 2026-08-01 — `true_*`/`false_*` call args (doc/08_tracking/bug/parser_true_false_prefix_call_arg_2026-08-01.md):**
`parse_call_arg_raw` read any call argument whose identifier started with `true_`
or `false_` as a *suffixed bool literal*, the rest of the name being a type
suffix. The Rust seed has no such production. Loud mode: `f(true_target.id)` and
`f(true_count + 1)` fail to parse (this is what killed Stage 3 on
`vulkan_backend.spl:1109`). Silent mode: `f(true_value)` parses but becomes
`true` with type suffix `value` → `unresolved type: value`, a likely contributor
to the 3,350 `unresolved type` errors previously blamed entirely on match-arm
scoping. Production removed, not narrowed — narrowing leaves the silent path.

**Gotcha — reproduce stage-3 parse failures WITHOUT a 21-minute bootstrap.** The
stage2 binary from any prior run (`build/bootstrap/stage2/<triple>/simple`) is a
standalone compiler; drive it with `native-build` on a scratch `.spl`. The bug
above went from "whole-tree parse-state defect, unreproducible in isolation" to a
9-line standalone repro this way.

**Gotcha — `bin/simple` is NOT the Rust seed.** It reports `simple-bootstrap
1.0.0-beta` and carries pure-Simple frontend bugs. The real seed oracle is
`src/compiler_rust/target/bootstrap/simple` (prints a "bootstrap seed only"
warning banner). Use it, not `bin/simple`, when asking "what is the correct
behaviour?" during bootstrap work.

## 2026-08-06 Stage 3 blocker family — several fixed, one still OPEN

### Cached render carrier handoff (2026-08-14)

Follow `doc/07_guide/ui/rendering/cached_render_entry_closure.md`. A purported
non-seed artifact under `release/` returns `missing command` for direct source
execution and exit 0/no output for native-build, while current source owns
fail-closed output checks. This is a blocker and possible stale/miscompiled
dispatcher, not proof of root cause or deployed Stage 4 lineage. Require exact
candidate, essential-smoke, provenance, deploy, and rollback receipts before
the render carrier build. Bug:
`doc/08_tracking/bug/self_hosted_cli_native_build_silent_no_artifact_2026-08-14.md`.

A dense sequence of Stage-3 self-host blockers were root-caused and fixed this
session (chronological, each superseding the previous hypothesis where noted):

- Non-termination (not a crash): `find_reexport_source` needed memoization
  (`548f2d3b1f6`, writeup `80eeb22ee7f`).
- Stack overflow: removed a `SymbolTable` scope guard that recursed unboundedly
  (`030ff43e330`) — **this fix is what re-opened the ud2 crash below**, see
  that entry for the current unresolved state.
- Dead `Effect`/`EffectSet` re-exports broke Stage 3 self-host (`35c8086a06b`).
- Missing `ByteOrder` import + an `Effect` facade collision (`9bb8727cbc3`) —
  **this is the currently-cited KNOWN BLOCKER for `bin/simple` provenance**
  (`t3_full_bootstrap_stage3_unresolved_type_byteorder_cache_validator_2026-08-06.md`).
  Do not re-open or contradict this status; it is genuine and still tracked.
- SIGSEGV: an untyped local made a vtable-bearing class read fields at the
  wrong offset — this was a field-offset RELRO write bug, not a MIR-lowering
  crash as first suspected (`9078535133c` → fixed `92d059e5ce7`).
- LLVM triple corruption: a one-slot field-offset shift, not an "empty arch"
  as first suspected (`dc8186a0e71`; the seed-mechanism hypothesis in an
  earlier doc was explicitly retracted, `057a15f09c7`).
- C runtime objects were dropped from the Stage 3 link line; put back
  (`52be0cdbc23`, corrected record `e1c7e10fafe`).
- `try_lower_bitfield_construct` SIGSEGV from a stale scope-chain lookup —
  guarded (`1ea6599e8fb`, in `switch_operators_calls.spl`).
- Generic native-build SIGSEGV confirmed to be seed-vs-selfhosted-scoped, not
  uname/target-detection-specific (`1d17d3cc657`).

**Still OPEN as of this session's last check:** `SymbolTable.lookup` ud2
nil-receiver crash. First diagnosed `789639d54f7`, then **the root cause was
corrected** — it's a binary-provenance mismatch (comparing a disassembled
binary that was NOT built from this repo's WC), not a codegen bug
(`e099de44b8f`). After correcting the WC to match `origin/main`, the
underlying scope-tracking bug is confirmed real and still open: fixing it with
an `rt_dict_contains` guard causes a *worse* failure (stack overflow, the same
bug `030ff43e330` fixed by removing a guard) — so neither "guard" nor
"no guard" is currently correct. Full detail and next-step options:
`doc/08_tracking/bug/stage3_symboltable_lookup_ud2_field_access_nil_receiver_2026-08-06.md`.
**Do not assume this is fixed** — check that doc's status before building on
top of Stage 3 self-host claims.

## Downstream feature experts depending on this layer (2026-08-06)

- [feature_expert/simpleos_toolchain_selfhost](../../feature_expert/simpleos_toolchain_selfhost/skill.md)
  — the SimpleOS clang+Simple migration. It depends on **exactly the seed-vs-
  self-hosted distinction this layer owns**: because the deployed self-hosted
  `bin/release/simple` SEGVs on `native-build` (**D1**,
  `deployed_selfhost_env_set_miscompile_segv_2026-07-14.md`), its
  `bin/release/x86_64-unknown-simpleos/simple` payload was built by
  `src/compiler_rust/target/bootstrap/simple` as a route-around. That makes the
  payload **staging evidence, never self-hosted evidence** — a redeploy landing
  here is what upgrades it. Related layer:
  [llvm_toolchain_port](../llvm_toolchain_port/skill.md).

## 2026-08-08 Stage 2 restored; Stage 3 monomorphize SIGSEGV still open

**Stage 2 was down, now fixed (`e7df6e01`):** an incomplete
`Mailbox`→`PriorityMailbox` rename (`a019ba19aa6`) left two defects: it
resurrected a dead `__init__.spl` "Re-exported from mailbox.spl" block that a
prior commit (`983058c5ff39`) had deleted, and left
`actor_scheduler.spl` with 3 stale `Mailbox` references (import, field type,
constructor call) to a type that no longer existed. Stage 2 died with `llvm
global load referenced undeclared symbol 'Mailbox'`. Fixed by renaming the 3
references and dropping the resurrected re-export block (verified: fresh
worktree, `build_stage2.sh` → exit 0, 794 compiled, 0 failed, linked ELF
125109 KB). Trap for future renames: **the frontend does not reject
undeclared field/type references at the point of use** — this class of defect
only surfaces downstream as an HIR-consumer/LLVM-global error, not a
parse/type error at the rename site. See
`doc/08_tracking/bug/stage2_mailbox_priorimailbox_rename_incomplete_blocks_build_2026-08-08.md`
and `doc/08_tracking/bug/actor_scheduler_mailbox_new_unresolvable_after_rename_2026-08-08.md`.

**Stage 3 `phase=monomorphize` SIGSEGV on `method=len` is a separate, still-OPEN
blocker** (diagnosis in flight as of this writing; no dedicated bug doc filed
yet under `doc/08_tracking/bug/` — do not assume one exists, and do not
conflate this with the WP-3.5 byteorder/cache-validator blocker documented
above, which is a different crash signature at the same phase). Anyone
resuming Stage 3 self-host work should re-check for a doc under
`stage3_monomorphize` or `method_len` naming before starting a fresh
diagnosis, since the fix may have landed since this note was written.

## Lint cost + binary provenance, measured 2026-08-09

Confirms and quantifies the WP-3.5 staleness note above. `bin/simple` →
`bin/release/x86_64-unknown-linux-gnu/simple` **is a Rust seed**; probe it
positively, since size and banner both lie:

```bash
bin/simple --version 2>&1 | head -2
# WARNING: this Rust-built Simple binary is a bootstrap seed only; ...
```

The staged pure-Simple binaries `bootstrap/stage{1,2,3}/simple` (3.4 MB,
identical) expose only `compile` and `native-build` — `stage3 lint` is
`unknown command`, exit 1 (fails closed). So **no pure-Simple binary can lint
today**, and `simple test` GREEN cannot prove anything self-hosted.

**The symlink target changes under you.** Three distinct release binaries in
one session: 29,573,408 B (Aug 8 12:14) → 58,940,120 B (Aug 9 04:30) →
29,577,536 B (Aug 9 04:50). Fixed lint startup moved 11.70s → 42.97s across
one of those swaps. Record `stat -c '%s %y' "$(readlink -f bin/simple)"` with
every timing, or the number is not reproducible.

**Lint cost model** (the circulating "4.4s/run" is stale; RSS ~350 MB still
matches): `≈ 11.7s startup + ~3.3–4.0s per function declaration`, superlinear
in declaration count (~n^1.25), driven by declaration count not bytes. A
120-line file costs ~119s. **Batching is worse** (2 files >600s vs 119s for
1). Phase split via `lint` vs `fmt --check` vs a 24-byte file: startup 10%,
parse 20%, **lint rules 70%**.

Fast path: `sh scripts/check/lint-cached.shs <files>` — 152.00s cold → 0.03s
warm, clean verdicts only. Note it invalidates on every rebuild, so in a busy
shared WC the payoff window is minutes. Full numbers, safety proofs, and
profiler dead ends (perf paranoid=4; gdb ptrace_scope=1 returns zero stacks
while exiting 0): `doc/07_guide/tooling/build_fast_path.md`.

## Update Rule

After any bootstrap, JIT stability, or redeploy-gate change, refresh this skill
with new wall status, fixed issue links, and concrete gotchas.

Template: `.spipe/spipe/doc/00_llm_process/template/layer_skill.md`

## Phase snapshots + resource policy (2026-08-17)

**Phase-snapshot convention** — `build/phase_snapshots/README.md`. Immutable,
lineage-named per-phase binaries: `phase1_<t1>/`, `phase1_<t1>_phase2_<t2>/`,
`..._phase3_<t3>/`, each holding `simple` (+ `.a` if needed). A snapshot is
copied ONCE at phase completion and never overwritten; phase N+1 (and every
side-lane task) runs against an explicit snapshot path — never `bin/simple`,
never the in-place stage output, both of which get replaced mid-flight. A
mid-bootstrap fix landing = a NEW generation (new t1); in-flight phase2/3
tasks keep their old lineage until done. The bootstrap script has its own
sibling mechanism: `src/compiler_rust/target/bootstrap.generations`
(`scripts/bootstrap/bootstrap-from-scratch.sh:1067`).

**Resource policy during bootstrap** — the phase compiler build OWNS
CPU/memory. Test/tool lanes run beside it `nice`d, capped at <=2 concurrent
test processes. earlyoom kills `simple` first under pressure: a 3.1 GB test
worker was killed at 9.97% free memory this session — an OOM-killed lane looks
like a crash, so check `dmesg`/earlyoom logs before debugging the binary.

**Parallel find-and-fix fleet** — sweep per-DIRECTORY under `timeout`,
dropping to per-FILE on a crash, so one crashing file never stops the sweep.
Land fixes in the SOURCE tree: later stages compile them in for free. Land via
scoped plumbing commits (only your paths) through all 7 pre-push guards
(`.claude/rules/vcs.md`). Fixes cross-linked from this round: seed sqlite
emulation (`208f11786f8`: DELETE WHERE fail-closed, real BEGIN/ROLLBACK
snapshots, UNIQUE), argv publish for delegated subcommands (`bdafd9d5b5a`,
`rt_set_args_vec`), `rt_file_atomic_write` in the Rust staticlib
(`src/compiler_rust/native_all/src/lib.rs:1155`).

## Snapshot-tree bootstrap gotchas (2026-08-17, later same day)

- **A frozen rsync tree must include vendored `gen/` dirs AND a `.git`.** A
  blanket `--exclude 'gen/'` stripped `src/compiler_rust/vendor/typenum/src/gen`
  and broke offline cargo (vendored checksums no longer match). And the stage
  engine binds Stage-3 identity to git HEAD/dirty state, so a snapshot tree
  without `.git` fails there too. Snapshot = full tree minus build outputs only.
- **planner-admission-v2 gate is unconditionally fail-closed** — it currently
  blocks ALL bootstraps; see
  `doc/08_tracking/bug/bootstrap_admission_v2_fail_closed_blocks_all_bootstraps_2026-08-17.md`.
  Last known-working script version: `b1ff6537ed8` ("feat: add admitted Stage4
  resume checkpoint").
- **Incremental profile clamps `selfhost_jobs` to 2**
  (`scripts/bootstrap/bootstrap-from-scratch.sh:815-819`). On a big box patch
  to 16 (fallback 8 when free memory < 40 GB) — the clamp is tuned for small
  machines.
- **Phase-generation rule:** if two phase-1 generations land before phase 2
  starts, phase 2 uses the NEWEST. Phases never stop at the first failure when
  forward progress is possible — collect ALL problems through phase 4, then
  fix in one pass.

**Standing test rule:** every bug fix ships (1) a spec reproducing the exact
defect and (2) a generalization spec probing similar problems nearby, both
cited in the bug doc. A fix without its reproducing spec is not done.

## Build-lane doctrine + pipeline bugs (2026-08-17, third round)

- **Exactly ONE compile-build owner at a time.** Two concurrent stage-2 builds
  nearly triggered earlyoom. Deconfliction: the SCRIPT-DRIVEN run survives;
  any ad-hoc/manual build yields and waits or pins to a snapshot.
- **Phase builds never wait for verification.** Sanity/tool-harness checks
  always run in a parallel `nice`d lane beside the phase build, never inline.
- **Phase 2 completed via dynload** — the phase-4 relink therefore needs
  `--full-cli` / `--mode=one-binary`; a dynload-shaped phase-2 output is not
  the one-binary artifact.
- **Pipeline bugs observed this session** (no bug docs filed yet — file on
  next touch): (1) stage-2 exits 1 SILENTLY with a 0-byte log under the
  transcribed sandbox env; (2) a phantom `stage2-capability.log` reference in
  the pipeline; (3) native-build has no keep-going flag — first error aborts
  the whole build, forcing the per-directory/per-file sweep workaround above.
- **Canonical phase-2-found compiler bug:** the LintDiag LLVM codegen defect —
  a real miscompile surfaced only by building the compiler with the phase
  binary. Treat phase 2 as a compiler-bug detector, not just a build step.
- **Stale-base clobber pattern (3 incidents tonight):** an agent editing on a
  stale base and landing verbatim reverts other sessions' fixes. Rules:
  commit SCOPED immediately after editing (Edit-tool changes are not
  auto-snapshotted), and the push lane must graft PER-FILE diffs onto current
  origin — never land a whole file verbatim. See `.claude/rules/vcs.md`
  (anti-revert protocol) for the general form.
## Per-phase run-to-end loop (2026-08-17)

Doctrine for every bootstrap generation, per phase:

1. **Run the phase to the end.** Never stop at the first error where the
   tooling can keep going — collect a FULL error census for the phase. One
   error per run is the slowest possible way to learn what is broken.
2. **Snapshot the phase binary immutably** the moment it lands, with lineage
   naming (phase + generation + source sha), so later timing/verification
   claims name an artifact that cannot be swapped underneath them. The
   symlink `bin/simple` is replaced by other sessions mid-session — a
   snapshot is the only stable referent.
3. **Verify completely, in a parallel niced lane**: attempt ALL tool builds
   even when some fail (another full census, not a first-failure abort), plus
   the test suites run with that exact snapshot.
4. **Start the next phase on the NEWEST available binary.** If a rebuild is
   in flight, wait for it rather than starting on a stale one.
5. Repeat the whole cycle per generation.

**Memory priority.** The phase compiler build owns CPU and memory; test lanes
throttle to 1 concurrent process when free RAM is low. Measured 2026-08-17
(session-measured, unfiled): earlyoom killed `jobs=8` stage workers while ~14
test lanes ran, forcing the build down to `jobs=2`. Verification lanes are
subordinate to the build, never co-equal.

**Silent-green hazard (HIGH).** `bin/simple test <spec>` has been measured
emitting ~1897 warning lines, ZERO pass/fail lines, and exit 0 —
`doc/08_tracking/bug/test_runner_emits_no_result_summary_silent_exit0_2026-08-17.md`.
Never accept exit 0 as proof of pass in a phase verification lane: require an
explicit results/count line, otherwise mark the lane INCONCLUSIVE and confirm
with a direct `bin/simple run` repro.

## Per-lane private build caches (2026-08-17)

Concurrent bootstrap lanes (phase-1 seed, phase-2 stage, phase-3 self-host,
phase-4 full CLI, census, tool builds) may run DIFFERENT compiler binaries over
the SAME source tree. Both engines' native-build cache scope keys now carry a
**lane** axis on top of the compiler identity they already had:
`SIMPLE_CACHE_SCOPE=<name>`, or `--cache-scope <name>` on the Rust
native-build / native-all CLIs. Unset ⇒ `default` (previous behaviour).

Entries are partitioned by a scope-derived DIRECTORY, so a cross-scope lookup
cannot name an out-of-scope entry — the miss is structural, not a hash compare.
Each cache dir records its owner in a `.cache_scope` marker; check ownership
without running a compiler via `scripts/check/check-cache-scope-ownership.shs
<cache-dir> <lane>` (PASS/FAIL/ERROR, `--selftest`). `bootstrap-from-scratch.sh`
gives each stage `build/bootstrap/native_cache/<lane>/` and refuses fail-closed
to build against another lane's cache; `resume-stage3-from-admitted.sh` fences
its stage2/stage3 dirs the same way.

- Design: `doc/05_design/compiler/incremental_build/per_lane_private_caches.md`
- Rust: `src/compiler_rust/compiler/src/pipeline/native_project/mod.rs`
  (`cache_lane`, `cache_scope_segment`, `cache_dir`, `object_cache_key`)
- Pure Simple: `src/compiler/80.driver/driver_build/incremental.spl`
  (`native_build_cache_lane`, `native_build_cache_scope_key`)
- Specs: `test/01_unit/compiler/cache/per_lane_cache_scope{,_prevention}_spec.spl`
- NOT changed: dependency-aware partial rebuild (`interface_digest_of`,
  `simple.sdn` traversal, `SmfManifest` load-verification remain uncalled).

---

## 2026-08-21 — snapshot pinning, PARTIAL fail-closed, threads

**What landed** (`src/compiler_rust/driver/src/cli/commands/misc_commands.rs`):
- Bootstrap input **snapshot pinning** — stages read a pinned snapshot instead of the live
  working tree (`bootstrap/.input-snapshot/`), so a parallel session's edit can no longer race
  a determinism comparison.
- `PARTIAL` outcomes are now **fail-closed** — a partial stage result is an error, not a pass.
- Threaded stage execution.
- Seed fixes shipped alongside: builtin-name shadowing, interpreter unwrap, vulkan externs,
  owned-process runtime restore.

**Gates:**
- `sh scripts/check/check-seed-builds-push.shs` → `PASS — <n> file(s) checked, seed bin + test
  targets compile cleanly at <sha> (seed content <digest> recorded green; ...)`.
- `sh scripts/check/check-c-runtime-compiles-push.shs` → after the owned-process runtime restore:
  `FAIL — 1 file(s) failed to compile: src/runtime/test/rt_browser_renderer_namespace_selfcheck.c
  (107 compiled clean, 2 skipped ...)` (was `FAIL — 5 file(s) failed to compile ... (103 compiled clean)`).
- `sh scripts/check/check-stage-binaries-runnable.shs` → still ADVISORY/RED: all four tracked
  stage binaries SEGV on `compile` and `native-build`.

**Bugs filed 2026-08-21:**
- `doc/08_tracking/bug/bootstrap_determinism_check_races_live_working_tree_2026-08-21.md` (the reason for snapshot pinning)
- `doc/08_tracking/bug/owned_process_runtime_lost_in_tree_wipe_restore_2026-08-21.md`
- `doc/08_tracking/bug/module_fn_shadowed_by_builtin_name_2026-08-21.md` — `Results: 4 total, 4 passed, 0 failed`
- `doc/08_tracking/bug/seed_helper_return_type_mistyped_as_tuple_2026-08-21.md`
- Still open and blocking self-host parity: `stage3_native_build_and_compile_segv_on_hello_world_2026-08-18.md`

**Depending feature expert:** `feature_expert/compiler_hardening/skill.md` (Phase 7 parity).

## 2026-08-21 — streaming parse repaired; named/glob HIR routing pending

A receipt-bound Stage 3 completed all 954 streaming surface parses after
`reset_all_pools()` changed from retained-backing `clear()` to whole-owner
replacement. The parser SEGV family is resolved by that run.

The first HIR diagnostic was then `unresolved type:
FrontendAsmTargetSpec`. That spelling came from an attempted alias workaround
for an earlier `ambiguous explicit callable dependency AsmTargetSpec` error.
The correct rule is explicit named import precedence over overlapping glob
routes, while conflicts among two named routes or two glob routes remain
errors. The source types retain their authored `AsmTargetSpec`,
`AsmConstraintKind`, and `AsmLocation` names. See
`doc/08_tracking/bug/stage3_callable_dependency_named_glob_precedence_2026-08-21.md`.

Do not diagnose later `Span`, `Type`, `ProcessResult`, or directory-symbol
messages as independent first causes until a fresh run proves the initial ASM
dependency is gone. Resume with a new Stage-2 admission and receipt-bound
Stage-3/4 run; never substitute the seed or bypass must-check.

## Must-check ledger handoff

The bootstrap owner is the only producer of must-check ledger PASS state.
It retains commit-ready logs under
`doc/08_tracking/check/evidence/<source-fingerprint>/`, refuses fingerprinted
input drift from `HEAD`, and records external TODO receipts only through
`--record-gate-pass <id> --evidence <repo-relative-committed-receipt>`. The
push consumer validates evidence blobs from the exact pushed revision.
Schema v3 requires a named owner on every row, actionable unblock text for
TODO/blocked rows, and `unblock_condition=none` for PASS. A bootstrap wrapper
must not publish a phase PASS until its exact receipt has been validated and
hashed; the bounded push consumer only verifies that retained state.

## 2026-09-06 — the shared checkout cannot bootstrap; operator gotchas

**Stage 2 admits only against content that does not move under it.** In the
shared working copy a peer editing anything under `src/**` mid-run makes Stage 2
refuse:

```
error: refused incomplete Stage 2 admission provenance
```

emitted at `scripts/bootstrap/bootstrap-from-scratch.sh:2703` and again at
`:2724` (the post-publication re-snapshot), each setting `stage2_status=4`. The
admission compares a `bootstrap_stage3_source_snapshot` taken before and after
the stage; any drift invalidates the private copy, which is deliberate — it
prevents a stop-after-stage2 false admission.

## macOS current-source Stage2 handoff (2026-09-08)

The current Apple Silicon lane reduced LLVM failed files from 374 to one.
`cache_gateway_v1.spl` still loses the slot for generic/imported
`CacheGatewayV1.virtual_source_store`; no Stage4 candidate exists and the July
deployment must remain untouched. The exact resume condition and capped-cycle
history are in `doc/03_plan/compiler/bootstrap/stage4_macos_deploy_2026-07-25.md`.

**Use a private worktree pinned to a commit.** `scripts/bootstrap/bootstrap-in-snapshot.shs`
exists exactly for this: it materialises COMMITTED content into
`git worktree add --detach` and runs the bootstrap there. Its header records
three failures in 70 minutes on 2026-09-05, each with a different error string
and each looking like a defect in the thing it named (`found TripleLt` from
transient conflict markers; `parent-stage2-sanity-candidate-mismatch` from the
Stage-2 binary being rewritten mid-hash; the provenance refusal above from two
files appearing under `src/compiler/10.frontend/`). Record:
[bootstrap_reads_transiently_broken_shared_working_copy_2026-09-05.md](../../../08_tracking/bug/bootstrap_reads_transiently_broken_shared_working_copy_2026-09-05.md)
and
[bootstrap_stage2_admission_refused_by_concurrent_source_edits_2026-09-05.md](../../../08_tracking/bug/bootstrap_stage2_admission_refused_by_concurrent_source_edits_2026-09-05.md).
Note the semantic: uncommitted edits are NOT built. Commit first.

### Three operator gotchas measured the same day

- **Never symlink `src/compiler_rust/target`.** The seed-input content hash walks
  those paths; a symlink defeats it and the run dies at
  `error: failed to fingerprint Rust seed inputs`
  (`bootstrap-from-scratch.sh:1766`, from `seed_inputs_hash pre` at `:1765`).
  The message names no path, so it reads as a corrupt tree. Point
  `CARGO_TARGET_DIR` at the fast disk instead of relinking the tree.
- **Always capture the bootstrap's own stdout to a file.** The per-phase logs do
  NOT carry the failure reason — the reason (the two errors above, among others)
  is printed on the driver's stderr/stdout only. A run whose console output was
  lost has to be repeated.
- **Do not trust `bootstrap-progress.log` as a liveness oracle.** Measured on
  this darwin host, the watcher reported
  `alive-no-progress cpu_pct=0.0 tree_processes=0` while the build was compiling
  at full tilt. `scripts/bootstrap/bootstrap-progress-watch.shs:27-31` documents
  `alive-no-progress` as REPORTED, never acted on (the watcher kills nothing),
  and `scripts/check/check-bootstrap-progress-watch.shs:235-238` has a selftest
  asserting a busy tree is NOT reported that way — so this is a host-specific
  false stall (process-tree enumeration and CPU sampling differ on macOS), not
  the documented behaviour. Root cause NOT established here; treat a
  zero-process, zero-CPU sample on darwin as "unknown", never as "dead", and
  confirm with `ps`/log growth before killing anything. Related:
  [bootstrap_progress_monitor_reports_live_run_as_dead_2026-09-03.md](../../../08_tracking/bug/bootstrap_progress_monitor_reports_live_run_as_dead_2026-09-03.md).

## Seed-vs-self-hosted PARSER divergence is a real Stage-3 blocker class (2026-09-06)

Stage 3 failed in **parse**, not in HIR/MIR/codegen — an unusual shape for this
layer, and the first place to look when the Stage-3 log's first error is a
`[parser_error]` rather than a segfault or an unresolved name:

```
[parser_error] path src/compiler/driver/driver_source_pipeline_parsing.spl
line 309:16: expected :, got -> '->'
```

Stage 3 is compiled BY Stage 2, so a Stage-3 parse error is a statement about
**Stage 2's parser** (i.e. about `src/compiler/10.frontend/`), never about the
file it names. The Rust seed parsed the same file fine, which is exactly the
signal: any construct the seed accepts and the self-hosted frontend does not
will surface here the moment someone writes it into `src/`.

Diagnosis without a bootstrap. `bin/simple` is the Rust seed and does not read
`src/compiler/10.frontend/` at all, but the self-hosted parser can still be run
in-process under it:

```simple:skip
use compiler.frontend.flat_ast_bridge.{parse_and_build_module}
use compiler.frontend.core.parser.{parser_has_errors, parser_get_errors}
val module = parse_and_build_module(source_text, "probe.spl")
```

Seconds per file instead of a multi-hour bootstrap, and it takes a whole real
source file, so "does Stage 2 accept `src/compiler/**/foo.spl`?" is answerable
directly. Same pattern as `test/01_unit/compiler/frontend/layer_decl_parse_spec.spl`.

Trap found while fixing this one: a new separator token in
`parse_match_arms_common` is only HALF the work. `token_requires_rhs()`
(`core/tokens.spl`) makes a trailing `->` suppress the following
Newline/Indent so a return type may wrap onto the next line, so a block-bodied
arm silently kept only its FIRST statement and handed the second to the arm
loop as the next pattern — parsing "cleanly" and wrong. The parser must hand
the lexer `lex_mark_current_token_as_generic_close()` before advancing past a
token that looks like a binary operator but opens a block. Record:
[stage3_selfhost_parser_rejects_arrow_match_arms_2026-09-06.md](../../../08_tracking/bug/stage3_selfhost_parser_rejects_arrow_match_arms_2026-09-06.md).

## Stage-2 candidate SIGILL family + phase-1 script traps (2026-09-26/27)

Three distinct SIGILLs in the Stage-2 candidate, all "mid-parse", all
invisible under `simple run`, each with a record and a landed fix:

| symptom | root cause | fix / record |
|---|---|---|
| `ud2` on the first bare `return` executed | seed cranelift lowered bare `return` in an inferred-`ANY` fn to the fail-fast trap | seed `body.rs` returns tagged nil `3` — [backend](../backend/skill.md) § 2026-09-26 |
| OOB on `lex_env_save_enabled[0]` | module-level array empty because `__module_init_*` never ran for this consumer | `lex_env_save_on()` guard — [compiler_driver](../compiler_driver/skill.md) § 2026-09-26 |
| stack overflow under `env`/`host_os` | `host_os -> shell_output("uname -s") -> _io_runtime_process_run_raw -> host_os` | the primitive branches on compiled-in `platform_name()` (`rt_platform_name`, no spawn): [io_runtime.spl](../../../../src/lib/nogc_sync_mut/io_runtime.spl) :37-46, `e52371ff594`; record [stage2_candidate_env_get_infinite_recursion_sigill_2026-09-26](../../../08_tracking/bug/stage2_candidate_env_get_infinite_recursion_sigill_2026-09-26.md) |

Rule: a candidate SIGILL that "never reproduces under `simple run`" is evidence
about the SEED's codegen or about module-init ordering, not about the file the
backtrace names.

Phase-1 entrypoint traps (`1b66acd7379`, `6870c4a6039`):
- `run-phase1-local.shs` exec'd `bootstrap-windows.sh` (a `#!/usr/bin/env bash`
  script with `set -o pipefail`) via `sh` — fatal where `/bin/sh` is dash
  (`set: Illegal option -o pipefail`, exit 2 before any step). It is
  `exec bash ...` now; Git Bash hid this because there `sh` IS bash.
- `bootstrap-windows.sh` exported `SIMPLE_WINDOWS_MATERIALIZED_LINKS_RECEIPT`
  unconditionally. On Linux the materializer is a no-op that writes no
  receipt, and `bootstrap_stage3_git_state` treats a non-empty value as "a
  receipt exists" and chased the absent file — surfacing only as "could not
  bind preflight source and git state" after every Rust stage had built
  green. The export is now guarded by `[ -f "$materialized_receipt" ]`.
- `check-bootstrap-preflight.shs` `capture_bindings` returned a bare `1` from
  five steps; each now names the failing step on stderr
  (`preflight bind: <step> failed`).

**`VAR=` in POSIX shell sets EMPTY, not unset** (`dced8d0dd80`; 4 scripts:
`cert/redeploy_gate/candidate_frontend_admission.shs`,
`check-phase2-low-memory-source-reclaim.shs`,
`check-rocm-engine2d-font-readback.shs`, `check-seed-native-build-invariant.shs`).
`SIMPLE_EXECUTION_MODE=` was meant as "use the default", but
`src/compiler_rust/driver/src/exec_core.rs` ~:223 takes the JIT default only
on `Err(_)` (var UNSET); `Ok("")` goes to `parse_str_checked`, which rejects
the empty spelling and hard-exits 2. Use `env -u SIMPLE_EXECUTION_MODE ...` or
a scoped `unset`. The same rule applies to every fail-closed selector variable.

## Restricted native prefix evidence (2026-10-11)

Restricted native prefix evidence must bind the original `build.env` digest,
workspace, compiler digest, backend and frozen runtime-capsule receipt digest.
`NativeAdapterEvidence.pm` checks those identities before accepting prior green
evidence. The legacy one-file adapter requires its matching original build
receipt; older prefix results without bindings are not upgraded retrospectively.
This remains local evidence integrity, not signed provenance, whole-bootstrap
qualification or formal proof. See `doc/07_guide/tooling/native_incremental_adapter.md`.

## Host config feeds the job ceiling (2026-10-09)

`bootstrap_build_jobs_resolve` ceiling: explicit arg > `SIMPLE_BOOTSTRAP_MAX_BUILD_JOBS`
> host config `max_build_jobs` > 16; the memory clamp budget likewise reads
`worker_mem_mib` (default 3300). Values come from `host-env.shs --get` in a
child shell, so nothing new is exported into the `SIMPLE_*` native-build
environment fingerprint. See `doc/00_llm_process/feature_expert/host_config/skill.md`.

- 2026-10-25: Stage 3 runs from a frozen admitted Stage 2 (source fixes need a Stage 2 rebuild); #4498 closure-struct prescan, #4499 inner `/src/` naming, Windows `mswsock` link (#4430). Per-file src to obj is now the default; opt out with `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`. Knobs and cache protocol: `doc/07_guide/tooling/bootstrap_options.md`.
- 2026-10-25 (later): Per-file src to obj is the DEFAULT (#4525 compiler, #4542 guide, scripts PR 2026-10-25): each module lowers to its own `aot-<hash>.o` in the per-module object cache under `SIMPLE_NATIVE_BUILD_CACHE_DIR`, codegen fans out over `SIMPLE_NATIVE_BUILD_THREADS` (scripts: host.sdn `max_build_jobs`), then all objects link into one binary. Stage 3 scripts pass `SIMPLE_BOOTSTRAP=` empty so the bootstrap_fixed shortcut is not forced; `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` opts back into the whole-program lane (hashed into the Stage 3 args). First-object proof: 9-module closure, 9 objects, first at 160 s, last at 174 s, binary runs.

- Default build mode (user policy 2026-11-04): unset `SIMPLE_FILE_WORKERS` resolves to `NATIVE_PER_FILE_PIPELINE_DEFAULT_V1 = "1"` (`native_file_worker_v1.spl`): file-based src → obj, one process per file (parse → HIR → MIR → obj), then link. Supersedes the 2026-10-26 opt-in. Opt-outs are per invocation only: `SIMPLE_FILE_WORKERS=0` (two-pass shard route), `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` (whole-program route), `SIMPLE_MIR_SHARDING=0`. Never flip a shared default (config, script-global env, constant) to suit one build; pass the option at the call site with a why-comment. Gap: per-package library archives are not yet the default link input. Runtime proof pending a stage3 binary: `sh scripts/check/check-per-file-overlap-receipt.shs <receipt dir>`. See `doc/07_guide/tooling/bootstrap_options.md` § Default build mode.
- 2026-12-27 update (supersedes the 2026-11-22 reconciliation): for Phase 3/4 bootstrap scripts (`scripts/bootstrap/build-phase3-phase4.sh`, `config/bootstrap.sdn` `stage3_file_workers: 1`), **`--compile-mode=file` (`src -> obj`, `SIMPLE_FILE_WORKERS=1`) is the mandatory DEFAULT everywhere (pure-Simple AND Rust seed via `seed_phased_route_debug_gate`)**; phased HIR/MIR/OBJ (`--compile-mode=shard`, `--build-mode=phased`, `SIMPLE_HIR_SHARDING=1`, `SIMPLE_MIR_SHARDING=1`, `SIMPLE_MIR_SHARD_COUNT`, or unguarded `SIMPLE_FILE_WORKERS=0`) is **forbidden unless explicitly approved by the user** with `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`. Old standalone `p3-*.shs` scripts (`p3-selfbuild-stage3.shs`, `p3-manual-link-stage3.shs`, `p3-smoke-stage3.shs`, `p3-targeted-stage2-build.shs`, `p3-entry-groups.shs`) are deprecated migration stubs delegating to `build-phase3-phase4.sh`.

## BuildRunner collection identity (2026-10-29)

Transport collection checks task name, attempt, host and immutable task digest
before output handling, even for failures with no outputs. Later manager
admission does not replace this boundary. See
[collection guide](../../../07_guide/tooling/buildrunner_collection_identity.md).

The native BuildRunner Hello fixture selects one-binary mode and versions its
cache identity. Preserve Darwin SDKROOT/deployment target before manager launch;
compiler exit zero, direct Hello and production worker admission are distinct
gates. See the BuildRunner stage-trace guide's native Hello prerequisites.

A source type annotation can preserve a frozen producer's imported optional
class owner without removing its methods. The BuildRunner session probe
requires a real state mutation and native42 result; keep compiler-inference
status open until the unannotated source works with a rebuilt producer.

### Linux native archiver preflight (2026-10-29)

Canonical bootstrap now checks the strict native owner's working LLVM archiver
before pure-stage source compilation on Linux. Seed-only preparation is separate;
GNU ar or AR overrides do not satisfy this check. Candidate ordering and broken
executable refusal are covered by `preflight-authority-milestone-test.shs`.
This is availability evidence, not tool-byte authority or Stage2 admission.
See [failure evidence](../../../08_tracking/bug/bootstrap_linux_archiver_late_failure_2026_10_29.md)
and [native staging](../../../07_guide/tooling/bootstrap_native_staging.md).

### Sanity memory reserve preservation (2026-10-30)

The canonical sanity scrub preserves an explicitly configured positive canonical
i64 `SIMPLE_BUILD_MEMORY_RESERVE_BYTES`; absence retains the compiler default
(min(24 GiB, installed RAM / 2); 24 GiB when the total is unknown),
and malformed values refuse before candidate execution. This does not change
hard memory enforcement or admit a previously rejected compiler. See
[reserve scrub evidence](../../../08_tracking/bug/bootstrap_sanity_memory_reserve_scrub_2026_10_30.md).

## Phase 3 HIR `unresolved name: cpu_count_checked` (2026-11-22)

integ25 Stage 2 -> Stage 3 (go-to-end) failed HIR on
`compiler.backend.runtime_c_compile_pool_v1`: the name was imported through the
`std.io_runtime` facade, which does not export it. Fixed import-only in #10770;
`scripts/check/check-io-runtime-facade-imports.shs` (#10777) now catches the
class statically. Details: [lib](../lib/skill.md) § "`std.io_runtime` facade
imports" and
`doc/08_tracking/bug/io_runtime_facade_unexported_import_hir_unresolved_2026-11-22.md`.

## Seed LLVM mangler: text builtin methods vs closure-wide free functions (2026-11-28)

- `s.byte_len()` on a text reaches `mangle.rs` as `MethodCallStatic`
  `str.byte_len`. The text-UFCS arm of `resolve_method_call_static` bound it to
  the lone free `byte_len` in the closure-wide suffix index, imported or not;
  `is_text_builtin_method_call` now keeps `byte_len` / `char_count` method calls
  out of every closure-wide arm. Free calls (`MirInst::Call`) still bind
  closure-wide by design (split-part facades have no use/import entry).
- Reproduce on `--backend llvm` only: Cranelift and the JIT do not run
  `mangle.rs`. A seed without `--features llvm` cannot show this class at all.
- Cranelift has its own half in `codegen/instr/closures_structs.rs`: a bare
  (untyped-receiver) `byte_len` / `char_count` takes the text builtin unless
  the calling module defines or imports one.
- The script lane (`simple main.spl`) is one flattened unit with no use map;
  scope there comes from the flattener's owner tags and import markers
  (`Lowerer::flatten_free_fn_out_of_scope`), applied in HIR method lowering.
- "In the use map" is wider than "named in a `use`": `collect_use_imports`
  also inserts bare names with several project candidates that the imported
  module owns (not `byte_len` / `char_count` since 2026-11-28).
- A copied seed binary stops linking Cranelift probes once the worktree it was
  built from is deleted (`refusing to weak-stub core enum runtime symbols`);
  measure baselines before removing the worktree.
- A small reproducer needs the Rust handler and a runtime archive:
  `SIMPLE_NATIVE_BUILD_RUST=1 <seed> native-build --source src --entry
  src/main.spl --backend llvm --runtime-path <dir with libsimple_runtime.a>`.
- Bug: `doc/08_tracking/bug/seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28.md`.

## Seed E1003 on a lambda whose result holds an array literal (2026-12-10)

The seed types `[]` as `[i32; 0]` and `["a"]` as `[text; 1]`. The fn-value
argument check (todo 1123, `check_fn_value_call_args` in
`src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`) compared a lambda's
inferred signature with the declared one structurally, so
`\task, cache: (rc, [], "")` passed to `fn(..) -> (i64, [text], text)` was
E1003 and Stage 2 stopped at `src/app/cli/native_build_worker_entry.spl`. The
message printed both sides as `fn(_, _) -> _`; release now names the differing
position (`fn_signature_difference`) and typed the one call site in source
(`019ccca39d5`). A lambda closure's array-literal result is accepted against
the declared unsized array (`literal_result_fits`: result position, closures
only, one direction, and only for a body with no explicit `return`, since a
lambda's type is its tail type alone); the closure local is bound to the
declared signature. Not fixed, filed as their own `seed_*_2026-12-10` rows: a
named function with no annotated result returning such a literal, `f = \x: []`
into a typed fn local, an early `return` in a lambda never judged against the
slot, an alias escaping the binding, and an unchecked direct call. Tests:
`src/compiler_rust/compiler/tests/fn_value_arg_tuple_result.rs`. Bug:
`seed_fn_value_arg_array_literal_result_false_e1003_2026-12-10`.
To check one file's HIR against a seed without a full Stage 2, run the seed's
`native-build --entry <file> --entry-closure --backend cranelift` with an
optimized (`--profile bootstrap`) seed: about 6 min for the worker entry
closure; a dev-profile seed needs hours. The Rust seed's `native-build` has no
`--help`: it starts a build in the current directory.

## Stage 4 Pure-Simple Policy & Family Admission Gate (TODO 1445, 2026-12-15)

- **Policy-pinned Stage 4 link (`src/compiler/70.backend/backend/stage4_pure_family_admission.spl`, `llvm_native_link_stage4_projection.spl`, `stage4_symbol_closure.spl`, `80.driver/driver_build/native_link_receipt_v1.spl`):** When `SIMPLE_RUNTIME_OWNER=simple`, Stage 4 requires matching `SIMPLE_STAGE4_PURE_POLICY_SHA256`, `simple-runtime-owner-policy/v1`, `simple-stage4-pure-family/v1` receipts (`provenance: "pure-simple-source"`), and transitive unique archive ownership, failing closed on `c`/`rust`/legacy fallbacks.
- **Design & specs:** `doc/05_design/runtime/stage4_pure_family_admission.md`, `test/01_unit/compiler/backend/stage4_pure_projection_spec.spl`, `test/03_system/app/compiler/feature/stage4_pure_runtime_and_slot_guards_spec.spl`.

## 2027-01-01 Windows MSVC, Cross-MinGW & Seed Timeout Hardening

- **Windows MSVC hosted & local worker parity (PR #22850, #22856):** Compiler-closure builds on 16 GiB `windows-2025` runners clamp to `batch=4`. `scripts/ci/windows-msvc-worker.shs` (`preflight` x64 PE `0x8664` + clean `env -i` smoke; `run-task` Job Object kill-on-close deadline) is shared across `windows-build.yml`, `rr-remote-build.yml` (adds missing `ilammy/msvc-dev-cmd@v1` + `/usr/bin/link` hide), and `platform-wide-rc.yml`.
- **Cross-MinGW & guard fixes (PR #22863, #22864):** `cross-compile-platform-{rc,tools}.shs` set `SIMPLE_LINKER_FLAVOR=gnu` for `windows-mingw` and forward `MALLOC_ARENA_MAX=2` / `MALLOC_TRIM_THRESHOLD_=0` + `batch=4` small-host defaults. `csm_mktemp_dir` uses `host_path_posix` (`g-script-named-dash`, 11/11 selftest). `phased-build-guard.shs` normalizes backslashes (`421/421` contract suites PASS). `scripts/lib/host.shs` adds `host_cpu_brand` and `host_rosetta_translated`.
- **`HirExpr` init fix & `compiler_mir` reseal (PR #22865, `1e0f4145c8e4`):** Added missing `has_type_: false` in `src/compiler/50.mir/_MirLowering/returned_struct_free_objects_v1.spl:248` (`E_ATTR_REQUIRED_UNINIT`; 465/465 `HirExpr` constructors verified) and bumped/resealed `compiler_mir` `2.297.0 -> 2.298.0`.
- **Rust seed Stage-2 300s timeout fix (PR #22871, `b1710fa4853a`):** Fixed exponential unmemoized/backtracking callee walks introduced by `939746de853` in `stored_array_copy.rs` (`external_sink_cache` + `seen` min-depth map) and `lowering_core.rs` (`clean` set + unified UFCS cycle `return true` + removing `visited.remove(callee)`). Verified `seed_callee_keep_and_param_alias` 4/4 (0.26s) and `scv_cold_init_dict_copy_count` 5/5 (0.13s); local MSVC Stage 2 advanced past the old 158-`.o` timeout point at ~800% CPU.
- **RC binary selection & batch sizing:** `rc-1.0.0-rc.90` and `rc-1.0.0-rc.91` are `[WITHDRAWN]` (slow programs / high memory). Use `rc-1.0.0-rc.86` until `rc-1.0.0-rc.92` (`53025076329`) publishes. On 64 GiB hosts with plenty of free RAM, `SIMPLE_FILE_WORKER_BATCH=32` avoids the ~90s/fork HIR-cache reload penalty seen at `BATCH=4`.
