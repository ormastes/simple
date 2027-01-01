# Phase Ladder and Component Builds in CI

Two workflows implement the first slice of
`doc/03_plan/infra/bootstrap/free_github_actions_ci_plan_2026-10-22.md`:

| Workflow | What it does | Triggers |
|---|---|---|
| `phase-ladder.yml` | Climbs every bootstrap lane to phase 4, one phase per rung, then publishes what each lane reached as the next numbered RC | push to `release_phase3` (bootstrap-relevant paths), nightly 04:17 KST, manual (only manual runs publish by default) |
| `component-build.yml` | Builds only the kernels, plugins, providers and SIMD variants a change touches, using an already-proven compiler | push and PR on `main`, `release/**`, `release_phase3`; manual |

## Phase ladder

### Lanes

| Lane | Runner | How it climbs |
|---|---|---|
| linux-x86_64 | `ubuntu-24.04` | native |
| linux-aarch64 | `ubuntu-24.04-arm` | native |
| linux-riscv64 | `ubuntu-24.04` | cross-built by the previous rung's linux-x86_64 compiler; sanity under qemu-user |
| darwin-arm64 | `macos-15` | native, 3 seed threads, 1 self-host thread (7 GB runner) |
| darwin-x86_64 | none | targeted by `platform-wide-rc.yml` on `macos-15`; Homebrew has no Intel LLVM bottle |
| windows-x86_64 | `windows-2025` | native |
| freebsd-x86_64 | `ubuntu-24.04` + FreeBSD VM | native inside `vmactions/freebsd-vm` |
| freebsd-riscv64 | none hosted | local QEMU guest; see below |

Each lane takes the hosted slot of its platform, shared with the RC, tools, SDK
and Windows builds, so a rung can wait for one of them. See `pr_landing_timing_race.md`
§ "Hosted slots shared by the heavy workflows".

### Limited-CI memory policy and cross-build boundaries

Hosted GitHub Actions runners carry 7–16 GB RAM, so `phase-ladder.yml` defaults `build_jobs` to `0` (automatic lane defaults in `phase-ladder-rung.yml`: `selfhost_threads: 1` on `linux-x86_64`, `linux-riscv64`, `macos-15`, `windows-x86_64-msvc`, and FreeBSD VM lanes; `2` on `linux-aarch64` (`ubuntu-24.04-arm`, verified at `peak_rss=13.24 GiB, swap=479 MiB` with 64 GiB swap headroom), and `windows-2025`) rather than forcing a high worker count across all lanes:

- `SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=1`: automatically exported by `build-next-phase-ci.shs` and `phase-ladder-step.shs` (`build_essentials` and `linux-riscv64` cross-builds) when `--threads 1` is selected and the variable is unset, so the per-file worker pool stays in single-worker low-memory mode instead of falling back to whole-program HIR/MIR. Explicit caller overrides are preserved.
- `SIMPLE_BUILD_MEMORY_RESERVE_BYTES`: set per lane in `phase-ladder-rung.yml` (`1073741824` on 14–16 GB lanes, `536870912` on `macos-15` and the 12 GB FreeBSD VM) and defaults to `268435456` (256 MiB) for the `phase-ladder-step.shs` and `resolve-bootstrap-compiler.shs` Hello probes when unset. Explicit caller overrides are preserved.
- `SIMPLE_CACHE_MAX_BYTES`: set to `12884901888` (12 GiB) in `phase-ladder-rung.yml` (and defaults to `17179869184` / 16 GiB in `build-next-phase-ci.shs` and `phase-ladder-step.shs` when unset) to keep incremental cache growth bounded while avoiding mid-build temp sweeps on older RC compilers.
- Incremental `actions/cache` across rungs and commits (`phase-ladder-rung.yml`): native lanes restore `build/ladder/cache` (skipped when `fresh=true`) keyed by platform + source hash with platform-scoped prefix fallback, then strip transient `owner_picks`, `queue-*`, `mir-queue-*`, `closure-request-*`, `*.tmp`, `*.tmp.*`, and `candidate-*.receipt` entries, prune superseded lower-phase cache directories, and save committed HIR/frontend/object entries (bounded to `12 GiB`) fail-closed only when `cache_save_safe=true` (quiescent non-cancelled, non-mem-kill Linux runs including clean 320m deadline exits, or successful non-Linux runs) so 4-vCPU runners converge across rungs instead of restarting cold.

Cross-build boundaries on hosted CI:

- Linux x86_64 / ARM64 runners can cross-build Linux targets (such as `linux-riscv64` and `linux-aarch64`), Windows GNU targets via `llvm-mingw`, FreeBSD targets with a FreeBSD sysroot (`FREEBSD_CROSS_CC` / `FREEBSD_SYSROOT`), and WASI targets.
- macOS targets (`darwin-arm64`, `darwin-x86_64`) require the Apple SDK on hosted `macos-15` runners.
- Windows MSVC targets require the Windows SDK and UCRT on hosted `windows-2025` runners (the default `windows-x86_64` ladder lane builds MinGW UCRT natively on `windows-2025` via `llvm-mingw`).

### One rung

`scripts/bootstrap/phase-ladder-step.shs <platform> <in-dir> <out-dir> [threads]`:

1. Finds the lane's highest phase in the earlier rungs' handoffs (`<platform>-p<N>/`).
2. Stages it as `build/bootstrap/stage<N>/simple`, so the resolver
   (`resolve-bootstrap-compiler.shs`, `config/bootstrap.sdn` `compiler: auto`) picks it.
   Rung 1 has no handoff, so the resolver takes the newest RC instead; when no RC
   package qualifies, the step builds phase 1 with the Rust seed (the `release.yml` commands).
   A `fresh=true` dispatch never takes an RC: it builds phase 1 from the commit with the
   Rust seed, except on `windows-x86_64-msvc`, where the seed is not allowed.
3. Builds phase N+1 with `build-next-phase-ci.shs` (capped at 4).
4. Requires the new compiler to build and run a hello world. `--version` alone is not enough.
5. Writes `<out-dir>/<platform>-p<N+1>/{simple,PHASE}` as the next rung's input.
6. From phase 3 on (`PHASE_LADDER_ESSENTIALS_FROM`, default 3; earlier phases record `not-built`), builds the **essentials** with the new phase: `simple_cli` (`src/app/cli/main.spl`, must answer `--version`), `simple_test_runner` (`src/app/test_runner_new/main.spl`) and `simple_build_runner` (`src/app/buildrunner/main.spl`), into `<handoff>/essentials/` with one line per binary in `essentials/STATUS` (`ok`, `failed`, or `not-built: <reason>`). A failed essential is recorded and its log kept, but does not stop the compiler climbing. Phase-4 essentials carry forward to later rungs. The RC package ships every `ok` essential in `bin/` and keeps `STATUS` as `bin/ESSENTIALS`; the run summary lists each lane's essentials. The riscv64 cross lane records `not-built` for now (it cross-builds only the compiler).

A lane that fails one rung is retried by the next rung from the same input.
Other lanes keep climbing.

### Retain a private producer handoff

Start a new Phase Ladder dispatch with `lanes=linux-x86_64`, `fresh=true`,
`publish=false`, and `retain_handoff=true`. Use enough rungs to reach Phase
3 or 4. Fresh dispatches keep compiler handoffs within this run. The private
job requires attempt 1 because rung artifacts are keyed by run and rung.

A successful job retains
`phase-ladder-handoff-linux-x86_64-<run-id>-<run-number>-attempt-1` for 14 days.
It contains the source-bound `phase-ladder-handoff.sdn`, the packaged compiler
with the full CLI and both sibling runners, and the package checksum. A
successful rung and all three `essentials/STATUS` entries are required.
The job can retain a successful Phase 3 handoff when a later attempt fails
before emitting a higher phase. The workflow revision supplies the packaging
and validation code. The recorded producer revision supplies the source,
licenses, fonts and other package data. Access follows repository Actions
permissions. The job creates only an Actions artifact.

On protected `main` or `release/1.0.0`, a private fresh Linux x86_64 first
attempt can set `recover_rung2_cache_run` to one completed prior run on that
same branch. Set `commit` to the exact source of the prior run's Phase 1
receipt. Rung 1 still rebuilds the producer in the new run. Rung 2 verifies both
Phase 1 source receipts, the prior workflow and attempt, the successful prior
rung 2 cache save, and the exact cache key for the current compiler inputs.
Recovery requires an exact hit at the usual cache path. A missing, ambiguous or
mismatched cache stops that recovery. The native file worker still validates
each restored cache hit, and compiler artifacts and admission receipts come
from the new run.

Dispatch Whole Test Lanes on the candidate ref to use this handoff. Pass the
Phase Ladder run ID as `actions_producer_run`, set `actions_producer_attempt`
to `1`, and supply the exact `actions_producer_workflow_sha` and
`actions_producer_source_sha`. The workflow SHA must be on a protected
branch. The source SHA comes from the handoff manifest and may differ from
the candidate. Whole Test Lanes verifies the artifact and rebuilds Phase 4
against the candidate when the retained package does not already match it.

For repair runs, dispatch a single rung, retain its evidence, and retry a failed
boundary only after a reviewed implementation or evidence change. Retain
matching passing receipts instead of replaying them.

### Numbering across bootstrap routes

GNU ladder phases count `seed -> P1 -> P2 -> P3` (then P4). The managed
bootstrap counts `Stage1` as the Rust seed, `Stage2` as the seed-built bootstrap
compiler, and `Stage3` as its successor. These are different numbering
conventions; similar generation shapes define no admission equivalence.
The GNU tool consumer still requires a qualified ladder P3 or P4.

Ladder P4 builds `src/app/cli/bootstrap_main.spl`; it is not the managed
full-CLI Stage4 built from `src/app/cli/main.spl`. Ordinary tests and docgen
still require an admitted final CLI. A phase label alone does not supply it.

### Release producer selection

For release qualification, choose the highest phase whose **actual compiler
binary** has a known-success receipt for that platform, then choose the most
recent qualifying producer within that phase. Bind the receipt to the binary
digest, source revision/digest, toolchain/runtime identity and digest, and the
exact Hello source/build/output evidence: compile succeeded, the emitted executable
ran with exit status 0, and produced the expected output. The `PHASE` file,
directory name, version banner, or resolver's Hello smoke by itself is not a
release producer receipt.

Skip lower phases already proven for the required release contract. If a
verified Phase 3 candidate exists, use that exact immutable binary to produce
Phase 3 (P3 -> P3), then build the Phase 4 full CLI from that output and run
the required tests.
A missing or incompatible candidate permits only an explicit, bounded fallback
to the next known-success candidate that supports the task; record why the
fallback was needed. Do not rebuild lower phases solely because the default
pipeline starts from the Rust seed, and do not fall through to the seed
implicitly. Keep each producer frozen and its outputs/cache private. Use the
normal cache policy and the release build's LLVM/LLD configuration with 24
build jobs for P3 -> P3 and Phase 4 native builds. Use any receipt-bound stage
resume command unchanged when it pins its own worker count. This is a selection
policy, not a claim that a Phase 3 candidate is currently admitted.

The existing `config/bootstrap.sdn` keys (`compiler: auto` and
`compiler_release: latest`) remain the selector inputs. The resolver's
`auto` ordering is a candidate-discovery convenience; its smoke result does not
replace the stronger release evidence above or add another configuration
layer. See the [release qualification guide](../release_full_bootstrap.md).

For a prerelease or beta, platform qualification may be partial only when at
least one platform binary is genuinely qualified and every missing or failed
platform is explicitly reported. Zero qualified artifacts, or any security or
artifact-integrity failure, cannot be reported as PASS. Stable releases retain
the complete required platform and release gates. This qualification policy
does not define tag triggers or infer which workflow a tag invokes.

### Publishing moves the default compiler

The `publish` job packages each lane's highest phase with
`scripts/release/package-phase1-spk.shs` and creates the next
`rc-<base>-rc.<N>` prerelease. The next ladder, `release.yml` and
`cross-arch-bootstrap.shs --compiler auto` then start from it. That is how
"each RC moves the default compiler forward". Manual runs can opt out with
`publish: false`.

Runs that nobody started by hand (nightly, or a push to `release_phase3`) build
but publish nothing, unless the repository variable `SCHEDULED_RC_PUBLISH` is
`true`. The same holds for the nightly run of `platform-wide-rc.yml`, which
would otherwise also start a publishing tools run. A nightly run uses the
workflow file of `main`.

### Running it

```sh
gh workflow run phase-ladder.yml --ref release/1.0.0                      # all lanes
gh workflow run phase-ladder.yml --ref release/1.0.0 -f lanes=linux-x86_64,linux-riscv64 -f publish=false
gh workflow run phase-ladder.yml --ref release/1.0.0 -f lanes=linux-x86_64 -f max_rung=1 -f fresh=false -f publish=false
```

For a bounded diagnostic advance, select the isolated work branch and use
`max_rung=1`, `fresh=false`, and `publish=false`. The manual budget accepts
1–4 and defaults to 4; push and scheduled runs retain four rungs. A single
rung attempts the next phase from the highest retained handoff, rather than
rebuilding Phase 1. Inspect the actual compiler/Hello result and receipts before
advancing again. A failed attempt requires a repair or new evidence, not another
unchanged retry. Successful wrapper mocks do not qualify a compiler.

Rung 1 starts from an RC package for the lane or a local stage binary. With
neither, it builds the Rust seed and phase 1 itself, so a lane with no RC package
still climbs. The rung installs what that needs: clang/lld/llvm on Linux, Homebrew
LLVM on macOS, rustup in the FreeBSD VM. Later rungs never use the seed.

### freebsd-riscv64 (local lane)

No hosted riscv64 FreeBSD runner exists. The lane runs in a local QEMU guest:

1. Cross-build the seed and `libsimple_native_all.a`
   (`cross-arch-bootstrap.shs --target freebsd-riscv64` with `FREEBSD_CROSS_CC`
   and `FREEBSD_SYSROOT`).
2. Build stage 1 in the guest with `--backend cranelift` (no `llc` in the guest).
3. Build stage 2 with stage 1.

The guest has no `git`: FreeBSD 14 has no riscv64 package repository. The SCV
cold-init admission only calls `git rev-parse HEAD` and `git ls-files -t`, so a
local stand-in that answers those two from the file tree is enough for a test
VM. Do not commit it.

## Component builds

Registry: `config/ci/components.sdn`. Each component lists:
- `paths`: prefixes whose change rebuilds it. Include the component's own
  sources and what it imports, so a library edit rebuilds its dependents.
- `build`: one command run with `$SIMPLE_BIN`.
- `cache`: the incremental directory.
- `output`: the artifact.

`scripts/ci/plan-components.shs` maps `git diff --name-only base..head` to
components. An unreachable base selects everything, never nothing.
A run is green without a build only when it says `0 selected`. A selected component
that is not built is red: no proven compiler, no output, or an unknown name.
`--selftest` runs first in CI.

Current components:
- kernels: `kernel-x86_64`, `kernel-aarch64`, `kernel-riscv64`
- plugin: `plugin-backend-wasm`
- provider: `provider-cli-native`
- SIMD: `simd-x86_64-avx512` (`--cpu x86-64-v4`, i.e. AVX-512) and
  `simd-aarch64-cross`
- programs on the shared service base: `ftpd`, `pump-echo`

`ftpd` and `pump-echo` list their own sources, `net_service`, `common/net` and
`nogc_async_mut/io`, not all of `src/lib/`: a build can take an hour, and nearly
every push touches the library. No nightly run covers the rest. After another
library change that they use, start them by hand:
`gh workflow run component-build.yml --ref <branch> -f components=ftpd,pump-echo`.

To build components by hand, from the repository root:
`SIMPLE_BIN=<compiler> sh scripts/ci/plan-components.shs --build ftpd,pump-echo`.
It stops at the first one that fails; `$SIMPLE_BIN` has to be the program itself
(`bin/simple-runtime` of a release package), not its launcher.

Building an AVX-512 variant does not need an AVX-512 CI host. Running it does:
dispatch to a host that reports `avx512f` in `/proc/cpuinfo`.

To add a component, add one `component <name>:` block. The workflow needs an
edit only when its `paths` do not yet cover the component's own sources.

### Cache rules

GitHub cache scope is per branch:
- `main` and each release branch save their own entries.
- PRs restore their base branch's entries and never save.

Keys are `component-<name>-<compiler digest>-<sha>`, with restore by
`component-<name>-<compiler digest>-`. So a new compiler never reuses the
previous compiler's objects, and the next commit on the same compiler restores
the previous incremental state. State is saved only after a successful build.

## Phase4 native tool acquisition

`.github/workflows/t32-tools-build.yml` consumes a qualified self-hosted P3+
producer; it does not qualify one by running a version banner. The resolver
still compiles and runs Hello, and the selected executable hash must match an
explicit approved hash when supplied. Neither a Rust seed nor an older release
may replace a failed explicitly pinned producer.

For immutable producer reuse, supply `producer_run`, `producer_artifact_id`,
`producer_artifact_name`, `producer_source`, `producer_phase` and
`producer_sha256`, with the expected `producer_workflow`. Metadata and exact
bytes are verified before restore; resolver selection then stays local. Record
the producer platform separately from the output target/ABI, particularly for
MSVC-hosted to MinGW cross rows. `native_gnu_only` requires the approved SHA.

`native_msvc_only=true` selects only the existing native Windows MSVC row;
`cross_only=true` continues to select the MSVC-hosted to MinGW row. The native
MSVC selector requires every immutable producer pin, `producer_phase=3` or `4`,
and the literal canonical workflow path
`producer_workflow=.github/workflows/windows-build.yml`. The existing verifier
accepts no basename, URL or ref-suffixed workflow alias. The current publisher
names its P3 artifact `approved-producer-windows-x86_64-msvc-p3-<producer_source>`;
the supplied artifact name must match actual verified metadata.
These declarations do not qualify an artifact: the unchanged metadata, exact
byte restore, and local-only resolver Hello gates must all succeed. Unknown
qualified producer pins remain blocked; a version banner is insufficient.
The selector is exported as `NATIVE_MSVC_ONLY=1` and has a distinct concurrency
key. It rejects GNU, cross, provider, diagnostic, crash-capture and
missing-inventory modes in the same attempt. Conflicting GDB/backfill jobs are
suppressed while the tool initializer runs the refusal. The default ten tools,
GNU selection and cross selection remain unchanged when the flag is false.

| Selector | Scope |
|---|---|
| default tool inventory | Established ten tool rows and normal platform selection |
| native_msvc_only | Existing native Windows MSVC row, with explicitly pinned qualified MSVC P3+ dependency |
| `tool=gdb_provider` | Signed private Windows UCRT GDB provider/dependency capture; no compiler/tool bundle admission |
| backfill_probe_only | Raw runtime-backfill build/inventory; no capsule admission |
| missing_inventory_only | Distinct t32_mcp_server readiness wrapper and/or six-entry mcpgdb bundle on Windows GNU |

Missing-inventory mode requires all producer artifact pins. It rejects GDB
provider-only, cross, codec/backfill/ledger/cache probes and crash capture in
the same attempt; `native_gnu_only` is a compatible GNU selection modifier.
Outside that mode, GDB-provider selection excludes raw backfill and tool rows;
raw-backfill selection excludes ordinary tools. New selectors default off.

The existing always-run tool artifact retains the exact generic
`build/phase4-tools/cache` directory alongside products and terminal evidence,
including a failed build's cache and the distinct runner-interpreter cache.
This upload adds no home, user-cache or ancestor glob. It does not claim that
ambient frontend/HIR caches outside that directory were captured, and retained
cache bytes do not establish a successful build or a qualified product.

The mcpgdb row additionally requires `gdb_provider_run`,
`gdb_provider_artifact_id`, `gdb_provider_artifact_name`, `gdb_provider_source`,
`gdb_provider_manifest_sha256` and `gdb_provider_tree_sha256`. These bind the
successful provider run/artifact and complete retained prefix, not just a GDB
filename. The canonical provider verifier checks actual bytes and the private
native environment. No ambient GDB or missing dependency fallback is allowed.

The six mcpgdb builds retain independent caches and source/producer/runtime
input records. Runtime provenance remains bounded source-pool/selection/cache
evidence; it is not selected-runtime-archive admission. Native offline protocol
acceptance proves catalogue, fresh workspace/session, the actual MI probe and
EOF only. Persistent debugger, Windows clangd and hardware remain separate.
`t32_mcp_server` is a readiness/options application entry, distinct from the
TRACE32 MCP transport server; its finite JSON output is not MCP acceptance.

Only GNU `simple_test_runner` rows run the interpreter-owner harness. The row
then builds the distinct `simple_interpreter` product, requires its canonical
product acceptance, and passes that exact executable to runner calibration.
Substituting the bootstrap producer for that required interpreter is forbidden.
A missing or unqualified distinct interpreter blocks runner acceptance.
Windows GNU SJ rows acquire the pinned official JJ archive, verify its
actual release build-version literal and dependency receipt, then request
`--require-native-sj-status`; Git passthrough alone does not satisfy that flag.

Protocol acceptance records spawn-to-initialize-ready time, matched-request
round-trip latency and available Windows root-process peak working-set
observations on its existing sessions. Missing memory observations retain a
reason. These are raw measurements: they do not establish warm-cache startup,
process-tree maximum RSS or an NFR performance PASS.

The native Simple LSP MCP image is also the explicitly selected query worker.
Before protocol acceptance, the same hashed image must pass bounded direct
positive and missing-file query probes. Collector receipts bind status, log
bytes/hash, limits and platform ownership/cleanup. POSIX probes use an inherited
directory descriptor; Windows uses the unchanged Job owner. The protocol child
sets `SIMPLE_BINARY` to that exact image, preserving the ordinary tool-text
error contract for a failed query and checking continued server liveness.
Direct prerequisite counts are recorded separately from protocol checks. An
ambient runtime cannot replace a failed worker.

Checker fixtures validate acquisition/refusal logic and do not execute or admit
the native products. Preserve matching green receipts; run only changed or
unexecuted rows. Final verification still needs admitted-runtime core/lib/MCP/
LSP checks, actual native server smokes, Simple regressions, generated/manual
SPipe quality, coverage and realistic startup/latency/RSS evidence. Stage2/3
bootstrap receipts cannot become general-test/docgen or release evidence.

## Known limits

- Path prefixes over-approximate the import closure: any `src/lib/` edit
  rebuilds every component. The exact closure needs
  `src/app/build/targets/change_classifier.spl`, which needs a released
  full-CLI binary to run.
- Historical stage-2 `surface_build` signal failures remain historical evidence,
  not a verdict for every later attempt. The 2026-11-30 Linux/Windows TLDR
  failures report missing provider metadata and ordinary worker exit1; their
  current-module ICE labels do not prove the older SEGV. Repaired-run
  qualification must use its own exact producer/source and retained outcome.
- The remaining 20-lane allocation, slot mutexes, release-selector config,
  provenance/admission, and the manual-debug transport from the plan are not
  implemented yet.

<!-- wave-f-perf-analysis-collection-refactoring-2026-11-19 -->

## Performance Analyzer Bootstrap Staging and Feature-Off Isolation (2026-11-18)

Canonical plan: [Simple Performance Analysis and Collection Refactoring](../../../03_plan/compiler/performance_analysis_and_collection_refactoring_2026-11-18.md) (`D11`, `D12`, §8.3–§8.4, §13.3, §16.2; guard spec: `test/05_perf/compiler/perf_analyzer_overhead_guard_spec.spl`).

To keep early CPU bootstrap fast, deterministic, and free of solver or whole-program dependencies, the phase ladder enforces strict staging for `PERF-*` symbolic analysis and collection refactoring (`src/compiler/35.semantics/perf/`):

| Ladder Stage | Performance Analyzer Policy |
|--------------|-----------------------------|
| **Rungs 1–3 (Phase 1 -> Phase 3 bootstrap)** | **Feature-off (`T0` existing facts only, `D12`, `I10`):** No mandatory symbolic cost analyzer, recurrence/AARA solver, analyzer plugin load, or source/MIR collection pipeline rewrite runs on the bootstrap compile path. Disabled analysis allocates zero `perf_analysis_contracts_v1` side tables and leaves emitted code identical. |
| **Phase 4 full-CLI & CI validation** | Builds and tests `T1`/`T2` lint/LSP/MCP perf analyzers alongside debug/release artifacts, runs `simple perf compare --baseline --current` differential checks (`C16`), and executes `perf_analysis_collection_refactoring_spec.spl` and `perf_analyzer_overhead_guard_spec.spl`. |
| **Optional `T3` deep analyzer plugins** | Packaged statically or loaded dynamically only through the audited plugin boundary (`I12`); a missing optional plugin reduces `T3` diagnostic coverage (`PERF-ANALYSIS-001`) without affecting normal compilation (`§14.3`). |

File-based incremental caching remains the compiler scheduling boundary across all rungs: per-function `FunctionCostSummaryV1` caches operate inside semantic lint/query sessions without introducing a mandatory whole-project HIR/MIR phase barrier (§13.3).

## Windows MSVC, Cross-MinGW & Small-Host Memory Clamps (2027-01-01)

- **Windows MSVC `windows-2025` alignment (PR #22850, #22856):** `windows-msvc-build` and `tools-windows-msvc` compiler-closure builds on 16 GiB `windows-2025` runners clamp to `batch=4`. `scripts/ci/windows-msvc-worker.shs` provides shared `preflight` (x64 PE `0x8664` + clean `env -i` smoke) and Job Object `run-task` deadline enforcement across `windows-build.yml`, `rr-remote-build.yml`, and `platform-wide-rc.yml`.
- **Cross-MinGW & allocator clamps (PR #22782, #22863):** `cross-compile-platform-rc.shs` and `cross-compile-platform-tools.shs` set `SIMPLE_LINKER_FLAVOR=gnu` for `windows-mingw` and forward `MALLOC_ARENA_MAX=2` / `MALLOC_TRIM_THRESHOLD_=0` + `batch=4` small-host auto-defaults. `native-platform-rc.shs` lowers small-host default `batch` from `8` to `4`.
- **Withdrawn RC binaries:** `rc-1.0.0-rc.90` and `rc-1.0.0-rc.91` are `[WITHDRAWN]` (slow programs / high memory from value-struct copying); do not use them for new work. Use `rc-1.0.0-rc.86` (or `rc-1.0.0-rc.92` once `53025076329` publishes).
- **Rust seed Stage-2 timeout fix (PR #22871, `b1710fa4853a`):** Fixed exponential unmemoized/backtracking callee walks from `939746de853` in `stored_array_copy.rs` and `lowering_core.rs` that caused 300s Stage-2 timeouts on `exported_type_visibility_v1.spl`, `param_effects/infer.spl`, and `interpreter_calls.spl`.
