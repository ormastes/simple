---
paths:
  - "src/compiler_rust/**"
  - "scripts/bootstrap/**"
  - "build/bootstrap/**"
alwaysApply: false
---
# Bootstrap & Binary Architecture

## Sanctioned bootstrap shell scripts

The only `.sh` files exempt from the "ALL code in `.spl`/`.shs`" rule are the
bootstrap scripts (CLAUDE.md counts 7; the gate exempts 8 paths, because `build-phase3-phase4.sh` was already exempt but uncounted), listed in `scan_forbidden_extension_files` of
`scripts/check/check-repo-hygiene.shs`: `bootstrap-from-scratch.sh`,
`bootstrap-seed.sh`, `bootstrap-verify.sh`, `build-phase3-phase4.sh`, and the
exec'd resume stages `resume-stage2-from-cache.sh`,
`resume-stage3-from-admitted.sh`, `resume-stage4-from-admitted.sh` plus the
worker `lib/stage3-native-build-worker.sh` (all under `scripts/bootstrap/`). They are POSIX
`sh` and are referenced by name from about 150 files, so they are not renamed.
Owner sign-off on this exemption is pending (coordinator default, 2026-11-26).
*(2026-11-29 / 2026-12-03 landed update: `scripts/bootstrap/bootstrap.shs` is the 7-phase POSIX `#!/bin/sh` main entrypoint with thin `bootstrap.sh`, `bootstrap.ps1`, and `bootstrap.cmd` launchers (`bootstrap.sh` is also exempted in `check-repo-hygiene.shs`); `scripts/bootstrap/build-phase3-phase4.shs` remains the shared Phase 3/4 engine with `.sh`/`.bat` wrappers; `phase3.shs`, `phase4.shs`, and `phase5.shs` carry top-12 `PROTECTED BOOTSTRAP SCRIPT` banners and are guarded alongside `build-phase3-phase4.*` and `config/check/bootstrap_protected_scripts.sdn` by `scripts/check/check-protected-bootstrap-user-permission.shs` requiring `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`.)*

## Bootstrap failure collection

During diagnosis, finish every independently runnable module/build/test row,
collect failures and delegate independent causes to parallel repair agents.
The exact immutable compiler must compile Hello World and execute its output
successfully before the next provisional phase starts; full qualification may
continue alongside it. A failure blocks only work needing that capability.
User-authorized time, memory or policy bypasses belong to separate monitored
DIAGNOSTIC attempts. Retain failed receipts and truthful identities; restore
normal gates before formal admission or promotion. Never turn missing inputs
or failed assertions into PASS. Preserve compatible frontend/HIR/native caches
and freeze latest requested release plus reviewed applicable unmerged fixes at
the next actual restart, without changing live source/producer bytes.

Full bootstrap follows the
[parallel collection graph](../../doc/07_guide/tooling/bootstrap_failure_collection.md#full-bootstrap-execution-graph):
build/sanity-check Phase 1 and collect its whole suite; build Phase 2; after
Phase 2 compile/run sanity, overlap its six subsystem test binaries with
Phase 3 and early Phase 4 from Phase 2. After Phase 3 sanity, overlap whole
tools/library tests with Phase 4 from Phase 3. Test both Phase 4 cohorts.
Use the shared managed-task owner for admission and process cleanup. Keep
frontend process limits separate from the selected code-generation job count.
After three unresolved repair cycles, retain the bug and scoped workaround,
continue independent cached work, and revisit the bug on the later rebuild.
Current RC1 qualification is Windows-only; remote synchronization and release
publication follow successful local bootstrap, tests and deployment.

Follow the
[shared collection policy](../../doc/07_guide/tooling/bootstrap_failure_collection.md) for terminal statuses, budgets,
cache preservation, and bug evidence. This is agent workflow guidance; it does
not change runner behavior.

## KNOWN BLOCKER (2026-08-06, check before redeploying): Stage 3 self-host fails

> **STATUS UPDATE 2026-08-18 — the ByteOrder blocker below is STALE
> (RESOLVED).** Re-probed under the current deployed seed (rebuilt 2026-08-18
> 06:12 with brace-escape + statx + env-cache fixes): the regression spec
> `test/01_unit/compiler/hir/hir_lazy_import_registration_flag_regression_spec.spl`
> is GREEN (`Results: 1 total, 1 passed, 0 failed`), and a minimal
> `use std.binary_io.{ByteOrder}` lazy-import probe resolves and runs clean
> under `bin/simple run` (see `scripts/check/check-bootstrap-preflight.shs`,
> which fences it). The BGS1 fix (`module_import_registration.spl:577-580` —
> the long-standing `module_lowering.spl:952-955` citation here was WRONG; that
> file is 503 lines and contains no such code, re-verified 2026-08-30) and the
> `Effect` facade collision fix are on main; a 2026-08-09 full bootstrap
> compiled all 803 Stage-2 files with 0 failures (125 MB non-vacuous binary).
> Per the bug doc's final update, the live bootstrap concern is no longer this
> error but output *vacuity* — verify the deployed binary by symbol
> count/banner, never exit code (see
> `stage3_vacuous_binary_is_enum_discriminant_garbage_not_a_link_failure_2026-08-08.md`,
> itself RESOLVED with fence
> `scripts/check/check-native-inprocess-positional-nonvacuous.shs`).
> **Run `sh scripts/check/check-bootstrap-preflight.shs` before any bootstrap.**
> The historical text below is kept for context only.

`bin/simple --version` right now prints the Rust-seed WARNING banner, and it
will keep doing so until this is fixed. `scripts/bootstrap/bootstrap-from-scratch.sh
--full-bootstrap --deploy` is the **correct, documented command** — it is not
broken and not missing — but it currently fails at Stage 3 (stage2 compiler
recompiling itself) with `unresolved type: ByteOrder` in `cache_validator.spl`,
then (once that's patched) an `Effect` facade collision in
`compiler.mir.__init__`. The wrapper correctly refuses to fall back to the
seed for the full CLI build, so **no redeploy will succeed until this Stage 3
defect is fixed in `src/compiler`** — this is a real compiler bug, not a
tooling/script gap. Full trace, root cause, and an in-progress fix:
`doc/08_tracking/bug/t3_full_bootstrap_stage3_unresolved_type_byteorder_cache_validator_2026-08-06.md`
(see also `doc/08_tracking/bug/deployed_bin_simple_still_seed_2026-08-05.md`).

**Stage numbering (this doc undercounts it — see the authoritative 4-stage
definition in `doc/07_guide/compiler/build.md` § "Bootstrap Stages"):** Stage 3
("self-hosted") only proves the Stage-2 binary can recompile the *minimal
bootstrap entry* (`bootstrap_main.spl`) — it is NOT the full-featured CLI.
Stage 4 ("Full CLI") is the separate step where the verified Stage-3 binary
compiles `main.spl`, producing the actual deployable `bin/simple` with every
subcommand (`test`, `lint`, `duplicate-check`, etc.). A binary at
`build/bootstrap/stage3/<triple>/simple` correctly answers only `compile`/
`native-build` — it has no `run`/`test`/`duplicate-check`, and that is
expected, not a defect in that binary. Do not assume "Stage 3 passed" means
tooling is usable; it means only the recompile-itself milestone was hit. The
current KNOWN BLOCKER above is at Stage 3, so Stage 4 is unreachable until
it's fixed.

**Do not paper over this by hand-rolling `cargo build --release` and manually
copying the result to `bin/release/<triple>/simple`.** That produces a fresh
Rust **seed**, not a self-hosted binary — the seed banner is the tell. Worse,
the fresh mtime makes the binary *look* current/deployed to the next lane,
which is exactly how this recurs: multiple sessions in this shared working
tree have each independently done this ad hoc "fix" today alone, and each one
resets the clock on the next lane's binary-provenance check without fixing
anything. Before touching `bin/release/**` yourself: (1) run `bin/simple
--version` and check for the seed banner, (2) if seed, check the bug doc above
for current status before assuming it's a quick fix, (3) if you only need a
*working* binary right now and self-host is still blocked, run the seed
explicitly and consciously (`--seed-ok`/`SIMPLE_RUST_SEED_WARNING=0`) rather
than silently leaving a freshly-copied seed masquerading as `bin/simple`.

## Default build mode: `file -> obj` via `simple_build_runner`
- **All bootstrap, CI, and local native builds MUST default to `file -> obj` (`--build-mode=file` / `--compile-mode=file`, `SIMPLE_FILE_WORKERS=1`).**
- **Never run phased or shard builds unless the user explicitly allows it:** Do not pass `--build-mode=phased`, `--compile-mode=shard`, `--parse-sharding`, `--hir-shards`, `--mir-parallel`, `--no-file-workers`, `SIMPLE_FILE_WORKERS=0`, `SIMPLE_HIR_SHARDING=1`, `SIMPLE_MIR_SHARDING=1`, or non-boolean `SIMPLE_FILE_WORKERS` (like `=2`) unless the user explicitly allows it (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`; non-boolean `SIMPLE_FILE_WORKERS` is always rejected).
- **`SIMPLE_PARSE_SHARDING` env removed:** Parse sharding is strictly behind the deprecated `--parse-sharding=1` CLI option.

## Default tooling runs on pure-Simple, NOT the Rust seed
**Policy:** every tool — `test`, `lint`, `fmt`, `check`, `build`, `run`, `-c`,
the MCP/LSP servers, doc-coverage, etc. — must run on the **pure-Simple
self-hosted binary** (`bin/release/<triple>/simple`, built + deployed via
bootstrap). The Rust seed (`src/compiler_rust/target/bootstrap/simple`) is
**bootstrap-only** and must not be the day-to-day `bin/simple`.
- If the self-hosted binary has a **perf or robustness problem** (slow startup,
  high RSS, a crash, a wrong result), **fix it in pure-Simple** (`src/compiler`,
  `src/lib`, `src/app`) and re-deploy — do **not** fall back to the seed as the
  default. File a bug/feature request for anything that can't be fixed in place.
- Verify bug fixes with the **deployed pure-Simple test runner**, not the seed.
- Reverting `bin/simple` to the seed is an emergency stopgap only, never the
  resting state; record a bug when you do it.

| Binary | Path | Role |
|--------|------|------|
| **Real binary** | `bin/release/simple` (`.exe` on Windows) | Self-hosted production compiler — **default for all tools** |
| **Platform binaries** | `bin/release/<triple>/simple` | Per-platform release (this is what `bin/simple` should point at) |
| **Rust seed** | `src/compiler_rust/target/bootstrap/simple` | Bootstrap-only seed (NOT for day-to-day tooling) |

- **NEVER copy Rust bootstrap binary to `bin/release/simple`** — that's the self-hosted binary
- **Bootstrap entry points**: `src/app/cli/main.spl` (full CLI), `src/app/cli/bootstrap_main.spl` (minimal)
- **`bin/release/simple` is fully self-sufficient** — in-process compilation, no subprocess calls
- External tool calls: `clang`/`clang++`/`cl.exe`, `gcc`, `mold`/`lld`/`link.exe`, `llc`, `uname`/`cmd`, `which`/`where`

## Incremental: rebuild ONLY pure-Simple
When you changed **only `.spl` sources** (src/compiler, src/lib, src/app) and the
Rust seed is unchanged, skip the cargo/Rust rebuild and re-run only the
pure-Simple stages:
```bash
scripts/bootstrap/bootstrap-from-scratch.sh --pure-simple
```

Bootstrap scheduling is selected separately with
`--strategy=adhoc|normal|full`; it does not replace `--mode`:

- `normal` is the default and reuses incremental caches. Once a compiler phase
  is admitted, its tool builds and compiler/tool tests use immutable compiler
  bytes plus isolated caches while the next compiler phase is allowed to run.
  Memory admission may queue side work; it must never create a second writer to
  a canonical cache.
- `adhoc` runs only explicitly selected diagnostic work and is non-admitting by
  default.
- `full` promotes hash-identical normal receipts, runs the remaining complete
  build/test DAG, terminalizes task crashes/timeouts, continues independent
  work, marks descendants `BLOCKED_UPSTREAM`, and reports only after every task
  is terminal. It does not imply deployment.

Canonical hash mismatches remain fatal for admission, publication, release, and
deployment. Warning-only mismatch handling is permitted solely for explicitly
labeled temporary diagnostic rows.

For the Windows/Linux parallel repair workflow, start dependent Phase 3/4
diagnostic builds after each exact compiler has compiled Hello World and its
output has executed successfully, while upstream qualification continues.
Freeze the producer bytes and source identity,
isolate writable caches and outputs, and share CPU capacity within memory
limits. This diagnostic scheduling rule does not change the admitted scheduler
or its receipt requirements; binary existence is neither the Hello gate nor
admission evidence. Apply the shared policy's explicit diagnostic exceptions,
finite repair budgets and session-specific worker selection.

Temporary source workarounds must link the owning canonical bug immediately
before the affected block. Use the
[bug-linked workaround workflow](../../doc/07_guide/tooling/bug_linked_workarounds.md)
for marker syntax, indexed review, and narrow recovery (runtime qualification
pending). Fix the owner, review related links, restore intended blocks, then
rebuild the smallest valid scope. Never use a recovery hash for automatic
checkout/reset or rewrite cache identities to force reuse.

The ordinary `bootstrap-from-scratch.sh` entry automatically uses this
supervisor. Explicit Stage-2 stop, Stage-3 recovery, receipt validation,
target-VM, and diagnostic-sweep commands remain direct specialized lanes.
- Reuses the existing `src/compiler_rust/target/bootstrap/simple` seed + runtime
  lib; **never runs cargo** (even if it detects stale Rust sources — it prints a
  note and proceeds). Errors out if no seed exists yet (build one with a full
  bootstrap first).
- "If the Rust seed can build the changed pure-Simple" is enforced by Stage 2: the
  seed recompiles the changed `.spl`. If Stage 2 fails, the new pure-Simple needs
  a Rust feature the seed lacks — drop `--pure-simple` and run a full bootstrap.
- Combine with `--deploy` to swap `bin/release/<triple>/simple` (same smoke gate).
- Pure-Simple build modes:
  - `dynload` (default): reuse `.simple/native_cache` unless compiler/AOP/loader
    inputs changed; native-build emits native plus SMF cache where supported.
  - `one-binary`: clear native cache and build the monolithic native executable.
- Dependency tracing intentionally over-invalidates around AOP/MDSOC weaving,
  loader ABI, interpreter adapters, execution mode, library path, and
  native-build environment knobs. Do not narrow this to import edges until the
  AOP and loader contracts expose stable cache keys.
- Direct Rust seed execution prints a `WARNING`; suppress it only for bootstrap
  automation (`SIMPLE_BOOTSTRAP=1`), explicit seed maintenance
  (`SIMPLE_RUST_SEED_WARNING=0`), or an acknowledged seed command
  (`--seed-ok` / `--rust-seed-ok`).
- Every bootstrap route that reaches the full server-producing stage must build
  the fresh MCP/LSP pair with `SIMPLE_NO_STUB_FALLBACK=1` and run the exact
  `initialize` -> `notifications/initialized` -> `tools/list` handshake plus
  `simple_status` and `lsp_symbols` before deploy. Earlier stages run their
  native fixture sanity; the separate Stage 2 MCP system spec covers its single
  cached MCP artifact but does not substitute for the Stage 5 pair gate.
- The bootstrap wrapper itself runs the shared compiler sanity before using
  Stage 2 and before accepting Stage 3: exact bootstrap version, unsupported
  `run` rejection, and strict native build/execute of `p2_add.spl`.
- **Required before a new Stage 2 is shared or used for `run`:**
  `sh scripts/check/check-stage2-interp-scope-reuse.shs --stage2 <stage2>` must end
  with `PASS` (exit 0). The bootstrap scripts do not run it yet. A seed older than
  `b5432743bec` built Stage 2 compilers whose `run` gave wrong numbers with exit code 0.
- Multiplatform bootstrap CI exercises both LLVM and Cranelift through that
  wrapper and uploads only the resulting pure-Simple Stage 2/Stage 3 binaries,
  never the Rust seed as a platform artifact.
- The Linux Stage 3 artifact owns the strict x86_64/AArch64/RISC-V LLVM
  execution gate through `check-llvm-simd-row-native-arch.shs`; Rust cross-build
  success alone is not pure-Simple architecture evidence.

## Verification tiering — match the gate to the change

The authoritative feature-development policy is
`doc/07_guide/compiler/minimal_bootstrap_configuration_composition.md`. Start
with the smallest named target, provider, and SCI projection. A compiler source
path is not itself a bootstrap reason; escalate only when compatibility evidence
requires a stage rebuild. Full bootstrap requires a typed incompatibility or an
explicit release/trust target. Unknown compatibility rebuilds conservatively
and never authorizes reuse.

### Standalone product targets are not compiler bootstrap

Focused compiler/interpreter/loader work may use an explicitly admitted Stage
2 or Stage 3 Simple binary under the rules in
`doc/07_guide/compiler/minimal_bootstrap_configuration_composition.md`. Record
path/hash/stage/provenance/commands, isolate output/cache, fail closed on an
unsupported command, and label the evidence by stage. Never substitute it for
Stage 4, general SPipe/docgen/test-runner, release, convergence, or cross-host
evidence, and never fall back silently to the Rust seed.

Office and other independently shipped target products must not rebuild the
compiler merely because their source changed. When a target can be compiled by
an existing admitted Phase 3 compiler, use a target-only wrapper with a stable
cache and output under `build/standalone/`, never `build/bootstrap/`. The
wrapper verifies Phase 3 provenance, records its digest, sets
`SIMPLE_NO_STUB_FALLBACK=1` and `SIMPLE_STRICT_FABRICATED_STUB_RATCHET=1`, and
fails closed when no admitted compiler is available. It must not silently
substitute the Rust seed or start Stage 1/2/3.

> **Prove the tier you think you're on — a cold cache is indistinguishable from
> a slow compiler.** Whenever you build incrementally, set
> `SIMPLE_NATIVE_INCREMENTAL=1`, pass a **stable** `--cache-dir`, and READ BACK
> the `[native-incremental] N reused / M rebuilt` receipt. No receipt, or `N=0`,
> means it was a cold full build regardless of intent.
>
> **The worktree trap (2026-07-27: four consecutive full rebuilds, ~4h, no
> binary).** A fresh `git worktree` gets its own EMPTY `build/`. A compiler
> rebuild driven from that worktree recompiles everything every time, while a
> warm cache (2,610 objects) sits unused in the main tree. Symptom: repeated
> `native-build worker timed out ... before producing a binary` at 180s, 7200s,
> and 5400s, across BOTH `llvm-lib` and `cranelift` — the backend swap changing
> nothing is the tell that the cost is upstream of codegen, exactly as that
> error message says ("loads the whole compiler + LLVM import graph BEFORE any
> codegen"). Before the first build in a worktree: symlink `build` to the main
> tree or copy `build/native_cache` in, then verify with
> `find <wt>/build/native_cache -name '*.o' | wc -l`.
>
> Two corollaries learned the same day:
> - **Read the whole error message before choosing a lever.** That timeout text
>   named the load phase AND offered "shrink `--source`"; swapping the codegen
>   backend was ruled out by the first half of the sentence, and cost 90 minutes
>   to disprove.
> - **`--source` is not pruned by `--entry-closure` before the loader walks it.**
>   `--source src/app` scans 2,465 `.spl` files across 206 app dirs; the
>   bootstrap entry needs `src/app/cli` (79 files). Point `--source` at the
>   narrowest directory containing your entry.

- **T0 — hosted seed probe (seconds).** Pure logic changes with no target/ABI
  dependence: run the affected `.spl` through the seed hosted (or `bin/simple`) and
  assert behavior. No kernel build. Cheapest; use it first whenever it can decide.
- **T1 — incremental kernel build (fast path).** Small pure-Simple **lib** change
  (a leaf function body, a string constant) that feeds the freestanding kernel.
  Build with a **stable** `--cache-dir` (do NOT wipe it between runs; a
  fresh/wiped cache dir is a cold build).
  - **Two different `native-build` pipelines exist and print different receipts
    — read the one you actually invoked.** Plain `bin/simple native-build`
    (no special flags) dispatches to the **pure-Simple driver**
    (`src/compiler/80.driver/driver_aot_native_output.spl`); its receipt is
    `[NATIVE] cache hit: <module>` (one line per reused module, silent on a
    miss). It is reached unconditionally — `SIMPLE_NATIVE_INCREMENTAL` is not
    read anywhere in `src/compiler/**` or `src/app/**` and has **no effect**
    on this path. Its cache key hashes the **entire loaded source closure**
    into `cache_scope_root`, so an unchanged rebuild reuses every module but
    editing **any one file** changes the whole scope directory and drops
    reuse to **0** for every module, not just the changed one (confirmed by
    direct fixture measurement 2026-08-08: 3/3 reused unchanged, 0/3 reused
    after a one-line edit to one of three modules — see
    `doc/03_plan/compiler/bootstrap/stage3_native_cache_incrementality_2026-08-07.md`
    "Layer 2"). This is a **deliberate, sound-but-coarse** tradeoff, not a bug:
    the scope directory always changes on any content change, so a stale
    object is never served, but a one-file edit currently buys nothing.
  - The Rust seed's **`native_project` pipeline**
    (`src/compiler_rust/compiler/src/pipeline/native_project`) has real
    per-module hardened-key reuse (folds opt-level, entry-closure flag,
    target, linker-script, and the closure's cross-module struct/enum/
    signature layout into the key — a leaf edit never ships a stale wrong
    binary) and prints `[native-incremental] N reused / M rebuilt`. This
    correctness key is **unconditional** whenever the object cache is live —
    it is NOT gated by `SIMPLE_NATIVE_INCREMENTAL`; that env var (and
    `NativeBuildConfig.incremental_hardening`) now controls only whether the
    receipt line is printed. `incremental` itself defaults to `true`
    (opt-out via `--no-incremental`). **But this pipeline is only reached via
    `SIMPLE_NATIVE_BUILD_RUST=1` or a cross-target executable build**
    (`native_build_wants_cross_target` in `driver/src/main.rs`) — routing
    ordinary `native-build` through it would mean falling back to the Rust
    handler, which conflicts with this repo's pure-Simple-default policy
    above, so it is not a drop-in replacement for the default path.
  - Reuse (either pipeline) requires the **same producer binary**: rebuilding
    the seed/compiler changes the fingerprint and invalidates every cached
    object (by design).
- **T2 — full kernel rebuild.** Any big/structural change: new modules, trait/type
  layout changes, entry-closure set changes, linker-script or flag/target/opt-level
  changes. (Under T1 these auto-trigger a full rebuild anyway; run T2 directly when
  you know the change is structural.)
- **T3 — full bootstrap.** Only for a typed bootstrap incompatibility or an
  explicit self-host convergence, release-trust, or DDC target. A change under
  `src/compiler_rust` or `src/compiler` is insufficient by itself; rebuild the
  smallest provider, consumer set, or compiler stage selected by compatibility
  evidence.

**Follow-up (not yet done):** `SIMPLE_NATIVE_INCREMENTAL` safe per-module reuse is
implemented only in the Rust seed's native-build pipeline
(`src/compiler_rust/compiler/src/pipeline/native_project`). The pure-Simple
self-hosted native-build path (`src/compiler/70.backend`, `src/compiler/80.driver`)
should gain the same hardened-key incremental reuse for parity once the seed path
has soaked. Reaching the <20s kernel-rebuild goal additionally needs incremental
**link** and cached entry-closure **discovery/import-map** — the two phases the
object cache does not touch (they dominate kernel build wall time).

## Is the lane actually dead? Resolve the PID before you say so (2026-09-14)

**`pgrep -f 'bootstrap-from-scratch'` returning 0 does NOT mean the lane died.**
The lane **execs into `scripts/bootstrap/resume-stage3-from-admitted.sh`**, so
the running process has a different name and that pattern misses it. Two
sessions made this exact mistake within an hour of each other on 2026-09-14, and
one of them (this one) was one step from filing a fabricated "lane dies
silently" harness bug against a process that was working normally.

Resolve the real holder instead — the lock records it for you:

```bash
out=<the --resume-stage3-from-admitted output root>
cat "$out.lock/pid"                     # the lane's own recorded pid
ps -o pid,etime,time,rss,command -p "$(cat "$out.lock/pid")"
pgrep -P <that pid>                     # walk the child chain to the worker
ps -o pid,etime,time,rss -p <worker>    # CPU climbing + GB-scale RSS = alive
```

Measured on the run that was called dead: `31736 -> 38398 -> 38401`, worker at
59 min elapsed, **53:48 CPU, 5.0 GB RSS**. Very much alive.

**A second lane refusing to start is the lock WORKING, not a failure.** The
refusal is printed, not silent:

```
mkdir: .../bootstrap.lock: File exists
error: bootstrap output is locked: .../bootstrap.lock
```

If you see that, another lane owns the output root. Do not delete the lock
without running the PID check above — `.simple/storage/build/bootstrap.lock` is
not a stale-file problem by default, and removing a live one lets two lanes
write one output root.

**Do not mutate the tree or the output root under a running lane.** A
native-build reads source from cwd, so a `git checkout`/rebase mid-run
invalidates everything it reads afterwards; and a second Stage 2 into the same
output root will replace `stage3/<triple>/stage2-admitted/simple` and
`stage3-planner-admission.receipt` beneath the run using them (the running
process keeps its open inode, so it survives — but its on-disk inputs no longer
describe it, and its result is contaminated). One lane at a time, tree frozen
for the duration.

**Lane logs are fully buffered.** A 0-byte `logs/<triple>/stage3-native-build.log`
on a live run means nothing has flushed yet, not that nothing happened. Confirm
with `lsof -p <worker>` that it is the process's fd 1/2, and judge liveness from
CPU/RSS rather than from log size.

## `exit=143 signal=TERM` in stage2-compiler-tests = scope OOM, not a watchdog (2026-12-01)

A Stage 2 run wrapped in `systemd-run --user --scope -p MemoryMax=18G|20G`
that ends with `VERDICT — ABORTED: stage=stage2-compiler-tests exit=143
signal=TERM` was killed by the **memory cgroup**, not by a phase timeout or
another session. The kernel memcg OOM killer SIGKILLs `compiler.snapshot`
(measured anon-rss 18.5 GiB, 7-20 min into the phase), then systemd's
`DefaultOOMPolicy=stop` stops the scope with SIGTERM — so the bootstrap sees
TERM. Proof: `journalctl -k | grep 'Memory cgroup out of memory'` 2-4 s
before the abort, and `journalctl --user` shows `Failed with result
'oom-kill'` for the scope. Four runs in 18-20 GiB scopes on 2026-12-01 died
this way (lanes N x2, P, H2); the other 143s that day were lanes stopping their
own scope (`systemctl --user stop`, `kill -TERM`) — check the lane's own
commands before suspecting another session.

**Size the scope for the phase, not for the build.** One full-CLI build worker
is base 4 GiB + floor 18 GiB x 150% = 31 GiB (`BOOTSTRAP_TREE_RSS_PHASE_*` in
`scripts/bootstrap/lib/tree-rss-policy.shs`). The whole-build plan now reads
the enclosing cgroup's `memory.max` (minus its non-page-cache usage) as an
upper bound on available memory. Measured plans on the 121 GiB host
(56-62 GiB available at the time): unscoped and `MemoryMax=64G` = 2 threads,
cap 32505856 KiB; `48G` = 2 threads, cap 25162996 KiB; `32G` = 1 thread,
small-host cap 29356064 KiB; `18G`/`20G` = **refused** (below base + floor,
22 GiB) with exit 125 naming the scope. The refusal fires when the phase
starts — about 35 min into the run, after the Stage 2 build — not at launch,
so pick `MemoryMax=64G` (or no scope) for a Stage 2 lane up front.

## Unified Phase 3 / Phase 4 Architecture & Protected Bootstrap Policy (2026-11-22)

See [phase3_phase4_shared_build.md](../../doc/07_guide/tooling/phase3_phase4_shared_build.md)
and [bootstrap_options.md](../../doc/07_guide/tooling/bootstrap_options.md) for full details:

1. **Shared Cross-Platform Phased Build Script (`scripts/bootstrap/build-phase3-phase4.sh` & Windows `scripts/bootstrap/build-phase3-phase4.bat`):**
   - One shared script across **Linux, macOS, FreeBSD, Windows (Git-Bash/MSYS2), and SimpleOS**.
   - Displays an **interactive Phased Build Menu** when invoked interactively without `--phase=...` (or with `--menu`), and accepts non-interactive `--phase=p3a|p3|p4|all`.
   - **Windows `.bat` (`scripts/bootstrap/build-phase3-phase4.bat`):** Supports 2 configs delegating to the same `.sh` script — **`mingw` is DEFAULT** (`--win-config=mingw`, `llvm-mingw` clang + `ld.lld`), and **`msvc` is optional** (`--win-config=msvc`, `clang-cl`).
   - **Deprecated standalone Phase 3/4 scripts** (`p3-selfbuild-stage3.shs`, `p3-manual-link-stage3.shs`, `p3-smoke-stage3.shs`, `p3-targeted-stage2-build.shs`, `p3-entry-groups.shs`, etc.): invoking them directly pauses with migration instructions showing how to run `build-phase3-phase4.sh` (including phased/shard mode) and returns without building.
2. **Default Bootstrap Skips Phase 1 & Phase 2 Once Phase 3+ Compiler Exists:**
   - In `scripts/bootstrap/bootstrap-from-scratch.sh`, when a working native pure-Simple Phase 3+ host compiler already exists (`bin/release/<triple>/simple` or `bin/simple` without the Rust-seed banner), **default bootstrap skips Phase 1 (Cargo Rust seed) and Phase 2 (`seed -> stage2`)** and delegates directly to `scripts/bootstrap/build-phase3-phase4.sh` (`P3 -> P4`).
   - Pass `--from-seed` / `--cold-bootstrap` (or `--full-bootstrap` in CI) ONLY when intentionally rebuilding Phase 1 & Phase 2 from the Rust seed; pass `--skip-seed` to require an existing Phase 3+ compiler without seed fallback.
3. **Compile Mode (`file -> obj` Default Everywhere) & Platform/CPU Unit Link (`native_host_match`):**
   - **`--compile-mode=file` (`file -> obj`, `SIMPLE_FILE_WORKERS=1`) is DEFAULT everywhere — pure-Simple AND Rust seed.**
   - **Phased HIR/MIR/OBJ is forbidden unless the user explicitly allows it (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`).** `SIMPLE_FILE_WORKERS` is boolean (`1` or `0`); never pass `SIMPLE_FILE_WORKERS=2`.
   - **Platform & CPU Link Policy (`scripts/bootstrap/stage3-native-host-link-policy.{sdn,shs}`):** Enforces mandatory **`native_host_match` tag check** (`target (platform, cpu) == host (os, arch)`). Minimizes `simple` to link **only** thin entry + `(platform, cpu)` static primitive archive (`libsimple-primitive-<platform>-<cpu>.a`) + dead-stripped primitive C core statically, while linking `lib/libsimple-{std,compiler-common,compiler,app}.dylib` (`.so`) dynamically. **Phase 3 builds ONLY native host targets** — non-native backends (other CPUs, VHDL, GPU/CUDA/Vulkan, Wasm) are NOT built during Phase 3, **but if a `.dylib` already exists on disk, `simple` can load and use it** (`--backend-plugin <existing.dylib>`).
4. **Phase 4 Dual-Mode Build (`--xray` + Optimized Release):**
   - Phase 4 builds **both** the optimized production binary (`simple`: `--profile=prod --release --strip`) AND the XRay-instrumented debug binary (`simple-debug`: `--profile=dev --debug --no-strip --xray`), plus Stage 5 essentials (`simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`).
5. **Zero-Compile `--path-check` Alive Verification & Protected Script Guard:**
   - Every core bootstrap script carries a top-of-file `PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER` banner.
   - Run `sh scripts/check/fast-verify-bootstrap-scripts.shs` for a sub-second check of sealed `.sdn` SHA-256 digests, protected banners, syntax, and `check-bootstrap-path-matrix-all.shs` across Unix/Windows/SimpleOS using extensible `PATH_ACTION|...|status=ALIVE` superset records without running actual compilation.

## 2026-11-29 Owner Target Architecture (Landed Baseline & Rollout Tiers)

**Landed baseline (`work/macos-spy-dynlib-unified-shs-ci-20261129`) & continuity rule:** `scripts/bootstrap/build-phase3-phase4.shs` (`#!/bin/sh`, `set -eu`, top-12 `PROTECTED BOOTSTRAP SCRIPT` banner), thin `.sh`/`.bat` forwarding wrappers resealed in `config/check/bootstrap_protected_scripts.sdn`, CI user-permission guard `scripts/check/check-protected-bootstrap-user-permission.shs` (`.github/workflows/{required-gates,bootstrap-scripts-contract}.yml` requiring `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`), and full macOS spy + `.dylib`. **Continuity:** any already-running bootstrap (e.g., active `mac_rc` Stage-4 build) finishes undisturbed first; Tier 1 changes apply when each platform begins its **next new bootstrap**.

1. **Unified `.shs` Cross-Platform Entrypoint (`scripts/bootstrap/build-phase3-phase4.shs`):**
   - Single POSIX `#!/bin/sh` (`set -eu`) `.shs` script across **Windows (`mingw` default / `msvc` optional, `x86_64` & `aarch64`), macOS (`arm64` & `x86_64`), Linux (`x86_64`, `aarch64`, `riscv64`, `gnu`/`musl`), BSD (`FreeBSD`, `OpenBSD`, `NetBSD`), and SimpleOS (`x86_64`, `aarch64`, `riscv64`)**; `--path-check --phase=all` emits `actions=17` (non-Darwin) / `actions=19` (Darwin).
   - Thin `.sh` and `.bat` forwarding shims are sealed alongside `.shs` and `stage3-native-host-link-policy.shs` in `config/check/bootstrap_protected_scripts.sdn`.
2. **Phase 3 (`P3a -> P3b`) — `one-binary` Default + Spy-vs-Plain Debug (`G-P3-HOST-SPY`):**
   - `LINK_MODE` defaults to `one-binary` (`libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero optional `src/plugins`).
   - Builds in **spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) on spy-capable hosts (`darwin-{aarch64,x86_64}`, `linux-{x86_64,aarch64}-gnu`, `windows-x86_64`), and in **plain debug** (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`) on platforms without spy yet.
3. **Phase 4a (`P4a`, FIRST in Phase 4, blocks `P4b`, `G-P4A-DYN-SPY-SANITY`):**
   - Runs **static-linked (`--p4-link-mode=one-binary` default)** `cli-debug-xray` (`simple-debug`, `backends_host_only`) -> **needed debug backend dynlibs** (`--needed-backends=auto` default, excluding already-static `llvm_lib`/`native` and non-providers) `dynlib-backends-debug` -> `dynlib-backends-sanity` with `--xray` when spy-capable else plain debug (`--profile=dev --debug --no-strip`); any mandatory failure blocks `P4b`.
4. **Phase 4b (`P4b`, SECOND in Phase 4, Gated on `P4a` PASS, `G-P4B-RELEASE-DYN`):**
   - Runs **static-linked (`one-binary`)** `cli-release` (`simple`) -> **needed release backend dynlibs** `dynlib-backends-release` -> Stage-5 essentials (`--profile=prod --release --strip`, zero `--xray`).
5. **Shipped macOS Spy+Dylib & Priority Tiers 1–2:**
   - **Shipped (macOS):** `DarwinLlvmFlagGuardCandidate`, `driver_xray_policy.spl` admission, `driver_xray_llvm_link.spl` + `driver_aot_native_output.spl` shared `.dylib` `--xray` linking, `xray_llvm_runtime_darwin.c` append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*`.
   - **Priority Tier 1 (next new bootstrap):** (1) Linux `x86_64`/`aarch64` `gnu` `dynlib` plugins + `dl_iterate_phdr` DSO spy; (2) Windows `aarch64` `gnu` + `x86_64` `gnu` (plain debug on `windows-aarch64` until ARM64 spy); (3) SimpleOS complete `P3 -> P4` using **SMF role-2 `dynload`** (`simpleos_smf_dynload.spl`, `loader_api.spl` `loader_dynopen_smf_library_bytes_for_arch`/`loader_dynsym`/`loader_dynclose`, `dynsmf_session.spl`, `dynsmf_component_bridge.spl`, `smf_enums.spl`) in plain debug until `bm_spy_emitter` lowering lands.
   - **Priority Tier 2 (deferred after Tier 1):** Linux `musl`, Windows `aarch64` `msvc`, BSD (`FreeBSD`/`OpenBSD`/`NetBSD`), `linux-riscv64` in plain debug (`--profile=dev --debug --no-strip`).
6. **Cross-References & SSpec Gates:**
   - Detail design: `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10)
   - Master plan: `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21)
   - System test plan: `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`
   - System specs: `test/03_system/app/compiler/feature/backend_host_static_dynlib_{common,linux,windows,macos,bsd,simpleos}_spec.spl`

## 7-Phase Bootstrap Architecture (2026-12-03, landed)

Plan: `doc/03_plan/infra/bootstrap/bootstrap_7phase_redesign_2026-12-01.md`.
See `doc/07_guide/tooling/bootstrap_options.md` and `doc/07_guide/tooling/phase3_phase4_shared_build.md` §8 for full flag tables:

1. **Main Entry & Launchers (`scripts/bootstrap/bootstrap.shs` + `.sh`/`.ps1`/`.cmd`):**
   - Orchestrates `scripts/bootstrap/phase1.shs`..`phase7.shs` and writes `<output>/summary.sdn` (`simple-bootstrap-summary-v1`).
   - **Default range = P4→P5** (`--from=4 --to=5`); **full bootstrap = P1→P5** (`--full`); explicit sub-ranges use `--from=N --to=N` (phases 6/7 require `--with-p6` / `--with-p7`).
   - **`--build-mode=file|phased`** (**`file` is DEFAULT** in `bootstrap.shs` / `phase3.shs` / `phase4.shs`, mapping to `--compile-mode=file|shard` in `build-phase3-phase4.shs`); `--dry-run` emits `PHASE_PLAN|phase=N|<argv>`; `--path-check` verifies alive action paths without compiling (`--simulate-host=<plat-cpu>` supported).
   - **Windows default = GNU ABI (`--mingw` / `llvm-mingw` UCRT; never GCC)**; `--msvc` (`clang-cl`) is opt-in.
2. **Phases 1–4 (`phase1.shs`..`phase4.shs`):**
   - **`phase1.shs`** (receipt-free): Rust seed + runtime archives (`phase1-seed.env`, `--cargo-features`, `--seed-dir`, `--fresh-cache`).
   - **`phase2.shs`** (receipt-free for Stage 2): Stage-2 trust root + Stage-2 compiler tests + optional P2-tail provenance-bound Stage-3 self-host check via `--produce-receipt=<typed-reason>` (`//bootstrap:stage3`).
   - **`phase3.shs`** *(protected)*: thin debug-only wrapper calling `phase4.shs --debug-only` with `SIMPLE_PHASE4_FROM_P3=1`.
   - **`phase4.shs`** *(protected)*: P4a debug compiler + debug backend dynlibs + `G-P4A-DYN-SPY-SANITY` + **P4a GPU provider dynload registry gate** (`scripts/check/check-gpu-provider-dynload-registry.shs`, running on Linux when `cc` + `src/runtime/runtime_native.c` exist or `SIMPLE_P4_FORCE_GPU_DYNLOAD_CHECK=1`, else logging `SKIP`) + content-keyed debug-build skip (`simple-phase4-debug-cache-v1`, cleared by `--invalidate=stage4|p4|debug|all` or `--fresh-cache`), followed by P4b static host-CPU `simple` (`src/compositions/backends_host_only`, fixed `--link-mode=one-binary`) + release backend dynlibs (`--needed-backends=auto|all|none|csv`) + Stage-5 tools + in-CLI `simple lint` check (`src/app/cli/lint_entry.spl`). Preserves `//bootstrap:stage4` receipt validation.
3. **Phase 5 Essentials & Authoritative Dynlib List (`phase5.shs`, protected):**
   - Base list only: 4 mandatory Stage-5 tools (`simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`, no opt-out) + 4 base essential apps (`devhub`, `caret`, `postgres_mimic_server`, `simple_web_server`; filterable with `--only=<csv>` or skipped via `--skip-apps` except under `--full`; `t32_mcp_server`, `t32_lsp_mcp_server`, `spipe-mcp`, `obsidian-lsp-mcp` excluded).
   - Owns the authoritative per-host backend dynlib list (`phase5.shs --list-backends`: darwin `c wasm vulkan opencl metal lean lua vhdl`; linux/windows `c wasm vulkan cuda hip opencl lean lua vhdl`; bsd `c wasm vulkan opencl lean lua vhdl`; simpleos `c wasm vulkan lean lua vhdl`) and writes `<output>/essentials/STATUS` (`<name>: ok|failed|not-built: <reason>`).
4. **Optional Phases 6 & 7 (`phase6.shs`, `phase7.shs`):**
   - Advisory phases exiting `75` with `SKIP: <reason>` (recorded in `summary.sdn`) when prerequisites are absent.
   - `phase6.shs` (`--with-p6`): Cranelift check via `scripts/check/check-cranelift-aot-aggregates.shs` (`SKIP` on unsupported arch, missing script, or absent P4 compiler).
   - `phase7.shs` (`--with-p7`): pure-Simple linker relink comparison — on Linux it first builds one program with each linker and compares them. Exits `75` with `SKIP: <reason>` without a phase-4 compiler; the full relink needs over 15 GB of memory and has no live receipt yet (todo 804).
5. **Protected Scripts & `bootstrap-from-scratch.sh` Compatibility Status:**
   - `phase3.shs`, `phase4.shs`, and `phase5.shs` carry top-12 `PROTECTED BOOTSTRAP SCRIPT` banners and are guarded by `scripts/check/check-protected-bootstrap-user-permission.shs` (`allow-protected-bootstrap-change`).
   - `scripts/bootstrap/bootstrap-from-scratch.sh` remains **hash-sealed** in `config/check/bootstrap_protected_scripts.sdn` (`fast-verify-bootstrap-scripts.shs --hashes-only`) and is actively delegated to by `phase1.shs`, `phase2.shs`, and legacy callers until end-to-end 7-phase verification (PR-G) and zero-caller retirement (PR-H). Prefer `scripts/bootstrap/bootstrap.shs` (or `.sh`/`.ps1`/`.cmd`) for new invocations.

## Python phase policy (owner, 2026-11-27)

Python is allowed only up to the point where Phase 2 is built and verified:
pre-p2 trust gates may stay Python, because judging an unverified Simple binary
with itself is circular. From Phase 3 on, everything is pure Simple
(`.spl`/`.shs`). A script used both pre-p2 and p3+ keeps its Python copy for the
pre-p2 path, gains a Simple twin, and every p3+ caller uses the twin
(duplication accepted; parity on identical inputs + runtime measured). Do not
change hash pins of pre-p2 trust gates. Census:
`doc/08_tracking/todo/python_phase_census_2026-11-27.md`.
Documented Python exceptions (owner default 2026-11-27, embedded-host or
protocol-bound, not ported): `scripts/tool/renderdoc-*.py` run inside
qrenderdoc's embedded interpreter (`import renderdoc`; no Simple host exists),
and `tools/jupyter/` (kernel wrapper, labextension shim, transport helper) is
Python because the Jupyter kernel protocol host is Python.

## Seed build script (2026-11-24)

`bin/simple.exe` is a legacy git-tracked seed and goes stale; do not commit new
seed binaries. Build one with `sh scripts/setup/build-seed.shs` (pinned nightly
from `rust-toolchain.toml`; Windows default = `x86_64-pc-windows-gnu` +
llvm-mingw UCRT clang, `--msvc` = msvc + clang-cl; clang elsewhere, never gcc;
`--locked --profile bootstrap -p simple-driver`, `SEED_JOBS` default 4). It
installs atomically to the gitignored `bin/local/simple.exe` (point
`SIMPLE_BINARY` at it); `--in-place` overwrites the tracked `bin/simple.exe`
and warns not to commit it. A locked target fails with exit 1 and no temp
left behind. The seed source revision goes to the untracked `<dest>.seed-rev`.
`SEED_FEATURES=vulkan,cuda` (comma-separated `simple-driver` cargo features,
default none, recorded in `<dest>.seed-features`) builds a seed whose hosted
`test` runs the GPU specs; the bootstrap script itself never passes GPU
features, and a self-hosted binary reaches GPU through the provider DSOs
(`doc/05_design/gpu_dynamic_backend_provider.md`), not seed features.
`--check` reports FRESH/STALE/DIRTY/UNKNOWN against the last commit and any
uncommitted change under `src/compiler_rust`/`src/runtime` (exit 0/1/1/2;
setup.shs prints it); `--selftest` runs 8 fixtures.

## Bootstrap Commands
```bash
# Fast zero-compile verification of protected bootstrap scripts + alive path matrix:
sh scripts/check/fast-verify-bootstrap-scripts.shs

# Canonical 7-phase bootstrap entrypoint (default: P4 -> P5, --build-mode=file, --needed-backends=auto):
sh scripts/bootstrap/bootstrap.shs
sh scripts/bootstrap/bootstrap.shs --full                                          # P1 -> P5 from Rust seed
sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --dry-run   # plan all 7 phases
sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --path-check
# Phased HIR/MIR/OBJ is forbidden unless explicitly allowed by the user:
# SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1 sh scripts/bootstrap/bootstrap.shs --build-mode=phased --invalidate=p4
sh scripts/bootstrap/phase5.shs --list-backends                                    # authoritative host dynlib list
# Windows launchers (GNU/llvm-mingw UCRT DEFAULT; --msvc opt-in):
#   scripts\bootstrap\bootstrap.cmd --dry-run
#   pwsh -File scripts\bootstrap\bootstrap.ps1 --msvc --dry-run

# Transitional compatibility entrypoint (hash-sealed in bootstrap_protected_scripts.sdn):
sh scripts/bootstrap/bootstrap-from-scratch.sh
sh scripts/bootstrap/bootstrap-from-scratch.sh --skip-seed        # require existing Phase 3+; never fall back to seed
sh scripts/bootstrap/bootstrap-from-scratch.sh --from-seed        # cold rebuild from Phase 1 Rust seed (--cold-bootstrap)

# Direct shared cross-platform Phase 3 / Phase 4 engine (defaults to --compile-mode=file, file -> obj):
sh scripts/bootstrap/build-phase3-phase4.sh --menu
sh scripts/bootstrap/build-phase3-phase4.sh --phase=p3 --compile-mode=file    # DEFAULT: file -> obj (SIMPLE_FILE_WORKERS=1)
sh scripts/bootstrap/build-phase3-phase4.sh --phase=p4                        # builds release `simple` + debug-xray `simple-debug` + Stage 5 tools
sh scripts/bootstrap/build-phase3-phase4.sh --phase=all
sh scripts/bootstrap/build-phase3-phase4.sh --path-check

# Windows .bat launcher (delegates to build-phase3-phase4.sh; mingw DEFAULT, msvc optional, file -> obj DEFAULT):
#   scripts\bootstrap\build-phase3-phase4.bat --phase=p3 --compile-mode=file
#   scripts\bootstrap\build-phase3-phase4.bat --win-config=msvc --phase=p3 --compile-mode=file

# Full bootstrap + deploy (historical warning preserved below):
scripts/bootstrap/bootstrap-from-scratch.sh --deploy
# WARNING: --deploy replaces bin/release/<triple>/simple with the STAGE4 CLI
# without any smoke gate. Verified broken 2026-06-11 (lint coredumps, test
# silent no-op, -c exit 1). After --deploy, ALWAYS smoke-test:
#   setsid timeout 30 bin/simple -c "print(1+1)"   # expect 2
#   bin/simple lint <any .spl>                      # must not core dump
# If broken, restore the working seed:
#   cp src/compiler_rust/target/release/simple bin/release/<triple>/simple.new \
#     && mv bin/release/<triple>/simple.new bin/release/<triple>/simple
# Windows:
scripts/bootstrap/bootstrap-windows.sh --deploy
# Windows default lane = llvm-mingw UCRT (gnu): clang + lld, compiler-rt + libunwind, NEVER GCC.
# Source the env setup FIRST (puts llvm-mingw first on PATH, requires clang/ld.lld/llvm-ar).
# MSVC (clang-cl) is the optional --msvc lane (needs VCINSTALLDIR/LIB). Never use GCC.
. scripts/setup/windows-gitbash-bootstrap-env.shs
# Manual stages:
cd src/compiler_rust && cargo build --profile bootstrap -p simple-driver -p simple-native-all
SIMPLE_BOOTSTRAP=1 src/compiler_rust/target/bootstrap/simple native-build \
  --source src/compiler --source src/lib --source src/app \
  --entry src/app/cli/bootstrap_main.spl -o build/bootstrap/stage2/<triple>/simple
```

## Redeploy #79 Key Findings (2026-07-11)

**Parse-Error Gate False Positives:** The phase-2 parse-error gate (checking
`par_had_error` flag) is structurally correct but currently false-positives on
speculative/fragment re-lex errors. Known open bug; fix in flight. Gate behavior
is sound for deployed binaries but may cause spurious bootstrap failures during
stage2 diagnosis.

**Driver Import Pattern:** `use lazy` dynload for the compiler driver was never
implemented. Bootstrap now imports `compiler.driver.driver` directly in
`bootstrap_main.spl`. If changing driver initialization, verify direct imports
still resolve.

**Native-Build Closure Discovery:** The native-build recursive dependency
tracer follows plain `use` imports but does NOT traverse `export use` shims.
Only direct imports trigger cascading closure collection. Plan closure manually
for re-exports if needed.

**Runtime Path Requirement:** `SIMPLE_RUNTIME_PATH` env var MUST point at the
seed target directory for hosted linking. The `--runtime-path` CLI flag alone
does not set it. Ensure the wrapper sets both when invoking native-build in
hosted mode (e.g., `SIMPLE_RUNTIME_PATH="$seed_target" bin/simple native-build`).

See `.claude/memory/ref_architecture.md` for detailed architecture.

## Reaching Stage 3 from a seed-rooted Stage 2 (site 20, closed 2026-09-13)

A trust-root Stage-2 lane (`--full-bootstrap --stop-after-stage2`, no receipt)
publishes the Stage-2 admission receipt and the sanity/provenance parent pair,
but until 2026-09-13 nothing invoked the LAST producer, so Stage 3 was
unreachable (`bootstrap-policy-error: reason-receipt-required`). Add the typed
reason to the same command and the planner receipt is produced for you:

```bash
sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap \
  --stop-after-stage2 --mode=dynload --jobs=half \
  --produce-stage3-receipt=verify-landed-compiler-fix
# -> bootstrap-policy: stage3-planner-receipt=<output>/stage3-planner-admission.receipt
# -> bootstrap-policy: resume with: ... --resume-stage3-from-admitted=<output> --bootstrap-receipt=<receipt>
```

The reason is yours to type — it is never defaulted and never invented; the
producer validates it against its own allow-list
(`bootstrap_planner_v2_reason_allowed`) and re-verifies the whole parent
authority before emitting anything. The flag is REFUSED (exit 64) outside the
trust-root Stage-2 lane rather than silently ignored, and a producer failure
fails the run leaving no receipt. Pinned by
`scripts/check/check-bootstrap-stage3-receipt-autowire.shs`.

## Deferring the Stage 2 compiler-test matrix (2026-12-07)

`--defer-stage2-compiler-tests` (opt-in; only with `--stop-after-stage2`, any
other combination or a repeat exits 64 before storage setup) builds,
sanity-admits and receipts Stage 2 — including `--produce-stage3-receipt` /
`--produce-managed-receipt` and the pinned source — but does NOT run the
matrix. It writes `<output>/stage2-compiler-tests/<platform>/deferred.env`
(`status=deferred`, bound to the candidate sha), prints
`VERDICT — DEFERRED: stage=stage2 ... matrix=not-run` and exits 0. The matrix
is not passed: managed resume (`verify-stage2-compiler-tests.shs` check) and
the legacy Stage 3/4 resumes (`--if-deferred`) refuse that output until
`admit-built-stage2-compiler-tests.shs` runs the full matrix there and
publishes the PASS receipt for the same candidate. The marker is never
deleted; a marker naming another candidate is refused. A later non-deferred run
into the same output removes it only after its own matrix PASS. Use it when the matrix
runs later anyway with longer budgets, so it runs once:

```bash
sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2 \
  --defer-stage2-compiler-tests --mode=dynload --backend=llvm --jobs=half --output=OUT \
  --produce-stage3-receipt=verify-landed-compiler-fix \
  --produce-managed-receipt=release-trust-verification
sh scripts/bootstrap/admit-built-stage2-compiler-tests.shs --source-root=PINNED \
  --output=OUT --platform=<triple> --backend=llvm --strategy=normal
```

Pinned by `scripts/bootstrap/tests/managed-stage2-tests-resume-test.shs`,
`receipt-reason-startup-test.shs` and
`scripts/check/admit-stage2-compiler-tests-lane-test.shs`.

## State 2026-10-25 (release/1.0.0)

Stage 3 runs from a frozen admitted Stage 2; source fixes need a Stage 2
rebuild. #4498 prescans all closure structs in the bootstrap-fixed MIR lane;
#4499 fixes inner `/src/` module naming; Windows links `ws2_32` + `mswsock`
(#4430).

Per-file src to obj is the DEFAULT (#4525 compiler, #4542 guide, scripts PR 2026-10-25): each module lowers to its own `aot-<hash>.o` in the per-module object cache under `SIMPLE_NATIVE_BUILD_CACHE_DIR`, codegen fans out over `SIMPLE_NATIVE_BUILD_THREADS` (scripts: host.sdn `max_build_jobs`), then all objects link into one binary. Stage 3 scripts pass `SIMPLE_BOOTSTRAP=` empty so the bootstrap_fixed shortcut is not forced; `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` opts back into the whole-program lane (hashed into the Stage 3 args). First-object proof: 9-module closure, 9 objects, first at 160 s, last at 174 s, binary runs. A full

Per-file pipeline flip readiness (P-F): unset `SIMPLE_FILE_WORKERS` takes `NATIVE_PER_FILE_PIPELINE_DEFAULT_V1` (`native_file_worker_v1.spl`, `"1"` since 2026-11-04: file-based src→obj is the DEFAULT); `SIMPLE_FILE_WORKERS=0` / `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` are per-invocation opt-outs. Never flip a shared default (config, script-global env, constant) to suit one build; pass the option at the call site with a why-comment. Stage 3 scripts pass a set value (0|1) through and hash it into the args receipt (unset = unchanged hash, resume-compatible; worker gets `per-file:fw=0|1`). Prove overlap with `sh scripts/check/check-per-file-overlap-receipt.shs <receipt dir>` (obj_done(A) < hir_start(B), first-object ms, objects/min). See `doc/07_guide/tooling/bootstrap_options.md`.
Stage 3 run of the per-file lane is not yet proven.
Exception (2026-11-13, owner request): Stage 3 reads `stage3_file_workers: 0` from tracked `config/bootstrap.sdn` (env `SIMPLE_FILE_WORKERS` overrides) until bug #8504 layers 2-3 are fixed; the resume's tree RSS cap now defaults to the admitted Stage 3 MemoryHigh (no private ceiling/cap pair) and its go-to-end follows `SIMPLE_BOOTSTRAP_GO_TO_END` (default 1). Table: `doc/07_guide/tooling/bootstrap_options.md` § "Repo-tracked bootstrap settings".

Shard knobs, `.spab` (`SIMPLE_FRONTEND_SPAB`, opt-in), DigestV1 (unknown algo =
miss) and the Lean cache gates: `doc/07_guide/tooling/bootstrap_options.md`.
*(2026-12-27 reconciliation: `build-phase3-phase4.shs`, all bootstrap/CI/release scripts, pure-Simple, and Rust seed default to `file -> obj` / `--compile-mode=file` / `SIMPLE_FILE_WORKERS=1`. Phased HIR/MIR/OBJ is disabled unless the user explicitly sets `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`.)*
Never `git stash`; never GCC on Windows.

**Independent oracle (2026-11-27):** a test oracle or fixture generator whose value is that it is NOT Simple (reference `hashlib`/`cryptography`/`sqlite3`, an independent HTTP/SigV4 checker) stays Python as the policy exception `INDEPENDENT_ORACLE`; census rows in `doc/08_tracking/todo/python_phase_census_2026-11-27.md`.
