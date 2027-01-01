# Round-robin CI (branch tips, all platforms)

A small CI service for one Linux host. It cycles over the tip of every branch
that matches `ci.branches` (default `main release/*`). For each tip it builds
every target for every platform, then runs the test lanes, and records the
result per commit. When something breaks, `ranges` shows the last good and
first bad commits, and `bisect` narrows the range down to one commit.

| File | Role |
|---|---|
| `config/ci/round_robin.sdn` | branches, worker counts, platforms, targets, tests |
| `scripts/ci/rr/rr.shs` | scheduler, workers, GitHub poller, `ranges`, `bisect`, `status` |
| `scripts/ci/rr/lib.shs` | config parsing, content keys, ledger |
| `scripts/ci/rr/common-tests.shs` | checks run on every build artifact (format/CPU per triple, manifest, `--version` smoke test) |
| `scripts/ci/rr/selftest.shs` | end-to-end test on a fixture repo (2 essential + 2 other targets) |
| `.github/workflows/rr-remote-build.yml` | remote leg for Windows MSVC and macOS (dispatch only) |

## Run it

```sh
sh scripts/ci/rr/selftest.shs                 # 33 checks, ~30 s, needs clang + git
sh scripts/ci/rr/rr.shs start                 # background: scheduler + workers + gh poller
sh scripts/ci/rr/rr.shs status                # queues, running jobs, tip result per target/platform
sh scripts/ci/rr/rr.shs ranges                # BROKEN rows: FIRST BAD <commit> or a good..bad range
sh scripts/ci/rr/rr.shs bisect -b main -t compiler -p x86_64-unknown-linux-gnu
sh scripts/ci/rr/rr.shs commit <sha|branch> [-t T] [-p P] [--queue]   # one commit's record
sh scripts/ci/rr/rr.shs stop [--graceful]
```

State lives in `build/ci-rr/` (ignored by git):
- `ledger.tsv`: one row per branch, commit, target, platform and status
- `results/<key>.status`
- `logs/<key>.log`
- `artifacts/<key>/`
- `status.txt`: rewritten on every scheduler pass, so it can be served as a static page

## How it decides what to run

- **Round robin.** On every pass (`poll_seconds`) the scheduler fetches only the
  matching branches into a bare mirror and queues jobs in priority order:
  essential tier first, then target and platform order, then the branch's turn.
  The branch order rotates on each pass, so no branch starves. Build jobs and
  test jobs go to separate queues: `build_workers` take builds and
  `test_workers` take tests. A test is queued only after its build dependencies
  have passed for that commit.
- **No change, no rebuild.** A job's key hashes the git tree hashes of the
  target's `inputs:`, plus its command, the platform's `env:`, the common test,
  and its dependencies' keys. If a commit doesn't touch a target's inputs, the
  key stays the same, so the earlier result and binaries are reused. The ledger
  row for that commit is marked `cached` and nothing runs. Two branches at the
  same tree share results.
- **Stale tips.** If a branch moves, queued jobs for its old tip are dropped.
  Jobs that are already running, and bisect jobs, are kept.
- **Statuses.**
  - `pass`, `fail`: stored per key.
  - `skip`: the platform's `requires:` isn't met, or the test has no way to run
    that platform's binaries. Never counted as a breakage.
  - `blocked`: a dependency failed.
  - A cached `fail` isn't retried. To forget it after an infrastructure problem,
    run `rr.shs retry <key>` or `rr.shs retry --failed`.

## Finding the broken commit

`ranges` walks each branch's first-parent history (`history_depth`). A commit
whose key equals a known result has that result without being built. That's
why a docs-only commit after a breakage is known bad for free. Each broken
target and platform is reported one of two ways:
- `FIRST BAD <commit>`, when the commit before it is known good;
- a `good..bad` range listing the untested candidate commits.

`bisect` queues the middle untested candidate, plus any dependencies it needs,
at the highest priority. Repeat `ranges` and `bisect` until one commit is left.

## One commit's build/test record

`rr.shs commit <rev>` prints every target and platform result for that commit.
`<rev>` can be any sha (it is fetched from origin if the mirror doesn't have
it, even off-branch) or a branch name. It doesn't need the commit to have been
built itself. A result recorded for another commit with the same content key
applies, and the row says `via <commit> (same inputs)`. Each row shows the
status, the time taken, the reason for a failure, and the log path.

- Exit codes: 0 means everything passed or was skipped, 1 means something
  failed or was blocked, and 3 means some results are still missing.
- With `--queue`, the missing targets (plus any dependencies that are missing)
  are queued ahead of the round robin. The command returns immediately; rerun
  it later to read the result.

## Never slowing PRs

The round-robin is background work, so it gives way to everything else:
- **GitHub runners.** Before sending any job to GitHub, the poller checks the
  repo's queued runs. If any `pull_request` run is waiting for a runner, or
  more than `gh_max_queued` runs (default 0) are queued, it sends nothing that
  round. The jobs stay in the local queue until GitHub runners are idle.
  `gh_yield_to_pr: 0` turns this off.
- **The local host.** Every job runs under `nice -n 19` and `ionice -c 3`
  (idle I/O class) when those tools exist, so PR authoring, pushes and local
  checks keep their CPU and disk. `low_priority: 0` turns this off.
- **No hooks.** Nothing runs on push or on a PR. The service only fetches,
  and you only call `rr.shs` when you want to.

## Platforms

| Platform | Runner | Notes |
|---|---|---|
| `x86_64-unknown-linux-gnu` | local | host; builds, tests, smoke runs |
| `aarch64-unknown-linux-gnu` | local | cross build; set `run:` to a qemu wrapper to run its tests |
| `x86_64-pc-windows-gnu` | local | cross build with llvm-mingw (`bootstrap-prereqs.shs install-llvm-mingw`); skipped until it is installed |
| `x86_64-pc-windows-msvc` | gh `windows-2025` | clang-cl, pinned LLVM 23.1.1, `ilammy/msvc-dev-cmd@v1`, `/usr/bin/link` hide, shared `scripts/ci/windows-msvc-worker.shs` preflight |
| `aarch64-apple-darwin` | gh `macos-15` | native build, tests and smoke test |
| `x86_64-apple-darwin` | gh `macos-15-intel` | experimental tier |

For `gh` platforms, the poller dispatches `rr-remote-build.yml` with the commit,
target, platform and key, at most `remote_slots` at a time. It finds the run by
its title `rr <key>` and downloads the `rr-<key>` artifact (status, log,
binaries) into the same ledger. Inside the run, `rr.shs run-one` builds any
missing dependencies first. The per-platform artifact store is kept in
`actions/cache`, so a test job reuses the compiler built by an earlier run.

The Linux host needs `gh` signed in with permission to dispatch workflows on
this repository (`actions: write`). The workflow must exist on
`gh_dispatch_ref` (`main`).

## Processes and sizing

`start` launches these on the host:
- one scheduler, which only runs `git fetch` and plans jobs;
- `build_workers + test_workers + any_workers` heavy workers;
- one GitHub poller, if any platform uses `gh`.

Each worker runs bootstrap with `--jobs = ncpu / workers`, so raising the
worker counts adds parallel jobs without oversubscribing the CPUs. The defaults
are 2 build + 2 test workers locally and up to 4 GitHub jobs. Raise them when
the host has spare memory. Each worker keeps its own git worktree under
`build/ci-rr/ws/`, so builds are incremental. Set `clean_workspace: 1` to start
every job from a clean checkout.

## Adding a target

```sdn
target my_tool:
    tier: other              # essential targets are always scheduled first
    kind: build              # or test
    platforms: host aarch64-apple-darwin   # all | host | list
    deps: compiler           # `compiler@host` = use the host build of the dep
    inputs: src/app/my_tool src/lib        # paths whose change triggers a rebuild
    run: {bin:compiler} build --target=//tools:my_tool
    collect: build/targets/my_tool         # copied into the artifact store
    bin: my-tool{exe}
    smoke: my-tool                         # common test runs `my-tool --version`
```

Placeholders:
- `{triple}`, `{exe}`, `{jobs}`, `{run}`
- `{out}`: a fresh per-job output directory
- `{ws}`: the worktree
- `{art:dep}`, `{bin:dep}`: the dependency's stored artifact directory and its binary

## Integration with Simple CI 20-Slot Policy (2027-01-01)

Landed on `release/1.0.0` (with CI config/scripts/workflows synced onto `main` via PR #22870, `c56cf9079f98`):

- **20-slot policy & controller (PR #22857, `3e9f85996d50`):** `config/ci/simple_ci_policy.sdn` defines 20 unique named slots (`max_standard_jobs: 20`, `max_macos_jobs: 5`, `max_macos_spare_jobs: 1`, 600s budget `45+75+420+60`). `scripts/ci/simple-ci-plan.shs` adds `validate-policy`, `plan-pr`, atomic generation-fenced `slot-acquire`/`slot-release`/`slot-reconcile`, and numeric SemVer `select-release-tag`. `.github/workflows/simple-ci-controller.yml` runs report-only dry-runs on GitHub.
- **Pure-Simple implementation (PR #22869, `03bb68b706b5`, `release/1.0.0`):** `src/app/ci/{slot_ledger_v1,check_plan_v1,execution_receipt_v1,server_v1,main}.spl` implements the same contract in pure Simple extending `ci_v1.spl` and `pipeline_runner.spl` (`validate-policy` PASS, `ci_server_v1_spec.spl` 14/14 PASS on `rc-1.0.0-rc.86`).
- **Windows MSVC worker parity (PR #22856, `be39dd7403a5`):** `scripts/ci/windows-msvc-worker.shs` (`preflight` + Job Object `run-task`) aligns `windows-build.yml`, `rr-remote-build.yml`, and `platform-wide-rc.yml` on `windows-2025`.
- **LAN coordinator & GH readiness (PR #22868, `b583adb9f97f`):** `config/ci/ci_home_arpa.sdn`, `scripts/ci/setup-ci-server.shs`, `scripts/ci/setup-windows-msvc-worker.shs`, and `scripts/ci/check-gh-ci-readiness.shs`. Live remote writes remain gated on 6 GitHub secrets, 2 repo vars, physical `ci.home.arpa`, and central KMS/Authenticode signer deployment.
