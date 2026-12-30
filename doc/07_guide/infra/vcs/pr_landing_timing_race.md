# Landing a PR on `main` is a timing race, not a checklist

The mechanics of opening and merging a protected PR are already written down and
are not repeated here:

- `.claude/rules/vcs.md` § Push/land — the push/`gh pr create`/`gh pr merge`
  recipe, the two required checks, the `opened`-is-not-in-`pull_request_target`
  trap, and the "push only YOUR commit" scope rule.
- `.claude/skills/spipe.md` — the `gh workflow run review-admission.yml`
  dispatch, the two admission traps (a byte-identical `--body-file` fires no
  `edited` event; repeated edits cancel the workflow's own in-flight run), and
  the user-authorized emergency ruleset bypass.

This page covers only what those two do not: **why a correct recipe still fails
repeatedly, and the loop that gets around it.**

**A pending PR is not waiting for review — diagnose before waiting (2026-09-27).**
`spipe-vcs-v3-main` sets `required_approving_review_count: 0`, and every PR
here is self-authored, so no provider approval will ever arrive and none is
needed. When a PR sits `BLOCKED`, read the cause instead of waiting:
`gh api repos/ormastes/simple/rulesets/21573643 --jq '.rules[]|select(.type=="pull_request").parameters.required_approving_review_count'`,
`gh pr view <n> --json reviewDecision,statusCheckRollup` — a required context
`QUEUED` means runner starvation (cancel
in-progress runs whose PR is already merged or closed), a missing `SPipe Self Review Admission` means do the
self review: a **higher model than the authoring session** (Fable/Opus, effort
`high`+) reviews the exact head, posts it as `gh pr review --comment`, and on
zero P0/P1 dispatches the admission. Never park a self-authored PR "awaiting
review".

**Resolve your own PR — the author lands it; nobody else will.** PR approval is
impossible here (every PR is self-authored as `ormastes`; `gh pr review
--approve` always fails) and not required (count 0). So the agent that opened a
PR owns it until it is merged or closed:
1. Review the exact head at high effort with a higher model than the author
   (`claude -p --model claude-fable-5-1 "review PR #<n> ..."`); fix every P0/P1
   on the branch; post the review with `gh pr review <n> --comment`.
2. Draft -> `gh pr ready <n>`. Superseded/duplicate -> `gh pr close <n>
   --comment "superseded by #<m>"`.
3. Bring the branch up to date with `origin/main` (merge, keep both sides).
4. Fire the admission check: `gh pr edit <n> --body-file <f>` with a body that
   really differs (identical body = no event = no check-run).
5. Poll `gh pr view <n> --json mergeable,mergeStateStatus` every 20 s; merge
   with `gh pr merge <n> --merge --delete-branch` once `MERGEABLE` and
   `CLEAN|UNSTABLE`; on "base advanced" repeat 3-5.
6. Verify with `git ls-remote origin main`. Never end a session with your PR
   parked "awaiting review".

## Why it is a race

Three properties compose into one:

1. **The ruleset requires two checks with strict up-to-date.** `Code Idiom &
   Structural Ratchet Gates` (`.github/workflows/repo-hygiene.yml`) runs
   automatically on `pull_request`. `SPipe Self Review Admission`
   (`.github/workflows/review-admission.yml`) does **not** — on a
   `pull_request` its job is skipped, and the dispatch path is
   `workflow_dispatch` only.

   Per `.claude/rules/vcs.md` and `.claude/skills/spipe.md`, the *normal* path
   is that a genuine `edited`/`synchronize` event creates the check-run as
   **skipped**, and GitHub's rollup accepts a skipped required check — that is
   how PRs land routinely. Measured 2026-09-06 that did not happen: the gate
   sat `expected`/`queued` with no satisfying run, and only a dispatch cleared
   it. So do not assume either behaviour. Read `gh pr checks <n>`: if admission
   is already skipped or successful, you need no dispatch; if it shows
   `expected` with no run, dispatch it (step 2 below).
2. **Strict up-to-date means every advance of `main` invalidates your branch.**
   You must update-branch again, which pushes a new head, which re-runs check 1
   and re-invalidates check 2 (`review-admission.yml`'s `pull_request_target`
   job "Reset same-head admission immediately" exists precisely to do that on
   `synchronize`).
3. **`main` advances continuously and the runner queue is deep.** Measured
   2026-09-06: `main` advanced roughly every 5-10 minutes, 75 jobs were queued
   across 9 branches, and one PR's required gate sat `queued` for 17+ minutes.

So the window in which your branch is simultaneously up-to-date and has both
checks green is often shorter than the time it takes to earn them.

## What does not get you out of it

- **Auto-merge is disabled repo-wide.** You cannot queue the merge and walk away.
- **`--admin` alone does not bypass a *ruleset*** — only a listed bypass actor
  does (measured 2026-09-06 with `bypass_actors: []`: `Required status check
  "SPipe Self Review Admission" is expected.`). **Since 2026-09-28 the owner is
  listed with `bypass_mode: pull_request`**, so `gh pr merge <n> --admin --merge`
  now lands a reviewed PR without update-branch or the admission dispatch, but only
  after `Code Idiom & Structural Ratchet Gates` has passed on its head (owner,
  2026-12-30); direct push stays rejected.
  Recipe and rules: `.claude/rules/vcs.md` § "Force-landing a PR". The loop below
  remains the non-admin path.

## The loop that works

Ordering is mechanical, not stylistic — dispatching before update-branch wastes
the dispatch, because the update-branch push resets the admission.

1. **Update branch** to the current `main` (`gh pr update-branch <n>`, or rebuild
   your commit on `origin/main` per the scope rule in `.claude/rules/vcs.md`).
2. **Dispatch admission — only if `gh pr checks` shows it `expected` with no
   run.** If an `edited`/`synchronize` event already produced a skipped
   check-run, skip this step. Otherwise dispatch, only after step 1 has landed a new head, and only
   with the user's explicit instruction, since `self_attestation` is a claim in
   the repo owner's name:

   ```bash
   gh workflow run review-admission.yml --ref main \
     -f pull_request_number=<n> -f session_id=<session-label> \
     -f reviewer_model=<model> -f reviewer_effort=high -f self_attestation=PASS:0:0
   ```

   The dispatching actor must be the PR author.
3. **Poll BOTH checks**, not just the one you dispatched. `gh pr checks <n>` /
   `gh pr view <n> --json mergeStateStatus`. A green admission with a still-queued
   ratchet gate is not mergeable, and vice versa.
4. **Merge the instant both are green.** The published admission decision is
   short-lived — `doc/07_guide/infra/software_release.md` § Protected PR scoped
   self-review admission describes it as a ten-minute check that any push,
   retarget, ruleset change, diff drift, or expiry invalidates. Do not batch this
   step behind other work.
5. **On "base advanced", go back to step 1.** This is the expected outcome, not
   an error to investigate. Budget several full cycles.

## PR-path CI is required checks only (2026-09-27)

Outside the owner's admin PR merge, the two required contexts must report
fast. They used to wait hours behind ~300 queued runs because every PR push
fanned out to ~35 heavy workflows. Now:

- On a PR, only the required jobs run by default: `fast-gates` in its own
  one-job workflow `required-gates.yml` ("Required Gates") and the
  `review-admission.yml` broker. Every other `pull_request` /
  `pull_request_target` workflow listens for `types: [labeled]` ONLY, so an
  ordinary PR push (opened / synchronize / reopened) creates no run for it at
  all -- not even a skipped one. Its jobs also carry
  `if: github.event_name != '<event>' || contains(github.event.pull_request.labels.*.name, 'ci:full')`
  so adding some other label does not fire the matrix. `repo-hygiene.yml` has
  no PR trigger at all any more (main push + dispatch only).
- **Label `ci:full`** opts a PR into the full matrix (extended ratchet lane,
  bootstrap, platform tests, ...). Adding the label fires a `labeled` event,
  so the heavy lanes start without a push. They do NOT re-run on a later push
  to the PR: remove and re-add the label to re-run them. Path filters still
  apply to the labelled run.
- Every heavy lane still runs on push to `main` (PR-only workflows gained a
  `push: branches: [main]` trigger with the same `paths:`), so nothing is
  unenforced — it is enforced post-merge instead of pre-merge. The four
  workflows whose `push:` had no branch filter (aot-lane-fences, rtl-toolchain,
  rust-bootstrap-multiplatform, windows-build) now push-trigger on `main` only,
  so pushing a `work/*` branch no longer queues them twice.
- Every PR/push workflow has `concurrency` keyed on PR number or ref; test
  lanes use `cancel-in-progress: true` (latest commit wins, also on `main`),
  writers (`cache-main-writer`, `cache-promotion`, `release`,
  `t32-tools-release`, `candidate`, `macos-phase23-evidence`) keep `false`.


### Drift and the guard (2026-11-30)

Nothing enforced the rule above, and by 2026-11-30 thirteen workflows listened
for plain `pull_request` again. Measured on `release/1.0.0` PRs, 06:47-09:20
UTC, 40 completed runs of the required job (GitHub-hosted `ubuntu-24.04`; no
self-hosted runner is registered):

| part | median | max |
|---|---|---|
| queue wait (job created -> started) | 1144 s | 3307 s |
| job (started -> completed) | 145 s | 174 s |
| - checkout (sparse) | 23 s | 33 s |
| - xxhsum/LLVM provision + PR endpoint fetch | 14 s | 29 s |
| - gate step (84-row local tier, `--jobs 8` on 4 vCPU) | 95 s | 137 s |

The wait is the hosted-runner pool, not the job. In the same window 485 hosted
jobs started for 1137 runner-minutes: 152 jobs / 386 min were PR-event runs of
non-required workflows (Bootstrap Scripts Contract 244 min, Runtime Link
Completeness 112, Runtime File Copy Mode 17, Component Builds 8, XRay 5), 55
jobs / 130 min were the required job itself, and six Phase Ladder rung jobs
(five `workflow_dispatch`, one push; 340-minute timeout) held six slots for the
whole window. Live samples showed 8-10 jobs running while 5-7 required-gate
jobs sat queued.

- Seven of the thirteen have a push lane and are label-gated again:
  bootstrap-sanity-evidence, bootstrap-scripts-contract, component-build,
  macos-stage3-hir-memory, riscv-rtl-truth, runtime-file-copy-mode,
  runtime-link-completeness-platforms. A push lane is bounded to one run per
  workflow per ref by `cancel-in-progress`; a PR lane scales with the number of
  open PRs.
- Six are PR-only with narrow `paths:` and stay as they are, listed in
  `scripts/check/pr_workflow_label_gate_exempt.txt`: gating them on `ci:full`
  would leave them with no automatic run. Give one a push trigger, then gate it
  and drop its entry.
- `sh scripts/check/check-pr-workflow-label-gate.shs` (manifest row
  `local-pr-workflow-label-gate`, run by the required job) fails a PR that adds
  an ungated `pull_request` / `pull_request_target` workflow or a job that runs
  for any label. The job check is a presence check on the job-level `if:`.

Not fixed by this: the required job is still about 145 s of work once it has
a runner (the local tier grew from 10 rows to 84), and long
`workflow_dispatch` runs share the same pool as the required check.

## Hosted slots shared by the heavy workflows (2026-12-30)

The account runs 20 hosted jobs at a time over all its repositories. On
2026-12-30 all 20 were busy and one of them was a required check: of 16
required jobs created 03:37-06:21 UTC the wait was 1037 s (median) and 5505 s
(max), the job itself 236 s. A `max-parallel` limits one matrix of one run;
three ladders, an RC, its tools run and an SDK run still add up.

So every long build job of `phase-ladder-rung.yml`, `platform-wide-rc.yml`,
`platform-wide-tools-rc.yml`, `sdk-release.yml` and `windows-build.yml` holds one of seven slots, one per platform family, across
all workflows, runs and refs of this repository:

| slot `hosted-heavy-...` | platforms |
|---|---|
| `linux-x86_64` | linux-x86_64 |
| `linux-aarch64` | linux-aarch64, windows-aarch64 |
| `riscv64` | linux-riscv64, freebsd-riscv64, simpleos-* |
| `darwin` | darwin-arm64, darwin-x86_64 |
| `windows-x86_64` | windows-x86_64 |
| `windows-x86_64-msvc` | windows-x86_64-msvc |
| `freebsd` | freebsd-x86_64, freebsd-aarch64, and any name not listed |

- `queue: max` is required in each block. Without it a group keeps one waiting
  job and cancels the older one; with it up to 100 wait, first in first out.
  It must not be combined with `cancel-in-progress: true`.
- A new long job takes the slot of its platform. Do not add an eighth slot
  without taking one away elsewhere: simple-ide holds 3 (two spec slots and one
  short), simple-caret-suite 4 (three and one), simple-os and
  simple-engineering one per open branch. With one branch each that is 16 of
  20, which leaves 4 for required checks.
- A matrix over several slots has no `max-parallel`: waiting jobs of one
  platform must not hold back another platform.
- What gets slower: heavy runs that need the same platform take turns. From job
  times of 2026-12-28..30, one ladder plus one full RC needs about 34-54 h in
  the busiest slots, and a tools run adds 20-45 h per slot (partly estimated).
  A nightly therefore completes every second day or later, and a hand-started
  ladder or SDK run can wait a day or more behind queued tool shards.
- `schedule` uses the file of `main`, so a change here lands on `main` too.
- Outside the slots, so not in the 16: `release.yml` (a tagged release must not
  wait behind a nightly), short jobs (`resolve`, `select`, `publish`,
  installers), the daily 02:00-04:00 UTC workflows, and the lanes a push to
  `main` starts.

## A release PR that landed before its job ran (2026-12-26)

Most release PRs are merged before their required job gets a runner (47 of 56
runs measured). The live tip then contains the head, the merge to judge is the
live tip itself, and five such runs failed only because the tip moved in both
rounds. So before each round, and before the refusal after the last one, the
last step of the job (`scripts/check/release-base-revalidate.shs`) asks whether
the head is an ancestor of the live tip of the PR's own base (`ls-remote`,
complete history). If it is, the step ends with a verdict of its own, which it
also writes to the run's summary:

```
PASS — NOTE, nothing revalidated: head <h> is already in <branch> at <sha>; the job checked it on base <b>, <branch> has moved on
```

It judges nothing, and only this step ends: all other steps ran. The commit
must be contained, an equal tree does not count. A failed fetch or a rewound
line gives no NOTE, and an open PR is judged as before.

## Two tiers of the required job: `local` and `job` (2026-12-26)

Both are rows of `config/check/must_check_gates.sdn`, and both the job and the
landing run read them there. The difference is whose scripts run:

| tier | scripts | use it for |
|------|---------|------------|
| `local` | the base's copy | a check that a PR must not weaken for itself |
| `job` | the PR's own copy | selftests and fixtures, to catch a checker that the PR breaks |

The row list always comes from the base, so a PR cannot drop a row for itself.
The limit of tier `job`: it catches a checker that the PR broke, not one that
the PR weakened for itself. Choose the tier by that rule. A new row first runs
on the PR after the one that adds it. Taking a row out needs two landings,
first the row and then its script, because the base's list still names it.
Checks that need the data of the PR event (seals of the merge, size of the
merged tree, traceability, changed guide links) are steps of the workflow and
not rows.

Four groups in tier `job` judge the product and still run the PR's copy: the C
kernels of Engine2D, the ROCm provider, the end of a guarded child when its
parent dies, and the bootstrap scripts. Checker and code change together there,
and the base's copy would refuse such a PR.

```bash
sh scripts/check/run-gate-tier.shs --tier job --range BASE..HEAD --ref HEAD --base BASE --manifest-rev HEAD --jobs 8 --budget 600
```

## Notes

- Run the loop detached from anything slow. Every minute spent between step 3
  going green and step 4 is a minute in which `main` can move.
- `publish` is not a required check and fails on every PR; `UNSTABLE` is
  mergeable. See `.claude/rules/vcs.md`.
- A red job that is red for everyone is not yours. Diff your PR's failing job
  names against a recently merged PR before investigating.
