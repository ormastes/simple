---
paths:
  - "**"
alwaysApply: false
---
# Version Control

- Use **jj** (Jujutsu) as primary VCS, colocated with git (plain `git` when jj is absent)
- **Land via pull request — direct pushes to `main` are rejected server-side.**
  Since 2026-09-05 the `spipe-vcs-v3-main` ruleset (`.github/rulesets/`) requires a
  PR and two required status checks: `git push origin <sha>:main` fails with GH013
  even for a one-commit fast-forward. Auto-merge is disabled on the repo.
  **Force-land = admin PR merge (since 2026-09-28).** The ruleset's only bypass
  actor is the owner with `bypass_mode: pull_request`
  (`admin_merge_bypass: owner_pull_request_only` in `.spipe/policy/vcs.sdn`,
  pinned by `check-github-policy-projection.shs`). So `gh pr merge <n> --admin
  --merge` lands a reviewed PR that is `BEHIND`, once its required check is green, while a
  direct push to `main` stays rejected. Recipe: see § "Force-landing" below.
- **Topic branches exist only to carry a PR.** No long-lived feature branches; the
  branch is deleted at merge. **`.spipe/policy/vcs.sdn` is the canonical source
  for this** — read it, not this prose, when the two disagree. Its
  `authoring.ordinary_change` block requires `branch_pattern: work/*`
  (so name the branch `work/<topic>`, NOT `<area>/<topic>`),
  `unique_branch: required`, `unique_workspace: required`, and
  `main_worktree: read_only` — ordinary changes are authored in their own
  workspace, not by committing in the shared main worktree.
  `direct_protected_ref_update: deny` is the same rule the server enforces.
  The `server_profiles.standard` block names the two required checks and
  `approving_reviews: 0`, matching the ruleset.
- Commit: `jj commit -m "message"` (auto-tracks all changes, no staging needed)
- Push/land (`land.shs` still gates the rules.sdl quick-group against COMMITTED
  content; run it first, then):

  ```bash
  git push origin <sha>:refs/heads/<topic>          # only YOUR commits — see "Scope" below
  gh pr create --base main --head <topic> --title "..." --body-file <file>
  gh pr edit <n> --body-file <file>                 # REQUIRED once: fires the admission check (below)
  gh pr merge <n> --merge                           # when mergeStateStatus is CLEAN or UNSTABLE
  git push origin --delete <topic>
  ```

  **Required checks:** `Code Idiom & Structural Ratchet Gates` (runs on
  `pull_request`) and `SPipe Self Review Admission` (`.github/workflows/review-admission.yml`).
  The admission workflow's `pull_request_target` types are `[synchronize, edited,
  closed, reopened]` — **not `opened`** — so a freshly opened PR sits `BLOCKED` with
  no admission check-run at all. Any `edited`/`synchronize` event creates it; for
  that event the job is skipped, and a *skipped* check-run satisfies the ruleset
  (how PR #375 and #379 landed). `publish` is NOT required and fails on every PR
  (runner has no `bin/simple`) — `UNSTABLE` is mergeable.
  **Timing:** the recipe above is correct and still fails repeatedly, because
  strict up-to-date races `main`'s own advance rate. Measured 2026-09-06 the
  admission check did NOT arrive as a skipped run and had to be dispatched —
  read `gh pr checks` rather than assuming either behaviour. Auto-merge is off
  repo-wide. The update-branch -> dispatch -> poll-both -> merge-now ->
  retry-on-"base advanced" loop, with measurements, is in
  `doc/07_guide/infra/vcs/pr_landing_timing_race.md`.
  **(2026-09-12) `mergeable: MERGEABLE` is not enough — waiting for
  `mergeStateStatus: CLEAN` before merging can hang forever under a busy
  queue.** `CLEAN` requires the branch to be reported up to date AND every
  required check green at the SAME poll, which a fast-moving `main` and a slow
  admission dispatch may never both satisfy simultaneously. Do not spin on
  `CLEAN`; merge as soon as `mergeable: MERGEABLE` holds together with
  `mergeStateStatus` in `{CLEAN, UNSTABLE}` per `gh pr view <n> --json
  mergeable,mergeStateStatus`, retry on a "base advanced" merge failure by
  re-running the update-branch -> dispatch -> poll loop above — or skip the
  loop with the admin PR merge once the code check is green (§ "Force-landing").
  **Reviewing someone else's PR:** a stale merge snapshot can DELETE landed work
  with no merge conflict and no failing check. Detection recipe:
  `doc/07_guide/infra/vcs/stale_merge_snapshot_rewind.md`.
  **Scope:** with many sessions sharing one clone, local `main` carries other
  sessions' unpushed commits. Do not push the branch tip; rebuild only your commit
  on `origin/main` (`git read-tree origin/main` into a temp `GIT_INDEX_FILE`, add
  your blobs, `git write-tree`, `git commit-tree -p origin/main`) and push that sha.
- Fetch: `sj raw jj git fetch && sj raw jj rebase -d main@origin` (git: `git fetch origin`)

## Force-landing a PR (verified 2026-09-28)

Measured: `bypass_actors: []` made every ready PR sit `BEHIND` forever (8 of 8
green, none landable). The owner PR-only bypass fixes that without opening
direct push. Proven on PR #1818 (merged while `BEHIND`, `242b168bef3`).

```bash
gh api repos/ormastes/simple/rulesets/21573643 --jq .bypass_actors   # expect owner, pull_request
gh pr diff <n>                                    # 1. real review: bugs, swept-in files, rewinds
git fetch origin main && git diff origin/main...<head> --stat   # 2. PR's own delta only
gh pr review <n> --comment -b "..."               # 3. self-authored: --approve always fails
gh pr merge <n> --admin --merge                   # 4. lands past BEHIND; required check must be green
git ls-remote origin refs/heads/main && git push origin --delete <branch>   # 5. verify + clean
```

Directly before step 4 run `git fetch origin <base> && git merge-tree --write-tree origin/<base> <head>`
and on exit 1 sync the PR first (`sh scripts/vcs/gh-pr-sdn-sync.shs <n>`): GitHub merged
three PRs whose reseals crossed without reporting the conflict (#20533, #20649, #20655)
and left two seals on the release line. `pr-fix-land.shs` does this itself.

**Release lines too (2026-09-28).** `spipe-vcs-v3-release-lines` (`release/*`)
carries the same owner PR-only bypass. `SPipe Self Review Admission` is a
user/LLM review, not a hard lock: every push to `main` or `release/**`
invalidates it on ALL open PRs (`review-admission.yml` push trigger) and it
expires after 10 min, so under parallel landing it never stays green. The owner
reviews and overrides with `--admin` instead (first used on release PR #1863).

**Wait for the required check (owner, 2026-12-30).** Merge only when `Code Idiom &
Structural Ratchet Gates` has PASSED on the PR head. Pending, cancelled, skipped or
missing is not green; a merge cancels a waiting run, so the check never happens.
This replaces the earlier permission to land over pending checks. `pr-fix-land.shs`
refuses otherwise; the base merge it makes itself is not waited for.

**Enforced by GitHub (owner, 2027-01-02).** The ruleset `owner-required-check-no-bypass`
(id 31083031) covers `main` and `release/*`, requires `Code Idiom & Structural Ratchet
Gates` and has no bypass actor: `--admin` still lands a PR that is `BEHIND`, but not one
whose check is pending, failed or missing. On that day #23025 and #23030 were merged
before their check ended; both failed, and the second turned every later PR red. It is not
strict, so it does not bring back the `BEHIND` livelock. Its name must not begin with
`spipe-vcs-v3-`: `github-policy.shs verify-live` refuses an extra ruleset of that family.
If the CI itself is broken, only the owner can switch the rule off, in the repository settings.

Rules: never force-land a PR whose checks are **failing** (only behind),
never ANOTHER session's active draft (newest commit < 20 min, or its body names
an unmet evidence precondition) — your OWN finished draft: `gh pr ready`, then
land it; and never without step 1-2 — a
bypassed merge skips the strict up-to-date re-run, so the stale-snapshot class
(`doc/07_guide/infra/vcs/stale_merge_snapshot_rewind.md`) is on you. If the
projection ever drops the bypass, `github-policy.shs verify-live` shows the drift;
re-apply with `github-policy.shs apply-live --yes`.

## When `jj git push` fails ("External git program failed")

Origin's HTTPS token is dead. Push the topic branch over SSH instead, then open the
PR as above. **Do not push to `refs/heads/main` over SSH** — the ruleset rejects
that path too (superseded 2026-09-05; the old direct-to-main recipe here no longer works).

```bash
TIP=$(jj --ignore-working-copy log -r '@-' --no-graph -T 'commit_id')
GIT_SSH_COMMAND="ssh -o BatchMode=yes -i ~/.ssh/id_ed25519_this_mac" \
  git push git@github.com:ormastes/simple.git "$TIP":refs/heads/<topic>
GIT_SSH_COMMAND="ssh -o BatchMode=yes -i ~/.ssh/id_ed25519_this_mac" jj --ignore-working-copy git fetch
```

Always verify with `git ls-remote` after a merge — a clean-looking exit is not proof the content landed.

## Rebase conflict loop (root-first)

Parallel agent sessions force-push main continuously; a rebase can conflict a whole chain. Never resolve at the tip — resolve the ROOT and let descendants auto-rebase, looping until empty:

```bash
jj --ignore-working-copy log -r 'roots((main@origin..@) & conflicts())'   # find root
jj --ignore-working-copy restore --from <chosen-side> --to <ROOT> <paths...>
```

Side policy is per-path: paths whose latest truth is local restore from the pre-rebase local tip sha; paths already superseded upstream restore from `main@origin` (verify by symbol-grep on origin first). `--ignore-working-copy` is required — it skips the WC snapshot and dodges "Concurrent checkout" races.


## Pushing a release tag

`git push origin refs/tags/vX.Y.Z[-pre.N]` goes through the same pre-push hook
as a branch push, and **needs no `--no-verify`** as of 2026-09-07.

A tag push carries zero new commits, so every range-scoped gate is vacuous on
it: the range resolves to 0 commits and the guards correctly answer `ERROR —
nothing was checked` (exit 2) rather than a false pass. Until this was fixed the
first blocking row killed the push — measured pushing `v1.0.1-beta.1`,
`BLOCKING gate push-conflict-markers failed (exit 2)`, on a commit that was
already on `origin/main` and had already passed those same gates through PRs
#457 and #458. The only way through was `--no-verify`, which disables *every*
gate rather than only the vacuous ones, on the one push where provenance matters
most.

`check-push-must-pass.shs` now recognises `refs/tags/*` and admits it **fail
closed**, on one condition it verifies rather than assumes:

```
push-must-check: tag refs/tags/vX.Y.Z -> <commit> is already published on
                 refs/remotes/<remote>/main; 0 new commits, range gates do not apply
```

The tag is admitted only when its target commit is already an ancestor of the
push remote's `main` — i.e. the content was gated when it landed through a PR. A
tag pointing at unpublished content is **refused**:

```
tag refs/tags/vX.Y.Z points at <commit>, which is not published on
refs/remotes/<remote>/main; land the commit through a pull request first
```

That is deliberate. A tag push is not an admission path for content that has
never been through the gates, and this is what stops "skip the checks for
releases" from becoming a hole. The conflict-tree union still runs over the tag
in every case, because it is not range-scoped.

Consequences for the release flow:

- fetch first — the check needs `refs/remotes/<remote>/main` to exist locally,
  and says so instead of failing open if it does not;
- tag the commit that is already on `main`, never a local-only commit;
- if you see the refusal, the fix is to land the commit, not to bypass the hook.

### Verified end to end, and one trap

Proven on 2026-09-07 against the real remote through the installed hook, with
no `--no-verify`:

```
push-must-check: tag refs/tags/<probe> -> fd22bf49c05 is already published on
                 refs/remotes/origin/main; 0 new commits, range gates do not apply
 * [new tag]     <probe> -> <probe>
```

**Never use a `v`-prefixed name for a throwaway or probe tag.** Two rulesets
cover `refs/tags/v*`: `spipe-vcs-v3-version-tag-creation` (rule `creation`) and
`spipe-vcs-v3-version-tags` (rules `update`, `deletion`, `non_fast_forward`).
The second lists **no bypass actors**, so a `v*` tag is immutable the moment it
exists — `git push origin --delete` returns:

```
remote: error: GH013: Repository rule violations found for refs/tags/<name>.
remote: - Cannot delete this tag
```

Not even the repository owner can remove it without first editing or deleting
that ruleset. A mistyped or throwaway `v*` tag is therefore permanent. The
verification above was run with such a name and left
`vgate-probe-004312` behind, which is why this paragraph exists; see
`doc/08_tracking/bug/stray_vgate_probe_tag_2026-09-07.md`. Probe with a name
that does not start with `v` (e.g. `probe-tag-gate`), which no ruleset covers
and which deletes cleanly.
## Promoting a release line onto main (2026-11-27)

A release line that absorbed main and moved on cannot land on main through the
range gates: `main..release/<x.y>` was 21,916 commits and +4.6% files on
2026-11-27, against a 64-commit bound and a ±0.15% size band, although every
one of those commits was gated when it landed on the release line. Like a tag
push, such a promotion carries **0 unreviewed commits**, and it is admitted the
same way — fail closed, on conditions that are verified, never by branch name.
`scripts/check/release-promotion-admission.shs` is the one predicate; the push
dispatcher (`check-push-must-pass.shs`) and the required `fast-gates` job both
call it and admit on exit 0 only:

1. the base is `main` (push: `branch.<b>.merge` is exactly `refs/heads/main`;
   CI: the PR's base ref);
2. the head is published on a versioned `release/<x.y>` of the **live** remote
   (`git ls-remote`, never a local tracking ref): it is that tip or an ancestor
   of it; or its tree is byte-identical to the tree of that **tip** (never an
   interior commit), the tip itself descends from main, and
   `git rev-list <head> --not <main> <tip>` is exactly the head — an extra
   parent would smuggle unreviewed history in behind an identical tree;
3. live `main` (and the PR's base sha) is an ancestor of the head, so nothing
   of main is dropped or re-merged.

```
PASS — release promotion: <head> tree == published release/<x.y> <head>; 0 unreviewed commits
PASS — release promotion: <head> tree == published release/<x.y> tip <tip>; the head is 1 new commit carrying that tree, 0 other unpublished commits
NOT ADMITTED — <reason> (normal gates apply)
```

On admission the range-bound checks are skipped (commit bound, per-commit size
band, range scans, the `local` tier rows, the push ledger), and the verdict
says so by name: `... ref(s) admitted as a RELEASE PROMOTION (range gates and
ledger NOT run for them; ...)`. The promoted tree is still checked: the
conflict-tree guard; the tree-size guard's absolute 90,000/150,000 band,
duplicate-entry, `src/` band and path-floor checks (`--push-tip`); every sealed
`*.sdn` against its seal (`check-sdn-crc32-sealed.shs --rev`); and conflict
markers in every file that differs from main. Anything not admitted — an extra
commit on top, an extra parent, an interior or pre-merge release tree, main
ahead of the release line, a commit that exists only locally — runs the normal
gates and fails them.

```bash
git fetch origin main 'refs/heads/release/*:refs/remotes/origin/release/*'
git rev-list --left-right --count origin/main...origin/release/<x.y>   # left MUST be 0
git branch work/release-into-main-<date> origin/release/<x.y>
git config branch.work/release-into-main-<date>.remote origin
git config branch.work/release-into-main-<date>.merge refs/heads/main
sh scripts/check/release-promotion-admission.shs --base-ref main \
    --head "$(git rev-parse work/release-into-main-<date>)" --remote origin   # expect PASS
git push origin work/release-into-main-<date>
gh pr create --base main --head work/release-into-main-<date> ...
gh pr merge <n> --admin --merge        # once the required check is green
git fetch origin && git diff --stat origin/main <promoted sha>   # must be empty
```

If left is not 0, merge main into the release line through an ordinary PR
first. In CI the verdict is computed in a private commit-only scratch
repository (~60 s for an admitted promotion, ~4 s for an ordinary main PR),
bound to the checked-out tree with `--expect-tree`, by the predicate **as
committed at the PR's base** — a PR cannot edit the script that admits it. The
one exception is a base that does not carry the script at all (the first
promotion, which brings it to main): the checked-out copy runs and the log
says `NOTE — base <sha> has no release-promotion predicate`. `--selftest`
(25 fixtures) runs in the required job on every PR.

Limits, stated rather than closed:

- **`release/*` has no creation rule.** `spipe-vcs-v3-release-lines` governs
  updates to an existing line, not who may create `release/<new x.y>`. Anyone
  who can push a new versioned release branch could create a line that then
  vouches for its own content. The admission trusts "published on a live
  versioned release line"; it does not prove that line was itself gated.
  Closing this needs a ruleset change, which is an owner decision.
- **An admin merge while `BEHIND` carries the usual risk.** If main advances
  after the PR is cut, the merge is no longer a pure promotion: GitHub merges
  the two lines and the result is a tree no gate saw. Admission is evaluated
  at CI time against the main of that moment. Confirm
  `git rev-list --count <head>..origin/main` is 0 immediately before
  `gh pr merge --admin --merge`, and re-sync the release line if it is not.

## Tree-identical sync merge (0-file range, 2026-12-05)

Step 1 of a promotion merges `main` into the release line. When the release
line already carries all of main's content the merge is **tree-identical** to
the release tip, so its range changes 0 files — and
`push-private-import-baseline` (`check-private-import-baseline.shs --range`)
refused it as `ERROR - nothing was checked (range changes 0 files ...)`.
Opening the sync as `--head main` instead does not work either: the required
check then judges main's own tip against the release tip (113 "removed" `rt_*`
symbols and 17 "rewinds" on #14368), not the merge result.

The gate now admits a 0-file range **fail closed**, on one verified condition:
the pushed tip is a merge commit whose tree is byte-identical to its **first**
parent, and **every** parent is the tip of, or an ancestor of, `main` or a
versioned `release/<x.y>` on the **live** remote (`git ls-remote` of
`MUST_CHECK_PUSH_REMOTE`, else `origin`; never a local tracking ref). Requiring
every parent, not only the identical one, stops a `-s ours` merge from
smuggling unpublished history in behind an identical tree. First parent only:
a merge whose tree equals parent 2 (`commit-tree main^{tree} -p rel -p main`)
drops what only the release line carried -- a stale-snapshot rewind:

```
PASS - tree-identical merge: <new> tree == first parent <p>, published on origin refs/heads/release/1.0.0 (<tip>); all 2 parents published (live ls-remote); 0 files changed, range checks do not apply
```

Every other 0-file range stays `ERROR` (exit 2): an empty non-merge commit, a
merge with any unpublished parent (identical or side), a parent only on a
`work/*` or non-versioned `release/<name>` branch, or one known only through a
local `refs/remotes/...` ref. `--selftest` pins these cases (the positive one
through an ancestor of `release/9.9` plus `main`'s tip). Push the sync merge on
a `work/<topic>` branch with upstream `release/<x.y>`, as any other
release-line PR.

The same predicate (shared: `scripts/check/lib/tree-identical-merge-admission.shs`)
also admits such a tip in `check-no-stale-snapshot-rewind.shs`, which otherwise
scans main's interior commits arriving through parent 2 (#14421 failed on 17
"rewinds" in `e4ce64e689f`), for two-dot ranges only (a three-dot range's left
side is never checked). Every commit below an admitted tip is already
published history and the tip adds no content, so nothing can be rewound:
`PASS — 0 commit(s) checked: tree-identical merge: ...`. Any other range is
scanned as before. Note the required CI job runs the **base's**
`scripts/check` (`run-trusted-base-gate.shs`), so a gate fix only takes effect
on PRs opened after it lands on the base.

A live tip that is not in the local clone (CI's shallow checkout while
`main`/`release` advance mid-run; #14421 failed twice that way) is fetched,
bounded by a 120 s timeout and tried once per sha, with **no** `--depth` (a depth
fetch moves the shallow boundary and cuts history the later scans need), no
ref or FETCH_HEAD written. A failed fetch
means that ref does not admit (fail closed).

**Base anchor (2026-12-05).** "Tree == first parent, every parent published"
was not enough: `commit-tree OLD^{tree} -p OLD -p TIP` (a stale checkout that
merged the tip with `-s ours`) satisfies it with `OLD` an old commit of the
line itself, and landing it rewinds the line from `TIP` to `OLD`. The rewind
gate answered `PASS — 0 commit(s) checked ... nothing can be rewound`; without
the admission its scan passed too, because it judged a merge against its first
parent only (an empty diff). Both are fixed:

- the admission takes the range base and requires the first parent to be
  anchored on it: the first parent **is** the base; or (the line advanced
  after the merge was cut) the first parent is an older commit of the base's
  history, the clone is not shallow, and no other parent carries base history
  the first parent lacks. No base, an unanchored first parent, or a first
  parent *ahead* of the base (the commits between them, published on another
  line, do change the line the range lands on): refused, the scan runs;
- the rewind scan judges a merge against its first parent **and**, for every
  parent that carries base history the first parent lacks (`base_side_parents`
  in the shared library; log line `merge also judged against base-side parent
  <p>`), against the **auto-merge** of that parent with the first parent
  (`git merge-tree --write-tree`, conflict markers included; contributor
  window from the base-side parent). Only what the merge itself dropped
  counts: swapped parents auto-merge to the base-side tree, so the whole
  rewind shows, and so does a stale topic that `-s ours`-merged the release
  tip or a conflict resolved by keeping the stale side. What the brought-in
  commits changed was judged on those commits and is not counted again (a
  `git revert` topic, or six commits each under the threshold, stay clean
  after an update-branch merge). Without a usable auto-merge the parent
  itself is the comparison (stricter). In a shallow clone a parent with no
  visible common ancestor with the base is an `ERROR` (the cut may hide the
  ancestry), never "no base-side parent".

A commit that removes recently landed work on purpose says so in its message:
`This reverts commit <sha>` for a full revert, else `Rewind-Allowed: <n> <reason>`
with the exact number of files the gate names.

## Release base moved during the required job (2026-12-23)

The last step of the required job, `Refuse a stale release PR merge candidate`,
used to fail whenever `release/<x.y>` moved between the event and the end of
the job. Jobs wait 25-60 minutes for a runner and a merge lands every few
minutes, so nearly every PR failed with all gates green (runs 51328151064,
51320511909). The rule is unchanged: a verdict never vouches for a merge
result that was not checked. The step now revalidates instead of refusing,
through `scripts/check/release-base-revalidate.shs`, read from the **event
base** (a PR cannot edit the script that admits it; a base without the script
refuses as before).

When the live tip differs from the checked base, each round fetches the live
tip, completes the commit graph if the clone is shallow, requires the tip to
descend from the event base (a rewound or rewritten line is refused), builds
`git merge-tree --write-tree <live> <head>` and runs, with the gate programs
of the live tip, on that merge: conflict tree, conflict markers in every file
the merge changes, **all** SDN seals, todo ids and the todo seal count, bug
record truncation, tree size against the new base, the stale-snapshot rewind
scan, traceability, guide links, and the live tip's `run-gate-tier.shs` on
every `range` and `ref` row of its local tier plus fourteen `tree` rows
(below). Gates run in parallel; measured 2026-12-24 in a
shallow, blob-less clone with the job's sparse cone, a round took 40-85 s
(about 10 s to build the merge and its checkout, then the tier: 30-70 s,
bounded by `local-runtime-link-completeness` and
`local-bootstrap-unified-scripts-contract` at 25-30 s each; this host, not a
CI runner). At most 3 rounds run inside the step's 300 s limit. The selftest
takes about 55 s. Before round 1 the runner
must reproduce the tree of GitHub's own merge. The tip is read again after each round; a
fourth tip after 3 rounds refuses with the old message. Any fetch, merge-tree
or gate error, a conflict, or "nothing was checked" refuses.

```
PASS — release base unchanged: candidate <m> was validated on base <sha>
PASS — release base revalidated: merge of head <h> onto live base <sha> (tree <t>) passed <n> gate(s) in round <r>; the job checked base <b>[; not judged, already red on that base: <ids>]
FAIL — <reason>
Release base changed during validation. Sync the PR and validate the new merge tree.
```

**Tree rows on the new merge (2026-12-24).** Fourteen `tree` rows can break
only in the combination of the PR with what landed after the event base, so
they run again on a checkout of the new merge. They are named by manifest id
in `TREE_IDS` in the script: `local-render-single-owner`,
`local-shs-host-constructs`, `local-module-file-dir-ambiguity`,
`local-torch-dyn-facade-lexical-owner`, `local-silent-default-baseline`,
`local-host-shs-standalone-copy`, `local-cli-help-surface-codegen`,
`local-bootstrap-unified-scripts-contract`, `local-stage2-build-input-app-dirs`,
`local-runtime-link-completeness`, `local-no-global-git-config-write`,
`push-stage2-parent-runtime-inheritance`,
`push-stage2-parent-runtime-launcher`, `push-private-import-baseline`. The
checkout is a private worktree of the merge in the job's own sparse cone
(all fourteen pass in that cone; none needs a file outside it), with the live
tip's `scripts/check`, `scripts/lib` and `config/check` put over it (every
file is written as its raw blob and compared with its blob id) and the
merge's own scripts handed to the script-scanning checkers as data
(`TRUSTED_GATE_CANDIDATE_DATA_ROOT`), as the trusted launcher does with base =
live tip. The live manifest is read strictly: a row of a tier or mode the
script does not know, or a listed id that is not exactly one `tree` row of
the local tier, refuses, so a new mode on the release line refuses moved-base PRs until
the script learns it.

**Shrunk baselines on a moved base (2026-12-25).** A PR that removes fixed
rows from a ratchet baseline passes here as in the first pass: the live tip's
`run-trusted-base-gate.shs --overlay-baselines` brings in the merge's
private-import baseline and its removals from `SHRINK_ONLY_BASELINES`. A row
the PR adds excuses nothing.

**A listed row that is already red on the new base is not blamed on the PR.**
When such a row plainly FAILs on the merge, it alone is run again on a
checkout of the live tip. If it plainly FAILs there too (exit 1, a `FAIL` verdict as its last
line, no "nothing was checked" anywhere in its log), the verdict
names it and does not count it: `...; not judged, already red on that base:
<ids>`. A row that passes on the base, or that on either side exits with any other
status (2, 126, 127, a signal, a timeout) or answers "nothing was checked",
refuses. `push-private-import-baseline` runs without the empty attribute
source, because its own controls set attributes. A gate
that exits 0 without a verdict line refuses as well. The cost is stated, not hidden: a break the PR adds to a row that is
red on the base is not seen until the base is green again. This applies to
the fourteen rows only; any other failed gate or row refuses.

**What this does not re-run.** Selftests, fixture replays and checks of the
event itself do not read the base side. The other 89 `tree` rows the local
tier runs stay judged on merge(event base, head)
only, and so do the job's direct steps that read the merged checkout (core-lib
purity, `select-language-reference-examples --check-all`, and the other
steps outside the tier). A defect one of them would find only in the
combination with the base move passes, and no required check re-judges them
on the landed tree (`release-seals.yml` audits seals only: every published commit
since its last successful run, through `scripts/check/release-seals-range.shs`;
one run works and one waits per branch, and the `base` input of a manual run
skips a commit that can never be checked).
Adding a row is one id in `TREE_IDS`. A PR that shrinks a baseline under
`scripts/check` or `config/check` is judged against the live tip's copy and
refused on a moved base; so is a merge that changes
`config/check/bootstrap_protected_scripts*` against the live tip (the
launcher's permission check is not reproduced). `--selftest` (70 checks over
scratch repositories, including two reseals of one record meeting, a
combination-only break, a gate or row program rewritten by the PR, an unknown
row shape, a missing id and the workflow step itself) runs in the required
job on release PRs only.

## Pre-push guards

**(2026-09-28) Merging main into a stale PR branch no longer trips the 64-commit bound:** `check-push-must-pass.shs` excludes `refs/remotes/<remote>/main` from the conflict-tree union and uses the tip's merge-base with it as the per-ref range base, so only the branch's own commits count; `check-tree-size-push.shs` bands a merge against its closest parent. Missing remote main ⇒ NOTE on stderr and the old range (fail-closed); 65 genuinely new commits still FAIL. **(2026-11-17) Release lines too:** the per-ref base is the closest unique merge-base among remote main and every `refs/remotes/<remote>/release/<x.y>` (conflict-tree union already excluded advertised release tips), so merging an advanced `release/1.0.0` into a release-based PR counts only the branch's own commits (selftest: release-line merge fixture).

### What ACTUALLY runs on push (verified 2026-09-01 — read this before trusting any "Wired into" line below)

The installed hook is `scripts/check/pre-push-conflict-tree-guard.shs`. It runs
`check-hook-installation.shs` (line 118) and then, at line 135,
`exec sh "$repo_root/scripts/check/check-push-must-pass.shs" --from-pre-push-hook`.
It runs no guard of its own. The single authoritative enforcement surface is
therefore the `push,`-tier rows of `config/check/must_check_gates.sdn`, each of
which must ALSO have an exact-match `'<id>:<mode>:<command>'` case in
`run_manifest_push_gates` (`check-push-must-pass.shs`) — an unmatched row hits
the fail-closed `*)` default and returns 2, so a manifest row alone is not
wiring and a dispatch case alone is dead code.

The blocking `push-no-direct-rt` row scans the exact pushed commit and compares
its forbidden-site count with the committed base of the outgoing range. This
is a branch-delta ratchet: stale frozen counts already exceeded by `main` do
not block a zero-delta topic, but one newly introduced site does. The tracked
baseline remains authoritative outside this push-specific comparison mode.
The interpreter-extern registry gap ratchet likewise compares the pushed tip
with the outgoing range base, so existing mainline gaps cannot be attributed
to an unrelated topic while a branch-added gap remains blocking.
The SFFI v2 aggregate applies this policy to child-guard identities: the tip
must introduce zero newly failing guards relative to the outgoing base.

Several per-guard bullets below end with "Wired into
`pre-push-conflict-tree-guard.shs`". **That phrase is stale for at least
`check-seed-builds-push.shs`, `check-c-runtime-compiles-push.shs` (it is a
bootstrap-tier automated gate, not a push gate) and `check-no-direct-rt.shs`
(dispatch case present, manifest row absent), and `check-unbacked-extern-ratchet.shs`
has never appeared in the push tier at all.** The repo already admitted this
class of drift in `run_push_gate`'s own comment: "That is why
.claude/rules/vcs.md described several guards as 'wired into the pre-push hook'
while they appeared in no enforcement surface". The bullets are retained for
their mechanism and incident history, which remain accurate; treat the manifest,
not the prose, as the source of truth for what enforces.

Added to the push tier 2026-09-01 (rt_* dual-implementation directive):
`push-rt-dual-implementation` (blocking — `check-rt-dual-implementation-ratchet.shs`,
freezes the 2,488 single-lane `rt_*` symbols) and `push-dual-run-shadow`
(advisory — `check-dual-run-shadow.shs` needs a runnable `bin/simple` and exits 2
without one, which as a blocking gate would block every push from a
binary-less host; `push_blocking: false` records the verdict on stderr instead).


**Run them from the REPO ROOT of a real clone.** Until 2026-08-01 both guards
failed open on the working directory: from a `git archive` worktree under
`/dev/shm` or `/run/user/1000` (no `.git`) they printed `nothing to push` and
**exited 0 without checking anything**. They now exit **2** instead. The third
guard, `check-tree-size-push.shs` (added 2026-08-01), was built fail-closed on
cwd from the start and is verified from exactly that archive worktree. Read the
verdict line, which is always the last line of stdout:

| verdict | exit | meaning |
|---------|------|---------|
| `PASS — <n> commit(s)/file(s) checked ...` | 0 | safe; `n` is always > 0 |
| `FAIL — ...` | 1 | do not push |
| `ERROR — nothing was checked` | 2 | could not determine; do not push |

`OK` is no longer emitted — a passing run always states how many commits or
files it actually examined, so a vacuous run cannot be mistaken for a real one.
An explicitly-supplied range that resolves to 0 commits is an ERROR, not a pass.
A bare revision (no `..`) is rejected rather than silently reinterpreted.
Details and the fixture-based proofs:
`doc/08_tracking/bug/pre_push_guards_fail_open_on_cwd_2026-08-01.md`.

- **No `.jjconflict-*` trees in the outgoing range — run `sh scripts/check/check-no-conflict-tree-push.shs` (exit 0 = safe).** With no argument it checks `main@origin..@-`, exactly what `jj git push --bookmark main` sends. **`jj git push` does NOT block a conflict commit**; on 2026-07-25 one was pushed and `main` carried no source files at all across two commits until it was repaired. A jj conflict commit's git tree contains *only* `.jjconflict-base-0/` and `.jjconflict-side-N/`, so a clone gets an empty repo. Symptom to recognise: `git cat-file -p <sha>:<path>` says *"exists on disk, but not in <sha>"* — that reads like one missing file but means the whole tree is gone; confirm with `git ls-tree --name-only <sha>`. Range only — never `main@{0}` (that sweeps the whole reflog).
- **No literal conflict-marker text in pushed file content — run `sh scripts/check/check-no-conflict-markers-push.shs` (exit 0 = safe).** Same default range as the tree guard. This catches a different failure than the one above: a `jj rebase` can inject conflict-marker text into file CONTENT (both jj's `<<<<<<< conflict N of M` / `%%%%%%%` / `>>>>>>> ... ends` style and git's classic `<<<<<<< HEAD` / `=======` / `>>>>>>>` style) without the commit being tree-conflicted, so the tree guard misses it. On 2026-07-30 exactly this happened: a rebase wrote markers into 38 tracked files, including the Rust seed `src/compiler_rust/runtime/src/value/mod.rs`, breaking every seed build. The guard flags a file only when it has a matching open+close marker pair, so prose that merely mentions marker syntax (e.g. this file, jj's own vendored docs) doesn't false-positive.
- **No structurally wrong tree in the outgoing range — run `sh scripts/check/check-tree-size-push.shs` (exit 0 = safe).** Same default range as the two guards above. This is the gate that the other two cannot be: they only recognise `.jjconflict*` entries and literal marker text, so a tree truncated for any OTHER reason — a git index truncated by ENOSPC, an API `base_tree` landing that silently inherited an already-wiped base — passes both. `main` was wiped to near-zero files **twice in 24 hours** that way (`118c636ead8`: 109,375 files → 4) with every guard green; the only thing that ever caught it was a human counting `git ls-tree -r --name-only $C | wc -l`. Four fail-closed checks: **size band** (±0.15% of the base the push replaces, *plus* an absolute 90,000/150,000 floor and ceiling — the absolute floor is the only check that fires when the BASE is itself already wiped and the delta is therefore zero); **duplicate tree entries** (a real corruption listed `src/lib` twice at **109,815 files — higher than the healthy 109,543** — so a floor-only check is blind to it; `git fsck` is authoritative but takes >2min here, use it for investigation not gating); **`src/` entry band** 13..25 (measured 15, the corruption showed 9 — the strongest single signal); and **load-bearing path floors** (`src/runtime ≥ 150` — measured 185, corruption showed 0, a proven canary. `src/std` is NOT a canary: it holds one file, so a non-empty test on it is vacuous). A lane that legitimately moves more than the band allows states `--expect-files <n>`, which RECORDS the expected post-count in the verdict and recentres the band — every other check still applies, and there is no flag or env var that turns one off. To carry that count into CI, put `Expected-Tree-Files: <n>` as a trailer on the LAST commit of the PR: the push hook and the required CI step "Check the size of the merged tree against the base" both read it. That step compares the merge commit with the BASE only (`--merge-result <base> <merge>`), because the closest-parent band accepts a merge that kept a damaged PR head. `--selftest` runs before every scan and is fatal (36 fixtures). Proofs, including a real `git push` where the duplicate-entry fixture was blocked by this guard ALONE: `doc/08_tracking/bug/no_automated_tree_size_gate_2026-08-01.md`.
- **Test-tree divergence guard RETIRED (2026-11-09, owner decision).** `test/01_unit` and `test/02_integration` are the only unit/integration trees; the legacy `test/unit` and `test/integration` shadow trees were migrated (unique specs kept) and deleted, so `check-test-tree-divergence*.shs` and its baseline no longer exist. Do not recreate a second mirror tree.
- **The Rust seed must still compile — run `sh scripts/check/check-seed-builds-push.shs` (exit 0 = safe).** Same default range as the guards above. This closes a gap none of them cover: they all check tree STRUCTURE (conflict trees, marker text, tree size, test-tree divergence, revert patterns) — none of them compiles anything. Incident 2026-08-11: `origin/main` was found unbuildable — `cargo build --release --bin simple` in `src/compiler_rust` failed with unresolved-import (E0432) and missing-enum-variant (E0599) errors from two independent incomplete changes that landed hours apart, and every existing guard passed because a structurally clean tree can still fail to compile. Mechanism **(changed 2026-08-18 — the old path filter was FAIL-OPEN; see below)**: the guard digests the seed's own CONTENT at the new tip (the git tree object ids of `src/compiler_rust` and `src/runtime` plus the `Cargo.lock` blob id) and skips compiling **only** when that exact content has already been recorded green by a previous run of this guard (marker dir `$SEED_GREEN_MARKER_DIR`, default `/mnt/data/.seed-build-guard-green`, written only after a genuine green compile; deleting it is always safe and merely forces recompilation). The files-changed count is still reported for non-vacuity — a docs-only push reports `n > 0`, never `n = 0` — but it no longer *decides* anything. Otherwise the guard materialises the NEW tip into an isolated `git worktree add --detach` (never the shared, contested working copy) and runs `cargo check --release --bin simple` — deliberately `check` not a full `build`: `check` runs the complete frontend (parse/resolve/type-check/borrow-check) and only skips codegen+link, so it catches E0432/E0599-class errors identically to `build` while being materially cheaper; the guard's own `--selftest` proves this by `cargo check`ing a fixture with a deliberate unresolved import and a nonexistent enum variant and asserting both the FAIL and the exact `E0432`/`unresolved import` text, plus a clean sibling fixture that must PASS. Uses a dedicated `CARGO_TARGET_DIR` under `/mnt/data` (fast NVMe, not the space-constrained root fs), reused warm across runs; `KEEP_BUILD_DIR=1` keeps the worktree for debugging. **Why the path filter had to go (incident 2026-08-18, `doc/08_tracking/bug/origin_main_unbuildable_missing_half_1e40de916bb_2026-08-18.md`):** `origin/main` sat unbuildable again — E0432 at `compiler/src/interpreter_call/core/function_exec.rs:10` (importing `module_globals_generation`, which existed nowhere at origin) and E0599 at `compiler/src/interpreter_sffi.rs:125` — while every push over it reported PASS, because origin's tip commits were docs-only and the filter short-circuited without compiling anything. The filter's inference ("the range didn't touch the seed, so buildability cannot have REGRESSED") is true and beside the point: it presumes the base was green, and nothing ever established that, so one broken base launders every later docs-only push into a green verdict. This is the same fail-open `check-c-runtime-compiles-push.shs` avoided by being tree-scoped. The fix keeps a fast path (a full `cargo check` is 1-2 min warm on this host and this guard runs on every push; a guard that is routed around with `--no-verify` protects nothing) but rests it on a **positive proof** — "this exact seed content was compiled and passed" — instead of an absence. Content-keying rather than commit-keying matters because shas churn constantly under rebase, so a per-commit green cache would almost always miss. Verified against reality: on the real broken tip the guard now says `FAIL — cargo check failed in e9e22a1230f: error[E0592]: duplicate definitions with name INLINE_INT_BITS` (exit 1) for the *docs-only* range `e9e22a1230f~1..e9e22a1230f`, and PASSes on the tree carrying the missing half `1e40de916bb`.

Same verdict convention as the others: `PASS — <n> file(s) checked, seed bin + test targets compile cleanly at <sha> (seed content <digest> recorded green; ...)` (or `... seed content <digest> at <sha> byte-identical to a tree this guard already compiled green (<timestamp>)` on the fast path) exit 0 / `FAIL — cargo check failed in <sha>: <first error>` exit 1 / `ERROR — nothing was checked` exit 2; a 0-files range is always ERROR. `--selftest` runs before every scan and is fatal (**5 fixtures** as of 2026-08-18, up from 4: the new one replays the fail-open — a fixture repo whose seed carries an E0432 import and whose tip commit is docs-only must still be compiled and must FAIL, and it separately proves the range really is docs-only, that a fresh marker store excuses nothing, and that marker recording is live rather than dead code). Wired into `pre-push-conflict-tree-guard.shs` alongside the size/tree/markers guards. See `doc/08_tracking/bug/origin_main_unbuildable_rust_seed_2026-08-11.md`.
- **No mass exported-runtime-API deletion — run `sh scripts/check/check-runtime-api-regression-push.shs` (exit 0 = safe).** Same default range as the guards above. Incident 2026-08-11: commit `6e2f613d302`, titled "fix(runtime): preserve u64 across erased values", was a stale-snapshot clobber that silently DELETED 44 runtime functions (-1896 lines from `value/collections.rs`, -156 from `value/sffi/value_ops.rs`) — the whole `rt_string_*` API, array ops (push/pop/sort/find/take/map/reduce/reverse), `rt_collection_remove`, `rt_value_unbox_int` — and every existing guard passed: the size guard bands on file COUNT, not symbols inside existing files; the revert guard needs an exact-blob match against ONE prior commit, and this was a stale-forward snapshot, not an exact revert. Mechanism: extracts the DEFINED `rt_*` symbol set from committed content only (`git show <rev>:<path>`) at both range endpoints, across the Rust runtime (`src/compiler_rust/runtime/src/**/*.rs`, `pub extern "C" fn rt_*` / `pub fn rt_*`) and the C runtime (`src/runtime/*.c`/`*.h`, incl. baremetal stubs, `rt_NAME(...) {` definitions) — evaluated as **separate** sets, never unioned, because they are parallel implementations of the same names and unioning them was tried and found to mask real Rust-only removals when a same-named C fallback still existed. FAILs when >=5 symbols are removed in one push (matches `check-no-revert-push.shs`'s `--min-files=5` precedent: a handful of intentional removals is routine, 44 is not), OR — no escape, ever — when a removed Rust symbol is still `pub use`-re-exported in `runtime/src/lib.rs` (unbuildable crate, detected statically without invoking cargo). Escape for the count check only: `--expect-removals <n>`, which RECORDS the accepted count in the verdict line and recentres the threshold for that push, same philosophy as the size guard's `--expect-files`. Verdict: `PASS — <n> symbol(s) checked, 0 removed` exit 0 / `FAIL — <n> symbol(s) checked in <range>, <k> symbol(s) removed: <names>[; <m> still re-exported in lib.rs (unbuildable): <names>]` exit 1 / `ERROR — nothing was checked` exit 2; a 0-symbol range is always ERROR. `--selftest` runs before every scan and is fatal (4 fixtures: incident-replay must FAIL naming the removed+unbuildable symbols, forward-progress must PASS, a single below-threshold removal must PASS, empty range is checked for `EV_CHECKED==0`). Validated directly against the real incident: `sh scripts/check/check-runtime-api-regression-push.shs '6e2f613d302~1..6e2f613d302'` FAILs, naming 45 removed `rt_*` symbols and flagging the unbuildable set. Wired into `pre-push-conflict-tree-guard.shs` alongside the size/tree/markers/seed-build guards.
- **MANDATORY (promoted 2026-08-11): the C runtime must compile — run `sh scripts/check/check-c-runtime-compiles-push.shs` (exit 0 = safe).** This is the seventh guard and the first that runs a COMPILER. Incident 2026-08-11 (`doc/08_tracking/bug/runtime_native_c_uncompilable_unsigned_box_never_implemented_2026-08-11.md`): `src/runtime/runtime_native.c` used the type `RtCoreUInt` and the functions `rt_core_as_heap_uint` / `rt_value_u64` at 8 sites with **zero declarations anywhere in the tree** — `clang -fsyntax-only` fails outright, so that file had **never** compiled — and it sat in `main` looking green. It looked green because every other guard is a text-and-tree check: conflict-tree entries, conflict-marker text, file counts, test-tree diffs, blob-vs-history comparison, and `rt_*` symbol-set deltas. Source that is well-formed as BYTES, non-conflicted, correctly sized, forward-moving, and symbol-preserving passes all six while being complete nonsense to a compiler. Note especially that `check-runtime-api-regression-push.shs` greps for `rt_NAME(...) {` **definitions** and is therefore blind to a *use* of a symbol that was never defined — the exact defect here. Mechanism: `$CC -fsyntax-only` (parse + semantic analysis, no codegen, no linking, no CMake, no SDL/OpenSSL/SQLite dev packages, seconds not minutes) over every `*.c` under `src/runtime/` excluding vendored code per CLAUDE.md's Owned-Code Scope (`src/runtime/vendor/**`, `miniaudio.h`, `stb_image.h`, `stb_truetype.h`). **The compiler's exit status is read directly into a variable on the line after the invocation — never through a pipe**, since a pipeline's `$?` is `tail`/`grep`/`head`'s status and has produced false greens in this repo before. Three-way classification: exit 0 = compiled; exit≠0 where every error is a missing header that does **not** exist in the repo = SKIP (an external SDK such as `wasmtime.h` is not installed here — reported separately, never counted as compiled, never a pass); anything else = FAIL, including a missing header that DOES exist in-repo, because that is a broken include path and a real defect. Verdict: `PASS — <n> file(s) compiled, 0 errors` exit 0 / `FAIL — <n> file(s) failed to compile: <names>` exit 1 / `ERROR — nothing was checked` exit 2. Non-vacuity is absolute — a run that fed 0 files to a compiler is ERROR, and **a machine with no `clang`/`cc`/`gcc` is ERROR, never a pass**: absence of a compiler is absence of evidence. `--selftest` runs before every scan and is fatal (8 fixtures: well-formed must-PASS; undeclared-TYPE and undeclared-FUNCTION must-FAIL replaying the incident's exact shape; unknown external header must-SKIP; an in-repo header off the include path must-FAIL *not* skip; plain syntax error must-FAIL; an empty tree must yield 0 compiled so the caller is forced to ERROR; a deliberately broken `.c` under `vendor/` must not be scanned at all). Scope note: unlike the range-based guards this one checks a TREE (`--root DIR`, default the working tree), not a `BASE..NEW` delta — compilability is a property of a tree, since a push that edits only a header can break a `.c` it never touched, so a changed-files-only scan would be fail-open. Known limit, stated rather than papered over: `-fsyntax-only` does not link, so a declared-but-never-defined symbol still gets through. **Promotion history:** landed advisory 2026-08-11 at `04848434af0c` because it was honestly RED on `main` — `src/runtime/platform/async_linux_uring.c` failed with `use of undeclared identifier 'NULL'` at line 733 (missing `#include <stddef.h>` in its `!SPL_HAS_IO_URING` stub branch). Fixed same day by adding the include; the guard now reports `PASS — 96 file(s) compiled, 0 errors (2 skipped for unavailable external dependencies)` (the two skips are `counterpart_worker_runtime.c` and `scv_wasm_shim.c`, both genuine external-SDK-header SKIPs, never counted as compiled). Wired into `pre-push-conflict-tree-guard.shs` alongside the other guards.
- **Direct `rt_*` call-site ratchet — run `sh scripts/check/check-no-direct-rt.shs` (exit 0 = safe).** Not a tree-structure guard like the others above — it is a RATCHET on Simple product code (`*.spl` under `src/`, excluding `vendor/`), not a hard zero-bar: it counts direct `rt_*(...)` call sites, splits them into allowlisted-provider vs. forbidden-product using `scripts/check/no_direct_rt_allowlist.txt`, and FAILs only when the forbidden count exceeds the recorded baseline in `scripts/check/no_direct_rt_baseline.txt`. Measured 2026-09-07 in the ENFORCED scope (`--roots src`, the manifest row at `config/check/must_check_gates.sdn:10`): `PASS — 16342 file(s) scanned (roots=src, src=6072), forbidden=6072, extern_decls=6455 (baseline 6072)`. The baseline read **7776** until 2026-09-07 — 1,704 above the real count, i.e. the ratchet could absorb 1,704 NEW violations before noticing; tightened to the measured 6072. Scope matters and has caused two agents to report contradictory numbers: the DEFAULT roots (`src,examples,tools,scripts,test`) count **27320** forbidden sites and the gate FAILs there, but the push tier runs `--roots src` only, so the wider figure is not what enforces. The old 2026-08-18 figure (`forbidden=12948 (baseline 12948)`) predates both the 2026-08-28 roots widening and the migration work that shrank `src`. `--critical` (or `SIMPLE_RT_CRITICAL=1`) switches to a stricter mode where ANY forbidden call site fails, for use on critical/mission-critical build lanes. Selftest runs first, unconditionally, and is fatal. Wired into `pre-push-conflict-tree-guard.shs` alongside the other full-scan (not range-bound) guards.
- **No NEW `== nil` / `!= nil` reader of an Option-typed slot — run `sh scripts/check/check-nil-option-reader-mix.shs --rev <NEW> --base <BASE>` (exit 0 = safe).** In compiled Simple `None == nil` is FALSE while `.is_none()` / `.is_some()` are right for both `None` and flat nil, so a reader `x.slot == nil` takes the wrong branch as soon as the slot's producer yields `None`. Incident 2026-11-22..24: the mechanical NIL-UNSAFE-001 producer rewrites (`nil` -> `None`) kept leaving readers behind and ~900 were fixed by hand across PRs #11164, #11172, #11279 (a missing dashboard session read as present; `static_.init == nil` skipping zero-fill in three instruction selectors; `AdaptiveSet.remove` reporting every miss as removed). Mechanism: static and deliberately conservative — it collects Option producers (fields declared `T?` / `Option<T>`, functions and methods declared `-> T?` or returning `None` / `Some(..)` with no declared type) and flags `<recv>.name ==/!= nil` and `name(..) ==/!= nil` only when the slot resolves: the receiver type is known (a chain rooted at `self`, a parameter, an annotated or constructor-initialised local, a local bound to a call with a unique declared return type, a `for`/`if val` binding, walked over declared field types, method return types and list indexing) and declares the field Option, or EVERY declaration of that name is Option. Replayed against the hand-fix commits it catches 206 of 302 field readers and 108 of 123 call readers of `ef2a17bc62d`. Local-variable readers, ambiguous names, builtin methods, `test/` and spec matchers are blind spots, listed in the script header. It only FLAGS, never rewrites: inside a generic class a call returning an optional of a type parameter must be bound to a local before `.is_some()` (E-RTI-003 on compilers before PR #11283). Committed-content mode (`--rev`: a private index + `checkout-index`, never the working copy and never `git archive`, which lazily fetched all of `src/` — 69 s — in the sparse blob-filtered fast-gates clone; missing `.spl` blobs come in ONE batched fetch and a failed fetch is ERROR). It is a DELTA: a reader absent from the baseline is still accepted when it already exists at `git merge-base BASE NEW`, so a branch cut before a fix never blocks an unrelated PR; the frozen run (`--rev` alone) is in the extended job. Baseline `scripts/check/nil_option_reader_mix_baseline.txt`, keys `path|slot|reader text|occurrence` (no line numbers): 7 entries, all formally bound cache-key code (`reverse_reference_projection_v2.spl`, `hash_algorithm_registry_v1.spl`) that needs a model review to change; a baselined reader that is gone is STALE and also FAILs. `--generate-baseline` is for reviewed updates only — do not "fix" a FAIL with it. Verdict: `PASS — <n> file(s) checked ..., <k> grandfathered reader(s), 0 new, 0 stale` exit 0 / `FAIL — ...; new: <file:line ..>; stale: <keys>` exit 1 / `ERROR — nothing was checked (<reason>)` exit 2; 0 files is ERROR. `--selftest` runs before every scan and is fatal (21 fixtures, 11 of them through `--rev` in a scratch git repo). Wired as the `local`-tier row `local-nil-option-reader-mix` (required `fast-gates` job and `land.shs`; not in the push tier — measured ~9 s, over the 10 s push budget once the other rows run).
- **ADVISORY (added 2026-08-18, honestly RED — see below): tracked stage binaries must actually run — run `sh scripts/check/check-stage-binaries-runnable.shs` (exit 0 = safe).** This is the eighth guard and the first that EXECUTES a tracked artifact. Incident 2026-08-18 (`doc/08_tracking/bug/stage3_native_build_and_compile_segv_on_hello_world_2026-08-18.md`): the git-tracked binary `bootstrap/stage3/simple` SEGVs (rc=139) on a three-line hello world, for **both** of the two commands it supports, while `--version` answers cleanly — which is exactly why it looked healthy. Every guard above passed over it, because every one of them checks trees, ranges, or source: conflict entries, marker text, file counts, test-tree diffs, blob-vs-history, `rt_*` symbol sets, and C that parses. Even `check-c-runtime-compiles-push.shs`, the only one that runs a compiler, runs it over SOURCE. A binary blob is opaque to all of them: correctly sized, non-conflicted, forward-moving, symbol-preserving — and stone dead when you run it. Mechanism: enumerates every git-**tracked** file named `simple` under `bootstrap/` via `git ls-files` (never a hardcoded list, so a new stage is covered the day it lands), materialises it (working-tree file by default; committed content via `git cat-file blob <rev>:<path>` when `--rev` is given **or** the tracked path has no working-tree file, so a locally-deleted artifact is exercised rather than silently skipped), and runs each supported command on a three-line hello world in a private temp dir under `timeout`. **The exit status is read DIRECTLY into a variable on the line after the invocation, never through a pipe** — a pipeline's `$?` is the last command's status and has produced false greens in this repo. Classification: rc 0 = OK; rc >= 128 or 124 = CRASH (139 = SEGV, 134 = abort, 124 = timed out); any other non-zero = FAIL; crashes and failures are both offenders, named separately in the verdict. **Command scope is exactly `compile` and `native-build`, and must stay that way:** stage binaries are the BOOTSTRAP cli (`src/app/cli/bootstrap_main.spl`, dispatch at lines 459-492), which deliberately exposes only those two — it has no `run`, `test`, `lint`, `fmt` or `build`, so probing for them is a category error that has already misled one investigation. `--version` is probed only as a liveness precondition; a passing `--version` is explicitly **not** a pass, since that is the exact thing that hid the incident. Verdict: `PASS — <n> invocation(s) executed across <k> binary(ies), 0 crashes` exit 0 / `FAIL — <n> invocation(s) executed across <k> binary(ies), <m> crashed/failed: <names>` exit 1 / `ERROR — nothing was checked (<reason>)` exit 2. Non-vacuity is absolute: a run that executed 0 binaries is ERROR, and **finding no tracked stage binary at all is ERROR, never a pass** — absence of an artifact to test is absence of evidence. A tracked path whose content cannot be materialised is likewise ERROR; a tracked artifact that is not executable is an offender, not a skip. `--selftest` runs before every scan and is fatal (6 fixtures, all built as real executables probed by the real scanner: a working fake must PASS; a fake that SEGVs on `compile` while `--version` succeeds must FAIL, replaying the incident's exact shape; a plain non-zero exit must FAIL; a fake whose `--version` itself crashes must FAIL; a non-executable tracked artifact must FAIL; a repo with no stage binary must execute 0 invocations so the caller is forced to ERROR). Scope note: like the C-runtime guard and unlike the range-based guards, this checks a TREE (`--root`/`--rev`), not a `BASE..NEW` delta — runnability is a property of an artifact, and the incident binary was untouched by the push that would have shipped it. Known limit, stated rather than papered over: it proves the commands do not crash, not that their output is correct. **Landed ADVISORY because it is honestly RED on `main`**: measured 2026-08-18, `FAIL — 12 invocation(s) executed across 4 binary(ies), 8 crashed/failed` — **all four** tracked stage binaries (`bootstrap/stage1/simple`, `stage2/simple`, `stage3/simple`, `stage3/x86_64-unknown-linux-gnu/simple`) SEGV on both commands, which is broader than the filed bug record's stage3-only scope. Repair needs a bootstrap redeploy, which is blocked separately; promote this guard to MANDATORY once that lands and it goes green.
- **No NEW unbacked extern declarations — run `sh scripts/check/check-unbacked-extern-ratchet.shs` (exit 0 = safe).** Stage 3 of `doc/08_tracking/bug/unregistered_extern_silent_nil_2026-08-01.md`: an extern with no runtime backing silently returns nil instead of failing, and the tree already carries 1,466 such symbols, so the population cannot be made fatal at once. This guard freezes them in `scripts/check/unbacked_extern_baseline.txt` and fails any push that ADDS one. Classification is delegated to `scripts/check/extern-backing-census.shs` (the single source of truth, which reads DEFINED symbol tables out of real link artifacts via `nm`, not text-grep), and the frozen set is the **union** of the census classes `GENUINELY_MISSING` and `DEAD_DECLARATION` — never `GENUINELY_MISSING` alone: Stage 2 verified all 262 `DEAD_DECLARATION` symbols and **zero** were dead (70 have a real `.spl` call site in another file, 41 have non-`.spl` references, 111 are documented public API), so baselining only the 1,203 would ratchet live public API straight to fatal. Same rule as the test-tree divergence guard in both directions: a baselined symbol that is no longer unbacked (became backed, or its declaration was removed) is a **stale baseline** and also FAILs, because a baseline that no longer describes the tree is how a ratchet silently stops ratcheting. Verdict convention identical to the guards above: `PASS — <n> unbacked extern symbol(s) checked, 0 new, 0 stale` exit 0 / `FAIL — <n> symbol(s) checked, ...` naming every offending symbol exit 1 / `ERROR — nothing was checked` exit 2; a 0-symbol comparison is always ERROR, and a missing deployed binary or a failed census is ERROR, never a pass. `--selftest` runs before every scan and is fatal (5 fixtures, measured 2026-12-11 `PASS — 5 selftest fixture(s) checked`: clean must PASS; a new unbacked symbol must FAIL naming it; a baselined-but-now-backed symbol must FAIL as stale; an empty scan must ERROR; the `--target` class must PASS clean and FAIL naming a new symbol). `--target <triple>` is a separate, purely static tier (no binary, no `nm`) that ratchets `c_source_target_excluded` — `rt_*` symbols whose every C definition is gated out for that OS — against `scripts/check/unbacked_extern_baseline.target-<os>.txt`; the Windows run is the advisory push row `push-unbacked-extern-target-windows` (~3-4 s, `MUST_CHECK_ADVISORY=1` / extended CI job). Deliberate-update path: `--generate-baseline` — **for reviewed updates only, exactly like the divergence baseline's `--generate-baseline`. Do not "fix" a FAIL with it without reading the diff**; a FAIL naming new symbols is real new debt, and regenerating hides it. Runtime ~20s. Does not flip any default and deletes no declaration — Stage 2 proved deletion unsafe.
- No leaked markers in previously-conflicted files: `git grep -c '^<<<<<<<' $TIP -- <paths>` must be 0.
- Stale `.git/index.lock` with no live holder: `find .git/index.lock -mmin +5 -delete`. Check `pgrep -af 'jj (rebase|restore)'` first — a D-state jj may still be progressing (verify via `/proc/PID/io` deltas) and must not be killed.
- Edit-tool changes are not auto-snapshotted: commit immediately after editing, and re-verify file content (`grep`) after any `workspace update-stale` — a parallel-session reconcile can silently clobber uncommitted edits.

## Push tier minimised to < 20 s; required CI check < 1 min (2026-09-23)

User targets that day: the pre-push gate finishes in **< 20 s** for a typical
push and the required GitHub check in **< 1 min**, so a PR can land that fast.
Measured over 67 real pushes before the change, a push took median 171 s and
p75 ~16 min with no per-gate timing anywhere in the logs. The dispatcher now
prints `push-must-check: gate <id> exit=<rc> <n>s` per row, and the push tier
was cut to ten diff-scoped, cached, committed-content rows: conflict-tree,
tree-size, conflict-markers, text-encoding (UTF-8 + no CR in touched .spl/.sdn/.shs/.sdl), sdn-crc32-sealed, rust-duplicate-reexport
(touched .rs only), no-stale-snapshot-rewind, range-shs-hygiene (touched .shs
parse + new guard wired), runtime-api-regression, rt-dual-implementation (delta
vs base, content-keyed census cache). The required status context
"Code Idiom & Structural Ratchet Gates" is now carried by the `fast-gates` job
in `required-gates.yml` (its own one-job workflow since 2026-09-27; `repo-hygiene.yml` no longer runs per PR), which runs all 10 against the PR's base..head with a
sparse checkout. `no-stale-snapshot-rewind` is included: it is BLOCKING at push
and the push tier is bypassable, so a class with no automatic lane would be
unenforced. It consults up to 40 first-parent ancestors as contributors, so that
job fetches `PR_COMMITS + 41` rather than `PR_COMMITS + 1` — a shallower fetch
would have left it exiting 0 over a near-empty window, which is a silent
weakening rather than a FAIL. A PR that merges another line (main into a
release line) made that depth-bounded clone list 5,094 commits for a 61-commit
range (#12180); `scripts/check/pr-range-exact-fetch.shs` now fetches commit-only
history when the local count differs from the PR's, and the rewind gate
prefetches its blobs in one batch. The extended job runs it too (`--range`, in the
"Push-tier core gates" step). The 47-step ratchet lane is the non-required
"(extended)" job and runs on every main push and on PRs labelled `ci:full`
(since 2026-09-27 every non-required PR workflow triggers only on the
`labeled` event and runs only for `ci:full`, so a plain PR push starts just
"Required Gates" and the admission broker; see `doc/07_guide/infra/vcs/pr_landing_timing_race.md`
§ "PR-path CI is required checks only"; enforced since 2026-11-30 by
`check-pr-workflow-label-gate.shs`, row `local-pr-workflow-label-gate`, after
13 workflows had drifted back to plain `pull_request`), including the FROZEN
rt-dual comparison so main's own single-lane debt stays a red verdict there.
Local-CI receipts now only affect the extended job. Classes that moved
out of the blocking push tier (C runtime compile, whole-tree guard wiring,
extern-registry gap, rules registry, module owners, source-list parity, etc.)
are caught by the extended job on the PR and on main, and by the merge lane's
own merge-tree + CRC + rt-delta checks. Details:

- **Advisory rows (`push_blocking: false`) are skipped on an ordinary push.**
  They never blocked, their verdicts sat red for weeks with nothing acting, and
  they were ~80 % of the wall time (plan-acceptance sweep, llm-caret ~180 s,
  main-test-runnable ~60 s). The rows stay in the manifest (wiring preserved,
  exact dispatch arm still required, fail-closed) and `MUST_CHECK_ADVISORY=1`
  runs all of them. The skip prints a count; it is never silent.
- **New blocking rows:** `push-sdn-crc32-sealed` (every sealed `*.sdn` at the
  pushed sha must verify against its `.csm` sidecar seal — a stale seal made the
  whole `bug_db.sdn` load as nil), `push-rust-duplicate-reexport` (rustc E0252 class,
  static, ~2 s; the full seed `cargo check` is outside the budget and belongs to
  CI), `push-no-stale-snapshot-rewind` (the e274cd33719 class itself).
- **Sealed SDN files use `.csm` sidecar seals (2026-11-03).** `dir/X.sdn` is
  sealed by a sibling `dir/X.<algo>_<lowercase hex>.csm` (algo in
  `crc32` 8 hex / `xxh3` 16 / `blake3` 64; per-file policy in
  `config/check/sdn_seal_policy.sdn`, default `xxh3`); there is no line-1
  `#sdn-crc32:` header any more (legacy headers still load with a deprecation
  warning for one release). The hash is over the LF-normalized file (CR dropped),
  through ONE function: `hash_hex` in
  `src/lib/nogc_sync_mut/database/csm_seal.spl` and its shell twin
  `scripts/check/sdn-seal-lib.shs`. States: one matching sidecar = OK; one
  mismatching / unknown algo / wrong width = CORRUPT (fail closed); several =
  MERGED_UNSEALED (loader accepts with a warning, writers reseal, the gate
  FAILs with "run reseal"); none on a policy-listed file = MISSING (fail
  closed). The seal is a separate file, so the data never conflicts on line 1.
  **(2026-12-15) Two PRs that reseal the SAME file DO conflict, on purpose:**
  a writer fills a new sidecar with the fixed line `seal-of <repo-relative path of X.sdn>`
  (`csm_anchor` / `csm_anchor_text`), so each reseal is an exact git rename and
  two of them meet as `CONFLICT (rename/rename)` on a git merge, rebase or
  cherry-pick. **(2026-12-25)** GitHub does not reliably mark the second PR DIRTY:
  #20533, #20649 and #20655 were merged with both seals, so check with
  `git merge-tree` before merging (§ "Force-landing a PR"). Empty sidecars are never rename-detected: PR #17499's rebased commit
  kept its own new seal beside the base's, was admin-merged, and left release
  red (`tracking_seal_drift_after_release_merge_2026-12-11`, repaired by
  #17505). Resolve with `gh-pr-sdn-sync.shs <pr>` or `pr-fix-land.shs` (both
  accept a conflict limited to seals of sealed files and reseal). All 2,900 existing
  sidecars were filled with their anchor in the same change (content only, same
  names; `csm_seal_file` also fills a legacy empty seal it meets). Gap: `jj rebase`
  merges by path, without rename detection. After any merge touching a sealed file run
  `sh scripts/check/reseal-sdn-crc32.shs <file.sdn>` (it strips legacy headers
  and keeps exactly one sidecar) and commit the `.csm` changes with the data.
  `bug_db.sdn` is frozen: `push-sdn-row-shape` refuses a new row there (it belongs in
  `db/<bug_id>.sdn`). On a conflict in it: union the rows, delete every `bug_db.*.csm`, run
  reseal. `sdn-rows-merge.shs` / `gh-pr-sdn-sync.shs` still union rows; the
  latter now leaves exactly one resealed `.csm` in the merge tree. Writers
  (`bug.spl`, `todo.spl`, `core.spl`, `bug-claim.shs`, `sync-tracking-db-status.shs`)
  add the new seal first, publish the data, then prune the old seals.
  **(2026-12-25)** The blocking row `push-sdn-seal-presence` judges the sealed files a push
  touches completely (exactly one seal, right hash); untouched drift stays a NOTE.
- **`bug_db.sdn` row conflicts resolve automatically (2026-11-03).** Its (pre-sidecar) line 1
  `#sdn-crc32:` seal changes on every row edit, so any two PRs touching rows
  used to conflict. `.gitattributes` maps it to `merge=sdn-rows`;
  `scripts/setup/setup.shs` sets `merge.sdn-rows.driver = sh
  scripts/vcs/sdn-rows-merge.shs %O %A %B %P`. The driver unions rows by id
  (newer `updated_at` wins, one-sided deletes honoured, append-only log tables
  merged as row multisets) and reseals via `reseal-sdn-crc32.shs`. Same id +
  same timestamp + different content exits 1 with standard markers (fail-closed);
  a clone without the config gets a plain text merge. Selftest:
  `sh scripts/vcs/sdn-rows-merge.shs --selftest` (row `local-sdn-rows-merge-selftest`).
  **GitHub never runs merge drivers**, so on github.com such PRs still show
  DIRTY: run `sh scripts/vcs/gh-pr-sdn-sync.shs <pr>` (or `--all --base <b>`).
  It merges the base into the PR head in the object store (`git merge-tree`)
  with the driver injected via `git -c`, verifies every seal, refuses any
  non-SDN conflict or out-of-scope file change, and pushes the merge commit
  to the PR branch through the normal pre-push gates.
- **`push-rt-dual-implementation` is a DELTA vs the commit the push replaces**
  (`--baseline-rev`); frozen-baseline drift is printed as information. The
  frozen comparison blocked 15 unrelated pushes in one day once main was red.
- **Demoted to advisory (run with `MUST_CHECK_ADVISORY=1`, enforced by the
  extended CI job):** guard-wiring, sffi-v2-authority, main-test-runnable,
  no-direct-rt, windows-checkout-damage, orphan-part-files, the five
  `*-spirv-pinned` rows and windows-msvc-toolchain-contract (blocking `tree`
  rows read the working checkout), c-runtime-compiles, no-document-symlinks,
  rules-quick, interpreter-module-owners, interpreter-extern-registry-gap,
  type-walk-constructor-parity, runtime-source-list-parity,
  transient-scope-text-field-promotion, port-io-single-owner,
  no-mock-file-system-io. `check-c-runtime-compiles-push.shs` gained a
  content-keyed green marker (6 s -> 0 s on a hit);
  `check-no-mock-file-system-io.shs` went from 28 s to 1 s; the
  plan-acceptance sweep's default job count is 2.
- The extended CI job also re-runs the core classes (`Push-tier core gates`
  step) with the C compile included, because the push tier is bypassable.

## Standalone origin-health watchdog (NOT an eighth pre-push guard)

`sh scripts/check/watch-origin-tree-health.shs` is a pull-based safety net,
distinct in kind from the five pre-push guards above. The guards run (or are
supposed to run) synchronously on push and can block one; the watchdog never
runs on push, never blocks a push, and never mutates refs — it only FETCHES
origin/main read-only, on a timer, and inspects whatever tip is actually
there. It exists because detection of a wipe must not depend on the pusher's
hooks having run: `doc/08_tracking/bug/fourth_tree_wipe_6f86ff32a7d_guard_not_enforced_2026-08-11.md`
found that a stale `core.hooksPath` plus a non-executable hook file silently
downgraded every guard above to advisory for a real push, and the wipe was
only found by luck.

```bash
sh scripts/check/watch-origin-tree-health.shs --once                # single check, verdict + exit code
sh scripts/check/watch-origin-tree-health.shs --once --rev <sha>    # check an explicit rev, no fetch
sh scripts/check/watch-origin-tree-health.shs --watch [interval_s]  # loop (default 300s), alerts on state CHANGE only
```

Same verdict convention as the guards: `PASS — <n> invariant(s) checked,
origin/main healthy (<files> files)` exit 0 / `FAIL — ...` exit 1 / `ERROR —
nothing was checked` exit 2. Thresholds (90,000/150,000 absolute file-count
band, `src/` entry band 13..25, `src/runtime >= 150` canary) mirror
`check-tree-size-push.shs` — that script is the source of truth; the
watchdog's `--selftest` cross-checks the two files' literal values so they
cannot drift apart silently. On detecting a bad tip it prints the exact
restore recipe (temp-index read-tree from the healthy parent, fast-forward
`commit-tree`, push) but never runs it — it only alerts, never auto-restores.
No cron/systemd unit is installed by default; running it continuously is an
operational choice for whoever owns the watching machine.

## Sync must never clobber (anti-revert protocol)

Hourly/periodic "sync" commits (e.g. `chore(sync): session work products`) have
repeatedly REVERTED other sessions' landed fixes by snapshotting a **stale**
whole working copy and pushing it — while falsely claiming "fixes preserved at
origin versions". A sync that reverts is worse than no sync. Mandatory:

1. **Rebase before you snapshot.** `sj raw jj git fetch && sj raw jj rebase -d
   main@origin` FIRST, resolve, and only then snapshot the WC. Never commit a WC
   captured before the latest fetch.
2. **Never whole-WC-commit files this session didn't change.** A sync commit
   carries only files THIS session actually authored. Do not `jj commit -a` /
   `git add -A` a full stale tree. Scope the commit to your changed paths.
3. **Revert guard (blocks the push).** For every file in the outgoing range,
   confirm the change is a forward delta, not a rewind of someone else's fix:
   `git diff main@origin..$TIP -- <path>` must not restore an older version of a
   file you didn't touch. If any hunk reintroduces code origin already moved past
   (symbol-grep origin to confirm), STOP and drop that path — do not push.
4. **Never write "fixes preserved at origin versions"** unless you verified it by
   symbol-grep on `main@origin` for each fix. An unverified preservation claim is
   how the last three clobbers hid themselves.

Non-code artifacts (docs, skills, workflows, spipe state) may sync freely; the
danger is only `src/**`, `scripts/**`, and other product code — hold those to the
guards above. Upgrade path: a `scripts/check/` pre-push hook that fails when the
outgoing range reverts a product file the committer didn't author.

## LLM wiki before commit

Before committing feature work, refresh the related LLM wiki entries so the
commit ships with current knowledge links: the affected
`doc/00_llm_process/feature_expert/<feature>/skill.md` and
`doc/00_llm_process/layer_expert/<layer>/skill.md`. Templates:
`.spipe/spipe/doc/00_llm_process/template/{feature,layer}_skill.md`. Commit the
wiki update in the same change as the work it describes.
