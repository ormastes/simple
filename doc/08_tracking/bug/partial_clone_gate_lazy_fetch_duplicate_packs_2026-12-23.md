# push gate lazy-fetches release tips; each one adds a ~191 MB duplicate pack

Status: open. Nothing changed. The cause below is the BEST CANDIDATE, NOT PROVEN. Area: push gates, shared partial clone.

## Symptom
`.git/objects/pack` of the shared clone gains a ~200 MB pack at push times
(about 265 packs, 49 GB). The newest ones hold the same 102451 objects.

## Command
`scripts/check/check-push-must-pass.shs`, about line 1915 (release lines loop of
`rebased_push_published_base`) and about line 2000 (no-release-upstream branch):

    git rev-parse --verify --quiet "$sha^{commit}" >/dev/null ||
        published_line_fetch ...

`$sha` comes from a live `ls-remote`. In a `blob:none` clone, `rev-parse` of a
missing commit starts a lazy fetch of it. It succeeds, so `published_line_fetch`
(a named fetch that sends haves) is never reached.

## Why git does not see that it has the objects
1. The lazy fetch uses `fetch.negotiationAlgorithm=noop`: no haves, so the server
   resends the commits and trees back to the shallow boundary (~65000 objects, 14 MB).
2. `index-pack --promisor` then runs `repack_local_links()` (builtin/index-pack.c):
   objects the new pack links to, whose local copy is not in a promisor pack, are
   packed again into a new pack with an EMPTY `.promisor`. All 102451 of them also
   sit in a non-promisor pack. git finds that copy, so the next fetch packs them
   again.

## Evidence (read only)
- Each 200 MB pack (empty `.promisor`) follows, about 10 s later, a ~14 MB pack
  whose `.promisor` is one line "<sha> <sha>" (fetch by object id, no ref name).
  Seen for 6e2508f579, d106957900, d076ea5b6d, 7023ec7406: release merge commits
  a few minutes old.
- Two of the 200 MB packs: identical object lists (102451 of 102451).
- All 102451 are also in packs without `.promisor`.
- The newest fetch times fall inside lane push windows (push logs 14:58-15:02,
  14:59-15:05). Timing only: no per-process trace was taken.

## Not proven
- No trial fetch or trace was run. `GIT_TRACE2_EVENT` on the next normal push
  would name the parent command.
- `lib/tree-identical-merge-admission.shs` (`have_tip`) also fetches by object id
  and leaves the same kind of `.promisor` line; it may add some of the copies.
- Step 2 of the mechanism is from the v2.55.0 source (summarized fetch) and the
  pack contents, not from a run.

## Proposed fix (needs the gate owner)
1. At both sites: `GIT_NO_LAZY_FETCH=1 git rev-parse --verify ...`, so a missing
   tip goes to `published_line_fetch`. This removes the 14 MB full refetch.
   It does NOT by itself stop step 2: any promisor fetch can trigger the repack.
2. To stop step 2, the non-promisor duplicates must go, or the gate must not
   fetch (for example measure from an already-fetched base and refuse with
   "run git fetch first"). A full repack of the shared clone would do the former:
   the clone owner's decision, not to be run by a lane.
3. Until then: fewer fetches and pushes (current one-per-hour limit).
4. Test for 1: a fixture partial clone with an unfetched tip; the gate must leave
   no `.promisor` line of the form "<sha> <sha>".

## Side finding
`.git/objects/maintenance.lock` (0 bytes, dated the 29th of an earlier month)
blocks automatic maintenance in the shared clone. Not removed.

## Observed on one named fetch (2026-12-23 15:45)
Pack list compared before and after `git fetch origin release/1.0.0` (haves sent):
a 3.3 MB pack (798 objects, `.promisor` "<sha> refs/heads/release/1.0.0") and,
2 s later, a 7.9 MB pack with an EMPTY `.promisor` (10670 objects).
So a fetch does add a second, repacked pack (`index-pack --promisor`). The 200 MB
size was not reproduced: it has been seen only after fetches by object id.
That the gate line starts those is still not proven.
