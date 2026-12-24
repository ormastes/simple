# Trusted BASE runner fails every PR that shrinks a ratchet baseline

Canonical bug: `trusted_base_gate_stale_baseline_row_catch22_2026_12_01`.
Related: `trusted_base_gate_overwrites_authorized_protected_manifest_2026-11-30.md`
(same overlay, different file).

## Symptom

PR #13322, head `767dbc6dd30`, CI merge commit `243a2fc6e7d`, BASE
`2ad46e28c32`, run `46634984275`: the required job "Code Idiom & Structural
Ratchet Gates" failed one of 96 rows, `push-text-len-unit-mix`:

```
src/lib/nogc_sync_mut/js/engine/interpreter_async.spl prefix (len() as byte width) (STALE baseline row; remove it)
FAIL — 8 touched file(s) checked, 0 new / 1 stale unit-mix row(s), ...
```

The PR fixed that site and deleted its row from
`scripts/check/text_len_unit_mix_baseline.txt`. On the head and on the merge
commit the same gate PASSes.

## Cause

`scripts/check/run-trusted-base-gate.shs` replaces all of `scripts/check` and
`config/check` with BASE's copies (only `private_import_baseline.txt` and the
protected-script manifest cross back). The BASE checker therefore compares the
fixed tree against BASE's baseline, which still lists the fixed site, and fails
it as STALE. Keeping the row instead fails the local pre-push gate, which
reads the candidate's baseline. Every PR that improves a ratcheted site is
stuck between the two; only an admin merge lands it.

## Fix

The launcher (itself extracted from BASE by `required-gates.yml`) rebuilds each
baseline in its BASE-authored `SHRINK_ONLY_BASELINES` list as the BASE lines that
the candidate's stage-0 index blob still carries as exact whole lines (BASE
comment and blank lines always kept). The result is a subset of BASE by
construction; no candidate byte is installed:

- a row the PR removed is dropped, so its stale verdict goes away;
- a row the PR added is ignored (NOTE line), so the violation it would excuse
  is still NEW and FAILs;
- a swapped row (one removed, one added) still FAILs on the added violation;
- a deleted baseline file keeps BASE's copy.

`sh scripts/check/run-trusted-base-gate.shs --selftest` exercises these cases
through the same overlay function as the real run, with a toy ratchet that
uses the real gates' verdict shape (7 fixtures). With the overlay made a no-op it fails
`remove-fixed-row` (1 of 7); with the fix, 7 of 7 pass.

Because CI runs the BASE launcher, the fix takes effect for PRs whose BASE
already contains it. #13322 goes green after a rebase onto such a base or a rerun against it.

## Affected baselines

The required job runs the local tier: every `local` row plus the `push` rows
with `push_blocking=true` (`run-gate-tier.shs` `select_rows`; `ci` and
`bootstrap` rows are not selected). Run 46634984275 checked 96 rows. These
baselines are read from the overlaid working tree by one of those rows, fail on
a stale row, and each data row excuses one existing violation. They make up
`SHRINK_ONLY_BASELINES`:

| baseline | row |
|---|---|
| `text_len_unit_mix_baseline.txt`, `text_len_bounded_byte_scan_baseline.txt` | `push-text-len-unit-mix` |
| `module_file_dir_ambiguity_baseline.txt` | `local-module-file-dir-ambiguity` |
| `render_single_owner_baseline.txt` (added 2026-12-25) | `local-render-single-owner` |
| `torch_dyn_facade_lexical_owner_baseline.txt` (added 2026-12-25, no rows today) | `local-torch-dyn-facade-lexical-owner` |

Membership is by exact whole line. A baseline holding two identical rows keeps
both until the PR removes both, so a duplicated row can still fail as stale.
That is conservative, not loosening; the listed files have no duplicates.

The same catch-22 applies to ratchets whose rows run only in the `ci` tier:
`cpu_lane_hotloop`, `guard_wiring_unwired`, `pid_keyed_build_artifact`,
`orphaned_docstring` and `ui_backend_isolation`. Those rows are not in the
required job, so they are deliberately not listed. Add one to the list only if
its row joins the local tier, after the three properties above are checked for
it. `cpu_lane_hotloop` rows carry a count: lowering a count changes the line,
so the BASE row drops out entirely and the remaining hits FAIL as NEW.

## Not covered, stated rather than closed

These trusted-lane gates read their baseline from a commit (`git show
<rev>:...`), not from the overlaid tree. The overlay can neither help nor harm
them, so they read the CANDIDATE's baseline even in the trusted lane:

- `local-nil-option-reader-mix` (`nil_option_reader_mix_baseline.txt`, `--rev {rev}`);
- `push-lib-common-no-os-import` (`lib_common_no_os_import_baseline.txt`, `--rev`);
- `push-continuity-proven-setters` (`continuity_proven_setter_allowlist.txt`, `--changed {range}`, reads `$head:`);
- `local-rt-dual-implementation` (`rt_dual_implementation_baseline.txt`, `--rev {rev} --baseline-rev {base}`; a delta against BASE, so the frozen rows are informational).

Whether a PR can add rows to those four baselines depends on each gate (the
nil-option gate deltas against the merge-base). That is a separate trust question, and it is not closed here.

Baselines outside the list, such as floors, perf or pixel thresholds, counts and
required lists, keep the old behaviour: BASE's copy is used, and deleting a row from
those could loosen a check.

## Same fault in the moved-base revalidation (2026-12-25)

`release-base-revalidate.shs` (since a06411757fc, #20406) re-runs rows on the
merge with a moved release tip. It put the live tip's `scripts/check` in place
without the overlay above, so a PR that removed fixed rows failed as STALE each
time release moved: #20522, run `51611485497`, `push-private-import-baseline`,
`9343 checked, 4 stale`. Its header listed this as a known limit; neither the
commit nor the PR gives a reason for it.

It now calls the live tip's launcher (`run-trusted-base-gate.shs
--overlay-baselines <tree> --base <live tip>`), so both passes use one function
and one list. The merge tree's index holds the three-way merged baseline, so
rows that release gained meanwhile are kept. A row the PR adds still excuses
nothing. The step runs the event base's copy: the fix works for PRs whose
event base contains it.

All five shrink-only baselines belong to rows the revalidation re-runs:
`push-text-len-unit-mix` with the range and ref rows, the other three by id in
`TREE_IDS`. A torch row carries a call count: lowering it changes the line, so
the old row drops out, the new one is ignored and the calls that remain FAIL as
new. Remove all of that symbol's calls, or none, in one PR.
