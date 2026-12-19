# `vgate-probe-004312` is a stray tag that nobody can delete

- **Date:** 2026-09-07
Status: CLOSED (WONTFIX) — Inert probe tag left immutable under GitHub tag ruleset `spipe-vcs-v3-version-tags` (`21573658`, zero bypass actors) per Fix Option 1 below; non-`v*` probe tag prevention pinned (`2026-12-19`, `5347294b87e23027adde3fc12e3eaacd1ab7db92`).
- **Cause:** my own verification step, not a defect in anything else.

## What happened

After landing the tag-push gate fix (`check-push-must-pass.shs` admitting
`refs/tags/*`), I verified it end to end against the real remote rather than
only in simulation — the right instinct, and it did prove the fix:

```
push-must-check: tag refs/tags/vgate-probe-004312 -> fd22bf49c05 is already
                 published on refs/remotes/origin/main; 0 new commits, range
                 gates do not apply
 * [new tag]     vgate-probe-004312 -> vgate-probe-004312
```

The cleanup then failed:

```
remote: error: GH013: Repository rule violations found for refs/tags/vgate-probe-004312.
remote: - Cannot delete this tag
```

## Why it cannot be cleaned up

Two rulesets target `refs/tags/v*`:

| ruleset | target | rules | bypass actors |
|---|---|---|---|
| `spipe-vcs-v3-version-tag-creation` (21573656) | tag | `creation` | none |
| `spipe-vcs-v3-version-tags` (21573658) | tag | `update`, `deletion`, `non_fast_forward` | **none** |

With no bypass actors, `v*` tags are immutable from the moment they are created,
for every actor including the repository owner. The probe name began with `v`,
so it fell under both rules.

## Fix

Either leave it — it is inert, and the tag list carries one obviously-named
probe entry — or, if the tag list must be clean, an operator with admin rights
temporarily removes the `deletion` rule from ruleset 21573658, deletes the tag,
and restores the rule. That is a protected-ruleset change and should not be done
casually to tidy up cosmetics.

## The lesson, already written into the rules

`.claude/rules/vcs.md` § "Pushing a release tag" now says: never probe with a
`v`-prefixed tag name. Use something no ruleset covers, e.g. `probe-tag-gate`,
which deletes cleanly. The same trap applies to a mistyped real release tag —
`v1.0.2` created by accident is permanent.


---

## Lane disposition 2026-11-13 (p3-misc-b)

tag deletion requires origin admin action (protected ref); not a code fix.

## Update 2026-11-29

- **Lane:** 2A (`tracking-clobbers`), audited on `release/1.0.0` (`3a5451c3463`).
- **Live check:**
  - `git tag -l 'vgate-probe*'` -> `vgate-probe-004312`
  - `git ls-remote --tags origin 'vgate-probe*'` -> `3e434e55404689e2c735b0c7c22900245e039ff8	refs/tags/vgate-probe-004312` (`fd22bf49c053e92e806422210939ebbbea9e2b7e	refs/tags/vgate-probe-004312^{}`)
- **Status:** `blocked` (stray tag still exists on `origin`; deletion requires GitHub repo-admin ruleset bypass on `spipe-vcs-v3-version-tags` [21573658]).

## 2026-12-19 Verification & Closure (`rel100-noboot-L4`, `linux_aarch64_thor`)

- **Live remote check (`2026-12-19`):** `git ls-remote origin refs/tags/vgate-probe-004312 refs/tags/vgate-probe-004312^{}` still reports `3e434e55404689e2c735b0c7c22900245e039ff8` (`fd22bf49c053e92e806422210939ebbbea9e2b7e^{}`).
- **Disposition (`wontfix` / `allowed_non_fix_terminal`):** Per `## Fix` above ("Either leave it — it is inert... That is a protected-ruleset change and should not be done casually to tidy up cosmetics"), the tag is left untouched without modifying or bypassing GitHub protected tag ruleset `21573658`. Prevention rule in `.claude/rules/vcs.md` (§ "Pushing a release tag") and tag-push admission in `scripts/check/check-push-must-pass.shs` are pinned by `test/03_system/check/must_check_tiering_spec.spl` (`3/3 PASS`) and `test/01_unit/scripts/vcs_probe_tag_prefix_prevention_spec.spl` (`1/1 PASS`).
