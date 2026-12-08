# Carbon pack version floors lost during release merge

Protected release commit `dae46671801b73aa38e8b843a88d3ed54d2461f7`
contained these admitted manifest floors. Subsequent merge `9d48fe5db78`
(PR #15585; source changes include the IAS front/HIR work) lowered five
unrelated manifest entries. The later release revision
`33836fa622b18a599ea6409e36bc33f2dc6884b0` retained the rollback.

| Pack | Prior semver / ABI | Rolled back semver / ABI |
|---|---|---|
| simple_nogc_sync_mut | 1.13.0 / 1.13 | 1.11.0 / 1.11 |
| simple_gc_async_mut | 1.3.0 / 1.3 | 1.2.0 / 1.2 |
| compiler_mir | 1.4.0 / 1.4 | 1.3.0 / 1.3 |
| compiler_codegen | 1.4.0 / 1.4 | 1.2.0 / 1.2 |
| compiler_driver | 1.13.1 / 1.13 | 1.11.0 / 1.11 |

The exact source comparison shows no changes in those five pack roots
between the protected revisions. Preserve the independently advanced
compiler_front 1.7.0 and compiler_hir 1.4.0. Restore the five floors; do
not revert IAS source or infer new ABI claims. These are manifest corrections,
not a new SDK or package release.

The Carbon planner previously checked unchanged semver/ABI-major when a
public interface changed, but an unchanged source tree with a lower version
could pass. Validate the requested explicit Git base manifest before any
plan/build work: semver precedence (numeric core and prerelease) and ABI
major/minor must not decrease for retained pack IDs. ABI major advancement
may reset minor. Keep the existing interface-change checks in addition.
New pack IDs have no previous floor. A valid explicit base commit predating the manifest retains the existing
initial-history behavior; an invalid/missing ref or invalid present manifest
fails. The base commit is resolved once for both floors and source digests.

The executable selftest adds an unchanged-source Git rollback negative case,
numeric prerelease reversal and ABI-minor reversal, stable advancement,
ABI-major reset, stable-to-prerelease reversal, invalid explicit ref, duplicate
base row and invalid base semver. The exact previous
protected manifest is the historical floor for checking the repair.

## Rebase over subsequent protected changes

Protected `c95350addbf161bc532c14c913b9391eb8877d89` added MIR, codegen and
compiler-driver sources after the earlier floor comparison. Its manifest
advanced codegen 1.2.0 -> 1.3.0 and driver 1.11.0 -> 1.12.0 from the already
lowered values. Preserve those independently intended minor/ABI advances
above the historical floors: codegen 1.5.0 / ABI 1.5 and driver 1.14.0 /
ABI 1.14. The changed MIR implementation receives 1.4.1 / ABI 1.4; the two
unchanged library packs retain their exact historical floors. Front/HIR
1.7.0 and 1.4.0 remain unchanged. This PR changes no pack source bytes.
