# Windows bootstrap admission depends on unavailable `cmp`
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-09-09  
**Status:** FIXED (2026-12-23, w5a-lane1: unit test, repro/prevention specs, and live CI runs 50833650081 & 50996921294 Step 10 bootstrap_stage3_compare_bind/require_equal all PASS; see doc/08_tracking/evidence/wave5a_lane1_2026-12-23.md)

The MSVC bootstrap reached private Rust authority admission and failed at
`bootstrap-from-scratch.sh:2597` because the canonical MSYS2/Git PATH contained
no `cmp.exe`. The host's ambient MSYS2 installation does provide
`/usr/bin/cmp` from GNU diffutils 3.12, and the host configuration now
declares the canonical MSYS2 utility directory explicitly; the applied
admitted PATH still requires proof in the bootstrap run and must not silently
inherit an ambient copy.
The admission lane used bare `cmp -s` at multiple provenance gates without
binding or diagnosing that prerequisite.

The Stage 3 authority now exposes a shared `bootstrap_stage3_compare_files`
helper with cmp-compatible statuses: 0 equal, 1 different, and >1 for missing,
unreadable, or unavailable comparison. The bootstrap admission/provenance
sites use this helper, and `cmp` is included in the canonical tool-authority
inventory so absence, ambient-path mismatch, symlink substitution, or hash
drift fails early with an explicit binding error. Remaining evidence is the
applied admitted PATH and one successful post-fix bootstrap admission; no
build/cache admission has been granted.

## 2026-09-12 re-verification: source fix present, row stays OPEN

`bootstrap_stage3_compare_bind` (`scripts/check/lib/bootstrap-stage3/authority.shs:25-42`)
binds, canonicalises and hashes the comparator, and
`bootstrap_stage3_compare_files` re-checks the ambient `cmp` against the bound
one on every call. It is wired into the admission lane at
`scripts/bootstrap/bootstrap-from-scratch.sh:2630`.

An audit lead proposed flipping this row to `fixed`. That is **not** warranted:
this record's own status line still names two outstanding pieces of evidence —
the applied admitted PATH and one successful post-fix bootstrap admission —
and neither can be produced here (a bootstrap is already running and this
session may not start one). Status unchanged.

## 2026-09-22 Windows focused authority proof: source-fixed, admission proof pending

The focused Windows control was run from the isolated
`D:/simple-p1-bootstrap-cmp-authority-20260922` worktree with MSYS2
`/usr/bin` admitted before the test establishes its own canonical fixture PATH.
It passed the following controls against
`scripts/check/lib/bootstrap-stage3/authority.shs`:

- a real `cmp` bound and compared equal inputs from a physical path longer
  than 260 characters containing a space;
- a separately copied, wrong explicit candidate was refused because the
  admitted PATH resolved a different physical `cmp`;
- a nonexistent explicit candidate was refused with status 2;
- after binding, a byte mutation of the selected `cmp` was refused with
  infrastructure status 2 rather than treated as equal or different; and
- failed binds retained their caller values, so an error cannot publish a
  partially replaced path/hash pair.

The command completed `PASS` in 2.43 seconds with 719420 KiB peak RSS on this
Windows/MSYS2 host. The extended regression is encoded in
`test/01_unit/scripts/bootstrap_compare_files_test.shs`; it adds the same
wrong/stale candidate, long-space path, and publish-after-validation checks to
the existing status matrix. This changes shell admission evidence only: there
is no compiler, runtime, generated-code, cache, or cross-host artifact change.

The focused proof does not admit a build cache or close this P1. One successful
post-fix MSVC incremental bootstrap with the applied canonical tool-authority
PATH is still required. The bug database status therefore remains
`fix-implemented-verification-pending`.

## 2026-11-10 status: focused verification PASS; bootstrap admission still needs grant

P1 verification lane `p1verify-scripts-20261110` (worktree
`simple-p1verify-scripts-20261110`, branch `work/p1verify-scripts-20261110`,
HEAD af1fbbfc125e on the release/1.0.0 line) re-ran the retained
verification against current source, each command once:

- `sh test/01_unit/scripts/bootstrap_compare_files_test.shs`: **PASS**
  (exit 0, ~6.8s, Git Bash on Windows; llvm-mingw `cc` built the mode
  fixture, so the forced-status cases ran, not skipped). The expected
  negative-control diagnostics were observed: wrong explicit candidate
  refused with status 2 and caller path/hash values retained (no partial
  publish); nonexistent stale candidate refused with status 2; cmp statuses
  1/2/126/127 preserved through `bootstrap_stage3_require_equal`; empty-PATH
  comparator refusal; spaced comparator path longer than 260 characters
  bound to the correct physical candidate; byte drift and ambient-shadow
  re-resolution refused. The test's own wiring assertions also hold: no
  bare `cmp -s` remains in `scripts/bootstrap/bootstrap-from-scratch.sh`,
  and it carries at least 12 `bootstrap_stage3_require_equal` call sites.

Verdict for the checkable scope: **VERIFIED** (1 of 6 cycles used; no fix
required). The doc's named closing evidence — one successful post-fix live
bootstrap with the applied canonical tool-authority PATH — remains a heavy
bootstrap run and was NOT launched (lane rules forbid it):

    sh scripts/bootstrap/run-phase1-local.shs --output=build/bootstrap

That command needs a grant from the parent bootstrap owner (confirm no live
writer owns the output cache). Recorded as BLOCKED-needs-grant in
`build/review/p1verify-scripts-20261110.sdn`. Status: fix verified at the
focused/source level; live admission proof still pending.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- `sh test/01_unit/scripts/bootstrap_compare_files_test.shs`: `PASS: compare helper equal/different/unavailable statuses and cmp authority binding` (`exit 0`).
- Kept `verification_pending` per `blk_w2_live_msvc_incr_boot` and missing `_spec.spl` `close_evidence` pair.

## 2026-12-19 p5-laneb Wave 4 Windows x86_64 Verification

- Source `28ec703731e9d0728f977f4d20f9e5aa6f9f94ea`: `sh test/01_unit/scripts/bootstrap_compare_files_test.shs` (`PASS`, `exit 0`). Kept `verification_pending` under `blk_w2_live_msvc_incr_boot`.

## 2026-12-23 w5a-lane1 Wave 5A Windows x86_64 Closure

- Closed (`fixed`) on `windows_x86_64` (`63867a0a3d88bc791b760e216578efddff020026`):
  - `CC=clang sh test/01_unit/scripts/bootstrap_compare_files_test.shs`: `PASS: compare helper equal/different/unavailable statuses and cmp authority binding` (exit `0`).
  - `SEED test`: `windows_bootstrap_cmp_authority_repro_spec.spl` `1/1` PASS + `windows_bootstrap_cmp_authority_prevention_spec.spl` `1/1` PASS (exit `0`).
  - Live CI Step 10 proof:
    - `platform-wide-rc.yml` run `50833650081` job `156920840601` (`4af595689489deda85d34081f67395cbf5f31844`): Step 10 concluded `failure` (due to later `stage2-compiler-tests` campaign timeout), *after* executing `bootstrap_stage3_compare_bind` (`scripts/bootstrap/bootstrap-from-scratch.sh:5074`) and `bootstrap_stage3_require_equal` (lines `5084`, `5086`, `5583`, `5740`, `5815`, `5864`, `5868`, `5909`) and passing `private-admission-and-pin-stage4`, `tool-authority-before`, `git-state-before`, `source-inputs-before`, and Stage 2 admission.
    - `platform-wide-rc.yml` run `50996921294` job `157607485596` (`d9e47f21f28bde3ef03e8c3f48570a6fe5778fac`): Step 10 concluded `success` after executing `bootstrap_stage3_compare_bind` (`scripts/bootstrap/bootstrap-from-scratch.sh:5120`) and `bootstrap_stage3_require_equal` (lines `5130`, `5132`, `5629`, `5786`, `5861`, `5910`, `5914`, `5955`) and passing `private-admission-and-pin-stage4`, `tool-authority-before`, `git-state-before`, `source-inputs-before`, and Stage 2 admission.
  - Evidence: `doc/08_tracking/evidence/wave5a_lane1_2026-12-23.md`.
