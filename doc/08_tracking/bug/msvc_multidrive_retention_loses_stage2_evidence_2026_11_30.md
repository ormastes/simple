# MSVC retention lost the matrix evidence and compiler candidate

**Status:** closed (fixed) — verified on GH Actions `windows-build.yml` run `50768634605` (2026-12-21; `doc/08_tracking/evidence/goal_win_1245_ci_50768634605_2026-12-21.md`).

Bug: `msvc_multidrive_retention_loses_stage2_evidence_2026_11_30` (P1).

Run 46322155045, job 141532508469, source
`541a155fa519740ef69da2d062b25fd1d4941c6a` completed the native Stage2
build, sanity and receiver checks, then returned status 1 from the strict
compiler test matrix. Its advertised summary, rejection and test log were
not retained. The actual failing task and cause remain **UNKNOWN**.

The separate upload failed because workspace `D:/a/simple/simple` could
not parent a referenced object in the canonical `C:/Users/runneradmin/.cache/simple`
bootstrap CAS. Only five setup/controller files (134044778 bytes) survived.
The retained executable/library files are setup seed outputs, not an admitted
Stage2 or P3 producer. This later retention error does not explain the matrix
failure. No native retry or compiler change is justified by its aggregate exit.

The workflow also cached legacy Cargo locations while the canonical storage
owner selected user-storage Cargo home/target directories. The restore missed,
and no failure-time cache-save poststep was observed.

The candidate repair projects the existing canonical Cargo directories before
the seed build and explicitly saves them after failure. Early workspace/Cargo
and pre-strict pinned storage descriptors bind retention roots. Critical matrix
evidence is independently uploaded first. Declared produced roots and their
reachable owned CAS payloads are copied as ordinary bytes into physically
verified workspace `.msvc-retention`, preserving originals. SDN records hashes,
link relationships, missing/errors, truncation and charged rejected fragments.
Only a final ordinary-contained tree may be uploaded; partial evidence never
constitutes producer, phase, runtime or cache admission.

Validation: the first focused run passed 16 filesystem/controller fixtures in
0.304 seconds, with zero skips, including actual Windows file/directory symlinks,
owned CAS closure, outside/broken/cyclic targets, source replacement/change,
rejected-fragment bounds, early Cargo-only scope and empty selected outputs.
Changed Bash/YAML syntax and scoped whitespace checks passed once. These are
harness checks; the changed native retention route and compiler matrix are
**UNRUN**. No durability claim is made.

Root review additionally required absolute seed-path transport and finite
directory traversal independent of file count. The repair uses `cygpath -am`,
streaming directory/Cargo selection, a visited-entry budget, a depth budget
with one aggregate omission, and a separate manifest-row cap. Five new boundary
fixtures plus four affected traversal/Cargo cases passed once in 5.689 seconds,
with zero skips; the twelve unaffected earlier PASS results were held.

External evidence: `C:/dev/phase4-checker-evidence/msvc-retention-20261130/`;
original single-download evidence:
`C:/dev/lanes/phase4-msvc-producer-evidence-20261130/combined-541a/`.

### 2026-12-13 critical log ordering

A six-directory matrix with a five-entry collection budget reproduced a
missing Stage2 test log on Linux. Critical collection now copies the log and
two progress files before walking the matrix. The regression fixture verifies
that the log survives and the receipt still reports a partial capture.
The two hidden retention directories have separate upload assertions so an
unrelated diagnostic upload cannot mask a missing retention setting.
Native Windows cross-drive upload and matrix execution still need verification.

### 2026-12-15 oversized log keeps its tail

A critical diagnostic larger than the 64 MiB file limit kept only its head, so
a long matrix log lost the failing task at its end. Critical diagnostics are now
copied tail-first (`window=tail` in the manifest, state `TRUNCATED`, status
`PARTIAL`). Focused fixture `test_oversized_log_keeps_failure_tail` failed before
and passed after (`python -m unittest scripts.check.tests.test_retain_windows_msvc_bootstrap`,
33 tests, 1 pre-existing skip).

Status: fix-implemented-verification-pending. Native verification: rerun the
Windows MSVC producer workflow (`.github/workflows/windows-build.yml`) on a
separate-drive runner and confirm `.msvc-retention/critical` holds the matrix
log and `retention.sdn` upload succeeds.

## 2026-12-18 Lane W1 Windows Verification (`3f7adfedb100`)

- Re-verified `python -m unittest scripts/check/tests/test_retain_windows_msvc_bootstrap.py` on Windows x86_64: `Ran 33 tests in 11.090s, OK (skipped=1)` (32 executed).
- Held at `fix-implemented-verification-pending`: hosted separate-drive (`D:` workspace / `C:` CAS) CI retention upload (`todo:1245`) and distinct `_spec.spl` `close_evidence` pair remain pending.

## 2026-12-19 p5-laneb Wave 4 Windows Verification (`28ec703731e9`)

- Re-verified `python -m unittest scripts/check/tests/test_retain_windows_msvc_bootstrap.py` on Windows x86_64: `Ran 33 tests in 1.896s, OK (skipped=1)` (`32 executed`). Held `fix-implemented-verification-pending` under `blk_w2_multidrive_ci_todo1245`.
