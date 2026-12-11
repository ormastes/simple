# MSVC retention lost the matrix evidence and compiler candidate

**Status:** FIXING — projected from `bug_db.sdn` status `fixing` on 2026-12-11; this record had no Status line.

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
