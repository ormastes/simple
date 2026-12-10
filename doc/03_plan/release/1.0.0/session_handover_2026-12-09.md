# Session handover — Simple 1.0.0 completion

Date: 2026-12-09 / 2026-12-10 (Korea time)
Target: `release/1.0.0`

## Landed across Waves 1 & 2

- **Wave 1 (all 5 handover candidates + Eleventh Checkpoint merged onto `release/1.0.0`):**
  - PR #15863 merged at `ad47961831ffa6781cc5ec158114d72c88720928`: Wiki A4 bare-Git generation registry (`593560bb2777`, Cycle 3 native 0/0, `7,680` KiB).
  - PR #15865 merged at `9723a4d571ee267f31243f510c059b366b5940ef`: SCV SJ generation-fenced lease (`a4c9168ebd8f`, Cycle 1 native 0/0, `87,664` KiB) + stale `private_import_baseline.txt` cleanup.
  - PR #15868 merged at `e7659cdc225a0bf56e1b3e842c37cf50dc050496`: RBAC `DevHubProjectPermitIssuerV1` (`043ef53f527a`, Cycle 6 native 0/0, `1,616` KiB).
  - PR #15871 merged at `bb9cd17eda311c0ff9339971f6c391f7eccd2ad9`: SSOD access-session EdDSA binding (`b1ce7e6ad1d8`, Cycle 6 native 0/0, `392,760` KiB; `simple_nogc_sync_mut` `1.30.0`).
  - PR #15875 merged at `5a9d72b1b77d83f24079bf060b2b6a2e2dc35a23`: `AuthorityStoreV1` outward snapshot isolation (`8a38b8102b8c`, Cycle 1 native 0/0, `7,040` KiB; `simple_nogc_sync_mut` `1.31.0`).
  - PR #15878 merged at `6df7cce386835fce29d856812ad7b6caf322d7ed`: Eleventh completion evidence checkpoint.
- **Wave 2 (DevHub composition slices, SPipe specs/manuals, and SCV structural equality fixes merged onto `release/1.0.0`):**
  - PR #15891 merged at `a5856837051efb0f591ba6a5bcb456928306e71f`: Authenticated DevHub issue-evidence read ingress (`src/app/devhub/issue_evidence_ingress_v1.spl`), semantic `scope`/`principal` check fix in `project_permit_issuer_v1.spl`, SPipe spec & manual (`issue_evidence_ingress_spec.{spl,md}`), Cycle 1 `stage2-admitted` 0/0 (`873s`, `149,916` KiB, 3/3 `PASS`).
  - PR #15892 merged at `b1f06d042c8c35ed86a6d9c4b7383cf98fc4ff4b`: Immutable bare-Git wiki page reader & expected-old CAS writer (`src/app/devhub/wiki_git_page_v1.spl`), single-process + two-process concurrent CAS + `git fsck --strict` fixture, SPipe spec & manual (`wiki_git_page_spec.{spl,md}`), Cycle 1 `stage2-admitted` 0/0 (`602s`, `7,592` KiB, 3/3 `PASS`).
  - PR #15895 merged at `bac9a374d34a829025705a4e8a21126c2e950ac5`: Operator-authorized SCV checkpoint install & resume (`src/app/devhub/checkpoint_scv_install_v1.spl`), native equality fixes (`DbRecordPage`/`DbPageManifest` `__eq__` in `src/lib/scv/db_pages.spl`, `path_identity_same` in `checkpoint_objects.spl`, explicit tuple field checks in `checkpoint_store.spl`), `scv` Stage 2 build-input closure entry (`scripts/bootstrap/stage2-build-input-app-dirs.txt`), SPipe spec & manual (`checkpoint_scv_install_spec.{spl,md}`), Cycle 3 `stage2-admitted` 0/0 (`1080s`, `111,372` KiB, 3/3 `PASS`). Prior CI run `48414842816` passed 103/106 before the `scv` list entry; run `48416102445` stayed `queued` behind `Phase Ladder`/`Cortex` while all 11 local gates passed on `c6f39521a500`.
- **Simply draft PR #9** (`ormastes/simply#9`) remains untouched OPEN/draft at `46c0c41ea87b3532203b703272d07aa79952e102`. No public-site launch.

## Open work and state after Twelfth checkpoint

1. **Hosted ingress & transport boundaries:** HTTP/TLS endpoint wiring, request body/concurrency limits, and denial audit sink attribution for `issue_evidence_ingress_v1`, plus installed CLI/web transport handlers for `wiki_git_page_v1` and `checkpoint_scv_install_v1`, remain open.
2. **SCV restore & cross-platform coverage:** Modified `.page` corruption test, non-empty prior active generation install tests, and Windows/macOS SJ lease parity remain open.
3. **Bootstrap script baseline:** Pre-existing `scripts/bootstrap/bootstrap-from-scratch.sh` SHA-256 ratchet mismatch (`local-fast-verify-bootstrap-scripts`, `local-bootstrap-unified-scripts-contract`) on `release/1.0.0` remains open and unrelated to DevHub/SCV lanes.
4. **Simply:** Draft PR #9 untouched at `46c0c41ea87b3532203b703272d07aa79952e102`; 169 catalog items still need captures before publication.
5. **Full plan:** A1–A11, S1–S5, C1–C7, P1–P5 and milestones M0–M5 remain partially open across installed candidate conformance, hosted orchestration, team mail/messenger, whole-edition specification/export coverage, runtime C retirement, and final release qualification.

## Resume procedure

- Fetch `origin/release/1.0.0` (which moved to `bac9a374d34a829025705a4e8a21126c2e950ac5` prior to the Twelfth checkpoint PR). Rebase only clean, session-owned branches. `/home/yoon/dev/simple` preserves pre-existing dirty `.spipe/spipe` and untracked `doc/08_tracking/test/test_db.xxh3_4b4dcc83834e0f22.csm`.
- Use RAM-backed `/dev/shm` scratch/caches for `stage2-admitted` native builds with `SIMPLE_BUILD_MEMORY_RESERVE_BYTES=8589934592` and clean scratch/worktrees afterward; preserve receipt dirs under `/home/yoon/dev/simple-completion-*-native-20261209/`.
- Respect protected-branch PR rules (`gh pr diff` byte match, comments/checks inspection, exact-head review, `--admin --merge --match-head-commit`). Note hosted `Required Gates` runner queue saturation behind long-running `Phase Ladder`/`Cortex` jobs; verify all local gates cleanly and record exact runner state truthfully.

## Source records

- [Completion plan](simple_completion_plan_2026-12-08.md)
- [Evidence ledger](simple_completion_evidence_ledger_2026-12-09.md)
- [Twelfth evidence delta](simple_completion_evidence_delta_2026-12-09.md)
- [Issue-evidence hosted ingress design](../../../../05_design/app/devhub/issue_evidence_hosted_ingress_v1.md)
- [Wiki revision write boundary design](../../../../05_design/app/devhub/wiki_revision_write_boundary_v1.md)
- [Operations checkpoint design](../../../../05_design/app/devhub/operations_checkpoint_v1.md)
