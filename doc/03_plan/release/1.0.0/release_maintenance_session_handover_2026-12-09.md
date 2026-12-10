# Release 1.0.0 maintenance — session handover and continuation plan

## Scope and publication status

Target only `release/1.0.0`. This is a continuation of the eight-phase maintenance
program, not a new release, not a claim of release readiness, and not a request
to publish tags. Original plan: [maintenance debt](release_maintenance_debt_2026-12-07.md).
Prior phase checkpoint:
[phase 1 reconciliation and eight-phase status](release_maintenance_phase1_reconciliation_and_eight_phase_status_2026-12-08.md).

Handover branch base: `dd2cccdd74bbbb979b264ac08cecc083799b4dac`.
Latest independently reconciled tracker snapshot:
`2408b323bd9958805cba5c5dadc184c2fde7e9d4`. Counts are bound to that
snapshot, not asserted current at the later handover base. The shared checkout
was fast-forwarded to that snapshot with 111 local changes preserved, zero
ahead/behind at the observation, and tracked file count 157262 -> 157385.

Twenty-six session-owned maintenance PRs are verified merged, including the
initial plan; later tracker dispositions are not attributed to this session.
The goal is incomplete and blocked on the required audit and qualified runtime.

## Remaining work and phase gates

| Phase | Scope | Observed remaining | Next acceptance gate | Planning estimate |
|---|---|---:|---|---|
| 1 | Canonical bug/TODO registration | 750 arithmetic remainder of 1102 pinned findings | Exact source identity, deduplication, owner write/seal check, reviewed PR | 2–4 days |
| 2 | Priority owner verification | 323 of 394 | Exact issue-specific regression and evidence-backed disposition | 3–7 days |
| 3 | General owner verification | 936 of 1122 | Owner repair and exact verification; no speculative closure | 1–3 weeks |
| 4 | Warnings and lint | 76 previously identified Any warnings | Qualified runtime, strict lint and affected compiler/library/MCP checks | 2–5 days |
| 5 | Test debt and test DB | 1345 historical spec identities; 210 batches not run | Qualified runtime and exact per-spec result; strict DB integrity and writer ownership | 1–3 weeks |
| 6 | Nonplatform maintenance | 251 of 761 | Evidence-backed owner resolution; mandatory audit green | 3–7 days |
| 7 | Platform readiness | 461 deferred intents, zero activated | Source-pinned full CLI or guest admission for each target | 1–2 weeks |
| 8 | Release readiness | Not ready | All prior required gates and exact release-candidate evidence | After phases 1–7 |

Phases 2/3/6 overlap in 300 identities. The reconciled union contains 1,977
distinct identities, 717 terminal and 1,260 nonterminal. Terminal tracker
disposition is not equivalent to a passing runtime test. Do not sum the raw
phase counts or add the registration/test/platform queues to the union as if
they were disjoint. The estimates are rough parallel workload ranges, not
calendar guarantees; 2–5 weeks after blocker resolution, with unknown waiting time.

## Landed work

Verified merged PRs: #15066, #15075, #15088, #15106, #15110, #15115,
#15120, #15122, #15128, #15157, #15206, #15213, #15219, #15221, #15226,
#15231, #15232, #15241, #15253, #15255, #15263, #15276, #15292, #15293,
#15294, #15305.

Key outcomes: initial plan and canonical worklists; 352 of 1102 pinned
registration findings handled; structural test ledger reindexing without
changing historical test outcomes; finite test batches with NOT RUN status;
platform intents deferred; profiler timing and worker-lifetime repairs; checker
benchmark accounting; parser summary/sweep and revision-count tooling repairs;
runtime and phase checkpoints. These are not evidence of blanket bug closure.

## Prepared local candidates (not merged)

The following commits are recoverable from the local Git object store. Keep
their existing commits and evidence; do not overwrite other sessions' work.
Revalidate the exact base, changed paths, canonical identities, source blobs,
and relevant gates before any publication.

| Candidate | Preserved local revision | Disposition |
|---|---|---|
| Owner 16 registrations | ea9100d14df8909030801190e3b1add79d3e9043 | Historical owner check passed; latest canonical/alias review incomplete; audit blocked |
| Owner 12 registrations | 23d0bf84c97b96714cf1cf7238ce5ffe9124ea78 | Historical owner check passed; three source-drift holds; current canonical/alias review incomplete |
| Carbon immutable-base tooling | 9f1db318b6881779565e679988e4aa589e80183f | Focused fixture and independent review passed; shared audit blocked |
| Owner/platform checkpoint | 67d301f3bfd7cb3465a2b15255e2d36af435a381 | Independent review passed; stale base stopped publication |
| Warning typed arguments | 706539f7cd2f4b0a0a0574f96c88b6bc33e5ee6b | Runtime and strict-lint verification pending |
| Test DB load guard | 6d4c161d6578fd320a93acc1dfafdb12ee96e79f | Preserve typed schema; residual checks and runtime pending |

Four existing worktree roots under `C:/dev/wt/` respectively:
`release-maintenance-phase1-batch4-20261207`,
`release-maintenance-owner-intake13-20261208`,
`carbon-base-astra-20261208`,
`release-maintenance-runtime-checkpoint-20261207`.

The following two historical worktree directories are absent; both commits were
verified present in the local Git object store. Recreate isolated worktrees from
the exact commits if needed:
`release-maintenance-warning-typed-args-20261207`,
`release-maintenance-test-db-load-guard-20261207`.

The 750 figure is an arithmetic remainder (1102 minus 352 merged dispositions), not a new exact checker queue result. The 28 prepared registrations are not counted as landed. Exclude the three
drifted owner-12 records (seed interpreter dictionary removal, enum-match return
merging, trait-binder import classification) until re-reviewed against new blobs.
Do not claim that the historical full owner checks qualify a later rebased tree.

## Blocking dependencies

1. **TODO957 / compiler-sync-io audit.** Last full exact audit failed with 11
   violations in eight layers at `cccf4593`. At the handover base, the
   35.semantics counted import lines, audit script and baseline are unchanged:
   its count of 26 against limit 25 is still a blocker. Repair under the owning
   architecture lane and run the mandatory audit on the actual candidate.
   Do not raise the baseline or skip the gate to publish this document.
2. **Qualified self-hosted runtime.** Windows build evidence remains incomplete.
   Frozen native build and FreeBSD bootstrap-only diagnostic lanes reached their
   six-cycle stop criterion. Do not restart unchanged failures; obtain real
   owner repair evidence or a qualified replacement runtime first. Use the
   self-hosted runtime for product verification, not the Rust seed.
3. **Test DB residual responsibilities.** TODO1092 (strict scalar/duplicate/order),
   TODO1093 (shared publication consistency), and TODO1094 (legacy writer routing)
   remain blocked. Preserve concurrent typed-schema changes.
4. **Platform TODO958–962.** No monitored target established complete runtime
   admission; do not activate deferred items from aggregate workflow status.

## Terminal platform qualification results

| Target | Exact workflow | Final evidence |
|---|---|---|
| Linux ARM64 / earlier FreeBSD | 47840742849 | All eight selected jobs failed, no admission |
| Linux x86-64 | 47891277631 | All four selected jobs failed; diagnostic-only artifacts |
| macOS x86-64 / ARM64 | 47879747306 | All eight selected jobs cancelled; cause unknown |
| FreeBSD changed-source | 47907786998 | Aggregate success but all four BSD jobs failed; receipts show no admission |
| SimpleOS QEMU | 47853618455 | Terminal failure; ARM EFI seed Hello only is not guest qualification |
| Windows MSVC / GNU | 47833123523 / 47846387764 | Terminal failure, no qualified handoff |

All known session qualification handles are terminal. Do not dispatch the same
unchanged qualification again merely because it failed. Preserve exact diagnostic
evidence and obtain new source/runner repair evidence before a bounded retry.

## Parallel continuation order

- **Astra / architecture owner:** resolve TODO957 with semantic, owner-approved
  changes; independently review mandatory audit results. No baseline relaxation.
- **Sol / registration owner:** after audit clearance, revalidate the pinned
  owner16/owner12 candidates, remove drifted/duplicate identities, run canonical
  owner write and required checks, review exact heads and merge via PR.
- **Runtime / compiler owner:** qualify a current self-hosted runtime, then run
  affected compiler, library, MCP/LSP and exact warning/test checks. Prioritize
  urgent failures; preserve historical records until real verification succeeds.
- **Platform owner:** qualify Linux x86/ARM, macOS x86/ARM, BSD and SimpleOS QEMU
  individually. Once a platform qualifies, re-register matching 461 deferred
  intents in the canonical TODO DB only once, with source-bound admission
  evidence, and run its finite batches.
- **Independent reviewer:** verify exact row identities, source pins, staged path
  ownership and evidence; distinguish terminal dispositions from test PASS.
- **Merge owner:** use isolated work branches based on current
  `origin/release/1.0.0`, complete mandatory versioning/audit checks, inspect the
  exact PR diff and reviewer comments, merge to release only when admissible.
  Never directly push the protected branch, publish tags, or commit unrelated
  shared checkout changes.

Stop re-running already green checks. Use at most six changed-evidence
verification/fix cycles per feature, retain caches, and report concrete
blockers. Only mark phase 8 complete when actual phase evidence proves readiness.

## Session-host audit evidence

These files are local session-host receipts under
`C:/dev/wt/release-maintenance-audit-20261207/`; they are not embedded in this
handover and should not be assumed available on another host. Verify hashes
before reuse, or regenerate evidence from the exact source and authoritative
GitHub records if unavailable.

| Artifact | SHA-256 |
|---|---|
| verified_maintenance_pr_ledger_20261208.sdn | 83aff1bdee4de20b55318bf9c66e4aebe8408cfbb78fc6cbe54a2ad2729e2375 |
| phase236_incremental_lifecycle_2408b323.sdn | 8f7bf7ced4d73176b167fb5d0e9c79d1ed252496d9407430c2fa98f782a8e297 |
| owner_transfer_compiler_sync_io_cccf_sol.log | 00d5fa1cbdbE1784a2d076b5cf1921cda0707eaa1260cc519f1e9bd7d5e78c9b |
| metadata_lane_owner12_current_source_drift_holds.sdn | 7b685f5683c4ac193161a3c561aa79e87c5879f531869e3fcc858ae77b41e434 |
| arm_bsd_47840742849_terminal_disposition.sdn | 8ac8fc297324a272248e784e3d20d52a5246d211bdbae5e82616c07714ec19da |
| bsd_r4_and_darwin_arm_r2_terminal_disposition.sdn | 366d830dcf3e471fe259abe3f471aa83b50858c52468c6c981b5133cda17d8cc |
| darwin_47879747306_terminal_cancelled_disposition.sdn | 38c0ef762b6f08b59b820e3922d5ede48750f778fbcec52f0807a8dbdd47d3e4 |
| linux_x86_47891277631_terminal_disposition.sdn | 1b519eb7f998acf9ba7fc24f91a0245fce371b8534a9fbe28c392841fabf1a87 |

Publication of this handover itself remains conditional on the mandatory local
audit. A document-only delta does not establish a passing repository gate.
