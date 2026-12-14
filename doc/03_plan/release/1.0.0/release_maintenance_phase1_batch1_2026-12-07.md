# Release 1.0.0 maintenance — phase 1 tracking repair, batch 1

**Baseline evidence:** registration owner executed over canonical bug/TODO directories from `35c877f4c3c2b0b7e6c50f46d7054a8d56bca4a5`. The registration selftest passed 25 fixtures. `check-tracking-doc-registration.shs` read the canonical merged shard view and reported 4,036 primary rows, 8,343 documents, 1,762 explicit unresolved documents and 1,101 findings (exit 1; inherited backlog). The archived baseline registration log SHA-256 is `44fcBCEa8e38d14afd4770fc82e6ac7783b64fde6fd2ab8a2943087926ad54aa`.

**Scope:** registration integrity, not implementation qualification or bug closure. The initial aggregate census in `release_maintenance_debt_2026-12-07.md` is retained as historical evidence. The authoritative merged view has 3,214 parseable primary bug rows, 19 malformed primary bug rows, 803 TODO rows including initial plan registrations, and 1,345 test rows (5,362 parseable records). 46 additional auxiliary table width anomalies are provisional and require owner schema validation; not part of the primary registration check.

## Item-level work register

- `inputs_2026-12-07/release_maintenance_inventory.sdn`: all parseable primary bug/TODO/test records and disposition by phase; historical closed/passed records remain historical, not current release qualification.
- `inputs_2026-12-07/registration_triage.sdn`: 1,053 bug registration findings classified by exact document/row identity. 662 candidate new records, 27 existing document-reference reviews, 92 explicit-reference mapping reviews, 266 source-only record reviews and 6 row-parse reviews. A candidate is never permission to duplicate or close a record.
- `inputs_2026-12-07/high_priority_registration_queue.sdn`: 36 explicit high-priority document records, including 23 P1 registration candidates, seven literal High labels requiring priority mapping, and six existing-reference candidates (one P0, five P1). Explicit metadata line references retained. Existing closed/fixed/verified rows that disagree with an open document require lifecycle evidence; aliases alone are not closure.

- `inputs_2026-12-07/phase1_batch1_dispositions.sdn`: exact 42 accepted tracking repair dispositions and one date-provenance deferral.

## Verified candidate repairs

| Disposition | Count | Evidence |
|---|---:|---|
| Corrected malformed primary title cells | 18 | Canonical shard writer; all nine non-title cells unchanged, independent XXH3 checks, all logical auxiliary rows preserved. Legacy aggregate remains frozen; one legacy row now has a shard override. |
| Registered missing TODO document records | 21 | Exact document status lines and IDs 964–984; three explicit deferrals recorded blocked; unknown priorities marked P3 untriaged. |
| Reconciled explicit blocker mismatches | 3 | TODO 170, 416, 417 open→blocked on the cited document's explicit blocked status, retaining original priority and identity. |
| Unresolved date-tail corruption | 1 | `web_render_k1_lead_space_run_start_tie_2026-11-28`; retain lifecycle and defer date reconstruction until provenance established. |

The candidate owner audit reported 4,057 rows, 8,343 documents, 1,762 explicit unresolved documents, 1,059 findings (exit 1). Exact semantic finding-set comparison shows 18 malformed rows, 21 missing TODO registrations and three status mismatches removed; no findings added. Candidate audit log SHA-256: `1dca7f36738d4abacdd82a73a7126523721558c726b7dc0dfbca819d98e2d6cf` (full log retained locally as execution evidence). No existing bug status changed. The remaining audit is still FAIL; this batch is not a phase-1 completion claim.

## Remaining primary registration queue

| Finding | Remaining |
|---|---:|
| Unregistered bug documents | 689 |
| Bug rows without exact documents | 364 |
| Malformed primary rows | 1 |
| Marker-only TODO documents requiring owner status | 5 |

Handle high-priority identities first, then reviewed batches of exact document registrations, explicit aliases and legacy source-only mappings. Never infer closure from missing files, renamed descriptions, or a registration repair. Review auxiliary schema widths independently.

## New maintenance prerequisites

- TODO 985: `push-bug-close-evidence` timed out at 300-second Windows push budget despite zero bug changes in the plan range. The guard runs 14 fixtures before each range scan; host CPU was 100%. Diagnose fixture cost and cache only with exact content binding; retain fail-closed checks and negative fixtures.
- TODO 986: WSL `ubuntu-p2` is Linux x86-64, Clang 18.1.3, QEMU x86-64 and AArch64 8.2.2. A native Clang ELF executable ran successfully using a workspace `TMPDIR`; actual `/tmp` write failed and root mount reported `emergency_ro`. Do not qualify the Simple release or start guest build matrices until filesystem health and source-matched admitted compiler are proven. Keep platform TODOs 958–962 blocked until their individual prerequisites pass.

## TODO #985 — Windows implicit fixture-cost repair (2026-12-11)

Candidate base: `ec760a98cc3b3754350c59cb7f73d9d84d6ca2ea`. Independent
Astra review accepted the final guard source (SHA-256
`0d409b97ac59cf213cdf39e337f89dbb07573cf7839952062896b9212d89c733`).
The actual range scanner and all original 14 fixture expectations remain
unchanged. The fixture harness alone uses isolated Git configuration,
attributes, object storage and tar environment; inherited Git variables are
cleared only in that subprocess. The content key independently verifies
every dependency/tool read; cache failure or disabled caching runs fixtures.
Explicit --selftest still executes the full fixture harness. A positive marker
can only cache the fixture run, not a real revision-range verdict.

Windows X64 loaded-host evidence using Git Bash, dedicated initially absent
marker directory, actual tracker candidate range
`8ac7f4678e47..0490734485a0`:

| Control | Observed result |
|---|---|
| Cold implicit fixture + range (2400 s cap) | 14 original controls passed; genuine marker created; actual range PASS, exit 0, 1848.923 s |
| Warm actual range (900 s cap) | Exact-content/toolchain marker hit; actual range PASS, exit 0, 314.946 s |
| Warm invalid revision range (120 s cap) | Marker hit, then ERROR resolving range, exit 2 as expected |

Observed warm elapsed time was about 17% of the cold sample; these are
loaded-host observations, not controlled comparative performance claims.
The original unmodified push reached 922.839 s and was killed by its
900-second budget; that verdict remains UNKNOWN, not retroactively green.
No marker was fabricated or copied; the actual range is always evaluated.
No release product qualification is claimed. Keep the tracker transition
pending until the repair integrates, and retain the original guards.
