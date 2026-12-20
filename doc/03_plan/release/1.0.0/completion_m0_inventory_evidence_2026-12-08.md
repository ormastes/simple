# M0 / A1: completion inventory evidence — 2026-12-08

**Plan:** [December completion plan](simple_completion_plan_2026-12-08.md).
**Evidence pin:** release/1.0.0 at ce6e61c0788aa8f13b93a0df5ebe89b17a1b73fc.
**State:** partial. This is Git object and source inspection, not release qualification.

## Reproducible inventory

Enumerate Markdown blob IDs with `git ls-tree -r -z <revision> doc/01_research doc/03_plan`.
Compare paths and blob IDs for each pair of snapshots. Count additions (new path),
modifications (same path, changed blob), removals (missing path). A rename is
an add/remove. Do not infer a creation date from first appearance in a snapshot.
The supplied historical counts reproduce exactly.

| End pin | Research add / modify / remove | Plans add / modify / remove |
|---|---:|---:|
| af2ccf6ea6f7 (September) | 121 / 2 / 0 | 184 / 53 / 0 |
| bde473280a08 (October) | 85 / 11 / 0 | 214 / 26 / 0 |
| c49d57cdb240 (November) | 54 / 2 / 0 | 197 / 18 / 0 |
| 5942f0b5de97 (original December) | 34 / 2 / 5 | 159 / 27 / 52 |
| ce6e61c0788 (synchronized) | 3 / 0 / 0 | 9 / 0 / 0 |

Opening 79126c258229 → original review: 1,073 surviving added/modified paths.
Opening → synchronized: 1,085 paths. The
[SDN ledger](completion_path_inventory_2026-12-08.sdn) binds every surviving
changed path to opening, original and synchronized blob IDs and first changed
snapshot; 202 paths join by exact path to the
[November audit](../../../09_report/november_2026_plan_research_audit_2026-12-06.md).
The other 883 paths are explicitly unmapped/unverified, not classified as
missing or implemented. The audit has 259 path rows total (57 are outside this
surviving changed-path join); all 111 historical initiative rows are retained
without creating duplicate tickets. Status distribution reproduces: 82 partial,
13 active_dec, 12 implemented, 2 missing, 2 research_only.

The audit Git date is separate from the snapshot pin. Authored document dates,
accepted decision links, current owner, implementation/test references and
latest receipts still require per-initiative review. Historical doc verdicts
and deletion recommendations are not current authorization to remove files.

## B1-01 / B1-07: updated source disposition

The current source inspection detects real assertion calls and no
`fail("TODO...` matches in these 19 named suites. Counts below are lexical
`it "..."` headers and `expect(` calls, not observed executions. TODOs 418–431
remain open until the actual installed-runner evidence is obtained.

| Canonical suite (basename) | Scenario headers | Assertion calls |
|---|---:|---:|
| mir_lowering_types_negative_spec.spl | 7 | 20 |
| mir_lowering_types_property_spec.spl | 5 | 14 |
| mir_lowering_types_regression_spec.spl | 5 | 21 |
| mir_lowering_types_stress_spec.spl | 6 | 22 |
| mir_lowering_types_table_spec.spl | 11 | 73 |
| dir_tldr_aspect_a1_contract_spec.spl | 7 | 14 |
| dir_tldr_aspect_b3_join_point_facts_spec.spl | 5 | 12 |
| dir_tldr_aspect_c1_invalidation_spec.spl | 7 | 10 |
| dir_tldr_aspect_d1_scheduler_spec.spl | 8 | 17 |
| dir_tldr_aspect_e1_aspect_model_spec.spl | 4 | 14 |
| dir_tldr_aspect_f1_traversal_plugin_spec.spl | 5 | 13 |
| dir_tldr_aspect_g1_plugin_identity_spec.spl | 5 | 10 |
| dir_tldr_aspect_h1_fail_closed_gate_spec.spl | 4 | 6 |
| dir_tldr_aspect_h2_determinism_spec.spl | 3 | 7 |
| dir_tldr_aspect_h3_concurrency_spec.spl | 4 | 13 |
| dir_tldr_aspect_h4_corruption_spec.spl | 4 | 7 |
| dir_tldr_aspect_h5_plugin_allowlist_spec.spl | 4 | 9 |
| dir_tldr_aspect_nfr_spec.spl | 7 | 11 |
| dir_tldr_aspect_spec.spl | 12 | 19 |

Locations: `test/01_unit/compiler/50.mir/` and
`test/03_system/app/compiler/feature/`. Owners:
[MIR expansion plan](../../compiler/mir_lowering_types_expansion_tests_2026-11-02.md)
and [directory TLDR plan](../../agent_tasks/dir_tldr_aspect.md).
B1-01 and B1-07 move from historical missing to partial (source present,
execution unknown); neither is delivered. No new test, bug or feature ID was
invented.

## A2 runtime admission gap

The Linux RC.76 SPK was downloaded from the published release and its checksum
verified. The release manifest identifies Linux x86_64 as qualified Phase 1,
source revision 7f9f9bc1d5a4fffc69c61d0f775f72b6f231f214, package SHA-256
ee0cd57832eac2aadac077adc5a6bbb1ac530c5d77502de544dfd6b2abde7c61.
Extracted ELF runtime SHA-256
12bc11db493ed6fb9eaeb751da0df9ea994ec810af50982b7389719501e3d3a1;
version output was `simple-bootstrap 1.0.0-rc.1`. The manifest and PHASE file
agree this is bootstrap-only (Phase 1), not a self-hosted full CLI.
The installed SDK paths did not contain a Linux `simple` executable.
A local isolated Phase 2 LLVM build was started from the exact planning tree
(afd525fe00b, identical source to ce6e61c0788); requested 24 jobs, host
memory admission resolved 15. No installed-suite run has been claimed.
A2, B1 qualification, dictionary ordering, checked-channel and whole-edition
specification gates remain open.

## First-parent incorporation and document dates

The companion [date ledger](completion_path_dates_2026-12-08.sdn) adds a
first observed release-history commit, its author and committer timestamps,
a separately declared document date (with source line), a filename date hint,
and exact completion-plan task links to all 1,085 existing inventory paths.
It does not replace the November audit's original dates or dispositions.

Reproduce Git history with:

```sh
git log --first-parent --diff-merges=first-parent \
  --format='COMMIT%x09%H%x09%aI%x09%cI' --name-only \
  --diff-filter=AM --no-renames --reverse \
  79126c258229..ce6e61c0788 -- doc/01_research doc/03_plan
```

Keep the first occurrence of each inventory path. These are first-parent
release incorporation observations within the window, not necessarily original
creation events: September documents incorporated by the October 1 merge can
have an October first-parent timestamp. Read document headers from the exact
synchronized blob, not the current worktree; the first 40 lines provide an
explicit Date, Document date, Created or Written field, or a terminal
parenthesized ISO date in a heading. A filename date is only a hint.

| Evidence | Paths |
|---|---:|
| First-parent commit and both ISO timestamps present | 1,085 |
| Explicit document date | 361 |
| Explicit document date unavailable | 724 |
| Filename date hint | 417 |
| Direct source link to a completion-plan task | 9 |

Task labels are routing hints copied from the plan's explicit source links;
they are not canonical Feature DB or BugDB identifiers. In particular,
unmapped documents remain unresolved, and the ledger does not infer accepted
decisions, implementation, or test results from either date. This resolves
the date provenance subtask of A1 without closing the disposition audit.

## December 9 exact tracking-reference join

The companion [tracking-link ledger](completion_tracking_links_2026-12-09.sdn)
reads the same 1,085 historical source blobs and checks their literal
repository-relative references against release pin
`682fbc6ef3916681b4a040f3d04e5ec896119e49`. It records each source/target pair,
target kind, exact Git blob when present, and matching canonical tracking
record ID/status/field. This is navigation and source evidence, not a
delivery classification or approved requirement decision.

| Evidence | Count |
|---|---:|
| Inventory paths with at least one literal reference | 721 |
| Distinct source/target reference pairs | 7,252 |
| Target exists at current pin | 6,464 |
| Target absent at current pin | 788 |
| Canonical tracking joins (bug / feature) | 746 / 142 |
| Distinct linked tracking records | 258 |
| Inventory paths with a canonical tracking join | 233 |
| Paths linked by either November audit IDs or this join | 377 |
| Paths still lacking either kind of tracking link | 708 |

The 233 paths include 58 already mapped to November initiatives. The
remaining 175 are new tracking-navigation leads. Only nine tracking joins
refer directly to the inventory source path itself; the others pass through
an exact referenced path. Do not treat the union as 377 accepted
requirements or the 888 joins as distinct initiatives.

Extraction intentionally matches full repository-relative paths in the
historical blob to `doc/02_requirements`, `doc/04_architecture`,
`doc/05_design`, `doc/08_tracking`, `src` or `test` with Markdown/SDN or
Simple source suffixes. It does not resolve relative Markdown links,
abbreviated directories, glob patterns, prose synonyms or historical
renames. External vendored code is excluded. Presence is a Git tree lookup,
not test execution. Absent paths include 364 source and 332 executable-spec
references, plus 11 other test, 11 design, nine architecture and 61 tracking
references; absent does not imply a missing feature (a move or stale wording
may explain it).

Canonical lookup reads all 129 rows of the pinned feature database and
1,208 bug SDN shards. Feature joins use literal paths in the existing
source/requirement/research/plan/architecture/design/spec/implementation/test/
guide fields. Bug joins use the exact `file` field; a literal reference from
a bug shard to an inventory path is linked only for a single-record shard.
Record statuses are stored as observed at the current reference pin, not
promoted to current runtime results. No fuzzy name matching was used.

Reproduction: `git cat-file --batch` opens the inventory's stored
`synchronized_blob` values. Extract and deduplicate the literal paths per
source, compare with `git ls-tree -r -z <current-reference-revision>`, and
join exact fields from the two canonical tracking owners. The next
disposition pass must review path provenance, accepted decisions, canonical
ownership and live receipts before classifying any incomplete initiative.
