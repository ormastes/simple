# A1/C5 — explicit requirement-ID candidate join

Continuation of the [inventory](completion_m0_inventory_evidence_2026-12-08.md) and [exact path-link recovery](completion_trace_link_recovery_2026-12-09.md). Historical source inventory pin `ce6e61c0788aa8f13b93a0df5ebe89b17a1b73fc`; current requirement/test candidate pin `9bc0669836f779fff0b2d8f38eda7768b2e87d52` on release/1.0.0. All 1,085 synchronized changed Markdown paths are represented, including the original 1,073-path review set. This is a lexical ID join, not a clause disposition, semantic owner approval or execution report.

## Denominators and observed result

| Source-path candidate state | Paths |
|---|---:|
| No literal requirement/NFR ID | 826 |
| At least one literal ID without a declaration-shaped candidate | 82 |
| All IDs located, at least one has multiple declaration-shaped sites | 107 |
| Every literal ID has one candidate site | 70 |
| **Total** | **1,085** |

For paths with both unlocated and ambiguous IDs, the unlocated status takes precedence; all individual IDs remain in the join. There are 259 ID-bearing paths, 1,712 distinct path/ID pairs and 767 distinct literal ID spellings.

| Literal ID candidate state | IDs |
|---|---:|
| No declaration-shaped site | 290 |
| One declaration-shaped site | 389 |
| Multiple declaration-shaped sites | 88 |
| **Total** | **767** |

The current scan covers 1,000 tracked Markdown requirement documents. It yields 2,709 candidate declaration sites and 6,494 explicit test-tag ID/site pairs. 494 literal IDs have at least one matching test tag; 253 have both a single declaration-shaped site and at least one tag. These are candidates for semantic review, **not 253 covered or passing requirements**. For example `REQ-001` has 116 declaration candidates and 244 tagged sites; its numeric spelling alone cannot identify a requirement domain. Literal `REQ-NNN` is included as a placeholder spelling with no declaration or test candidate, not as an actual requirement.

The [machine-readable join](completion_requirement_id_candidates_2026-12-09.sdn) contains five tables: every historical source path (and original November initiative mapping), each unique literal source ID, each ID's candidate counts, declaration locations and test-tag locations. SHA-256 `a050ba67adae34c99bd3646bf7bde38efb7c8d2477fc74fcef288ec809aad8b7`. Line numbers refer to the current candidate pin, not the historical source tree.

## Reproduction boundaries

1. Read the 1,085 rows of `completion_path_inventory_2026-12-08.sdn` (`paths` table). Read each `synchronized_blob` with `git cat-file --batch`. Use UTF-8 decoding with replacement and the case-sensitive pattern `(?<![A-Za-z0-9_-])(?:REQ|NFR)-[A-Z0-9][A-Z0-9_-]*(?![A-Za-z0-9_-])`. Deduplicate within each source path. No interpretation of ordinary prose, examples, links or quoted text at this stage.
2. Enumerate `git ls-tree -r -z <current-pin> doc/02_requirements`, retaining tracked `.md` blobs. For each line outside a toggled backtick/tilde fence, look for the literal token immediately after a Markdown heading prefix, table first-cell prefix, or bullet prefix (allow opening backtick/asterisk markers). Table first cells must contain only the ID and formatting/space before the closing pipe. Matching locations are candidate declarations, not normative admission. The fence toggle is lexical, not a complete Markdown parser.
3. Run `git grep -n -E '^[[:space:]]*#[[:space:]]*@req([[:space:]:]|$)' <current-pin> -- test` and retain `.spl` paths. Match the same literal ID expression on each tag line. Deduplicate by ID/path/line. Do not count arbitrary comments, test filenames, generated manuals or source assertions as test-tag links.
4. Sort IDs and candidate sites lexicographically (then numeric line); retain inventory path order. Count zero/one/multiple declaration sites, not distinct documents or accepted decisions. No runtime command is executed; no source artifact is promoted.

## Concrete next owner review

At the current pin, `REQ-CARET-TRC-001` has a single [requirement row](../../../02_requirements/app/llm_caret/caret_workbench_ui.md#trc-family) (line 49: evidence badges remain distinct) and explicit [host](../../../../test/01_unit/app/editor/trace_view_host_spec.spl) and [producer](../../../../test/01_unit/app/editor/trace_view_producer_spec.spl) test tags (lines 2 and 3). This is a viable A8/C5 candidate, not proof that the published browser view obeys that rule. Similarly `REQ-CARET-EXT-001` and `REQ-CARET-EXT-002` point to the extension-manifest requirements and manifest SSpecs. Maintainers must review each candidate's scope, actual executable assertions and latest exact result before linking it as canonical coverage.

Use the 70 all-single-candidate paths as a bounded owner-review queue, then resolve generic or reused IDs by document/namespace and feature identity. The 826 no-ID paths require link/history/semantic review rather than inventing new identifiers. Neither absent candidate nor ambiguous spelling is itself evidence of missing functionality. Preserve the original readiness gates and the 111 initiative identities; do not automatically merge, retire or create tracker records based on this lexical result.
