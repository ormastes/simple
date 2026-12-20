# Release 1.0.0 phase 1 — ten exact metadata-only index notes (2026-12-07)

- Base for independent branch: `45367d98d0102470ddf51f489d269193dfe2203f`.
- Exact physical rows: 10 unique; raw row SHA-256 (UTF-8 excluding LF), priority, lifecycle, source and historical evidence blobs recorded in [latest preflight](inputs_2026-12-07/metadata_lane_latest_preflight.sdn). Rows are byte-identical to historical pin `ddfd6dec2d4439126dd18726cc91a30a08fbbc6e`.
- [Ten exact note manifest](inputs_2026-12-07/metadata_lane_remaining182_safe10.sdn) records original historical canonical paths and lines. Revalidation at the branch base found no exact standalone Markdown documents, no punctuation/date-normalized near document stems (similarity threshold 0.86), and no additional document mentions. Exact shared historical headings are evidence, not aliases. One historical source path is absent and its distinct cited regression remains; no restoration or new test is claimed.
- Lifecycle preserved: six fixed, two closed, one fix-implemented-verification-pending, one closed-obsolete. No row edits, source edits, executable changes, aliases, new defects, test executions, or closures are included.

## Pinned registration checker result

The independent overlay was made from the previously checked `source_only_batch80_tip` plus only the ten note files. The actual unchanged `scripts/check/check-tracking-doc-registration.shs --root <overlay>` returned exit 1 (preexisting findings remain). The exact multiset comparison by `(kind, identity)` removed only the ten manifest identities; zero findings added.

| Finding kind | Before | After |
|---|---:|---:|
| Unregistered bug documents | 603 | 603 |
| Bug rows without exact documents | 182 | 172 |
| Total | 785 | 775 |

[Independent remaining queue](inputs_2026-12-07/metadata_lane_safe10_independent_queue.sdn) contains 775 items. It does not include adjustments from the independently unmerged 16-record owner lane; no combined reduction is asserted. No claim is made that the full registration checker passes.

Audit artifact hashes (SHA-256, original audit directory files):

- Before checker log: `6bbacc9ad4bb8658706b453f3ba510a4e66783adb3952df45b156cce2d90f1de`.
- After checker log: `d3507e743fa8931e5413c43069db9f5f8f1ee984e0c822a6f1674ebb970187ef`.
- Independent queue: `f1073ae326b493523a69bf27b36c02f3337f068e338156d432179fdb4c6a384a`.
- Latest exact preflight: `d151812a2703a37275857ec1afad95f28e4c87c95faf6dee73318a184c0af974`.
- Note manifest: `80c48c8322bed0ecdd7e9a55849ddfe0698080353228d241d4703c7cb37654b1`.
