# Runtime and platform maintenance qualification checkpoint — 2026-12-07

## Windows current-source bootstrap

Frozen release source `f573c2fc472b5310827e624b914d95b649c48c9d`, official RC75 Windows MSVC Stage 3 bootstrap-only producer, attempt 6 terminal exit 1 at `2026-12-07T10:29:40.4982835Z`. The build collected two MIR lowering failures, no HIR/HIR-dependency/borrow/code-generation failures, and retained 1,609 native objects. A trial link reported an error; the final link was skipped and no P3b/Phase 4 runtime is qualified. Both MIR failures match the existing report `doc/08_tracking/bug/loader_relative_import_binds_toplevel_jit_instantiator_2026-12-05.md`; do not create a duplicate or close that issue on this evidence. The six-attempt limit is exhausted; retain caches and require a qualified producer or verified source fix before a new authorized build cycle.

- Terminal receipt SHA256 `5d7d7e1e020e397beedfadbbed8fdd81f0690b51925d3fa11f4d9392d9bd7a18`.
- Go-to-end manifest SHA256 `4e7163989b510246053f2f6244e363938f25951d37f899d9d2bd1479165e4ab1`.
- Historical published RC71 Windows MSVC Phase 4 binary SHA256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`, source `8d226d6a95bdcd854be5c912e1ffa54781485a84`, version command succeeds but current-checkout help reports stale generated CLI surface. Diagnostic invocation stopped; not admitted for current-source tests. RC76 source-bound manifest reports Windows highest phase 1 and Windows MSVC missing. RC75 is bootstrap-only.

## Platform qualification

- macOS ARM64 retry `47753395259` pinned `e448b2cd3419a34bc0a9997bd8515adcf991ce88`: Phase 3a→3b build failed, Phase 4a/4b skipped. No platform qualification.
- Cross-platform workflow `47740905221` cancelled before jobs; concurrent `47718443887` cancelled. Newer run `47759277307` queued at observation. No source-bound positive receipt for Linux x86/ARM, macOS, BSD, or SimpleOS QEMU; all platform parents remain blocked and deferred entries stay inactive.

## Verified independently of compiler

- #15206 fixes profiler clock origins (3 Python tests passed).
- #15221 fixes worker phase lifetime attribution (5 Python tests passed).
- #15226 fixes checker process-name accounting and explicit source limits (2 portable Python tests passed). Existing shell harness passed these tests then failed from Windows/MSYS manifest path mismatch; native Windows Python lacks `/proc`. Linux full-harness verification remains required.

The test DB load/guard and warning source candidates remain local and unverified. Neither historical tests nor static review alone establishes completion.

- #15231 fixes parse-summary output directory and write failure reporting (focused shell fixture PASS).
- #15232 fixes parse-sweep quoted roots, empty discovery, and missing paths (focused shell fixture PASS, original name-based discovery preserved).
- At subsequently observed release `ddfd6dec2d4439126dd18726cc91a30a08fbbc6e`, Phase Ladder `47815583807` and SimpleOS QEMU `47815583513` were pending; their preceding runs were cancelled. Still no source-bound platform receipt or deferred TODO activation.
## Later exact checkpoint (release maintenance day)

- PR #15241 merged as `2e4a38b482ee2071628f1a03b8f9df2c33825854`; exact merged-tree review confirmed only blocker reasons on TODO 958–960 and additions 1092–1094. The merged canonical TODO seal is `86339c7ddff7a7f8`; later release `704ea4d97cae11ca116d2f09feb12f94ba526bd6` retained all six rows with a valid new seal. No further publication of the redundant local reseal is needed.
- Replacement platform runs at `3d1b7772b0f844535db888ee474f7d660055e511`: Phase Ladder `47822323742` pending, SimpleOS QEMU `47822323640` pending, Linux/MinGW binaries `47822323805` queued, all with zero artifacts at observation; preceding runs cancelled. Cross-compile `47759277307` remained queued. RC76 still latest. No activation of the 461 deferred intents.
- Literal-root parse-summary candidate `6fd5d79fc3b272a35197db07795564279e8a71e8` remains local: mandatory compiler-sync-io audit at its source parent `45367d98d0102470ddf51f489d269193dfe2203f` observed nine baseline overruns across six components, archived log SHA-256 `64f54aa2d93778c1ef43fdf40b871be49eee574e8368e61cb1e3b2db29a85341`. Later source changed; current counts unverified. Existing TODO 957 owns broader intake; one dedicated untriaged historical-evidence proposal awaits canonical registration. No guard change.
- Revision-count diagnostic candidate `ac8c4f8d789481633a75a0ff58efcc06076aa34f` remains local. Its focused fixture passed, independent static review passed, and mandatory hook installation/conflict-tree checks passed. New-ref publication-base verification refused the push after release moved to `2d9df40e0532c36e81a59f0e84dc8edd349b5429`; no remote branch or PR. Deferred pending stable release window, not a merged repair.

## Missing phase 5 test identities: bounded owner audit

The original worklist contained 92 missing test identities. The prior exact same-blob candidate ID 659 is included here; 91 still have no exact replacement recommendation. All 74 ordinary rows were examined in four disjoint batches at release pins `0abb02187b2a8cce9dfe3bc2c43785caf90fcc23` (40) and `6378f30a7999c6db8012de72eacc7ab1070b17fb` (34). Eighteen rows are held for platform/runtime (16) or defensive owners (2).

| Disposition | Count |
|---|---:|
| Exact byte replacement (existing ID 659 recommendation) | 1 |
| Ambiguous existing target identity | 33 |
| Deleted, no exact replacement in bounded deletion-commit additions | 17 |
| Insufficient current content identity | 11 |
| Historical identical copy, current target changed | 9 |
| Missing, no bounded history evidence | 3 |
| Platform/runtime owner held | 16 |
| Defensive owner held | 2 |

[Identity summary](inputs_2026-12-07/phase5_missing_all_bounded_audit_summary.sdn), SHA-256 `0f21f3c73654354845a16e2c839585b45764833b7a33fca41517595ca22a7b44`, links each disposition to its adjacent batch evidence. The audit neither registers new identities nor changes status; deleted or ambiguous rows require owner adjudication. All 1,345 test-debt records are Simple specs; no standalone Python/shell fixture is an exact replacement for the pinned results. No runtime qualification claim.

Independent bounded review confirmed exactly 92 unique IDs matching the original missing worklist: 74 disjoint audited rows and 18 held. For ID 659, historical rename commit `42cf9e4e` records R100, and the parent source, renamed target, and both audit snapshots share blob `19090853a66bd2307f53932df719d8cef8e317d2`. Pinned result remains unknown.

PR #15253 merged as `19ec48dba9b802e8ced802065f6e28b292b7cc94`, ten disjoint registration notes only, all 16 mandatory push gates PASS. Pinned queue 785 → 775 (327 of original 1,102 findings handled by merged batches); no bug closure or runtime claim. The owner-impact candidate's separate 785 → 769 pinned audit is not yet a merged reduction and must not be counted twice.
- #15255 merged as `ca9f412638e90413ac76352358b7a8b319b62d78`: no-GC family edge census path identity repair. Focused CLI fixture red before and green after (1 test, 2.088s); independent exact review PASS and all 16 mandatory push gates PASS (2104439ms). This is a tooling fix, not a registration reduction or compiler qualification.

## Phase 6 nonplatform lifecycle reconciliation

At release `eb61c873261fb3eb2aa39d93cfa6565856abdf8f`, all 761 pinned nonplatform debt records resolved uniquely: 593 bugs and 168 TODOs. Bugs: 432 tracker-terminal and 161 nonterminal; TODOs: 43 closed and 125 nonterminal (75 open, 50 blocked). Total 475 terminal, 286 remaining; 16 newly terminal relative to the phase 6 baseline of 459. There are 300 phase 2/3 overlapping IDs; of the additional 461 phase 6 IDs, 460 are terminal and one nonterminal. Do not add the phase totals as independent progress. One bug validity change, no priority changes or missing/ambiguous IDs. No runtime qualification claim.

- [TODO lifecycle audit](inputs_2026-12-07/phase6_todo_lifecycle_eb61c873.sdn), SHA-256 `1f199181c98ee16ccbc4accd8e6c38463a3d3ff79a8c179392256b5b7628e146`.
- [Bug lifecycle audit](inputs_2026-12-07/phase6_bug_lifecycle_eb61c873.sdn), SHA-256 `c546bcb52a0d5db0bf10956a869b36807ace0e4c88bba5007a80ed256db90575`.

Independent phase 6 review confirmed both audit copies, all 761 unique IDs, overlap counts, and exact 16 newly terminal transitions. The sole validity transition was `module_tldr_docstring_phantom_layout_2026_11_30` (`fixing`/false → `fixed`/true); the one additional nonterminal record is retained for its existing owner and verification, not counted closed.

The compiler-sync-io follow-up ran once against fully populated release `ca9f412638e90413ac76352358b7a8b319b62d78` (all 12 audited layer directories and five named core inputs). Exit 1, ten observed overruns across seven components: sync_library 23/22 common, 26/25 semantics, 220/218 backend, 444/434 driver, 199/195 CLI, 151/150 app.io; blocking I/O 14/13 MIR, 91/89 backend, 182/179 driver, 54/52 CLI. Actual/baseline pairs, not current-head claims. The audit and baseline stayed unchanged while 42 audited source paths changed since the older sample. Archived log SHA-256 `49868cad007f022c632d9b552744f30701234ee855fb3fe41af777f536a3bd53`; independent exact review PASS. The dedicated open/untriaged proposal under TODO 957 remains pending registration; no limits changed.

The revision-count candidate later rebased cleanly to `63d30a75240f962ced12b539a5d065fd0c1641a4`, but the immediate remote preflight found release had advanced to `eb61c873261fb3eb2aa39d93cfa6565856abdf8f`; no further push attempted. Retain local candidate until stable publication window.

The existing Phase Ladder workflow supports a manual named-lane concurrency group, exact commit input, and publication-disabled runs. Source-pinned manual run [47840742849](https://github.com/ormastes/simple/actions/runs/47840742849) was dispatched on `eb61c873261fb3eb2aa39d93cfa6565856abdf8f`: lanes `linux-aarch64,freebsd-x86_64`, `max_rung=4`, `publish=false`, `fresh=false`, default build jobs. Both requested targets queued. No new refs/tags or publication. Existing active manual lanes had skipped Linux ARM and FreeBSD; Linux x86/macOS selection remained uncertain, so those are held rather than duplicated. SimpleOS source-pinned authority remains unresolved. No platform admission and no activation of the 461 deferred intents at dispatch.

Warning candidate `706539f7cd2f4b0a0a0574f96c88b6bc33e5ee6b` remains unapplied: exact source-drift audit against release `b44eef1fd0c4cf4e6ce505b2ba2ace59b8b79398` compared all 13 owned paths and found each unchanged from common base `1afb92436a7dcc6e8b67901a8b15d306509008ec`, including absent additions. No equivalent fix landed, no source conflict. [Audit](inputs_2026-12-07/phase4_warning_typed_args_source_drift_b44eef1f.sdn), SHA-256 `b85c0b074cdeaebb1c25a12c8ab308133b4156607bbb6dd347bbbf83c06c1bdf`. No compiler/lint execution; still requires admitted runtime.

Remaining ordinary row-to-note triage found 15 previously unheld residual IDs, none safe for standalone registration under exact identity and ownership criteria. [Disposition ledger](inputs_2026-12-07/metadata_lane_next_residual_holds.sdn), SHA-256 `9b1b792b0d72a74eeb122e0b645722e96f039331784381272ef7ae4d62e29afa`. Targeted `match_bare_ident_const_irrefutable` adjudication found an undated P2/closed MIR row and dated P1/closed interpreter row, distinct canonical ownership and shared symptom; the dated document already corresponds to the dated exact row. No alias or lifecycle change; [identity hold](inputs_2026-12-07/metadata_lane_match_bare_ident_identity_hold.md), SHA-256 `e63822b6ebdf3500743ab783f14241c33b1708950f650aed129c94295f2499dc`.

PR #15263 merged as `66301b46394041f3cc0b730c3c9abc1eed995f1a`: ten additional exact registration notes, pinned 775 → 765, all 16 mandatory push gates PASS. Before merge, release `442e78007971c16ece7d91c32bce7a06bc742242` retained the ten canonical rows, source blobs, eight cited tests and paths exactly; no lifecycle change. Cumulative merged registration reduction 337/1,102 (30.6%), 765 pinned findings remain. The owner-impact candidate's separate pinned delta remains unmerged.

Windows runtime checkpoint: manual GNU #47774829129 failed rung 1; receipts/diagnostics uploaded but no admitted runtime. MSVC #47833123523 was still running rung 1 with no artifact. RC76 remained latest. Local warning and test DB candidates still require source-qualified runtime.

Canonical database validation performance investigation: at the 864/1,177 hash receipt checkpoint, the existing owner check remained live. An isolated candidate to normalize native Windows paths reproduced scalar overhead (3 scalar invocations for 3 LF shards) but failed a differential operational-error fixture, so the path-mode change was rejected before commit. No seal, hash, guard, admission, or live validation setting changed. Any later optimization needs demonstrated error equivalence, not merely successful hash equivalence.

Test DB residual checkpoint at release `66301b46394041f3cc0b730c3c9abc1eed995f1a`: all 18 exact owner source paths from merged #15151 and retained residual candidate are byte-identical to `79b1448051423d6e8dade85685b6bf3b955d728b`. TODOs 1092–1094 remain blocked: strict scalar/duplicate/order validation, revision CAS and shared seal publication, and both volatile writer routes. Preserve the merged typed schema; no evidence of new implementation or runtime PASS. [Audit](inputs_2026-12-07/phase5_test_db_residual_checkpoint_66301b46.sdn), SHA-256 `ce156a1b37764442180652efabbf242ab45844d841a6dba66ab97775a0f34304`.

## Evidence digest normalization

The inline input hashes in this checkpoint refer to the original archive bytes. Git stores these text files with LF line endings. To verify an input from the archive, use the archive column. To verify the bytes returned by `git show <commit>:<path>`, use the committed column. Both columns use SHA-256 over file contents. Matching digests mean the archived bytes already use the committed representation.

| Input | Archive SHA-256 | Committed LF SHA-256 |
|---|---|---|
| [metadata_lane_match_bare_ident_identity_hold.md](inputs_2026-12-07/metadata_lane_match_bare_ident_identity_hold.md) | `e63822b6ebdf3500743ab783f14241c33b1708950f650aed129c94295f2499dc` | `e63822b6ebdf3500743ab783f14241c33b1708950f650aed129c94295f2499dc` |
| [metadata_lane_next_residual_holds.sdn](inputs_2026-12-07/metadata_lane_next_residual_holds.sdn) | `9b1b792b0d72a74eeb122e0b645722e96f039331784381272ef7ae4d62e29afa` | `9b1b792b0d72a74eeb122e0b645722e96f039331784381272ef7ae4d62e29afa` |
| [phase4_warning_typed_args_source_drift_b44eef1f.sdn](inputs_2026-12-07/phase4_warning_typed_args_source_drift_b44eef1f.sdn) | `b85c0b074cdeaebb1c25a12c8ab308133b4156607bbb6dd347bbbf83c06c1bdf` | `4c1c2ef815c757722703849ef2f3603a35645330766b1ebe59615418c0cf0a88` |
| [phase5_missing_all_bounded_audit_summary.sdn](inputs_2026-12-07/phase5_missing_all_bounded_audit_summary.sdn) | `0f21f3c73654354845a16e2c839585b45764833b7a33fca41517595ca22a7b44` | `6d918cefb54fc150336ae06a86f0abce2a67dff7a4c44aa7fb6e295a6f673d1b` |
| [phase5_missing_first20_deletion_blob_matches_0abb0218.sdn](inputs_2026-12-07/phase5_missing_first20_deletion_blob_matches_0abb0218.sdn) | `eab2917e405dd3274e5f6625499a7cccca041bedc93655dd18bfb5d10e255e25` | `b0a002a1bb042453de6ce5f6e698eae3123d3b656312b58f22adbb08a43e6a93` |
| [phase5_missing_first20_delta_0abb0218.sdn](inputs_2026-12-07/phase5_missing_first20_delta_0abb0218.sdn) | `6a3f4075f12571106d472587b3172bae8670edd8ed938eae370339fc9d6beef6` | `d3e75f5945c9c935782f35dd725baec9ab7743687d240ba519793757f0fd6902` |
| [phase5_missing_last14_deletion_blob_matches_6378f30a.sdn](inputs_2026-12-07/phase5_missing_last14_deletion_blob_matches_6378f30a.sdn) | `bc15df4dd68a0ab06b6e36247d3d25b12a390f2536db72d06888e46d18ccf596` | `bbf62ce428b1cb9311f1e66ca2299b60a297dfe37494eb89629c3638b85a5a1c` |
| [phase5_missing_last14_delta_6378f30a.sdn](inputs_2026-12-07/phase5_missing_last14_delta_6378f30a.sdn) | `4e589a88ff9f8d1613bdd67b5a399d7855cb3d99e734830c94530842c11a124d` | `929dbbaa401dcde967908ca5ae1546cd2820ae483ff8d9306f9a76a9a287fc0a` |
| [phase5_missing_next20_deletion_blob_matches_0abb0218.sdn](inputs_2026-12-07/phase5_missing_next20_deletion_blob_matches_0abb0218.sdn) | `bc15df4dd68a0ab06b6e36247d3d25b12a390f2536db72d06888e46d18ccf596` | `bbf62ce428b1cb9311f1e66ca2299b60a297dfe37494eb89629c3638b85a5a1c` |
| [phase5_missing_next20_delta_0abb0218.sdn](inputs_2026-12-07/phase5_missing_next20_delta_0abb0218.sdn) | `b892c002d08fd2e108a5e85716a37c0510a6b8556f16d9d879895124bf185b79` | `30d3a0eb0804a16a1c708aac242d32d12949b76fa8370c15272bc4fb7c0abb39` |
| [phase5_missing_third20_deletion_blob_matches_6378f30a.sdn](inputs_2026-12-07/phase5_missing_third20_deletion_blob_matches_6378f30a.sdn) | `bc15df4dd68a0ab06b6e36247d3d25b12a390f2536db72d06888e46d18ccf596` | `bbf62ce428b1cb9311f1e66ca2299b60a297dfe37494eb89629c3638b85a5a1c` |
| [phase5_missing_third20_delta_6378f30a.sdn](inputs_2026-12-07/phase5_missing_third20_delta_6378f30a.sdn) | `9b1097cecfc7e49bd195cad36d0121c1fcbeb24b93827d988019e139dbbec256` | `e00dbb62c51841da10ffef09b36f01b040d5c4376308338c340d986e40584c2e` |
| [phase5_test_db_residual_checkpoint_66301b46.sdn](inputs_2026-12-07/phase5_test_db_residual_checkpoint_66301b46.sdn) | `ce156a1b37764442180652efabbf242ab45844d841a6dba66ab97775a0f34304` | `79e3be41efc9963ed765892cc5de2568dbe64e7de6560ec921d7a2a120bd653f` |
| [phase6_bug_lifecycle_eb61c873.sdn](inputs_2026-12-07/phase6_bug_lifecycle_eb61c873.sdn) | `c546bcb52a0d5db0bf10956a869b36807ace0e4c88bba5007a80ed256db90575` | `688c10cbf89e88fe48ed36d02fbda4145bcb84d3ec43958536d46cb1f9d4af86` |
| [phase6_todo_lifecycle_eb61c873.sdn](inputs_2026-12-07/phase6_todo_lifecycle_eb61c873.sdn) | `1f199181c98ee16ccbc4accd8e6c38463a3d3ff79a8c179392256b5b7628e146` | `9d76ce987d2a29551f29e807feb4ccf9d8f6a910fecc28d641958dda33c28ad7` |
