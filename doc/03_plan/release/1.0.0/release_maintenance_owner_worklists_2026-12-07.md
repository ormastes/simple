# Release maintenance — owner worklists and remaining disposition

Scope: exact pinned release bf1605d68239 and later merged phase-1 snapshot c423b3c7aa21. These are evidence-backed routing lists, not execution or fault closure.

## Phase 1 — remaining new-record metadata

The 909-item pinned registration queue includes 601 new-record reviews. The new metadata inventory covers all 601 distinct documents; of 570 previously untriaged, 533 explicitly open, six unresolved, one pending, 22 partial/partially, one blocked, three conflicting and four unknown. 461 lack an explicit owner route. No unknown severity inferred. Eight exact P2/P3 OPEN examples remain held for appropriate defensive/owner review. The 272 source-only records and 36 associated/ambiguous references remain separate; no lifecycle changes.

## Phase 6 — other debt

The topical tracker join records 761 non-platform and 172 explicit platform-referencing candidates. Categories are routing hints and overlap other phases; not a count of unique new defects. Keep existing canonical bug/TODO identities. Prioritize existing TODO 360 (benchmark: 20 independent runs per row and private-memory/process evidence), 358 (container socket and fixture needed), 361 (base-owned CI, authenticated candidate/artifact/signer evidence). No benchmark, runtime, or blocked-prerequisite completion claim.

- Metadata: inputs_2026-12-07/phase1_batch7_new_record_metadata_sol.sdn
- Phase 6: inputs_2026-12-07/phase6_nonplatform_owner_worklist.sdn

## Phase 7 — dispatched qualification

All three workflows are pinned to release c423b3c7aa21e23c8d9cf94a6a4885325461dcb5. Initial query: macOS ARM64 queued, FreeBSD QEMU queued, cross-platform pending. No RC publication or tag creation authorized.

| Platform TODO | Existing workflow run | Admission condition |
|---|---|---|
| 958 Linux x86-64 | 47740905221 | Native execution and admitted full CLI; cross-compile alone insufficient |
| 959 Linux ARM64 | 47740905221 | Native ARM64 execution and admitted full CLI |
| 960 macOS | 47740854829 (ARM64), 47740905221 (x86-64) | Actual P4 execution and source-bound receipt per architecture |
| 961 FreeBSD QEMU | 47740858572 | Guest execution and bootstrap receipt; media-only contract insufficient |
| 962 SimpleOS QEMU | 47740905221 | Actual QEMU boot/execution receipt, not image creation alone |

The cross-platform run was dispatched with publish=false, trigger_tools_rc=false, variants=release, build_host_from_commit=true. The macOS workflow has contents:read. No self-hosted repository runners are registered; prior historical macOS success is not current-source qualification. Keep blocked until positive evidence; then re-add linked per-item TODOs from platform_debt_index.sdn for the exact ready environment, preserving source identity and priority.

Phase 6 TODO 358 fixture: test/01_unit/scripts/check_dist_build_host_handoff_sdn.shs executed on c423b3c7aa21, exit 0, PASS, retained output SHA-256 be1bd3339d511447adeddf1bc6c61b460db92c4e0e11bba3ddb2284bc13da3b9. This proves the mocked handoff SDN contract only; actual container socket/host handoff remains blocked.
