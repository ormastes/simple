# Phase 1 registration and eight-phase release status

**Release 1.0.0 is NOT READY.** Phase 8 records that current-source runtime qualification and platform admission are outstanding. Phase 7 records 461 inactive deferred per-item TODO intents. These are planning entries awaiting environment admission.

## Phase 1 registration

At release commit `66301b46394041f3cc0b730c3c9abc1eed995f1a`, 337 of the original 1,102 registration findings had merged dispositions. The remaining 765 comprise 603 documents awaiting registration and 162 bug rows awaiting exact documents. The reconciliation assigns one disposition to each remaining finding. [Pinned findings](inputs_2026-12-07/phase1_pinned_765_findings_66301b46.sdn) | [Disposition reconciliation](inputs_2026-12-07/phase1_coverage_reconciliation_765_66301b46_v3.sdn)

| Disposition at the pin | Findings |
|---|---:|
| Locally accepted, awaiting merge at the pin | 44 |
| Routed to an owner or specialist and held | 475 |
| Historical or ambiguous | 59 |
| Reviewed, concrete owner unconfirmed | 187 |
| **Total** | **765** |

The final intake manifest contains 13 proposed rows. Eleven correspond to documents in the pinned queue. Two new proposals fall outside that queue and are excluded from its totals. The reconciliation incorporates two source-drift holds that supersede earlier local acceptances. [Intake manifest](inputs_2026-12-07/metadata_lane_intake15_final13_manifest.sdn) | [Final holds](inputs_2026-12-07/metadata_lane_intake15_final13_holds.sdn)

## Eight-phase status

Each phase has its own evidence pin. The status ledger records the evidence boundary and prerequisites for further work on each phase. [Pinned status ledger](inputs_2026-12-07/release_maintenance_8phase_pinned_status_2026-12-08_v4.sdn)

| Phase | Scope | Recorded status |
|---:|---|---|
| 1 | Registration and canonical DB maintenance | `PARTIAL-MERGED` |
| 2 | Urgent owner verification | `TRACKER-PARTIAL-RUNTIME-HELD` |
| 3 | Nonurgent owner verification | `TRACKER-RECONCILED-RUNTIME-HELD` |
| 4 | Warnings and lint | `LOCAL-CANDIDATE-RUNTIME-HELD` |
| 5 | Test debt and stable test DB | `RUNTIME-HELD` |
| 6 | Nonplatform maintenance debt | `TRACKER-PARTIAL-RUNTIME-HELD` |
| 7 | Linux x86/ARM, macOS, BSD, SimpleOS platform readiness | `PLATFORM-HELD` |
| 8 | Release readiness | `NOT-READY` |

## Evidence file hashes

The archive column is the SHA-256 of the original file bytes. The committed column is the SHA-256 of the LF text stored by Git. The nine child-manifest hashes in the consolidated owner disposition index refer to archive bytes. Each input below links to its committed copy.

| Input | Archive SHA-256 | Committed LF SHA-256 |
|---|---|---|
| [phase1_pinned_765_findings_66301b46.sdn](inputs_2026-12-07/phase1_pinned_765_findings_66301b46.sdn) | `5be8392be546a41e1131b5a08d3d4f5175f7a0c42d64dbce7823b59b280fd341` | `f5d16d0793df4ffa24fba03c0eedf8e1d2a3162c1bb6392143fa19213ceac1a8` |
| [phase1_coverage_reconciliation_765_66301b46_v3.sdn](inputs_2026-12-07/phase1_coverage_reconciliation_765_66301b46_v3.sdn) | `36ee93910d6024fa60d2f0944e2ef343482c3d8ed27831537eb7cf1dd14d206b` | `f12ec5efe2ac5ea67ea3f93e224e9cd8b12fbe45479edf1c30f9cffb96a5e664` |
| [phase1_owner_disposition_b1_b5_nz_consolidated_v2.sdn](inputs_2026-12-07/phase1_owner_disposition_b1_b5_nz_consolidated_v2.sdn) | `b8c14d25592caf3c53eeeee1bc330107620746ff509c8535e5eb1ac348748c64` | `b8c14d25592caf3c53eeeee1bc330107620746ff509c8535e5eb1ac348748c64` |
| [phase1_owner_impact_lane_b_proposal.sdn](inputs_2026-12-07/phase1_owner_impact_lane_b_proposal.sdn) | `bad44f3a0cc001b2e40863f7bb3e20634706a7d8b07dd2da98ad94e5743c4a42` | `9386aabbd86b6a0897c144202cd2e982f9907ab4f3b3fa798e95519ad93ef853` |
| [phase1_owner_impact_lane_b_round2_proposal.sdn](inputs_2026-12-07/phase1_owner_impact_lane_b_round2_proposal.sdn) | `a5e48cd9e802e5ef5eec83eda7fdf7c69b5dad97d3a429ed59014df1eea7ff8f` | `a5e48cd9e802e5ef5eec83eda7fdf7c69b5dad97d3a429ed59014df1eea7ff8f` |
| [phase1_owner_impact_lane_b_round3_proposal.sdn](inputs_2026-12-07/phase1_owner_impact_lane_b_round3_proposal.sdn) | `4ce93cf9832ad7dd611eff79a658c186c2eb1e4a03f709253e3b906b6b5e9f90` | `4ce93cf9832ad7dd611eff79a658c186c2eb1e4a03f709253e3b906b6b5e9f90` |
| [phase1_owner_impact_lane_b_round4_am_proposal.sdn](inputs_2026-12-07/phase1_owner_impact_lane_b_round4_am_proposal.sdn) | `4ac2e7e2b226755efe8b7ba1941a4b54fba4471c02fa3d7560b0baf737c09a76` | `4ac2e7e2b226755efe8b7ba1941a4b54fba4471c02fa3d7560b0baf737c09a76` |
| [phase1_owner_impact_lane_nz_proposal.sdn](inputs_2026-12-07/phase1_owner_impact_lane_nz_proposal.sdn) | `daa1c36220e0a0dcf4ca816b17274396aff321746d87cbfd7f9d89ac9c01835b` | `0bf5bfdb3641578fdf451c0fd99129371bb42f78fa71cefc1e812f45ed7c432c` |
| [phase1_owner_impact_lane_nz_round2_proposal.sdn](inputs_2026-12-07/phase1_owner_impact_lane_nz_round2_proposal.sdn) | `0b189a623e538cb22dbe1fab3b5dbd6b757fe7482e1ea161d0eded76ff7e9f31` | `6430420cd4e24b6a53d97d6acc464482468db990567ae9fb9cf78ee39de51494` |
| [phase1_owner_impact_lane_nz_final_metadata_holds.sdn](inputs_2026-12-07/phase1_owner_impact_lane_nz_final_metadata_holds.sdn) | `5b59b0d873b456a6eddb6f3abbd5ecaaccd733e4657fe861d9113f9972a354f0` | `4257f8a2083640deb348e5b6340bd73a467bbbf03d3dc88b5320cbdab7567870` |
| [phase1_owner_impact_lane_b_round5_am_proposal.sdn](inputs_2026-12-07/phase1_owner_impact_lane_b_round5_am_proposal.sdn) | `c56950c87458edf7c11a946e9109ae7dc3daf6015fd1f7f849566ff36c4a442a` | `c56950c87458edf7c11a946e9109ae7dc3daf6015fd1f7f849566ff36c4a442a` |
| [phase1_owner_impact_lane_b_am_residual_title_routing.sdn](inputs_2026-12-07/phase1_owner_impact_lane_b_am_residual_title_routing.sdn) | `4b85c73ea0667002bab4da92cdea2ae3ebc1edf19ebb5147135ab1c505aaea19` | `4b85c73ea0667002bab4da92cdea2ae3ebc1edf19ebb5147135ab1c505aaea19` |
| [phase1_unrouted_215_metadata_owner_routing_proposal.sdn](inputs_2026-12-07/phase1_unrouted_215_metadata_owner_routing_proposal.sdn) | `da2392ebf54804e01363e90ac51e87157df569d0665b551a200a5026bb876109` | `b8f8798c3d5b027b542a9287f99083203098b3c9a751c5c93ada028b709db7bd` |
| [phase1_unrouted_194_first97_lane_b_owner_routes.sdn](inputs_2026-12-07/phase1_unrouted_194_first97_lane_b_owner_routes.sdn) | `ff371c7a2cfed9ef8f33f32138d04362d8c6c90623ff265acf44cefbc2529fc7` | `ff371c7a2cfed9ef8f33f32138d04362d8c6c90623ff265acf44cefbc2529fc7` |
| [phase1_unknown_last97_owner_route_audit_408c76c6.sdn](inputs_2026-12-07/phase1_unknown_last97_owner_route_audit_408c76c6.sdn) | `23aef8accd145892d8bc8d8f1acceea67fecfe108320c4516654ba0d7f7fbcdb` | `7e25df98b2b7828733af547b4536dab5acef658bded5c6386ca9e19ccb8a7364` |
| [metadata_lane_intake15_final13_manifest.sdn](inputs_2026-12-07/metadata_lane_intake15_final13_manifest.sdn) | `052261daf8ab4518c31d265546a93ba543abb9ccb61dd2e0f205e410047d8269` | `052261daf8ab4518c31d265546a93ba543abb9ccb61dd2e0f205e410047d8269` |
| [metadata_lane_intake15_final13_rows.sdn](inputs_2026-12-07/metadata_lane_intake15_final13_rows.sdn) | `56751955c349c1e36d99d070fe2198ccd8002be2ef9824c6173a73142f674b93` | `56751955c349c1e36d99d070fe2198ccd8002be2ef9824c6173a73142f674b93` |
| [metadata_lane_intake15_final13_holds.sdn](inputs_2026-12-07/metadata_lane_intake15_final13_holds.sdn) | `58a30b08f16ca274e63e61d46f6df5f7495efcdd5a8da6fe5118b11fb23283e1` | `58a30b08f16ca274e63e61d46f6df5f7495efcdd5a8da6fe5118b11fb23283e1` |
| [release_maintenance_8phase_pinned_status_2026-12-08_v4.sdn](inputs_2026-12-07/release_maintenance_8phase_pinned_status_2026-12-08_v4.sdn) | `1007071376bbbe47cd08107ef8c8b6ef23679adbeaa0060aacf760aef5476256` | `5ea917b30bcd44f2209d8e2ed5460b9b23ca5d7f8c299bf4c463e08b0f4c0fab` |
