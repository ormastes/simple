# Release maintenance phase 1 — remaining malformed row and high-priority identity review

This batch addresses the last primary malformed row reported in the previous canonical registration audit and six exact high-priority document references. No bug lifecycle is changed.

## Tracking repairs

- `web_render_k1_lead_space_run_start_tie_2026-11-28`: the primary row had nine fields, including truncated `-11-28` and a missing date. The ID and both dated investigation logs independently identify 2026-11-28. Reconstruct `created_at` and `updated_at` from the earliest/latest retained dated evidence (both 2026-11-28); these are explicitly reconstructed dates, not a claim of recovering the original byte sequence. Preserve all other primary cells, including status and validity, and every auxiliary row. The original shard contained an intra-table blank before its second investigation log; canonical extraction treats blank as table termination. Remove that separator before writing so both dated logs remain present. Independent logical-row comparison and XXH3 verification pass.
- Six explicit document aliases in the registration owner are backed by existing canonical row `file` or `reproducible_by` references to the exact documents. The registration fixture checks all six pairs; date punctuation alone still does not grant identity. Existing bug statuses are preserved; TODO 992–997 track independent lifecycle reconciliation against owner evidence.
- Five marker-only TODO documents receive new triage work items 987–991. These describe owner/status triage, not a guessed lifecycle for the source marker. Unknown priority is explicitly untriaged.

The per-item dispositions are in `inputs_2026-12-07/phase1_batch3_dispositions.sdn`. The registration owner fixture suite now passes 26 fixtures, including the six reviewed aliases.

## Phase 2 readiness and platform qualification prerequisites

Sol's pinned canonical merged inventory found 11 valid unresolved P0 rows (one open, ten implemented awaiting verification). `inputs_2026-12-07/phase2_p0_verification_queue.sdn` records each ID, observed status, target environment, prerequisite and evidence family. Verify current canonical status before work; no historical seed-only result qualifies an unresolved P0. The memory-safety-sensitive rows require defensive owner review and non-exploit correctness evidence only.

Published prerelease evidence: RC76's `phase-ladder-release.sdn` source `7f9f9bc1d5a4fffc69c61d0f775f72b6f231f214` reports highest Phase 1 for Linux x86-64, macOS ARM64/x86-64, Windows x86-64 and FreeBSD x86-64; Linux AArch64 is missing. This is not full CLI or current release qualification. The RC75 Windows MSVC `PROVENANCE.sdn` identifies an immutable Phase 3 bootstrap-only producer from `c6a67125d50e955a2d8b9a46ebb64eaf06b487c9`, SHA-256 `7e957cf7999b891de91709f8f5b3837059bf17a4894a63a462d470315e20386a`, with native Hello compile/link/run evidence. It does not include a Phase 4 CLI.

| Platform TODO | Current prerequisite |
|---:|---|
| 958 Linux x86-64 | WSL native compiler execution passed but filesystem health (986) and source-matched admitted compiler remain unresolved; RC76 only Phase 1. |
| 959 Linux ARM64 | RC76 manifest explicitly missing AArch64; establish actual target execution environment and admitted compiler. |
| 960 macOS | RC76 ARM64/x86-64 Phase 1 only; native runner and full CLI receipts remain unestablished. |
| 961 FreeBSD | RC76 Phase 1; QEMU executable availability alone does not qualify a guest. WSL filesystem health, guest image/SSH/toolchain and smoke/full receipts pending. |
| 962 SimpleOS QEMU | Current-source admitted compiler and per-target boot/application receipts pending; no RC76 SimpleOS qualification inferred. |

Windows producer compatibility: frozen source `f573c2fc472b5310827e624b914d95b649c48c9d`, RC75 exact producer. First launch failed on a precreated build root (corrected with a fresh path). The next actual compiler launch rejected the current one-binary full CLI entry: `exact Stage3 capsule requires bootstrap_main.spl or an explicit MIR-sharded dynload tool entry`. TODO 998 tracks the compatibility route and admission evidence. The supported shard/dynlib dry-run shows dynload but omits the `--go-to-end` flag that `run_stage3_step` adds to the real command; TODO 999 tracks this dry-run fidelity issue, with protected-script edit permission required. No successful producer or full CLI is claimed by these observations.

The actual supported shard/dynlib route proceeded through the RC75 compiler cold inventory (106,567 entries) but failed SCV admission on a tracked directory alias whose target was outside the sparse source projection. All four exact committed `examples/10_tooling/trace32_tools` targets were materialized without changing the frozen commit; a subsequent alias inventory found zero missing targets. A fresh private-cache retry was launched. No qualification is inferred until terminal success and real Hello evidence.

## Exact current-base audit

Base `84cc654110cb947518804b77f5ed1fe222590def`: 4,082 rows, 8,344 documents, 1,762 explicit unresolved, 1,036 findings. Staged tracking tree `c07741c657d981229eab88df8487f4318059ff96`: 4,095 rows, 8,344 documents, 1,762 explicit unresolved, 1,018 findings. Exact semantic finding-set comparison removed 18 findings and added zero: one malformed primary row, five marker-only TODO registrations, six unregistered bug documents and six reverse-link findings. No primary malformed rows remain in the checked snapshot. Both full audits still exit 1 for inherited registration backlog; auxiliary schema review remains outstanding. The actual registration fixture passed 26 fixtures. Base log SHA-256: `e82ba12e8313713eaa266304befdfa12f67650f076689e171dd8946564ad073b`. Tip log SHA-256: `938920f93b9cdce0904390ef11a0ea2d0ed9d52ba243b1a8c743c359ed87bc97`.

The subsequent materialization retry still failed PATH_IDENTITY_OPEN despite target directories being present. Windows had created the four Git aliases as file-type symbolic links. All four exact committed relative targets were restored as directory symbolic links in the private frozen source checkout; every alias resolves as a directory and Git reports no tracked changes. A fresh attempt is running; it remains unadmitted.
