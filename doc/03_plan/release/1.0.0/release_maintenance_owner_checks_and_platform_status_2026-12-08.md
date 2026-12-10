# Release maintenance owner checks and platform status

**Release 1.0.0 remains NOT READY** at `d9b435e1247bf6ab6d4e2775a30824b0cd7522fc`. The [verified maintenance PR ledger](inputs_2026-12-07/verified_maintenance_pr_ledger_20261208.sdn) records 26 merged PRs across all lanes. PR #15066 was the initial plan. The 25 subsequent maintenance PRs include tooling and reports. The separate registration count is 352 merged dispositions out of 1,102 original findings. The 337 recorded at the previous reconciliation plus the 15 merged in PR #15294 account for that total. The two owner candidates below remain unmerged and outside the total. [Previous reconciliation](release_maintenance_phase1_reconciliation_and_eight_phase_status_2026-12-08.md) and [15-note registration report](release_maintenance_phase1_metadata_next15_2026-12-08.md).

## Full owner checks

| Candidate | Exact check scope | Current candidate |
|---|---|---|
| 16 owner registrations | The original owner archive is `626b6dc4be635c40813b2a693718badd58daf3d1`. Its 103-byte receipt records a full owner check of 1,177 shards, zero offenders and exit 0. | The transferred candidate is `ea9100d14df8909030801190e3b1add79d3e9043`. The original PASS remains bound to the archived check. All 16 are potential reductions in the pinned findings. |
| 12 intake registrations | Archive `d22eda75e22115a35fb053536de0731b7720d171` retains the original intake. The full check ran against staged tree `85327a64e1e1e93481dfa9bc07e753f08a7b39d7` and checked 1,218 shards with zero offenders. The separate run receipt records exit 0. | Current candidate `23d0bf84c97b96714cf1cf7238ce5ffe9124ea78` is based on `d9b435e1`. Ten entries are potential reductions in the pin. The other two proposals fall outside it. |

## Compiler audit and Carbon check

The mandatory compiler synchronous-I/O audit on `cccf4593e59d016b1097f2025ba3815c9af287d4` exited 1. It recorded 11 violations across 8 of 12 checked layers. The source delta through `d9b435e1` added zero counted imports. The full-tree audit result remains bound to `cccf4593`; no audit rerun is recorded for `d9b435e1`.

The tested Carbon change pins the version check baseline to its starting commit. Original candidate `f4c0cc112cab9c9948e1464202fd7f657909450c` was transferred to `9f1db318b6881779565e679988e4aa589e80183f`. The change remains held. Its focused check supplies evidence for the baseline fix only.

## FreeBSD, Linux ARM64 and SimpleOS

| Workflow | Source | Recorded outcome |
|---|---|---|
| [FreeBSD and Linux ARM64 rung 1](https://github.com/ormastes/simple/actions/runs/47840742849) | `eb61c873261fb3eb2aa39d93cfa6565856abdf8f` | FreeBSD job `146703427242` failed in the seed-native compiler. Linux ARM64 job `146703428200` timed out during its climb with exit 124. Neither job produced an admitted handoff. |
| [Changed-source FreeBSD rung 1](https://github.com/ormastes/simple/actions/runs/47907786998) | `cccf4593e59d016b1097f2025ba3815c9af287d4` | FreeBSD job `146936837429` was queued at observation. Upstream seed repair `493d0994fcef` and focused regression `d5dc0726cc77` are present at this pin. The report records a source fix, and canonical registration remains held for an owner priority decision. FreeBSD runtime qualification remains outstanding. |
| [SimpleOS build summary](https://github.com/ormastes/simple/actions/runs/47853618455) | `5f73795f3a2d23a1d1004661daa98f08f63fcf42` | The workflow reached terminal failure. Summary job `146905540747` failed its critical-failures gate. The ARM64 seed-built EFI hello succeeded earlier; the x86-64 smoke and three-architecture Phase 2 jobs failed. |

TODO961 remains blocked on FreeBSD qualification, and TODO962 remains blocked on SimpleOS qualification. All 461 deferred platform intents remain inactive.

## Evidence hashes

Each link points to the committed receipt. Archive hashes cover the original bytes, and committed hashes cover the LF text stored by Git.

| Receipt | Archive SHA-256 | Committed LF SHA-256 |
|---|---|---|
| [foreign_shard_split_full_owner_check_sol.log](inputs_2026-12-07/foreign_shard_split_full_owner_check_sol.log) | `fc9da7ddc53bccdf44e3eba52e85536ae3550702aeeb16ea380e43bba57b575d` | `d69b47e6f371df4b95055058d062985af820caada57560b57509a8f90863eedc` |
| [owner_intake12_full_check.log](inputs_2026-12-07/owner_intake12_full_check.log) | `cf4b1561f039e70705d5ed708273d96910bbf5d4247e8a85144d482ab8ff5781` | `5890939e14968bc4a44c74aec3d9bf6b278c0eb98ab21bcccb63973903bcb42f` |
| [owner_intake12_full_check_run.txt](inputs_2026-12-07/owner_intake12_full_check_run.txt) | `2e21d593a2b6215fb4d71c6343e8b6cb65ef93862bc119f2e6dac8a50b66ca5f` | `b6f84092a3e0e9ceadea5b782e1c594dc0ea826fcf563faceb0f6ab40d40e105` |
| [owner_transfer_compiler_sync_io_cccf_sol.log](inputs_2026-12-07/owner_transfer_compiler_sync_io_cccf_sol.log) | `00d5fa1cbdbe1784a2d076b5cf1921cda0707eaa1260cc519f1e9bd7d5e78c9b` | `783fbb243e8908cea76a14f38d07fdf9f5fcd8b4c7662feb211d64340854f093` |
| [compiler_sync_io_cccf4593.followup.sdn](inputs_2026-12-07/compiler_sync_io_cccf4593.followup.sdn) | `b58586e1bcfc8e3d314b3455aa2fbf223ce4ef5162af5546c49f0591bdf75034` | `b58586e1bcfc8e3d314b3455aa2fbf223ce4ef5162af5546c49f0591bdf75034` |
| [freebsd_47840742849_failure_disposition.sdn](inputs_2026-12-07/freebsd_47840742849_failure_disposition.sdn) | `28b725a7f9d1e5129cb8f5f79655d2bbeecf68f5bfe75c3baadf64b556dae8be` | `bdc4f3722bfc1d41a19eec467d0db9b8eb7ba593ca42ff9b5e84f350ad71f394` |
| [seed_imported_method_const_default_rejected_2026-12-07_identity_hold.sdn](inputs_2026-12-07/seed_imported_method_const_default_rejected_2026-12-07_identity_hold.sdn) | `bbb6ef594a12a3122eb8097ffc60e35fa83c4274744ae9cfa49fcdfea7daee60` | `ba77750187df604519e95500015ef3c53f696b4a24c887ab4f3038903bce0fea` |
| [linux_arm_47840742849_simpleos_terminal_disposition.sdn](inputs_2026-12-07/linux_arm_47840742849_simpleos_terminal_disposition.sdn) | `7a0fd1e7d962bee118b8b7c4d044da33f3f2f50e33911af97cdc36a97858be95` | `79f8fa4aed94d21112decbe856503ea49aeeb59577d88609e008a23263e22af1` |
| [verified_maintenance_pr_ledger_20261208.sdn](inputs_2026-12-07/verified_maintenance_pr_ledger_20261208.sdn) | `83aff1bdee4de20b55318bf9c66e4aebe8408cfbb78fc6cbe54a2ad2729e2375` | `3d1d6274eb15ca82538173be7016311505b58b1885ef24ac57af54c335cbe3be` |
