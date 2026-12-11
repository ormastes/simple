# Release 1.0.0 maintenance debt execution register

Baseline: `810bba72e18e45cb9b8970583db04f650d3a59cd` (`release/1.0.0`, 2026-12-07). This supplements, not supersedes, the December 6 production-readiness plans. Owner: maintenance coordinator; branch `work/release-maintenance-debt-20261207`; isolated worktree `C:/dev/wt/release-maintenance-debt-20261207`. Research lanes: Sol (tracking/warnings/tests), Astra (platform qualification). Baseline inventory is not closure evidence.

## Baseline census

- Bug aggregate: 1,421 active-table IDs and 1,512 base-table IDs with zero intersection; 2,933 distinct IDs, 2,927 valid. Valid rows: 598 open, 391 fix-implemented-verification-pending, 45 fixing, 4 verification-pending, 2 blocked. Ten P0 and 132 P1 implemented fixes await verification; 18 P1 open, 3 P1 verification-pending, 1 P1 fix-in-progress-verification-pending. There are also 1,089 per-record SDN shards and checksum sidecars; reconcile against aggregate before lifecycle updates.
- TODO: 791 rows, 348 open (3 P0, 71 P1, 166 P2, 107 P3, 1 N2), 122 blocked (63 P1, 42 P2, 17 P3), 321 closed.
- Test DB: 1,345 rows, 830 unknown, 484 failed, 31 passed. Six resource-run rows do not prove current release qualification.
- Existing warning root-cause plan: `doc/03_plan/infra/misc/warning_allow_root_cause_cleanup.md`. Do not add broad suppression to obtain green checks.

## Ordered phases and exit criteria

| Phase | TODO | Scope | Exit evidence | State |
|---|---:|---|---|---|
| 1 | 952 | DB integrity and ownership: audit shards, duplicates, orphan records, lifecycle conflicts; distinguish historical and active records | Registration selftest and full audit; per-ID reconciled inventory, with unresolved records retained | In progress: [batch 1](release_maintenance_phase1_batch1_2026-12-07.md), [batch 2](release_maintenance_phase1_batch2_2026-12-07.md), [batch 3](release_maintenance_phase1_batch3_2026-12-07.md), [batch 4](release_maintenance_phase1_batch4_2026-12-07.md), [batch 5](release_maintenance_phase1_batch5_2026-12-07.md), [batch 6](release_maintenance_phase1_batch6_2026-12-07.md), [batch 7](release_maintenance_phase1_batch7_2026-12-07.md); [owner worklists](release_maintenance_owner_worklists_2026-12-07.md) |
| 2 | 953 | P0/P1 bugs, including verification-pending, prioritized by impact and reproducibility | Claimed IDs, focused regression, exact fix/verification receipts and owner lifecycle decisions | [394 urgent records](release_maintenance_test_and_urgent_worklists_2026-12-07.md); verification pending |
| 3 | 954 | Remaining bug and TODO debt in bounded area batches | Every active ID assigned to fixed, verified, duplicate/superseded with evidence, or blocked with concrete prerequisite; no silent deletion | [1,122 nonurgent owner records](release_maintenance_associated_notes_and_nonurgent_2026-12-07.md); resolution pending |
| 4 | 955 | Warnings, lint, deprecation and allow-list root causes | Strict lint/compile results and intentional exceptions with reasons; no warning suppression as repair | [Worklist](release_maintenance_phase4_worklist_2026-12-07.md); runtime pending |
| 5 | 956 | Failed/unknown tests and test-infrastructure debt | Test DB identity/runner reconciliation, actual execution on admitted compiler, executed/failed/skipped counts and receipt; no unknown converted to pass | [Test identity and rerun worklist](release_maintenance_test_and_urgent_worklists_2026-12-07.md); runtime pending |
| 6 | 957 | Other maintenance: build, packaging, dependency, docs, performance, architecture and deployment debt | Audited inventory by owner and traced closure or environment blocker; release gates unchanged | [Owner worklist and fixture evidence](release_maintenance_owner_worklists_2026-12-07.md); integration pending |
| 7 | 958–962 | Platform matrix below, independently qualified | Per-platform receipts and linked TODO statuses; unavailable environment remains blocked | [Qualification runs dispatched](release_maintenance_owner_worklists_2026-12-07.md); blocked pending receipts |
| 8 | 963 | Final release maintenance census and review | Reconcile all IDs, evidence, remaining blockers and merged PRs; SPipe acceptance review; no claim of release readiness without existing promotion gates | Open |

## Phase 7 platform lanes

| TODO | Environment | Readiness prerequisite | Execution evidence |
|---:|---|---|---|
| 958 | Linux x86-64 | Confirm Ubuntu/runner arch, toolchain, source-matched admitted full CLI | Hello, runtime smoke, compiler/lib/tool checks and representative test/consumer suite; `.github/workflows/linux-selfhosted-runtime-smoke.yml` |
| 959 | Linux ARM64 | Actual ARM64 runner or guest with target execution and admitted compiler; no extrapolation from x86 | Same suite and target receipt, including architecture and artifact hashes |
| 960 | macOS | Prepared macOS runner for each supported architecture; SDK, admitted compiler, native execution | `macos-arm64-p4-ci.yml`, native smoke/test receipts; retain existing TODO IDs 320–322, 331 as independent prerequisites |
| 961 | FreeBSD | QEMU binary, image, cloud-init, SSH/rsync and toolchain; verify guest identity before run | `sh scripts/check/check-freebsd-bootstrap-qemu.shs --smoke`, then `--full`; cross-reference TODO 319 |
| 962 | SimpleOS QEMU | Available QEMU targets, boot images and current-source admitted compiler; no identity-only qualification | Boot and current server bytes filesystem launch; `SimpleOsServerExecutionReceiptV1` for each supported target; cross-reference TODO 334 |

On Windows coordinator, `wsl --list --quiet` reports `ubuntu-p2` and `docker-desktop`; WSL presence does not prove Linux readiness. QEMU executables were not found on PATH; neither macOS nor ARM runner readiness was established. Reopen each blocked platform TODO only once its prerequisite has been checked. Newly uncovered platform-specific work must be registered individually in the canonical TODO DB, cross-linked to this matrix and existing IDs, not merely written in a report.

## Execution protocol

Use `doc/07_guide/infra/tracking/sync_tracking_db_status.md` and canonical bug/TODO/test records. Run registration owner selftest and full audit from a complete checkout; use status reconciliation dry-run only initially. Missing files/changed wording are not closure evidence. Preserve numeric IDs, status, valid flags, seals and generated projection ownership. Claim individual bugs before editing; record per-item baseline, scope, owner, phase, test command, actual result and PR. No direct protected-branch pushes. Each batch is isolated and follows SPipe intake, research, design, executable spec, implementation, refactor, verification and ship; a maximum of six changed verify/fix cycles per feature. Use admitted self-hosted binaries, never seed as default test runner. Do not rerun green checks without an input change. Preserve external/vendor exclusions. Follow existing production-readiness and promotion gates.

## Fixed/handled log

Batches 1–7 and the distinct issue-note batch record 205 exact tracking finding removals (not implementation fixes); the newly pinned distinct-note audit retains 897 findings. See [distinct issue notes and remaining owner inventory](release_maintenance_associated_notes_and_nonurgent_2026-12-07.md). See [batch 5](release_maintenance_phase1_batch5_2026-12-07.md) and [batch 6](release_maintenance_phase1_batch6_2026-12-07.md) identity reconciliation and [batch 7 P1 registration](release_maintenance_phase1_batch7_2026-12-07.md). New maintenance prerequisites and review tasks use TODO 985–999. See [phase 1 dispositions](inputs_2026-12-07/phase1_batch1_dispositions.sdn). The [test database identity repair](release_maintenance_test_db_reindex_2026-12-07.md) restores 486 conflicting ordinal associations while preserving all 1,345 recorded test outcomes; raw identity-validation follow-up is TODO 1000. No bug implementation or test execution is claimed fixed by these data-only changes. Update with exact IDs, dispositions, evidence paths and merged PRs as phases run; blocked entries must record prerequisite and next owner action. Research and baseline counts are complete for intake, not phase 1 reconciliation.

Phase 1 source-only notes: 32 exact additional removals (237 cumulative pinned removals, 865 remaining), with no lifecycle edits; see [source-only report](release_maintenance_source_only_notes_2026-12-07.md).

### SimpleOS QEMU Qualification (TODO #962, 2026-12-07 ARM64 Linux host)

- Host QEMU availability verified (`PATH=/home/yoon/.local/simpleos-tools/bin:$PATH`): `qemu-system-{x86_64,arm,aarch64,riscv32,riscv64}` 8.2.2 all pass `accelerator_probe_status=pass` (`tcg`).
- Harness & probe checks passed:
  - `sh scripts/check/check-sosix-qemu-matrix.shs --self-test` -> PASS (`sosix_qemu_matrix_self_test=pass`).
  - `sh scripts/check/check-simpleos-three-arch-qemu-bundle.shs --self-test` -> PASS (`7/7`).
  - `sh scripts/os/build-simpleos-riscv64-hello-kernel.shs --selftest` -> PASS (`3/3`).
  - `sh scripts/os/build_simpleos_fs_exec_probe.shs` (`x86_64`, `arm64`, `riscv64`) -> PASS (`clang-18` + `ld.lld`).
- Exact live blockers observed:
  1. `check-sosix-qemu-matrix.shs --all-guests --preflight` -> `ready_count=0`, `blocked_count=6`, `sosix_qemu_matrix_status=blocked`, `sosix_qemu_matrix_reason=unusable-spec-runtime` (neither Stage-3 `bin/simple` nor seed `bin/local/simple` is an admitted Stage-4 CLI, and all 6 `build/os/*.elf` guest kernels are absent).
  2. `check-simpleos-server-fs-launch-qemu.shs` -> `FAIL simpleos_server_fs_launch missing_web_artifact` (`build-simpleos-server-artifacts.shs` requires an admitted Stage-4 CLI + x86_64 SimpleOS sysroot + `libsimple_runtime.a`).
  3. `check-simpleos-arm64-servers-qemu.shs` -> `FAIL: missing required command: socat` (and requires Stage-4 compiler admission receipt + `build/os/sysroot-aarch64`).
  4. `test/03_system/os/server/simpleos_server_execution_matrix_spec.spl` -> `0/6` on seed (no `socat`/Stage-4 artifacts for ARM64 QEMU, no physical UNO Q or Linux comparison target).

Phase 1 source-only batch 80: 80 exact further removals (317 cumulative pinned removals; 785 remaining). Phase 6 profiler clock-origin fix landed #15206 with 3 passing focused tests. See [batch 80 report](release_maintenance_source_only_batch80_2026-12-07.md).

### Wave N+6 Audit Checkpoint (TODO #952 / #953, 2026-12-09 on `ad8a6ed4c56`)

- **#952 (Phase 1 DB identity and registration)**:
  - Pinned Phase 1 registration status remains `PARTIAL-MERGED` (`337/1,102` registration dispositions merged, `765` remaining at pin `66301b46`).
  - `sh scripts/check/check-sdn-crc32-sealed.shs --rev HEAD`: `PASS — 1230 sealed .sdn file(s) checked at HEAD, 0 stale`.
  - `doc/08_tracking/todo/todo_db.sdn`: `887` rows (`0` duplicate IDs).
  - `sh scripts/check/check-tracking-db-unique-ids.shs`: `FAIL` (`exit 1`) on `doc/08_tracking/bug/db/browser_layout_readback_and_shared_script_turn_2026-12-09.sdn` (`row-id=browser_layout_readback_and_shared_script_2026-12-09` stem mismatch from PR `#15744`, requires bug-shard owner remediation).
- **#953 (Phase 2 P0/P1 bug priority batches)**:
  - `doc/08_tracking/bug/db/*.sdn` (`1,219` shards; `1,214` valid, `5` invalid):
    - **P0**: `0` open (`6` `fix-implemented-verification-pending`, `5` `fixed`).
    - **P1**: `2` open (`BUG-LLVM-F64-TO-INT-RETURNS-IEEE-BITS-20261209`, `phase_ladder_linux_phase2_stage1_sigsegv_hir_2026-11-26`), `57` `fix-implemented-verification-pending`, `25` `wait-verify`, `3` `fixing`, `1` `deferred`, `58` `fixed`, `6` `closed`, `5` `verified`. (Since `0b45131b806`, `BUG-SEED-NATIVE-TEXT-ARRAY-GET-INDEX1-NONE-20261209` and `macos_test_runner_monitor_spawn_crash_2026-09-26` moved to `fixed`, and `stage3_policy_handoff_native_corrupt_exact8b_2026-09-23` moved to `wait-verify`.)
    - **P2**: `35` open, `140` `wait-verify`, `33` `fix-implemented-verification-pending`, `3` `blocked`, `1` `fixing`, `1` `verification-pending`, `103` `fixed`, `19` `closed`, `14` `verified`, `14` `closed-obsolete`, `3` `resolved-disappeared`, `1` `resolved-duplicate`, `1` `superseded`.
    - **P3**: `53` open, `89` `wait-verify`, `8` `blocked`, `1` `fixing`, `196` `fixed`, `309` `closed`, `11` `verified`, `3` `closed-obsolete`, `6` `resolved-duplicate`, `1` `resolved-disappeared`.
  - Aggregate `doc/08_tracking/bug/bug_db.sdn` (`1,425` `bugs_active` + `1,508` `bugs` valid): `0` open P0 (`10` `fix-implemented-verification-pending`, `27` `fixed`, `5` `verified`), `20` open P1 (`132` `fix-implemented-verification-pending`, `1` `fix-in-progress-verification-pending`, `3` `verification-pending`, `1` `deferred`, `274` `fixed`, `196` `closed`, `61` `verified`).
  - Phase 2 remains `TRACKER-PARTIAL-RUNTIME-HELD` pending current-source native runtime qualification and closure of the 2 open P1 shards.

### Wave N+8 Sync Checkpoint (TODO #952 / #953, 2026-12-10 on `4c8ed200958`)

- **#952 (DB integrity & TODO sync)**:
  - `sh scripts/check/check-tracking-db-unique-ids.shs`: `PASS — 4226 row(s) checked across 2 table(s), 0 duplicate ids` (the PR `#15744` stem mismatch was repaired by PR `#15763` `88220437ce3`).
  - `sh scripts/check/bug-db-shard.shs check`: `PASS — 1262 shard(s) checked, 0 offenders`.
  - `sh scripts/check/check-sdn-crc32-sealed.shs --rev HEAD`: `PASS` (`0` stale).
  - `doc/08_tracking/todo/todo_db.sdn`: `889` valid rows — `490` `closed` (`1` P0, `60` P1, `214` P2, `215` P3), `143` `open` (`2` P0, `30` P1, `30` P2, `81` P3), `256` `blocked` (`3` P0, `103` P1, `104` P2, `45` P3, `1` N2). Newly closed after verification: `#338` (PR `#15775`, `52/52` + `3/3` + `7/7` PASS) and `#499` (PR `#15779`, `31/31` + `4/4` PASS).
  - Synced Wave N+7/N+8 progress across `#339` (`#15767`), `#408` (`#15779`), `#501` (`#15774`), `#663` (`#15775`), `#760` (`#15849`), `#761` (`#15770`), `#782`/`#784`–`#786` (`#15765`), `#795` (`#15849`), `#895`/`#910`/`#911` (`#15761`), `#923` (`#15775`), `#1099` (`#15770`).
  - Phase 1 pinned registration ledger remains `PARTIAL-MERGED` (`337/1,102` merged, `765` remaining).
- **#953 (Bug DB totals via `sh scripts/check/bug-db-shard.shs count` on `4c8ed200958`)**:
  - Aggregate `TOTAL` (`bugs` + `bugs_active`):
    - **P0**: `0` open (`7` `fix-implemented-verification-pending`, `31` `fixed`, `5` `verified`).
    - **P1**: `3` open, `148` `fix-implemented-verification-pending`, `26` `wait-verify`, `4` `fixing`, `1` `deferred`, `337` `fixed`, `201` `closed`, `66` `verified`, `1` `cannot_reproduce`, `1` `closed-obsolete`, `4` `resolved-disappeared`, `1` `resolved-duplicate`, `2` `verification-pending`, `1` `workaround`, `1` `invalid`.
    - **P2**: `45` open, `192` `fix-implemented-verification-pending`, `136` `wait-verify`, `4` `blocked`, `15` `fixing`, `469` `fixed`, `342` `closed`, `36` `verified`, `17` `closed-obsolete`, `13` `resolved-disappeared`, `3` `resolved-duplicate`, `1` `superseded`, `1` `verification-pending`, `1` `invalid`.
    - **P3**: `152` open, `14` `fix-implemented-verification-pending`, `87` `wait-verify`, `8` `blocked`, `7` `fixing`, `463` `fixed`, `458` `closed`, `12` `verified`, `4` `closed-obsolete`, `6` `resolved-disappeared`, `8` `resolved-duplicate`.
    - **Important**: `1` `fix-implemented-verification-pending`, `1` `fixed`.
  - Landed Wave N+8 PRs: `#15811` (W8-4 CoreLexer/nested JSON), `#15849` (W8-7 `#760`/`#795`), `#15858` (W8-3 undeclared imports & census), `#15860` (W8-6 15 UTF-8 byte scanners), `#15861` (W8-2 `VisibilityChecker`), `#15862` (W8-9 6 unit specs & shard), `#15903` (W8-8 8 wait-verify bug shards), `#15906` (W8-5 5 `pipeline::native_project::tests` fixes & triage shard).
  - Phase 2 remains `TRACKER-PARTIAL-RUNTIME-HELD` awaiting current-source native runtime qualification and remaining open P1/P2 closures.

Phase 1 owner-impact registration candidate: 16 new OPEN records (13 P2, 3 P3), historical exact pinned findings 785 to 769 (16 removals, zero additions). The full owner check passed only on the immutable archival checked tree; current selective transfer preserves newer upstream lifecycle records and makes no latest global queue or runtime-qualification claim. See [owner impact report](release_maintenance_owner_impact_2026-12-07.md).

### Wave N+9 Continuation Checkpoint (2026-12-10 on `2a4d09794495`)

- **Blocking Dependency #1 (`TODO #957` / `compiler-sync-io-audit`)**: **CLEARED** via PR `#15953` (`5f53be575b86` -> merge `c4edbbde89b15b60078c97d8ede59e866d7a3b17`) without relaxing `scripts/audit/compiler_sync_io_baseline.sdn`; `sh scripts/audit/compiler-sync-io-audit.shs --check` returns `PASS — 5 pure async/Carbon core(s) clean, 12 compiler/interpreter/CLI layer(s) within sync-IO ratchet (10 improved)`, and canonical bug `compiler_cli_sync_io_import_ratchet_overruns_2026_12_07` is closed with reproducer/prevention evidence.
- **Prepared Local Candidates Landed / Disposed**:
  - PR `#15954` (`7a790e7bccb0`): `release_maintenance_session_handover_2026-12-09.md`.
  - PR `#15955` (`eaff4645ef8c`): owner checks & terminal platform status checkpoint.
  - PR `#15957` (`70f4d18cddea`): `owner16` 16 canonical open shards + `.csm` seals.
  - PR `#15956` (`0f90b2da4b13`): `owner12` 9 non-drifted shards + `.csm` seals and 3 source-drift holds.
  - `9f1db318` superseded by `9dba095f521e` + `036169a00c6f`; `2812c0dd5762` (`next17`) superseded by PR `#15294`; `706539f7` & `6d4c161d` remain **`RUNTIME-HELD`** (awaiting qualified self-hosted runtime).
- **Live DB Status (`2a4d09794495` + PR 6 closure)**:
  - Aggregate `TOTAL` (`bugs` + `bugs_active` via `bug-db-shard.shs count`): P0 `0` open (`7` `fix-implemented-verification-pending`, `31` `fixed`, `5` `verified`); P1 `3` open (`338` `fixed`, `201` `closed`, `66` `verified`); P2 `67` open (`471` `fixed`, `342` `closed`); P3 `155` open (`463` `fixed`, `458` `closed`).
  - Phase 7 (`TODO #958–962`) stays `PLATFORM-HELD`; Phase 8 stays `NOT-READY`.

### Plan-2 Lane T1 Maintenance Audit & Repair Checkpoint (2026-12-11 on `499bada1cad`)

Machine-readable SDN census: [plan2_t1_maintenance_checkpoint_499bada1.sdn](inputs_2026-12-07/plan2_t1_maintenance_checkpoint_499bada1.sdn). Base `499bada1cad` already includes PR `#16005` (Wave 2.5 working-session claim schema) and PR `#16013` (`8ab2d833e34`, all 4 Plan-2 P1 bugs `B1`–`B4`). No tracker DB files (`todo_db.sdn`, `bug_db.sdn`, `bug/db/*`) were modified by this lane.

- **`#952` (Phase 1 DB integrity & registration) — `partial-evidence`**:
  - **Repaired `check-tracking-doc-registration.shs --selftest`**: updated `test/01_unit/scripts/tracking_doc_registration_test.shs` after TODO `#331` (`simple_build_test_abnormality_macos_receipt_2026-08-24`) transitioned cleanly to `closed, true` (`DARWIN_RESOURCE_SCOPE_PASS`), adding `qrb2210-drm-kms-blocked` and `macos-receipt-closed`; selftest now returns `PASS tracking registration: 29 fixtures` (`exit 0`).
  - **Repaired Windows MSYS2 batch hashing in `scripts/check/sdn-seal-lib.shs`**: `_csm_native_chunk` now converts safe POSIX path chunks via one `cygpath -m` call instead of falling back to per-file `tr | xxhsum | head` forks, and strips GNU escaped leading `\` from `xxhsum` 0.8.4 output. Verified via `bug-db-shard.shs --selftest` (`PASS`) and `check-sdn-crc32-sealed.shs --selftest` (`PASS — 3 fixture repo(s) checked, selftest only`).
  - **Live DB-integrity regressions pinpointed on `499bada1cad`** (owner remediation required):
    1. `bug-db-shard.shs check` & `check-tracking-db-unique-ids.shs`: `FAIL` (`exit 1`) on **17 bug shards** introduced by PR `#16008` (`234e6e117cc`) — `1` unsealed (`bare_facade_export_unbound_without_sibling_import_2026_12_11.sdn`) and `16` filename/row-id stem mismatches (`-2026-12-11.sdn` vs `_2026_12_11`).
    2. `check-bug-db-table-shape.shs`: `FAIL` (`exit 1`) — `21` legacy misplaced `bug_investigation_logs` rows inside frozen `doc/08_tracking/bug/bug_db.sdn` (`1` under `bug_difficulty`, `20` under `bug_scope`).
    3. `check-bug-status-consistency.shs`: `FAIL` (`exit 1`) — `419` disagreements across `3,136` bug docs.
    4. `check-tracking-doc-registration.shs`: `FAIL` (`exit 1`) — `rows=4299 documents=8647 explicit-unresolved=1616 findings=811 checked` (`607` `unregistered-bug-document`, `204` `bug-row-without-exact-document`, `0` TODO findings, `0` duplicate/malformed rows).
- **`#953` (Phase 2 P0/P1 bugs) — `partial-evidence`**:
  - Live `sh scripts/check/bug-db-shard.shs count` (`1,328` shards):
    - **P0**: `0` open (`7` `fix-implemented-verification-pending`, `31` `fixed`, `5` `verified`).
    - **P1**: `1` open (`seed_stale_arity_enum_pattern_silently_unmatched_2026-12-11`), `7` `fixing`, `2` `verification-pending`, `27` `wait-verify`, `149` `fix-implemented-verification-pending`, `1` `fix-in-progress-verification-pending`, `1` `deferred`, `1` `workaround`, `340` `fixed`, `201` `closed`, `66` `verified`, `1` `cannot_reproduce`, `1` `closed-obsolete`, `4` `resolved-disappeared`, `1` `resolved-duplicate`, `1` `invalid`.
  - All 4 Plan-2 P1 bugs landed in PR `#16013` (`8ab2d833e34`) are recorded as `fix-implemented-verification-pending`: `BUG-ERASED-RECEIVER-COLLECTION-METHOD-GAPS-20261209` (B1), `phase_ladder_linux_phase2_stage1_sigsegv_hir_2026-11-26` (B2), `pure_simple_parser_mut_pattern_paren_lambda_divergence_2026-12-09` (B3), and `seed_lambda_early_return_not_judged_against_fn_slot_2026-12-10` (B4). Remaining blocker: fix `seed_stale_arity_enum_pattern_silently_unmatched_2026-12-11` and verify pending P0/P1 fixes on an admitted Stage-4 runtime.
- **`#954` (Phase 3 non-urgent bug/TODO debt) — `partial-evidence`**:
  - Live `bug-db-shard.shs count`: **P2** `73` open, `19` `fixing`, `4` `blocked`, `1` `verification-pending`, `136` `wait-verify`, `192` `fix-implemented-verification-pending`, `479` `fixed`, `342` `closed`, `36` `verified`; **P3** `160` open, `8` `fixing`, `8` `blocked`, `87` `wait-verify`, `14` `fix-implemented-verification-pending`, `467` `fixed`, `458` `closed`, `12` `verified`; **P4** `1` `fixed`; **Important** `1` `fix-implemented-verification-pending`, `1` `fixed`.
  - Live `doc/08_tracking/todo/todo_db.sdn`: `900` valid rows — `114` `open` (`3` P1, `29` P2, `82` P3), `32` `in_progress` (`2` P0, `28` P1, `2` P2), `256` `blocked` (`3` P0, `104` P1, `104` P2, `44` P3, `1` N2), `498` `closed` (`1` P0, `61` P1, `217` P2, `219` P3). Zero silent deletions.
- **`#956` (Phase 5 Test DB & test-infrastructure debt) — `partial-evidence`**:
  - **Production repairs**: updated `src/app/test_runner/nogc_sync_mut/test_db_validation.spl` (stale `RunRecord`/`TestRecord` -> `TrdRunRecord`/`TrdTestRecord`) and replaced Linux-only `is_dir("/proc/{pid}")` in `process_exists` with portable `std.nogc_sync_mut.io_runtime.process_is_running` in both `src/app/test_runner/nogc_sync_mut/test_db_validation.spl` and `src/app/test_runner_new/test_db_validation.spl`; replaced approximate `micros_to_rfc3339` in `src/app/test_runner_new/test_db_compat.spl` with exact `std.nogc_sync_mut.io.time_ops.timestamp_*` (fixing negative sub-second `-1` -> `1969-12-31T23:59:59Z`).
  - **Spec repairs**: updated 7 broken Test DB unit specs (`test_db_serializer_spec.spl`, `test_db_validation_spec.spl`, `test_db_integrity_spec.spl`, `test_db_types_spec.spl`, `test_db_core_helpers_spec.spl`, `test_db_edge_cases_spec.spl`, `test_db_trace_record_spec.spl`) and isolated `test/01_unit/app/tooling/test_db_performance_spec.spl` to use `save_to(db_path)`/`load_from(db_path)` + `TrdRunRecord`/`TrdTimingSummary` so running it no longer overwrites the tracked `doc/08_tracking/test/test_db.sdn`.
  - **Verification**: `184/184` examples PASS across 18 Test DB unit specs under Windows seed interpreter (`--mode=interpreter`), including `#1092`–`#1094` (`4/4`) and `test_db_resource_runs_and_identity_spec.spl` (`6/6`). `test_db_concurrency_spec.spl` passes `10/12` (2 same-process re-lock checks fail on Windows seed). Live `doc/08_tracking/test/test_db.sdn` (`XXH3 941b17705c79400f`, `1,345` rows): `1,254` present (`31` passed, `477` failed, `746` unknown), `91` missing (`7` failed, `84` unknown). Admitted Stage-4 runtime remains required for the 210 finite test batches and native `#1092`–`#1094` confirmation.
- **`#963` (Phase 8 final release maintenance census & review) — `partial-evidence`**:
  - Mandatory repo hygiene on `499bada1cad`: `compiler-sync-io-audit.shs --check` **PASS**, `direct-env-runtime-guard.shs --working` **PASS**, `doc/06_spec` contains `0` `*_spec.spl` files.
  - Phase 8 remains **`NOT-READY`** until: (1) PR `#16008` 17 bug-shard defects and Phase 1 registration gaps (`#952`) are resolved by shard owners; (2) an admitted Stage-4 pure-Simple runtime qualifies Phases 2–6 (`#953`, `#954`, `#955`, `#956`, `#957`); and (3) Phase 7 platform receipts (`#958`–`#962`) are admitted on target hardware/guests.
