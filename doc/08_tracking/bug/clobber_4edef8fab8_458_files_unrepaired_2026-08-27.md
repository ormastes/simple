# 4edef8fab8 stale-snapshot clobber: 458 files still unrepaired, 32,530 lines missing
## Resolved-duplicate 2026-11-30 (was: Open 2026-09-16 — needs owner triage)

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-08-27
**Offending commit:** `4edef8fab8` "feat: snapshot current development state"
(2026-08-26 01:21) — **11,225 files, +1,275,284 / −860,823**
**Status:** RESOLVED-DUPLICATE of `stale_snapshot_clobber_4edef8fab8e_2026-08-26` (2026-11-30). Historical: greatly reduced; 2026-08-27 counts stale. Re-measured 2026-11-11 (lane ne4): 96 files / 20,852 lines still below pre-snapshot baseline (was 458 / 32,530); sampled residue is mostly intentional post-snapshot refactor, see addendum
**Severity:** critical — it is an ANCESTOR of `origin/main`, so the deletions are live

## What it is

A stale whole-working-copy snapshot pushed over `main` — the exact anti-pattern
fenced by `.claude/rules/vcs.md` § "Sync must never clobber". It did not merge;
it replaced tracked content with an older working copy, silently reverting
landed fixes from other sessions.

**It compiles.** That is why it went unnoticed: in the Stage-3 case only the
CALLER of a surviving helper was deleted, so nothing failed to build and no gate
fired. `check-tree-size-push.shs` cannot see it either — the tree GREW (11,225
files touched, net +414k lines), so a file-count band is blind by construction.

## Confirmed consequence #1: the Stage-3 wall

Stage 3 self-host stops at module **261/713** with `ambiguous explicit callable
dependency`. That is not a new defect — it is the 2026-08-21/22 fix
(`stage3_callable_dependency_named_glob_precedence_2026-08-21.md`) having been
deleted. Symbol counts in
`src/compiler/20.hir/hir_lowering/_Items/module_reexport_materialization.spl`:

| symbol | `4edef8fab8~1` | `origin/main` |
|---|---|---|
| `canonical_callable_dependency_candidate` | 3 | **0** |
| `selected_rank` (explicit>glob tier) | 7 | **0** |
| `hir_ambig_dep_trace` | 33 | **0** |

Independently reproduced by the parent session with
`git show <rev>:<path> | grep -c`.

## Audit of what is STILL missing (2026-08-27)

Comparing `4edef8fab8~1` against `origin/main` for every `src/` file the
snapshot reduced:

- **458 files still hold less content than before the snapshot**
- **32,530 lines still missing**
- **56 files are absent from the tree entirely; 54 of those are genuinely
  deleted, not moved** (verified by searching the whole tree for each basename —
  2 of the 56 were relocated and are NOT losses)

Regenerate this list exactly:

    git diff --numstat 4edef8fab8~1 4edef8fab8 -- 'src/**' | awk '$1<$2 {print $3}' |
    while read f; do
      pre=$(git show 4edef8fab8~1:$f 2>/dev/null | wc -l)
      hd=$(git show origin/main:$f 2>/dev/null | wc -l)
      [ "$pre" -gt 0 ] && [ "$hd" -lt "$pre" ] && printf '%d\t%d\t%d\t%s\n' $((pre-hd)) $pre $hd "$f"
    done | sort -rn

### Worst 25 by lines still missing

| path | before | at HEAD | missing |
|---|---|---|---|
| src/os/installer/image_builder.spl | 2103 | 798 | 1305 |
| src/os/apps/servers_user/http1_request_frame_owner.spl | 1174 | 0 | 1174 |
| src/runtime/runtime_native.c | 13839 | 12798 | 1041 |
| src/lib/nogc_async_mut/fs_driver/mount_table.spl | 1676 | 799 | 877 |
| src/compiler/20.hir/generated/hir_codec.spl | 6981 | 6232 | 749 |
| src/compiler_rust/compiler/src/native_build_sffi.rs | 735 | 0 | 735 |
| src/os/apps/sshd/ssh_session_channel.spl | 1450 | 773 | 677 |
| src/os/kernel/scheduler/server_data_launch_grant_registry.spl | 662 | 0 | 662 |
| src/compiler_rust/compiler/src/interpreter/node_exec.rs | 3627 | 3127 | 500 |
| src/os/kernel/scheduler/process_execution_observation.spl | 609 | 137 | 472 |
| src/os/apps/sshd/arm64_ssh_request_context_owner.spl | 445 | 0 | 445 |
| src/compiler/35.semantics/lint/cow_alias_hotpath.spl | 408 | 0 | 408 |
| src/compiler/20.hir/hir_lowering/_Items/module_reexport_materialization.spl | 1397 | 1003 | 394 |
| src/compiler/20.hir/hir_lowering/_Expressions/expression_support.spl | 804 | 414 | 390 |
| src/compiler_rust/compiler/src/interpreter/sampler.rs | 385 | 0 | 385 |
| src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl | 4866 | 4501 | 365 |
| src/lib/nogc_sync_mut/spec/in_development.spl | 363 | 0 | 363 |
| src/compiler/80.driver/driver_hir_pipeline_lowering.spl | 1319 | 994 | 325 |
| src/compiler_rust/common/src/engine_receipt.rs | 315 | 0 | 315 |
| src/lib/nogc_sync_mut/tag_query/dev_id.spl | 298 | 0 | 298 |
| src/os/apps/servers_user/main.spl | 556 | 270 | 286 |
| src/lib/nogc_sync_mut/fs_driver/nvfs_posix_driver.spl | 680 | 402 | 278 |
| src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl | 831 | 561 | 270 |
| src/lib/common/contracts/os/server_data_namespace_v1.spl | 268 | 0 | 268 |
| src/os/kernel/scheduler/scheduler_task_mgmt.spl | 628 | 364 | 264 |

### Sample of files deleted outright (54 total, verified absent tree-wide)

- `src/os/apps/servers_user/http1_request_frame_owner.spl`
- `src/compiler_rust/compiler/src/native_build_sffi.rs`
- `src/os/kernel/scheduler/server_data_launch_grant_registry.spl`
- `src/os/apps/sshd/arm64_ssh_request_context_owner.spl`
- `src/compiler/35.semantics/lint/cow_alias_hotpath.spl`
- `src/compiler_rust/compiler/src/interpreter/sampler.rs`
- `src/lib/nogc_sync_mut/spec/in_development.spl`
- `src/compiler_rust/common/src/engine_receipt.rs`
- `src/lib/nogc_sync_mut/tag_query/dev_id.spl`
- `src/lib/common/contracts/os/server_data_namespace_v1.spl`
- `src/os/services/vfs/server_data_virtio_probe.spl`
- `src/compiler/10.frontend/cache_dir_evict.spl`
- `src/os/kernel/arch/riscv64/fw_cfg_named_file_v1.spl`
- `src/os/port/init/compiler_filesystem_guest_workflow_v2.spl`
- `src/compiler_rust/compiler/tests/native_build_and_alias_symbols_registered.rs`
- `src/os/kernel/arch/arm64/fw_cfg_named_file.spl`
- `src/lib/common/contracts/os/server_data_media_v1.spl`
- `src/os/port/init/compiler_filesystem_metadata_v2.spl`
- `src/os/kernel/loader/executable_launch_arguments_v1.spl`
- `src/os/kernel/fw_cfg/x86_64_named_reader_v1.spl`

Deleted-file concentration by area: `src/os/kernel` 12, `src/compiler_rust/compiler` 12,
`src/os/apps` 3, `src/lib/nogc_sync_mut` 3.

Two deletions deserve specific attention:

- **`src/compiler/35.semantics/lint/cow_alias_hotpath.spl` (408 -> 0)** — the
  COW-alias LINT, sibling of `scripts/check/check-cow-alias-hotpath.shs`. The
  gate was widened on 2026-08-26 while its in-compiler counterpart was already
  deleted. Anyone reading the gate as full coverage is wrong.
- **`src/runtime/runtime_native.c` is 1,041 lines short** of its pre-snapshot
  state. It was edited on 2026-08-26 (a `_GNU_SOURCE` fix) on top of a
  clobbered base, so that file is a repaired-but-still-reverted generation.

## Why the existing guards did not stop it

Every pre-push guard is a structure check, and this commit is structurally
perfect: no conflict trees, no marker text, correct file count (it GREW), no
mass `rt_*` symbol removal, and it compiles. `check-no-revert-push.shs` needs an
exact blob match against ONE prior commit; a stale-forward snapshot is not an
exact revert of anything. The one control that would have caught it is the
manual rule in `.claude/rules/vcs.md`: *never whole-WC-commit files this session
did not change.*

## Repair status

- **20.hir callable dependency** — restored surgically in a lane (byte-identical
  to `4edef8fab8~1`), deliberately NOT by reverting the snapshot hunk, which
  would have undone the later constant-time `visited_depth` fix (`808f5cc2dd`,
  measured 9.57x). **Restore is content-verified but its effect on the 261/713
  wall is UNMEASURED** — the repro run died in parse at 40/124 and 43/124,
  recorded as UNKNOWN, not clean.
- **Nine post-snapshot commits** are already piecemeal repairs of this same
  clobber (one titled `...clobbered by 4edef8fab8e`). They were uncoordinated;
  no one held the whole list until this audit.
- **The other 457 files are unrepaired and unowned.**

## Do NOT "fix" this by reverting the snapshot

A wholesale revert would undo every genuine change that landed after it,
including the 9.57x re-export fix. Repair must be per-file, restoring from
`4edef8fab8~1` only where HEAD has no newer intentional change. The list above
is the work queue, not a patch.


## 2026-11-11 addendum (lane ne4, batch p3-ne4-20261111)

Re-measured the doc's own regeneration command verbatim on release/1.0.0
tip (fa6366ca8bf5, this worktree):

- **96 files / 20,852 lines** still hold less content than
  `4edef8fab8~1` — down from 458 files / 32,530 lines at filing. 362 of
  the 458 queued files are no longer below baseline.
- Of the 96, **29 are at zero lines** (file absent). Basename sweep of
  those 29: 23 still exist under the same basename elsewhere in `src/`
  (moved); 6 are basename-absent, and each sampled case is an intentional
  post-snapshot change, not clobber residue:
  - `40.mono/instantiation.spl`, `40.mono/verify/post_mono_verify.spl` —
    the whole `src/compiler/40.mono/` phase directory was removed in the
    post-snapshot monomorphization refactor (directory no longer exists;
    mono is absorbed into 50.mir).
  - `70.backend/mir_test_builder.spl` — renamed to
    `backend/mir_test_builder_full.spl` (re-export comments at
    `src/compiler/70.backend/__init__.spl:22-23` name the rename).
  - `70.backend/backend/vhdl/*.spl` (9 files), `wasm_backend.spl`,
    `wasm/wat_codegen.spl`, `c_backend_*`, `llvm_lib_*`, `cuda_*`,
    `lean_mir_translate.spl`, `vhdl_*.spl` — the VHDL/Wasm/C-family
    backends were relocated to `src/plugins/backend_vhdl/`,
    `src/plugins/backend_wasm/` etc. (verified: `vhdl_abi.spl` now at
    `src/plugins/backend_vhdl/vhdl/vhdl_abi.spl`).
  - `src/compiler_rust/compiler/tests/process_checked_symbols_registered.rs`,
    `src/compiler_rust/driver/tests/interpreter_module_global_writeback.rs`
    — compiler_rust seed tests; compiler_rust is bootstrap-only legacy
    (not audited further here; rustc out of lane scope).
  - `src/os/apps/sshd/ssh_exec_status_contract.spl` (8 lines pre) — no
    same-basename or `exec_status` reference in current `src/os/apps/sshd`;
    sshd was heavily refactored (`ssh_deferred_exec_owner.spl` etc.).
    Small; genuinely-lost-vs-absorbed not proven either way from the
    basename sweep alone.
- The 67 partial-shrink files sit in areas with heavy intentional
  post-snapshot churn (CLI dispatch table shrunk to a 25-line shim by the
  2026-11-06 registry reconciliation, driver cache, editor, sshd session,
  QEMU runner scenario catalogues), consistent with refactor skew rather
  than a single surviving reverted hunk; the doc's own caveat applies —
  below-baseline line count is not proof of clobber damage.

Verdict: the 2026-08-27 headline queue is STALE as stated (458 -> 96,
most sampled rows intentional). The clobber repair is substantially
advanced; no confirmed live reverted hunk was found in the sampled
residue. Full closure needs a per-file refactor-vs-loss disambiguation
over the 67 partial-shrink rows — a dedicated lane, not completed here.
The Stage-3 wall evidence from 2026-08-27 remains historical; the
20.hir callable-dependency restore predates this measurement.

## 2026-11-11 addendum (lane hunk-audit-20261111)

Sibling-of-clobber audit: same merged-and-then-dropped defect class as
the 68596e901bd1 office hunk lost by transplant merge 9e7e7a526edb
(PR #7597, restored by interp8 as 2866c3af35e5 / PR #8269). Mechanical
signature sweep over the 2026-08-01..2026-09-15 fix-commit window
(src/app, src/lib; 120 commits selected, 412 signature lines,
P0 = office/dashboard): 56 commits had absent signatures, of which

- **3 genuine drops restored** (specs 6/6 GREEN interpreted, on
  work/hunk-audit-20261111):
  - `20c824be328e` FLOOR/CEILING negative-significance inversion
    (math_bridge.spl) — restored as 3ee9789eed71
  - `574e897a4805` circular references silently wrong instead of #CIRC!
    (file_formats.spl) — restored as 41a5f079e0bd, 3-way merged with
    the tip's newer spill-spec phase
  - `282d89f85df7` dependency-order recalculation (file_formats.spl) —
    restored as b7bfdecb91ea
- 2 office Calc-access candidates (`f67242086ac7`, `c0c2ef518afe`)
  recorded BLOCKED-not-dropped: absent, but the tip carries a newer
  channel-based transport reworking the same files; restoring would
  regress it.
- All other candidates excluded with rationale: the 2026-09-21
  layout-renderer module split (symbols verified in successor files),
  http_client/fs.spl moves, simd_scan and storage_roots reworks whose
  fix intent survives in evolved form, SPIR-V blob regeneration, and
  meta restore/revert commits.

Full machine-readable report: `build/review/hunk-audit-20261111.sdn`
(gitignored, on disk in the lane worktree). The three restored hunks
were all from the same office-fix campaign as the known
68596e901bd1 instance — the transplant dropped that campaign nearly
wholesale, not as a one-off.

## Update 2026-11-29

- **Lane:** 2A (`tracking-clobbers`), audited on `release/1.0.0` (`3a5451c3463`).
- **Re-measured regeneration count (`4edef8fab8~1` vs `HEAD` across `src/**`):** **90 files / 20,864 lines** below baseline (down from 96 files / 20,852 lines on 2026-11-11, and 458 files / 32,530 lines on 2026-08-27).
- **Breakdown:** 29 of the 90 are absent at their original paths (post-snapshot refactors/moves such as `40.mono/` absorbed into `50.mir/` and `70.backend/` plugins moved to `src/plugins/`), and 61 are surviving files with fewer lines than `4edef8fab8~1` without a completed per-file refactor-vs-loss disambiguation.
- **Status:** `open` (partially repaired; final per-file audit over the 61 partial-shrink files remains open).

## Update 2026-11-30 — resolved-duplicate

- **Lane:** p3-w1. **Status:** `resolved-duplicate` of
  `stale_snapshot_clobber_4edef8fab8e_2026-08-26` — both records describe the same
  commit `4edef8fab8e` (single parent `993760b729f`); that record is canonical.
- This record's unique open residue — the **61 surviving `src/` files** still below
  their `4edef8fab8e~1` line count without a per-file refactor-vs-loss audit — is
  carried into the canonical record as an open item.
