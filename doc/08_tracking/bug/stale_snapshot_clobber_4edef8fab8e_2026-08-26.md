# Stale-snapshot clobber: `4edef8fab8e` ("feat: snapshot current development state")

Status: **PARTIALLY REPAIRED — NOT fully accounted for.**
Filed 2026-08-26. Audit + first repairs 2026-08-27.

## What happened

`4edef8fab8e` (single parent `993760b729f`, author `t`, 2026-08-26 01:21 UTC)
landed a whole-tree snapshot captured from a **stale** working copy. It rewound
files that other sessions had already moved forward, and deleted files that code
still in the tree continues to reference.

## Corrected scale — the original ticket numbers were wrong

The first write-up said "624 files, -45k lines, 2 spec files truncated". Measured
directly from git, the real shape is roughly **18x larger**:

| measure | ticket claimed | actually measured |
|---|---|---|
| files touched | 624 | **11,225** |
| lines added | — | 1,275,284 |
| lines deleted | 45,000 | **860,823** |
| files fully deleted | — | **544** |
| files with net line loss | — | **6,505** |
| spec files truncated to 1 byte | 2 | **7** |
| tree file count | — | 120,170 -> 119,850 (-320) |

Anyone re-deriving these: the columns of `git diff --numstat` are
`added <TAB> deleted <TAB> path`. Summing `$2`/`$3` instead of `$1`/`$2` yields
the nonsense "+860823 / -0" and will send you down the wrong path.

## Current damage in `origin/main` (baseline `2b35049f8d7`)

Two disjoint populations. Both were measured by blob-id comparison, not by
reading diffs:

1. **Still absent** — deleted by the clobber and never restored: **523** of the
   544 (9 restored by earlier sessions and 12 restored in Batch 3 below).
   `doc` 307, `test` 155, `src` 50, `scripts` 9, `.spipe` 1, `examples` 1.
2. **Still rewound** — file still present but today's blob is byte-identical to
   the clobber's blob and differs from the pre-clobber blob, i.e. nothing
   forward ever touched it and it still carries the rewound content: **5,801**
   paths. `test` 5,173, `src` 324, `doc` 268, `scripts` 17, `.claude` 7,
   `examples` 4, `.codex` 2, `tools` 1, `.spipe` 1, `README.md` 1.
   Net lines lost in `src/` alone: **14,838**.

Of the 324 rewound `src/` files, **129 are strict supersets** (the clobber
deleted lines and added none, so restoring the pre-clobber blob is purely
additive and safe) and **195 are not** — those need a real hand-merge, because
origin/main carries lines the pre-clobber version never had. Re-running the same
superset test across the 195 found only **1** extra safe file, so **194 files
genuinely require hand-merge**.

## What was repaired

### Batch 1 — 7 truncated unit specs (landed)
Truncated from ~3 KB to 1 byte. Pre-clobber blob verified byte-identical to
`26de1a115c3`, so no generation ambiguity. All 7 pass: 42 assertions, 0 failures.

```
test/unit/compiler/frontend/lexer_types_spec.spl
test/unit/compiler/frontend/ast_types_spec.spl
test/unit/compiler/common/{config,error_types,effects,di,gc_config}_spec.spl
```

### Batch 2 — 105 pure-rewind `src/` files (landed)
The 129 strict-superset files minus 24 held back as entangled (below). +879 lines.

Verified:
- `cargo check --release --bin simple` — clean.
- `sh scripts/check/check-c-runtime-compiles-push.shs` —
  `PASS — 118 file(s) compiled, 0 errors`.
- The 7 Batch-1 specs — all `rc=0`, 6/6 assertions each.
- `bin/simple test test/unit/compiler` — **does NOT reach a verdict**, with or
  without this change. It aborts at `exit=1` with
  `error: semantic: variable mcdc_dynamic_probe_controller_load_builtin_current_owner not found`
  and never prints a `Results:` line. Confirmed **pre-existing on clean
  `origin/main`** by re-running it against a stashed tree: byte-identical
  failure and exit code. So this batch introduces no new failure there, but the
  suite is *not* evidence of a pass — it is a pre-existing red that should be
  filed separately. An earlier draft of this record claimed "no new failures"
  on the strength of a `grep` that matched zero lines; that was a vacuous check
  and has been corrected.

On the PR's `-67` deleted lines: none of it comes from the 105 restored `src/`
files. Checked per file with
`git diff origin/main -- <f> | grep '^-' | grep -v '^---'` across all 105 — the
result is **zero deleted lines in every one of them**. The restores are strictly
additive, as the superset test predicted. The `-67` is accounted for by the 7
truncated specs (whose 1-byte content is replaced) and by this record itself
being rewritten.

### Batch 3 — 5 dangling-export sources, 1 transitive source, and 6 specs

After rebasing this PR onto `origin/main` at `eccb04c8018e`, a complete audit
of the 112 Batch-1/Batch-2 paths found five restored public facades that named
modules still deleted by the clobber. Each missing source has an exact blob in
the immediate pre-clobber parent `993760b729f`. The restored scheduler registry
then exposed one transitive import of the still-deleted `server_launch_grants`.
All six sources were restored byte-for-byte, together with every matching spec
that was still absent:

```
src/compiler/00.common/dependency/member_visibility.spl
src/compiler/35.semantics/lint/cow_alias_hotpath.spl
src/compiler/70.backend/backend/common/mir_inst_variant_name.spl
src/compiler/90.tools/lint/_LintMain/nonexistent_type_lints.spl
src/os/kernel/loader/server_launch_grants.spl
src/os/kernel/scheduler/server_data_launch_grant_registry.spl
test/01_unit/compiler/dependency/member_visibility_spec.spl
test/01_unit/compiler/hir/member_visibility_enforcement_spec.spl
test/01_unit/compiler/lint/cow_alias_hotpath_product_fixes_spec.spl
test/01_unit/compiler/lint/cow_alias_hotpath_spec.spl
test/01_unit/compiler/lint_nonexistent_type_rules_spec.spl
test/01_unit/os/kernel/loader/server_launch_grants_spec.spl
```

The scheduler registry's matching spec was already present on `origin/main`
and byte-identical to the pre-clobber blob. No dedicated MIR variant-name spec
existed in the pre-clobber tree, so none was invented. The resolver-backed
dangling-import gate resolved the facade/source pairs and the transitive loader
dependency with zero dangling edges (12 files checked; one timed out and
remains explicitly unverified).
Executable compiler/spec verification remains blocked by the available
self-hosted binaries: the current artifact is a forbidden Rust seed, the older
pure-Simple artifact crashes with exit 139 on the compiler tree and all seven
focused specs, and the newer stage artifact does not implement `check`.

### Batch 4 — spawn recipe semantic cluster

After a conflict-free rebase onto `origin/main` at `15fef1d8e406`, the
production recipe owner and its coupled evidence were restored exactly from
the immediate pre-clobber parent:

```
7424484f1bfd  src/os/kernel/loader/spawn_recipes.spl
ce517332c301  test/01_unit/os/kernel/loader/spawn_seal_readiness_spec.spl
3bdfac8cb91a  src/os/kernel/loader/arm64_authenticated_media_fixture.spl
b670ce4695dd  src/os/kernel/loader/riscv64_authenticated_media_fixture.spl
ae118465e0b6  src/os/kernel/loader/x86_64_authenticated_media_fixture.spl
```

This restores the authenticated-server and SSH recipes,
`spawn_recipe_launch_contract_valid`, and the six Clang compile/link/execute
recipe constants used by production and specs. The matching
`clang_spawn_recipes_spec.spl` already had its pre-clobber blob and was not
rewritten. All imported named symbols were present in their current owners.
The resolver-backed closure included 18 production consumers, specs, and import
owners and reported zero module or symbol dangling edges; one file timed out and
remains explicitly unverified. This was verify/fix cycle 3, so the closure was
not rerun and no further cluster expansion was attempted.

## Entanglement found — restores are NOT independent

Restoring a rewound file frequently drags in a *still-absent* companion. This is
positive evidence the deletions were clobbers, not deliberate removals. Three
clusters were isolated and **deferred**:

- **Rust seed (18 files).** Restoring `common/src/lib.rs` gives
  `E0583: file not found for module engine_receipt` — `engine_receipt.rs` is in
  the still-absent set. Restoring that too then yields 7 more errors:
  `E0432 unresolved import simple_runtime::value::rt_heap_ref_wellformed` and
  `E0425` for `perf_counters::{STEAL_OK, STEAL_MISSING, STEAL_MISMATCH,
  STEAL_INNER_SHARED, STEAL_OUTER_SHARED}`. Those definitions live in
  hand-merge-only files. The Rust half cannot be restored piecemeal.
- **test_runner (5 files + `src/lib/nogc_sync_mut/spec/in_development.spl`).**
  `test_runner_args.spl` / `test_runner_single.spl` set `TestOptions.whole`, but
  the `whole` field — along with `TestOmissionStatus`, `TestOmissionEvidence`,
  `BlockedScenario`, `UnsupportedScenario` — was stripped from
  `test_runner_types.spl`, which is a hand-merge file. Restoring the cluster
  without it breaks every spec with
  `Cannot infer field type: struct 'TestOptions' field 'whole'`.
  Separately, `test_runner/__init__.spl` needs `spec/in_development.spl`
  (still absent) or every spec dies with
  `Module "std.spec" does not export 'in_development'`.
- **`src/runtime/test/rt_transient_heap_scope_selfcheck.c`.** Calls
  `rt_transient_scope_promoted_nodes`, still undeclared; restoring it turns the
  C runtime gate RED.

## NOT part of this incident

20 zero-byte `.spl` files in the tree (`src/compiler/99.loader/*`,
`src/compiler/test_pkg/mod.spl`, `src/app/debug/remote/types.spl`, the
`python_inspired_sample/` fixtures) were **already 0 bytes before the clobber**
— verified at both `4edef8fab8e~1` and `26de1a115c3`. They are pre-existing
placeholders. Do not "restore" them.

## Still open

- **523 still-absent files** — `engine_receipt.rs` and
  `spec/in_development.spl` were examined individually; both proved to be **real
  clobbers**, each surfaced by a build/test break rather than by inspection. The
  12 Batch-3 paths are also confirmed clobber deletions because their surviving
  public facades or transitive imports still require them. The other 521 are
  unclassified.

  **No deletion in this incident has been confirmed deliberate.** The
  deliberate-vs-clobber split the original ticket asked for therefore stands at:
  544 deleted, 21 restored, 14 proven clobbers, **0 confirmed deliberate**, 521
  unclassified. Every piece of evidence gathered so far points the same way —
  that this was an undifferentiated stale snapshot, not a set of intentional
  removals — but that is an inference from the examined paths, not a
  finding. Do not record a deliberate count without per-path evidence. The `doc` (307) and `test` (161) majorities are
  probably bulk-restorable, but were not attempted.
- **5,801 still-rewound files**, of which **194 `src/` files need hand-merge**
  and 5,173 are under `test/` (largely sspec wave-6 oracle work — `26de1a115c3`
  is "wave-6 real oracles batch 11", so the clobber may have rewound a large
  regenerated corpus; unverified).
- The three entangled clusters above.

Nothing here should be read as "the clobber is contained". Roughly **6,324
affected paths remain** in the recorded baseline, against 129 repaired by this
PR.

## Method to continue

```sh
git worktree add --detach /path/wt origin/main
# still absent:
comm -23 <(git diff --diff-filter=D --name-only 4edef8fab8e~1 4edef8fab8e|sort) \
         <(git ls-tree -r --name-only origin/main|sort)
# still rewound: main blob == clobber blob != pre-clobber blob
# safe to restore iff pre-clobber is a strict superset:
diff <(sort now) <(sort pre) | grep -c '^<'   # 0 => additive-only restore
```

Verify every batch before landing: `cargo check --release --bin simple`,
`sh scripts/check/check-c-runtime-compiles-push.shs`, and
`bin/simple test test/unit/compiler`. Restores are entangled — expect a batch to
surface a missing companion rather than to apply cleanly.


---

## Lane disposition 2026-11-13 (p3-misc-b)

partially repaired per in-file status; remainder needs the restoration lane with compiler/spec verification authority (seed cannot reach a verdict).

## Update 2026-11-29

- **Lane:** 2A (`tracking-clobbers`), audited on `release/1.0.0` (`3a5451c3463`).
- **Still-absent paths (`4edef8fab8e~1` -> `4edef8fab8e` deletions still absent at `HEAD`):** **289** total (down from 523): `182 doc`, `94 test`, `8 scripts`, `3 src`, `1 .spipe`, `1 examples`. The 3 absent `src/` files are `src/compiler_rust/compiler/tests/process_checked_symbols_registered.rs`, `src/compiler_rust/driver/tests/interpreter_module_global_writeback.rs`, and `src/os/apps/sshd/ssh_exec_status_contract.spl`.
- **Still-rewound blobs (`HEAD == 4edef8fab8e != 4edef8fab8e~1`):** **360** total (down from 5,801), only **10** in `src/` (down from 324): `renderdoc_vulkan_widget_capture.spl`, `parallel.rs`, `interpreter_async_tests.rs`, `codec.spl`, `bm25.spl`, `inverted_index.spl`, `device_backend.spl`, `web_profile.spl`, `gpu_offload.spl`, `process_stdout_capture.spl`.
- **Entangled items:** `src/compiler_rust/common/src/engine_receipt.rs`, `src/lib/nogc_sync_mut/spec/in_development.spl`, and `src/runtime/test/rt_transient_heap_scope_selfcheck.c` are now present at `HEAD`.
- **Status:** `open` (greatly reduced; remaining 10 still-rewound `src/` files and 289 absent paths still lack per-path closure audit).

## Update 2026-11-30 (lane p3-w1, release/1.0.0 `3c31accdba0`)

Census by `git ls-tree -r` joins (tip blob == `4edef8fab8e` blob != `4edef8fab8e~1` blob):
**359 still-rewound paths, 10 in `src/`**. Per `src/` file, also checked whether the
clobber blob ever appeared earlier in the path's history (true rewind) or is novel
(snapshot-authored forward content):

| file | verdict |
|---|---|
| `src/os/kernel/arch/riscv64/process_stdout_capture.spl` | **REWIND, restored.** Clobber blob == `711c590347f`, a stale standalone duplicate; undid `fa946add2ba` (move capture to scheduler owner). Restored byte-identical (compat re-export shim). The clobber also deleted `test/01_unit/os/kernel/scheduler/process_stdout_capture_spec.spl` — restored, 5/5 pass. Stale `arch/riscv64/process_stdout_capture_spec.spl` (re-added by transplant `88aac2ffe28`, tests the superseded API; its 4 scenarios are all in the scheduler spec) removed, with its 3 private-import + 1 raw-sffi baseline rows. |
| `src/compiler_rust/compiler/src/parallel.rs` | **REWIND, restored in a HELD `seed:` commit** (clobber blob == `ae55a746719`; dropped `read_trace::rts` from `2fc656b8a97`). cargo-unverified. |
| `src/compiler_rust/driver/tests/interpreter_async_tests.rs` | **Restored in the same HELD `seed:` commit**: tip asserted `await <non-future>` errors, but `interpreter/expr.rs` `Expr::Await` passes non-futures through. cargo-unverified. |
| `renderdoc_vulkan_widget_capture.spl`, `encoding/codec.spl`, `fts/bm25.spl`, `fts/inverted_index.spl`, `web_db_offload/device_backend.spl`, `web_db_offload/web_profile.spl`, `web_framework/gpu_offload.spl` | **FORWARD, not rewinds** — clobber blob novel in history; diffs add working code (`text_from_codepoints`, `bm25_score_default`, `GpuWdbDeviceReceipt` all resolve). Keep. |

Remaining (not bulk-restored), classified by the clobber's own numstat:
- 349 non-`src` still-rewound: 2 doc forward, 8 doc pure-deletion, 24 doc + 1 examples + 4 scripts + 310 test mixed.
- 289 still-absent deletions (182 doc, 94 test, 8 scripts, 3 src, 1 .spipe, 1 examples) — unchanged.
- Absorbed from duplicate `clobber_4edef8fab8_458_files_unrepaired_2026-08-27`: 61
  partial-shrink `src/` files need per-file refactor-vs-loss audit (figure carried
  from the 2026-11-29 measurement at `3a5451c3463`, not re-measured here).

Small remaining sets by path:
- still-rewound `scripts/` + `examples/` (all mixed): `scripts/audit/rt-process-contract.shs`,
  `scripts/check/check-mci-v2-rendering.shs`, `scripts/check/check-metal-provider-dynload-registry.shs`,
  `scripts/check/check-qemu-virtio-gpu-gl-capability.shs`,
  `examples/09_embedded/simple_os/arch/riscv64/simple_tool_probe_entry.spl`.
- still-rewound doc pure-deletions (8): `doc/00_llm_process/feature_expert/{flight_assurance,mission_critical_infra_hardening_v2,startup_launch}/skill.md`,
  `doc/00_llm_process/layer_expert/llvm_toolchain_port/skill.md`, `doc/04_architecture/simpleos_filesystem_toolchain_servers.md`,
  `doc/06_spec/03_system/feature/features/sdoctest/sdoctest_spec.md`,
  `doc/08_tracking/bug/check_no_direct_rt_counts_extern_declarations_as_call_sites_2026-08-18.md`,
  `doc/10_metrics/startup/cross_language_startup_benchmark_2026-08-18.md`.
- still-absent non-doc/test (14): `.spipe/stage2-native-metadata-sharing/state.md`,
  `examples/09_embedded/simple_os/arch/aarch64/mcp_entry.spl`,
  `scripts/audit/{cas-store-runtime-owner-contract,editor-dap-process-sffi-contract,editor-lsp-process-sffi-contract,process-piped-concurrency-contract,torch-dynamic-call-authority}.shs`,
  `scripts/bench/process_registry_lock_microbench.rs`, `scripts/os/generate_simpleos_server_tls_material.shs`,
  `scripts/os/lib/simpleos_server_credentials.shs`,
  `src/compiler_rust/compiler/tests/process_checked_symbols_registered.rs`,
  `src/compiler_rust/driver/tests/interpreter_module_global_writeback.rs`,
  `src/os/apps/sshd/ssh_exec_status_contract.spl`.

Recipe (one spawn each; no per-file loops):

```sh
cv(){ awk -F'\t' '{split($1,a," "); print $2"\t"a[3]}' | sort; }
git ls-tree -r 4edef8fab8e~1 | cv > pre; git ls-tree -r 4edef8fab8e | cv > clo; git ls-tree -r HEAD | cv > head
join -t"$(printf '\t')" clo head | awk -F'\t' '$2==$3{print $1"\t"$2}' > same
join -t"$(printf '\t')" same pre | awk -F'\t' '$2!=$3{print $1}' > rewound     # still-rewound
git diff --diff-filter=D --name-only 4edef8fab8e~1 4edef8fab8e | sort > del
cut -f1 head | comm -13 - del > absent                                        # still-absent
```

Status: `open`.

**Update 2026-11-30 (p3-v3):** `src/os/kernel/arch/riscv64/process_stdout_capture.spl`, the
compat re-export shim restored above, has since been **deliberately deleted** as a forward
change: nothing in `src/`, `examples/`, `test/` or `scripts/` imports it, and the owner is
`os.kernel.scheduler.process_stdout_capture`. Its absence is not a rewind; do not restore it.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Verified `test/01_unit/os/kernel/scheduler/process_stdout_capture_spec.spl`: `5/5 PASS` (`--mode=interpreter`).
- Remaining 289 absent paths, non-src rewound paths, held Rust seed `parallel.rs`/`interpreter_async_tests.rs`, and 61 partial-shrink `src/` files remain `open`.

## 2026-12-16 — Wave 9 Lane Z3 audit & non-frozen restoration (`release/1.0.0` `defe1fb7629c`)

### Post-restoration measured census (`4edef8fab8e~1` / `4edef8fab8e` / `HEAD` + restored files)

- **Still-absent paths:** **290** (down from 291 after restoring `scripts/os/generate_simpleos_server_tls_material.shs`): `182 doc`, `93 test`, `7 scripts`, `6 src`, `1 examples`, `1 .spipe`.
- **Still-rewound blobs (`HEAD == 4edef8fab8e != 4edef8fab8e~1`):** **260** (down from 359): `220 test`, `32 doc`, `6 src` (all 6 forward-evolved per 2026-11-30), `1 scripts`, `1 examples`.
- **Partial-shrink `src/` files (`4edef8fab8e` shrank lines & working tree < `4edef8fab8e~1`):** **40** non-frozen files audited (down from 61).

### Per-path disposition

1. **Absent `scripts/` (8 -> 7 remaining):**
   - `scripts/os/generate_simpleos_server_tls_material.shs` — **RESTORED** byte-identical from `4edef8fab8e~1`; actively called by `scripts/check/check-simpleos-arm64-servers-qemu.shs` and `scripts/check/rebuild-sosix-qemu-media.shs`.
   - `scripts/os/lib/simpleos_server_credentials.shs` — **superseded** (`make_os_disk.shs` / `make_os_disk.c` no longer source it or stage `SRVDB.CRT`/`PK8`/`MAN`; 0 callers).
   - `scripts/audit/cas-store-runtime-owner-contract.shs`, `editor-dap-process-sffi-contract.shs`, `editor-lsp-process-sffi-contract.shs`, `process-piped-concurrency-contract.shs`, `torch-dynamic-call-authority.shs` — **superseded / unwired** (targets refactored/removed: `cas_store.spl` local externs, `_checked`/`_result` process wrappers removed, `runtime_process.c` and `dyn_sffi_ops.spl` absent; restoring into `scripts/audit/` without CI/hook wiring would violate `check-guard-wiring.shs`).
   - `scripts/bench/process_registry_lock_microbench.rs` — **superseded** (unreferenced Rust microbench).
2. **Mixed-rewound `scripts/` (4 in 2026-11-30 -> 1 in `HEAD`):**
   - `scripts/check/check-mci-v2-rendering.shs`, `check-metal-provider-dynload-registry.shs`, `check-qemu-virtio-gpu-gl-capability.shs` — **forward-replaced** (no longer rewound at `HEAD`).
   - `scripts/audit/rt-process-contract.shs` — **superseded / forward-replaced** (`process_ops.spl` refactored from 14 to 6 `_process_.*_raw` wrappers; fails on `HEAD` under both `4edef8fab8e~1` and `4edef8fab8e`; baselined in `guard_wiring_unwired_baseline.txt`).
3. **Absent `src/` (6 at `HEAD`):**
   - `src/compiler_rust/compiler/tests/process_checked_symbols_registered.rs` — **superseded / out-of-scope (`src/compiler_rust`)** (bootstrap seed; `_checked` symbols removed).
   - `src/compiler_rust/driver/tests/interpreter_module_global_writeback.rs` — **out-of-scope (`src/compiler_rust`)** (bootstrap seed).
   - `src/os/apps/sshd/ssh_exec_status_contract.spl` — **frozen (`phase1_frozen simple-os`, `src/os`)** (untouched per frozen boundary; `sshd` refactored).
   - `src/lib/nogc_sync_mut/tag_query/{__init__.spl,dev_id.spl,tag_index.spl}` — **intentionally-relocated** (moved in `e4ab3dd9c47e` to `src/app/tag_query/nogc_sync_mut/`).
4. **Non-frozen `src/` partial-shrink (40 files) + optimizer CLI restoration:**
   - `src/app/optimize/analyze.spl` + `src/app/optimize/main.spl` (with pure leaf `src/app/optimize/optimize_args.spl` and `rc.71` digit fix in `src/app/cli/collection_planner_options.spl`) — **RESTORED / HAND-MERGED**: `4edef8fab8e` clobbered the `optimizer_cli_warning_flood_2026-06-27` concise per-pass reporting (`_opp_label`, `_labels_contain`, `_count_label`, `_report_opportunities`) and `--verbose` CLI flag (later `collection_plan` additions grew `main.spl` past `4edef8fab8e~1`, hiding it from line-shrink counts). Hand-merged with `HEAD` `collection_plan` / `typed_collection` flags, kept `optimize_args.spl` and `analyze.spl` free of `compiler.driver.*` imports, preserved `main.spl` re-exports, and fixed `rc.71` Pattern-B `.merge` on `total_weight` in `analyze.spl`.
   - Remaining 39 partial-shrink `src/` files — **intentional-refactor / relocated** (verified by symbol cross-reference and diff inspection: driver/hir/backend/blocks/editor splits, `HirExprKind.Assign` removal in `hir_definitions.spl` explaining `safety_checker.spl`, `CheckBackendImpl` retirement in `driver_helpers.spl`, `DbFsDriver` owner in `nvfs_posix_driver.spl`, `std.io_runtime` migrations in `file_stamp.spl`/`admission.spl`, and `in_development.spl` 5-arg `classify_in_development` update).

### Verification & mutation evidence

- `test/01_unit/app/tooling/optimize_args_spec.spl`: `6/6` `it` blocks PASS via Stage-4 `simple.exe run ... --mode=interpreter`.
- `test/01_unit/scripts/clobber_4edef_restored_test.shs`: `PASS` (exit 0; verifies Ed25519 DER cert/PKCS#8 key generation and invalid-arg rejection).
- 3 red/green production mutations passed/caught: `-algorithm RSA` in `generate_simpleos_server_tls_material.shs`, `verbose: false` in `optimize_args.spl`, and `if true:` in `analyze.spl` (`format_opportunity_lines`).
- **Status:** `open` (`182 doc`, `93 test`, `1 .spipe`, frozen `examples/09_embedded/simple_os`, `32 doc` rewound, and `src/compiler_rust` seed items remain outside this non-frozen lane).

## W15-RISCV Verification (2026-12-27, linux_aarch64_thor, `d79c435f3f6`)

- `test/01_unit/scripts/clobber_4edef_restored_test.shs`: `PASS` (`RC=0`).
- Disposition: remains `open` (multi-area corpus residue outside W15-RISCV scope).
