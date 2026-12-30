# Specs assert against product files that do not exist — negative legs pass vacuously (2026-08-10)

Status: **RED / OPEN**. 126 specs hold 192 references to absent paths at
`ebeee3bec33` (2026-12-22); the bug DB row has the current breakdown. As first
measured, 835 specs referenced 949 distinct product paths that were
absent from the committed tree. Two rename clusters are fixed (see Fixed
below); the remaining ~849 paths are DELETED or NEVER-EXISTED and their specs
are deliberately left RED.

## The shape

A spec reads a product path that is missing. The read returns empty content.
A **negative** leg then passes against that emptiness:

```
val src = read_file("src/compiler/80.driver/driver/incremental.spl")   # gone
expect(src.contains("legacy_cache_key")).to_equal(false)               # VACUOUS PASS
```

This **overturns a rule that several prior streams and their briefs treated as
sound**: "negative / absence assertions cannot be vacuous." They can. Absence
assertions are vacuous exactly when the subject they assert absence *in* is
itself absent. The prior exclusion was wrong and any vacuity census that
carried it under-counted.

Positive legs (`to_contain`, `to_equal(true)`) fail loudly on a missing file,
which is why this shape hid: it only ever manifests on the negative leg, and a
green negative leg looks like a satisfied invariant.

## Detection

`scripts/check/check-spec-missing-path-vacuity.shs` — fail-closed, three
controls in a fatal `--selftest` that runs before every scan (planted missing
path MUST be flagged; an existing path MUST NOT be; a path appearing only in
the spec's own comment MUST NOT be harvested). Verdict line last on stdout;
zero specs examined is `ERROR` exit 2, never a pass. Mutation proof: disabling
path extraction turns the selftest into `ERROR -- nothing was checked` exit 2.

Whole-corpus run: `FAIL -- 19614 specs checked, 2305 missing-path references`.

Full census: `doc/08_tracking/test/spec_missing_path_census_2026-08-10.tsv`
(`<spec>\t<missing path>`, 2004 rows after excluding `bin/release/**` build
outputs).

## Classification

- **RENAMED** — the file moved; the reference is stale. Tractable, fixed below.
- **DELETED** — the capability is gone. The spec asserts about something that
  no longer exists. Left RED: whether the spec or the product is wrong is a
  per-site product decision, not a mechanical edit.
- **NEVER EXISTED** — the spec was written against an **imagined harness**.

### RETRACTION (2026-08-10, Q33): `git log` is NOT a NEVER-EXISTED oracle here

**This repo is a SHALLOW clone.** `.git/shallow` holds 5 grafts; the whole
reachable history is **1876 commits with a floor of 2026-06-30** — roughly six
weeks. An empty `git log <path>` therefore means *"not touched in the last six
weeks"*, **not** *"never existed"*. Every NEVER-EXISTED claim made on empty-`git
log` evidence is unproven.

Concretely **disproved**: `scripts/qemu_rv64_http_test.shs` and
`scripts/qemu_rv32_http_test.shs` were recorded above as NEVER EXISTED. They are
**RENAMED** — they live at `scripts/qemu/qemu_rv{64,32}_http_test.shs` in the
committed tree today. Fixed in `simpleos_riscv_network_gate_spec.spl`.

The workable method is **structural, not historical**: resolve each missing path
against the *current* committed tree (`git ls-tree -r`) by basename and by
prefix-substitution rules, and accept only resolutions whose target is confirmed
present. Do NOT attempt a whole-history harvest (the predecessor's `git log
--all --name-only` exceeded 6.8 GB before abort; ENOSPC has wiped `main` twice
on this host), and do not trust a scoped `git log` either — it is shallow.

### Q33 classification of the 1026 absent paths (fresh scan of origin blobs)

| class | count | method |
|---|---|---|
| RENAMED-CONFIRMED | 43 | target present in committed tree via prefix-substitution family; rewritten |
| RENAMED-CANDIDATE-UNVERIFIED | 72 | exactly one basename match in the tree, but the implied prefix substitution is not a coherent rename family (e.g. `src/` => `test/fixtures/doctest/`); left RED, not guessed |
| UNRESOLVED (DELETED **or** NEVER-EXISTED) | 911 | no basename match anywhere in the committed tree. Shallow history cannot separate the two. Left RED. |

Full table: `doc/08_tracking/test/spec_missing_path_classification_2026-08-10.tsv`.

Note the census file `spec_missing_path_census_2026-08-10.tsv` is now **stale**:
it still lists the `doc/06_spec/test/**` family, which the predecessor's own fix
already eliminated (0 live references remain). It also contains extraction
artifacts (`config/1`, `config/2`, a path with a literal `\n`, prose fragments
such as ``examples/ide/**` contains sample integrations only``). Re-derive before
relying on it.

## Fixed

- `doc/06_spec/test/**` -> `doc/06_spec/**` (the `test/` segment was dropped
  from the generated manual tree). 25/25 references resolve. 3 specs.
- `examples/simple_os/**` -> `examples/09_embedded/simple_os/**` and
  `examples/ide/**` -> `examples/10_tooling/ide/**`. 108 references, 35 files
  including duplicate-tree twins. Only references whose renamed target was
  confirmed present were rewritten; non-resolving ones were left RED rather
  than guessed.

## Left RED (not weakened)

Everything else in the census, including:

- `native_build_cache_plumbing_spec.spl` — the whole
  `src/compiler/80.driver/driver/` directory is gone (DELETED).
- `simpleos_riscv_network_gate_spec.spl` — `scripts/qemu_rv{64,32}_http_test.shs`
  NEVER EXISTED.
- `.spipe_wrapped_entry_qemu_runner_spec.spl`,
  `scripts/check-heavy-work-preflight.shs`.

No spec was weakened, skipped, or softened.

## Fixed by Q33 (2026-08-10)

Rewrites applied **only in file-read position** (`read_text(`, `read_file(`,
`rt_file_read_text(`, `rt_file_exists(`, `file_exists(`) — deliberately **not**
in `to_contain("...")` content-substring position, where the argument asserts
what a product file's *text* says and repointing it would be a product decision,
not a path repair. 18 spec files, 57 lines, both legs of every duplicate
test-tree pair.

- `scripts/<f>` -> `scripts/{check,os,qemu,rtl}/<f>` — 13 paths. Includes the
  retracted qemu pair above. 14 spec files.
- `doc/07_guide/{editor_tui,ide_llm_integration_guide}.md` -> `doc/07_guide/app/`
  and `doc/07_guide/hardware/kv260_rv64gc_fpga_boot.md` ->
  `doc/07_guide/hardware/fpga/`. 4 spec files.

Duplicate-tree note: 7 twins were checked and genuinely diverge — the `01_unit`
leg of the `qemu_runner*` / `vfs_boot_nvme_lease` / `check_riscv_rtl_linux_smoke`
specs does not reference these scripts at all, so a one-leg edit is correct
there and was verified rather than assumed.

## Wholly-obsolete-spec candidates — FLAGGED, NOT DELETED

**202 spec files have >= 2 product-path references and EVERY one is absent.**
These are candidates for being obsolete outright rather than mis-pointed: the
subject they test may no longer exist. Deleting a spec requires owner approval,
so none was touched. List:
`doc/08_tracking/test/spec_wholly_obsolete_candidates_2026-08-10.tsv`.

Heaviest: `test_daemon_session_scheduler_spec.spl` (22/22 refs absent, both
legs), `lint_cache_spec.spl` (18/18), `test_daemon_concurrent_spec.spl` (16/16),
`llm_process_gen_spec.spl` (13/13), `test_daemon_execution_session_spec.spl`
(13/13), `sspec_maintain/rule_coverage_spec.spl` (13/13). The `test_daemon`
cluster in particular reads like a harness that was replaced wholesale.

## Follow-up

1. ~~Label the remaining paths via scoped per-path `git log`~~ — **retracted**,
   the clone is shallow. Structural resolution against the committed tree is the
   only sound method; see the classification table above.
2. Re-run any prior vacuity census that excluded negative/absence assertions —
   its exclusion is disproved. Specifically:
   `scripts/check/census-spec-vacuity.spl` (owned by another stream — do not
   race it), `doc/08_tracking/test/expect_vacuity_gate_full_corpus_census.md`,
   `doc/08_tracking/bug/comment_cheat_spec_census_2026-08-09.md`, and
   `doc/08_tracking/test/spec_vacuity_families_3_4_gate_gap_2026-08-10.md`.
   Expected correction is **upward in every case**: each excluded
   `to_equal(false)` / negated `to_contain` leg whose subject is a missing file
   is a vacuous pass that was scored as a real one. 2242 missing-path references
   across 747 specs bound the size of the miss.
3. Wire `check-spec-missing-path-vacuity.shs` into the gate once the backlog is
   burned down; it FAILs the whole corpus today.
4. Triage the 202 wholly-obsolete candidates: delete-vs-repair is a per-spec
   owner decision.

## Q34 (2026-08-10): 9 of 72 RENAMED-CANDIDATE-UNVERIFIED confirmed and fixed

Manually reviewed all 72 RENAMED-CANDIDATE-UNVERIFIED rows (prefix
substitution alone is not sufficient evidence of a rename family, so each
was checked individually: target existence, usage site, and whether the
literal sits in file-read position). Result:

- **9 confirmed and fixed** (target present in tree, literal in file-read
  position -- `read_file`/`read_text`/`rt_file_read_text`/`file_read`, or a
  path-returning fn feeding `rt_file_exists`): `doc/03_plan/agent_tasks/
  pure_simple_vhdl_riscv_gap_spawn_plan.md`, `doc/03_plan/
  chrome_modern_web_platform_compat_plan.md`, `doc/03_plan/sys_test/
  wpt_subset_migration.md`, `doc/04_architecture/mdsoc_architecture_tobe.md`,
  `doc/04_architecture/simpleos_multiarch_hal.md`, `doc/04_architecture/
  vhdl_support_matrix.md`, `doc/05_design/tensor_dimensions_design.md`,
  `doc/05_design/vscode_rich_editor_tui.md`, `doc/plans/
  riscv_rtl_simpleos_boot.md`. 18 spec files touched (both legs of every
  duplicate-tree pair: `test/system`+`test/03_system`,
  `test/unit`+`test/01_unit`, `test/integration`+`test/02_integration`).
  Two twins (`tensor_dimensions_spec.spl`, `http_baremetal_spec.spl`) had one
  leg already fixed upstream by another stream; confirmed by direct diff
  before editing only the stale leg.
- **1 rejected as file-read**: `doc/08_tracking/test/test_db.sdn` ->
  `examples/10_tooling/obsidian-search/data/db/test_db.sdn` is a real basename
  match but never read anywhere in the referring spec -- left RED, not
  guessed.
- **4 skipped, deliberately not fixed**: `doc/01_research/
  mcp_command_and_response_gap_analysis_2026-02-24.md`, `doc/02_requirements/
  feature/app/mcp_protocol_compliance.md`, `doc/05_design/
  simple_mcp_debug_design.md` all appear only inside a `docs = [...]` list
  asserted via `count_texts`/`has_text` in `mcp_protocol_gap_matrix_spec.spl`
  -- that is a documentation-linkage content assertion, not a file read;
  repointing it is a product decision per the standing rule. `doc/02_requirements/
  feature/security_aop.md` and `doc/06_spec/security_aop_spec.md` appear only
  inside markdown fixture text (`@@ ...`, `**Requirements:**`) that
  `traceability_spec.spl` parses as *sample input*, not real paths it reads --
  same reasoning, left alone.
- **63 still open** (of the original 72): most are basename-only collisions
  with no coherent rename family -- generic filenames (`new.spl`,
  `module.spl`, `dep.spl`, `mod_b.spl`, `g.spl`, `empty.spl`, `init.spl`) or
  cases where multiple distinct source variants resolve to a single target
  (three `multicore_green.spl` path variants -- `gc_async_mut`, `gc_sync_mut`,
  `nogc_sync_mut` -- all basename-match the one file at
  `nogc_async_mut/concurrent/multicore_green.spl`, which is evidence of
  coincidental collision, not three renames). Left RED per the no-guessing
  rule.

Updated: `doc/08_tracking/test/spec_missing_path_classification_2026-08-10.tsv`
(9 rows RENAMED-CANDIDATE-UNVERIFIED -> RENAMED-CONFIRMED; 52
RENAMED-CONFIRMED / 63 RENAMED-CANDIDATE-UNVERIFIED / 911
UNRESOLVED-DELETED-OR-NEVER-EXISTED of 1026 total).

### Census extractor noise (fixed)

`spec_missing_path_census_2026-08-10.tsv` carried two noise rows:
`test/01_unit/app/sspec_maintain/cache_spec.spl` -> `config/1` and
`config/2`. These are not paths -- they are a default-parameter value and a
call-site literal for a `config: text` parameter in that spec's own fixture
code, harvested because the extractor's prefix filter accepts any string
starting with `config/`. Fixed in
`scripts/check/check-spec-missing-path-vacuity.shs`: bare
`<prefix>/<digits>` literals (no extension, single numeric segment) are now
excluded -- no tracked file in this repo matches that shape. Selftest
re-verified green (3 controls unaffected: planted-missing still flagged,
existing-path still silent, comment-only still ignored). Census row count:
2004 -> 2002.

## Q35 (2026-08-10): all 63 remaining RENAMED-CANDIDATE-UNVERIFIED rows resolved

Reviewed each of the 63 rows left open by Q34. For every row, the target
basename match was confirmed present in the committed tree, then judged on
two axes: (a) is the rename family coherent (same file, not a generic
filename collision) -- verified by reading the target's actual content, not
just its path; (b) does the missing-path literal sit in file-read position
(`read_file`/`read_text`/`rt_file_read_text`/`file_read`/`rt_file_exists`/
`file_exists`) in the referring spec, not inside a `to_contain`/`to_equal`
content or algorithm assertion, and not inside a classification/categorizer
fixture where the string is merely an example input that need not resolve
on disk.

**8 confirmed genuine renames, fixed** (4 commits, all pushed):

| before | after | legs |
|---|---|---|
| `src/hardware/fpga_linux/riscv_fpga_linux.spl` | `src/lib/hardware/fpga_linux/riscv_fpga_linux.spl` | `fpga_linux_split_spec.spl` + `rtl_mdsoc_capsule_boundary_spec.spl`, both `test/03_system`+`test/system` legs (4 files) |
| `src/compiler/80.driver/build/layer_check.spl` | `src/compiler/90.tools/coupling/layer_check.spl` | `layer_ci_spec.spl`, `test/01_unit`+`test/unit` legs (2 files) |
| `test/util/game2d_pin_golden_hash.spl` | `test/fixtures/repro/game2d/game2d_pin_golden_hash.spl` | `game2d_golden_spec.spl`, `test/03_system`+`test/system` legs (2 files) |
| `src/app/llm_caret/claude_full/commands/extra-usage/extra-usage-core.spl` | `doc/11_archive/llm_caret_claude_full_hyphen_port/commands/extra-usage/extra-usage-core.spl` | `extra_usage_command_spec.spl` (no twin) |
| `.../extra-usage/extra-usage-noninteractive.spl` | `doc/11_archive/.../extra-usage/extra-usage-noninteractive.spl` | `extra_usage_command_spec.spl` (no twin) |
| `.../extra-usage/extra-usage.spl` | `doc/11_archive/.../extra-usage/extra-usage.spl` | `extra_usage_command_spec.spl` (no twin) |
| `.../commands/sandbox-toggle/sandbox-toggle.spl` | `doc/11_archive/.../commands/sandbox-toggle/sandbox-toggle.spl` | `review_rewind_sandbox_spec.spl` (no twin) |
| `.../ink/log-update.spl` | `doc/11_archive/.../ink/log-update.spl` | `log-update_spec.spl` (no twin) |

Each fix was verified: target content matches the referring spec's own
description (fpga facade module content, `LayerViolation`/
`find_layer_violations` in layer_check.spl, the FNV-1a determinism script
comment in game2d, and the 83-line `sandbox-toggle.spl` matching the
spec's `> 81` line-count assertion). The `src/compiler/80.driver/build/
baremetal.spl` -> `src/compiler/90.tools/verify/baremetal.spl` candidate
was checked the same way and **rejected**: the target is a ported
`verify-baremetal-setup.sh` script, not the `TargetPreset` struct file the
spec describes (`compile_to_llvm_ir_pure` -- 0 matches in the target).

**55 reclassified UNRESOLVED-DELETED-OR-NEVER-EXISTED** (not fixed, not
re-chaseable):

- **Coincidental basename collisions** (target content or context
  unrelated to the referring spec): three `multicore_green.spl` tier
  variants, three `crt0.s` arch variants (all basename-collide the same
  `arm32/boot/crt0.s`), `dep.spl`/`mod_b.spl`/`new.spl`/`module.spl`/
  `empty.spl`/`g.spl`/generic-name fixture paths, `login.spl`,
  `date.spl`, `api_spec.spl` (x2 sites), `hello_spec.spl`,
  `crypto_spec.spl`, `graph_spec.spl`, `tutorial.md` (vendored jj-cli
  docs, unrelated), `persistent.spl`, `alloc.spl`, `init.spl`.
- **Genuine target but never in file-read position** -- literal appears
  only inside a `to_contain`/`to_equal` content assertion, a
  classification/categorizer fixture string (`mock_categorize`,
  `infer_qemu_arch`, `screenshot_dir_for_spec`, `categorize_test_file`,
  etc. -- the string is a synthetic example input to an algorithm, not a
  path the spec reads), or a path-construction/normalization test
  (`llvm_backend.spl`, `F64.spl` -- asserting a naming convention's
  output, not reading the file): the 6 rows already flagged non-fixable
  in Q34 (`mcp_command_and_response_gap_analysis...md`,
  `mcp_protocol_compliance.md`, `security_aop.md`,
  `simple_mcp_debug_design.md`, `security_aop_spec.md`, `test_db.sdn`),
  plus `shb_types.spl`, `check-executable-size-budgets.shs`,
  `repo_hygiene_gate.spl`, `module_tests.rs`, `INDEX.md` (no longer found
  in the referring `.spl` source at all -- only in the generated
  `doc/06_spec/**.md` manual, which is out of scope to edit), the whole
  test-tree "reorg-shaped" family (`arm64_boot_spec.spl`,
  `remote_baremetal_runtime_spec.spl`, `tmux_rest_api_spec.spl`,
  `collections_qemu_spec.spl`, `runtime_error_stack.spl`,
  `riscv32_spec.spl`) -- all used only as example path strings fed to a
  categorizer/dir-resolver function, never read from disk -- and
  `km.spl`, whose spec *deliberately* asserts both the `.com` and
  non-`.com` on-disk spellings are tolerated (not a stale reference at
  all).
- **Extraction artifacts, not real single paths**: 4
  `multicore_green_*` rows whose "missing path" is actually a full shell
  command string (`src/compiler_rust/target/debug/simple test ...`)
  swept up from a `to_contain` assertion, and one
  `profile_report_contract_test.shs; ...; profile_binary_autoselect_test.shs`
  row that is a semicolon-joined multi-path string from a single
  assertion line, not one path.

No spec was weakened, skipped, or had an assertion softened. Every edit
touched only a `read_file`/`read_text`/`rt_file_read_text`/`file_read`/
`rt_file_exists` literal argument.

Updated: `doc/08_tracking/test/spec_missing_path_classification_2026-08-10.tsv`
(60 RENAMED-CONFIRMED / 0 RENAMED-CANDIDATE-UNVERIFIED / 966
UNRESOLVED-DELETED-OR-NEVER-EXISTED of 1026 total).

Commits: `8d8fc6b8bec` (fpga_linux), `3536ae52127` (layer_check.spl),
`2f8750351fb` (game2d_pin_golden_hash.spl), `f725c3c96e2` (llm_caret
archive family), `854b5ce5888` (TSV reclassification).

### Terminal note on the 911 UNRESOLVED bucket

Re-confirmed this bucket is **closed, not partially worked**: every one of
the 911 paths has zero basename match anywhere in the current committed
tree (`git ls-tree -r`), which is the only sound discriminator available in
this shallow clone (see Q33 retraction above). A deep-history harvest was
already attempted and aborted (>6.8 GB before abort, ENOSPC risk on this
host) -- that avenue is a proven dead end, not an unexplored one. Do not
re-open this bucket without a genuinely new method; re-running the existing
structural/historical methods against it will reproduce the same 911.

## Appendendum 2026-08-26: rule_coverage_spec pre-existing RED at HEAD

`test/01_unit/app/sspec_maintain/rule_coverage_spec.spl` scenario
"covers every stable rule with an executable witness" fails at HEAD
(verified via in-place `git show HEAD:` restore, `Results: 5 total, 4 passed,
1 failed`). The observed rule-id union is missing `SSDOC-ORA-002`,
`SSDOC-TRC-002`, and `SSDOC-TRC-003` relative to `sspec_rule_definitions()`.
Left RED per testing rules. Same-session note: the spec's modernization score
was raised 78 -> 86 (steps, captures, narrative) without touching the failing
assertion; mutation dual-check on a passing scenario (SSDOC-MNT-008
expectation) confirmed FAIL-then-green.

## Triage 2026-09-13

Massive census: 835+ specs reference 949+ nonexistent product paths,
each a vacuous-negative-assertion instance needing individual triage
(delete the spec assertion, or the path was renamed and the spec needs
repointing). Two rename clusters already fixed by prior lanes; the
remaining ~849 are DELETED-or-never-existed and deliberately left RED
per the doc. Whole-corpus scope, not a single fixable bug. Leaving
OPEN.



## 2026-11-03 detector discrimination repair

A scoped shell fixture reproduced three false positives in the current detector:
a path used as `to_contain` content, a categorizer input, and a quoted path in a
trailing comment. The old detector reported `FAIL -- 1 specs checked, 3
missing-path references` while its three original self-controls passed.
These are not file reads and cannot establish a missing read subject.

The detector now tokenizes quoted literals, escaped quotes, comments and
docstrings before identifying the first argument of named file-read/existence
APIs. Direct literals and literal `val`/`var` bindings are inspected. Binding
lookup respects indentation scopes, so same-named path variables in sibling
examples cannot leak into one another. Content-assertion and categorizer strings
are not harvested. Literal arguments split over lines remain visible.

The fatal selftest retains its original three controls and adds two fixture
families: missing bound/multiline reads must produce exactly two references;
content, categorizer, trailing-comment, docstring, escaped-quote and sibling
scope examples must remain silent, including direct and bound existing paths.
Unresolved dynamic bindings terminate without claiming a concrete path.

This remains a lexical detector: aliases, computed paths and interprocedural
path flow need semantic/manual review. A clean scoped scan does not certify
those inputs. No product assertions were deleted, weakened, or repointed, and
no whole-corpus clean verdict or closure of the outstanding absent-product-path
inventory is claimed. The broad bug remains OPEN.

## Update 2026-12-08 (p3-gates-lint 25-spec repair batch)

- Repaired **25** specs so they resolve against live repository/runtime targets without missing-path probes, verified individually under `SIMPLE_LIB=/home/yoon/dev/simple-wt-goal-bugs-3/src SIMPLE_BIN=/home/yoon/dev/simple/bin/local/simple timeout 50 /home/yoon/dev/simple/bin/local/simple test <spec> --mode=interpreter` (all 25 pass with 0 failures) and verified clean via `sh scripts/check/check-spec-missing-path-vacuity.shs <25 specs>` (`PASS -- 25 specs checked, 0 missing-path references`, exit 0):
  - Moved documentation targets (1 spec): `test/01_unit/lib/editor/host_simpleos_surface_contract_spec.spl` (repointed to live `doc/04_architecture/app/ui/vscode_rich_editor.md` and `doc/05_design/app/editor/vscode_rich_editor.md`, 8/8 pass).
  - Migrated ad-hoc binary-probe helpers to `use std.spec.engine_probe.{simple_binary}` (24 specs): `test/01_unit/app/cli/{bootstrap_single_positional_transport_spec,bootstrap_smoke_gate_seed_fail_closed_spec,build_subcommand_not_silent_spec,check_clean_file_passes_spec,jit_bare_assign_local_minting_spec,jit_string_bytes_bulk_fill_spec,query_outline_domain_blocks_spec,run_semantic_error_exit_code_spec}.spl`, `test/01_unit/compiler/70.backend/build_signature_nil_fields_fail_closed_spec.spl`, `test/01_unit/compiler/interpreter/{implicit_self_field_assign_spec,same_name_class_block_scoped_import_jit_spec}.spl`, `test/02_integration/app/startup_argparse_mmap_perf_spec.spl`, `test/03_system/app/scv/feature/scv_config_command_spec.spl`, `test/03_system/compiler/driver_synthetic_registration_live_spec.spl`, `test/03_system/compiler/module_import/{module_loader_e2e_spec,module_system_spec,module_var_len_corruption_spec}.spl`, `test/03_system/feature/app/cli/llm_runtime_control_binary_smoke_spec.spl`, `test/03_system/tools/deploy/smoke_spec.spl`, `test/03_system/tools/repl/{repl_basic_eval_system_spec,repl_commands_system_spec,repl_error_recovery_system_spec,repl_multiline_system_spec,repl_state_persistence_system_spec}.spl`.
- Whole-corpus `sh scripts/check/check-spec-missing-path-vacuity.shs` after batch: `FAIL -- 24442 specs checked, 438 missing-path references` across **192** specs (down from `549` missing-path references across `217` specs; remaining corpus hits include intentional absence tripwires, `@tag:in-development` specs, and generated/cross-arch probes). Status stays **open**.

## 2026-12-13 NVMe FAT32 direct I/O

Commit 048da91dbbd retired the synchronous FAT32 copy. The mount spec now
follows the live stub and the core import to the file operations implementation.
Eight assertions failed before the correction. The isolated example and scoped
path audit now pass. Of 17 other examples, eight passed and nine failed in the
compiler library interpreter. Six failures reported unresolved
`dbfs_owner_transaction_begin`. These remain outside the corrected example.

## 2026-12-13 DBFS write path

The mount spec still expected the old arena implementation and success on
failed commits. It now follows namespace writes through the device owner,
including sector writes, binding restoration and inode rollback on error.
The focused source example passed in the compiler library interpreter.
This is source evidence only.

Of the nine previously failing examples, seven reported unresolved
`dbfs_owner_transaction_begin` (the prior count of six missed the last
case). A direct owner module probe saw a ready provider and a positive mutex,
while an explicit import reported the missing module variable
`_DBFS_DEVICE_OWNER_MUTEX`. The separate root mount returned a mount error.

## 2026-12-13 SOSIX I/O consumers

The x86 runtime HAL boundary spec concatenated a read of the retired
`src/os/sosix/io.spl` into a negative check. It now includes `io_state.spl`
and `io_compat.spl` alongside `io_rw.spl`. A separate SOSIX spec requires
positive evidence from each file and checks the original raw-call exclusions.

The Linux interpreter library reported 3/3 passing examples on current
sources. A temporary tree removed the state owner, changed the console
write call, and introduced a raw port declaration in the compatibility
wrapper. All three examples failed as intended.

The original in-development x86 spec reported 2/5 before the path edit.
The CPU modules still declare raw CR3 operations, and the port declarations
moved to the common x86 owner. Those independent failures remain unresolved.
No hardware execution was attempted.

### NVMe root fixture follow-up (2026-12-13)

After #16833 and #16838 recovered seven DBFS/NVFS cases, the remaining
root mount failed on a zero-filled FAT32 device. The driver checks the boot
signature and geometry when mounting. The two focused cases now distinguish
a rejected blank device from an accepted device with a matching boot sector.
Both passed in the compiler library interpreter. The broader P2 remains open.

## 2026-12-16 Stage4 `fix/main.spl` contract follow-up (post-#17911)

Pre-merge review of PR `#17911` caught that `test/01_unit/compiler/bootstrap/stage4_fix_tool_sync_entry_spec.spl` was originally authored to enforce Stage-4 native-lowering invariants (`fn main() -> i64:`, `dry_run: bool`, `.substring(` with zero `.slice(` calls) against `src/compiler/90.tools/fix/main.spl`, and updating its assertions to `Int`/`Bool`/`.slice(` inverted that contract guard.

Follow-up commit (`537addb7e101` on `work/rel100-missing-paths-p1-fix-20261216`, based on `e4cd48e744dc`):
- Restored all seven original assertions and the `"uses the native-lowerable text substring API"` title in `stage4_fix_tool_sync_entry_spec.spl`, repointed solely to `src/compiler/90.tools/fix/main.spl`.
- Fixed `src/compiler/90.tools/fix/main.spl`: `fn main() -> i64:`, `dry_run: bool` on `FixToolApplicator.apply_to_disk` and `pub fn apply_fixes_to_disk` (with `@allow(primitive_api)` + `# reason:`), and `arg.substring(9, arg.byte_len())` (zero `.slice(` calls remaining, satisfies `check-text-len-unit-mix.shs`).
- Verified Stage-4 `rc.71 --mode=interpreter`: `stage4_fix_tool_sync_entry_spec.spl` `2/2 ok`, `script_language_spec.spl` `43/43 ok`, `os_compiler_bootstrap_spec.spl` `27/27 ok`, plus direct RED/GREEN mutation on `src/compiler/90.tools/fix/main.spl` (`arg.slice(9)` -> `FAILED`, restore -> `2/2 ok`). Caller specs `fix_engine_spec.spl` and `export_outside_init_fix_spec.spl` still hit pre-existing `rc.71` interpreter errors (`mutating method on a non-variable receiver` in `EasyFix.add_replacement` and `E-SFFI-MUTEX-001` via `compiler.tools.lint.main`). Status stays **OPEN** for the wider missing-path corpus backlog.

## Update 2026-12-18 (Wave 5 Lane D 18-spec `simple_binary()` migration batch)

- Migrated **18** non-frozen specs from ad-hoc `bin/...` / `src/compiler_rust/target/...` binary-probe helpers to shared `std.spec.engine_probe.simple_binary` (`CODE_SHA=95448d3ee0a15f567f94418d1e08bf765b73c7ba` on `work/rel100-wave5-missing-paths-20261218`, rebased onto `origin/release/1.0.0` `31b879afcdc`):
  - Compiler (`4` specs): `test/03_system/compiler/cross_engine_parity_receipt_spec.spl` (`4/4`), `test/03_system/compiler/e4_cache_identity_api_guard_spec.spl` (`4/4`), `test/03_system/compiler/native_struct_field_access_regression_spec.spl` (`3/3`), `test/03_system/compiler/robustness_cached_admission_parity_spec.spl` (`6/6`).
  - App / PKG / REPL / ERP (`8` specs): `test/03_system/app/pkg/feature/offline_frozen_diamond_drill_spec.spl` (`5/5`), `test/03_system/app/repl/feature/repl_effect_isolation_spec.spl` (`1/1`), `test/03_system/app/simple_erp/feature/simple_erp_bigbiz_spec.spl` (`1/1`), `test/03_system/app/simple_erp/feature/simple_erp_business_suite_spec.spl` (`2/2`), `test/03_system/app/simple_erp/feature/simple_erp_catalog_spec.spl` (`3/3`), `test/03_system/app/simple_erp/feature/simple_erp_dashboard_spec.spl` (`1/1`), `test/03_system/app/simple_erp/feature/simple_erp_extension_spec.spl` (`1/1`), `test/03_system/app/simple_erp/feature/simple_erp_full_suite_spec.spl` (`1/1`).
  - Interpreter / DAP / Perf (`6` specs): `test/03_system/interpreter/for_in_text_jit_system_spec.spl` (`3/3`), `test/03_system/tools/dap/dap_stack_trace_system_spec.spl` (`1/1`), `test/03_system/tools/dap/dap_stepping_system_spec.spl` (`1/1`), `test/03_system/tools/dap/dap_variables_system_spec.spl` (`1/1`), `test/05_perf/cli_dispatch_perf_spec.spl` (`9/9`), `test/perf/cli_dispatch_perf_spec.spl` (`9/9`).
- Every edited spec passed individually at `CODE_SHA` (`95448d3ee0a15f567f94418d1e08bf765b73c7ba`) under `SIMPLE_LIB=/home/yoon/dev/rel100-par5-missingpaths/src /home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple test --no-db --mode=interpreter <spec>`: **56/56** examples passed (`0` failed, `0` skipped).
- Red/green mutation checks on target `src/` files:
  - `src/app/test/language_contract_runner.spl` (`_is_supported_engine` returning `false`): `cross_engine_parity_receipt_spec.spl` went RED (`1 passed, 3 failed`), then reverted and re-verified `4/4` PASS.
  - `src/app/repl/session.spl` (`ReplSession.has_binding` returning `false`): `repl_effect_isolation_spec.spl` went RED (`0 passed, 1 failed`), then reverted and re-verified `1/1` PASS.
- Vacuity check `sh scripts/check/check-spec-missing-path-vacuity.shs` at `CODE_SHA`:
  - Scoped across the 18 modified specs: `PASS -- 18 specs checked, 0 missing-path references`.
  - Whole corpus: `FAIL -- 26161 specs checked, 326 missing-path references` across **148** specs (down from `381` missing-path references across `166` specs before batch; net `-55` missing-path references, `-18` specs). Status stays **open** for the remaining corpus backlog.
