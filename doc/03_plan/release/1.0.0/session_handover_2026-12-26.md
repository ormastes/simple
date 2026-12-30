# Release 1.0.0 Session Handover (2026-12-26)

This document captures the complete remaining work on `ormastes/simple` `release/1.0.0` (external CI, queued PRs, bug/TODO backlog, SimpleOS ports, and pending owner decisions) so work can resume cleanly on a **different host** (Windows, Linux, or macOS).

Anchor commits at handover sync time:
- `ormastes/simple` `origin/release/1.0.0`: `44dd5d172e3bda8f44709e0eaf9918fee841968a` (PR #21287 merged)
- `ormastes/simple-os` `origin/main` (read-only port source): `55d93876d1cfaa64823483b24fb0fd0b02fb5a20` (PR #343 merged)

---

## 1. New-Host Bootstrap & Mandatory Rules

### Repositories & Auth
```sh
git clone -b release/1.0.0 https://github.com/ormastes/simple.git
git clone -b main https://github.com/ormastes/simple-os.git   # read-only source for forward-ports
git clone -b main https://github.com/ormastes/simply.git
gh auth login
```

Always clear env token overrides when using `gh` keyring auth:
```sh
# bash
unset GITHUB_TOKEN GH_TOKEN
export MUST_CHECK_PUSH_BUDGET_S=3600
```
```powershell
# PowerShell 5.1
$env:GITHUB_TOKEN = $null
$env:GH_TOKEN = $null
$env:MUST_CHECK_PUSH_BUDGET_S = "3600"
```

### Mandatory Host-Wide Simple Build Policy
- **Default build mode**: `file -> obj` via `simple_build_runner` only.
- **Forbidden** unless diagnosing a phased-only bug with explicit `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`: `--build-mode=phased`, `--compile-mode=shard`, `--parse-sharding`, `SIMPLE_FILE_WORKERS=0`, `SIMPLE_HIR_SHARDING=1`, `SIMPLE_MIR_SHARDING=1`, `SIMPLE_PARSE_SHARDING`, `SIMPLE_BOOTSTRAP=1`.
- **Toolchain**: Clang only.
- **Native compiler install (do NOT rebuild from Rust seed unnecessarily)**:
  ```sh
  sh scripts/release/deploy-gh-rc-local.shs
  ```

### Working Conventions & Ratchets
- Never commit directly to `release/1.0.0`; always use a dedicated git worktree and branch.
- **Never** use bare `git stash`, `--no-verify`, or draft PRs for ready work.
- **Never** put `@` characters in commit messages or PR bodies on `ormastes/simple`.
- **Never** touch `scripts/bootstrap/*`, `.spipe/spipe`, or draft PRs `#20690`, `#20880`, `#20884` without explicit owner approval.
- After editing any sharded `.sdn` file under `doc/08_tracking/bug/db/` or `doc/08_tracking/todo/`, reseal and remove the stale `.csm` sidecar:
  ```sh
  sh scripts/check/reseal-sdn-crc32.shs <path/to/file.sdn>
  git rm -f <stale .csm if tracked>
  ```
- Frozen-legacy updates (for example `src/os/` or `examples/09_embedded/simple_os/`) require an authorized commit trailer such as `Allow-Frozen-Legacy-Update: simple-os` or `Allow-Frozen-Legacy-Update: simple-os-examples`.
- Fast pre-push ratchet checks:
  ```sh
  sh scripts/check/check-sdn-crc32-sealed.shs --no-selftest --presence HEAD^..HEAD
  sh scripts/check/check-bug-close-evidence.shs HEAD^..HEAD
  sh scripts/check/check-bug-db-table-shape.shs
  sh scripts/check/check-text-len-unit-mix.shs --changed origin/release/1.0.0..HEAD
  sh scripts/check/check-raw-sffi-unsafe-ratchet.shs --base origin/release/1.0.0 --rev HEAD
  sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD
  sh scripts/check/check-nil-outside-unsafe-added.shs --changed origin/release/1.0.0..HEAD
  sh scripts/check/check-continuity-proven-setters.shs --changed origin/release/1.0.0..HEAD
  sh scripts/check/check-frozen-migrated-sources.shs --range HEAD^..HEAD
  ```
- Fast local unit-spec runner recipe on Linux / WSL tmpfs (keep `TMPDIR` on tmpfs if host `/tmp` is read-only):
  ```sh
  export TMPDIR=/dev/shm/simple_tmp
  mkdir -p "$TMPDIR"
  timeout 90 bin/simple test <spec_path.spl>
  ```

---

## 2. Completed Milestones (Through 2026-12-26)

- **87+ PRs merged onto `release/1.0.0`** across SimpleOS forward-ports, bugfixes, and CI speedups (all verified ancestors of `origin/release/1.0.0`, remote branches cleaned up).
- **CI speedup landed (`#21107`, `2874d2ead8659`)**: eliminated duplicate 80-selftest + 4 product-check runs in `.github/workflows/required-gates.yml`, overlapped `tier=job` with `Fast push-tier`, and added `release/**` `cancel-in-progress` to `repo-hygiene.yml` and `pure-simple-shs-cleanroom-gate.yml` (keeping `main` non-cancelling). End-to-end PR merge times dropped to **~8m32s - 9m35s**.
- **All actionable strictly-Windows-only open bugs fixed -> `verification_pending`**:
  - `#21089` (`windows_stage2_tests_exceed_hosted_job_limit_2026-12-23`, P1, Stage 2 cache restore/save in `windows-build.yml`)
  - `#21119` (`TODO 1267` non-ASCII Windows UTF-8 package root, `wm_scene_registry_names_unknown_field_2026-12-26`, `wm_theme_bootstrap_contract_spec_red_10_of_12_2026-12-25`, honest receipt for `windows_p4_scv_admission_compiler_import_rss_2026_11_30`)
  - `#21124` (`bootstrap_stage2_seed_parent_retention_oom_2026-10-22`, P3, streaming `.o` + bounded worker cache + TLS cache clear)
  - `#21142` (`directx_resident_report_cannot_qualify_2026-12-25`, `seed_rust_build_not_reproducible_2026-11-02`, `rss_static_ceiling_52gib_request_2026-11-14`)

---

## 3. In-Flight Wave at Handover Time

Check live state first with:
```sh
gh pr list -R ormastes/simple --base release/1.0.0 --state open --json number,title,headRefName,headRefOid,mergeStateStatus,statusCheckRollup
```

| Item | Branch / PR | Scope & Notes |
| --- | --- | --- |
| **CI unblock (2 lines)** | **MERGED** PR `#21202` | Removes 2 stale lines on `release/1.0.0` in `scripts/check/private_import_baseline.txt`. |
| **Bugfix B1** | **MERGED** PR `#21173` | Fixes `agent_dashboard_poll_calls_missing_update_from_event_2026-12-24` + cuts 4,630-shard bug DB readonly load from 9.24 GB to 1.70 GB (`workaround_annotation_spec_needs_more_than_4gb_2026-12-25`). |
| **Bugfix B3** | **MERGED** PR `#21182` | 3 P1/P2 HIR/typecheck/MIR bugs (`untyped_parameter_beside_default_not_tagged_from_surface_2026-12-24`, `u64_list_plus_list_of_other_type_accepted_2026-12-24`, `typed_fn_pointer_call_passes_raw_word_to_untyped_parameter_2026-12-24`). |
| **Bugfix B4** | **MERGED** + follow-up PR `#21226` | `engine2d_damaged_redraw_draws_translucent_image_twice_2026-12-24` (`draw_ir_adv_spec.spl` 72/72) + `exists_check_on_plain_number_is_false_for_three_2026-12-25` (`verification_pending`). Follow-up PR `#21226` added `not expr.implicit_option_binding` guard in MIR (`exists_on_plain_scalar_prevention_spec.spl` 4/4) and folded non-optional primitive scalars in Rust seed `lower_condition`/`lower_exists_check` (`cargo check` exit 0). (`dashboard_cli_refuses_fourteen_documented_subcommands_2026-12-24` left `open` pending owner decision.) |
| **SimpleOS `#270`** | **MERGED** PR `#21188` | Remaining 4 files from `#270` (`x86_64/boot/baremetal_stubs.c`, `spawn_binary_kernel_abi_spec.spl`, `program_bounds_spec.spl`, `program_bounds.c`). |
| **SimpleOS `#340`** | **MERGED** PR `#21189` | Swap acts for kernel page table only. |
| **SimpleOS `#341`** | **MERGED** PR `#21193` | Update capability and task records in place (10 files, 137/137 specs). |
| **Wave 1 core bootstrap** | **MERGED** PR `#21180` | Wave 1 core parallel bootstrap fixes (L2-L6). Follow-up PR `#21228` merged from separate session. |
| **Bug DB full load** | **MERGED** PR `#21224` (`f672f653506`) | Fixes `bug_database_full_load_needs_over_6_gb_2026-12-25` (`open` -> `verification_pending`) via copy-on-first-write `_snapshot_bug_baseline` + per-id `_bug_shard_db_for_id` (4,630-shard `load_bug_database_checked`: `LOADED_OK` in `16.3s`, `2,296.3 MB` peak RSS on Windows seed `6dcf65e28bf3`), plus repairs live 6-col `bug_closure` header in `simpleos_ended_jobs_and_orphans_leave_things_behind_2026-12-25.sdn` (from `#21210`). Also `#21216` (`BugDatabase.all_bugs()` O(N)) landed/closed. |
| **SimpleOS `#265`** | **MERGED** PR `#21230` (`24d99a56015`) | Reconciled all 29 files of `35ec7cc4`: all kernel code, arm64 `baremetal_stubs.c`, and `vmm_shared_mmap_spec.spl` refused-range test already present/superseded (`vmm_shared_mmap_spec` 46/46, `execve_spec` 8/8); ported remaining 2 doc/evidence files. Skipped `arm64_open_truncate_spec.spl` (missing `scripts/check/check-arm64-kernel-pages.shs`). |
| **P0 Ownership Flow** | **MERGED** PR `#21209` | Recorded 2026-12-26 receipts and marked `ownership_flow_transfer_refinement_verification_2026-11-07` `blocked` on Lean 4.30. |
| **Wave 2A** | **MERGED** PR `#21244` (`6fed436c563`) | Fixes `seed_jit_with_as_value_in_text_crashes_2026-12-25` (`verification_pending`, `__enter__` return type resolution in `stmt_lowering.rs`). |
| **Wave 2B** | **MERGED** PR `#21252` (`0260773c2b1`) | Fixes `seed_any_cast_to_f64_accepts_text_and_nil_2026-12-25` (`rt_any_cast_float_checked` in Rust+C) and `seed_enum_as_int_wrong_in_both_lanes_2026-12-25` (explicit discriminant evaluation in HIR/interpreter/MIR). |
| **Wave 2C** | **MERGED** PR `#21258` (`57134e413d5`) | Fixes `nil_as_int_does_not_stop_in_compiled_lanes_2026-12-25` and `seed_jit_any_into_f64_scalar_reads_zero_2026-12-25` (checked implicit any-to-float scalar/dict conversions). |
| **Wave 2D** | **MERGED** PR `#21263` (`3cf6b56f250`) | Fixes `seed_jit_module_scalar_struct_never_copied_2026-12-25` (`HirGlobalStructInit` vtable header + `TAG_HEAP` in Cranelift & LLVM) and `seed_chained_list_change_loses_the_second_2026-12-26` (chained array mutator writeback in interpreter + removal of mid-chain `push_chain_copy_head` copy in MIR). |
| **Wave 2E** | **MERGED** PR `#21269` (`9e0535ab9d1`) | Completes `seed_jit_module_call_ignores_argument_names_and_defaults_2026-12-25` (separate-compilation lane in `import_loader.rs::record_top_level_qualified_fn_param_rows`) and fixes PR `#21260` unbound instance method arity regression (`hir/lower/expr/simd.rs`, `array_release_tests` 86/86). |
| **Wave 3 — Lane B (MIR)** | **MERGED** PR `#21278` (`35c10a447ab`) | `native_u8_array_oob_read_returns_zero_2026-12-23` (`open` -> `verification_pending`, Decision 36 Step 2 Option A in `expr_dispatch.spl`, `mir_lowering_stmts.spl`, restored 2-arg `@simple.dense.u8_at`, updated 4 specs) + `text_cast_to_int_differs_by_lane_2026-12-25` Open 2 (exact-width `rt_any_cast_int_checked` in `runtime.h`, `runtime_alloc_observer.c`, `expr_dispatch.spl`, `nil_as_int_prevention_spec.spl`, `rt_cast_twins_selfcheck.c`); bumped `compiler_mir` & `compiler_codegen`. |
| **Wave 3 — Lane C (FE/HIR)** | **MERGED** PR `#21279` (`4e5f1aaf01f`) | Pure-Simple halves of `duplicate_top_level_function_lane_divergence_2026-12-22` (same-sig duplicate = error by default, overloads = warning by default, bodyless `DECL_FN` overwrite guard; `duplicate_function_definition_spec.spl` 20/20, `hir_wave1` repro 5/5) and `native_unit_write_in_place_reaches_other_copies_2026-12-25` (Decision 2026-12-25 Option A in `hir_lowering`; `unit_write_in_place_refused_spec.spl` 10/10); bumped `compiler_front` & `compiler_hir`. |
| **Wave 3 — Lane A (Seed)** | **MERGED** PR `#21280` (`6cd799ce8d3`) | Rust-seed JIT/MIR weaving denial fix clearing `blk_jit_weaving_denial` (`seed_advice_of_other_module_skipped_and_denial_ignored_2026-12-24` -> `verification_pending` alongside `#21277`), Open 3 AOT float cast hardening (`lowering_expr_ops.rs`, `seed_cast_any_f64_and_enum_int.rs`), and verbatim `seed_jit_empty_u8_pop.spl` fixture test (`seed_jit_empty_u8_array_pop_returns_nil_word_2026-12-23` -> `verification_pending`). Verified `seed_aop_cross_module_and_denial` 4/4, `weaving::tests` 20/20, `u8_optional_nil_jit` 8/8, `seed_cast_any_f64_and_enum_int` 4/4. |
| **Wave 3 — Step D (Seed)** | **MERGED** PR `#21282` (`da97dc22a48`) | Rust-seed parity halves of `duplicate_top_level_function_lane_divergence_2026-12-22` (`find_duplicate_top_level_function`, bodyless overwrite guards) and `native_unit_write_in_place_reaches_other_copies_2026-12-25` (`find_unit_me_method`, `find_unit_field_write_target` + `Value::Unit` checks in interpreter, `unit_kind_of_expr` + erased `.value` fallback in HIR/JIT); both moved `open` -> `verification_pending`. Verified `impl_duplicate_check::tests` 6/6, `interpreter_private_fn_cross_module_collision` 6/6, `seed_dupfn_and_unit_write` 6/6. |
| **Wave 4A (Seed)** | **MERGED** PR `#21288` (`d1ace7b5a8a`) | `seed_coalesce_local_optional_type_context_2026-12-23` (`open` -> `verification_pending`): hardened `check_optional_binding_argument` (`calls.rs`) with `same_declared_type`, exposed `static_call_return_type_name_parts` (`stmt_lowering.rs`), hardened `lower_coalesce` (`control.rs`) for unwrapped `TypeId::ANY` cross-module static defaults, and added 3 cross-module tests in `tests/optional_call_argument.rs` (20/20 PASS; `coalesce_same_declaration_tests` 3/3 PASS). `driver_aot_native_output.spl:371` annotation kept until rebuilt seed deployment + Stage 2 green. |
| **Wave 4B (HIR)** | **MERGED** PR `#21287` (`44dd5d172e3`) | `native_undeclared_word_beside_nil_reads_three_as_nil_2026-12-26` (`open` -> `verification_pending`): added `tail_optional_branch_return_type_v1` in `src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl` gated strictly on `has_nil and has_payload` so untyped `if/elif/match` tails beside `nil` infer `Optional(payload)` without breaking `Unit`-returning void branches. Bumped `compiler_hir` (`3.104.0`). Verified `untyped_tail_return_infer_spec` 20/20, `undeclared_tuple_return_type_spec` 6/6, `statement_branches_not_joined_spec` 19/19, `optional_arm_join_native_spec` 8/8, `loop_variable_beside_nil.spl` run `77 0 3`. |

Also merged from concurrent sessions: `#21190`, `#21192`, `#21194`–`#21201`, `#21203` (this doc), `#21204`, `#21205`, `#21208`, `#21210`, `#21211`, `#21221`, `#21223`, `#21228`, `#21242`–`#21251`, `#21253`–`#21257`, `#21259`–`#21262`, `#21264`–`#21268`, `#21271`–`#21277`, `#21281`, `#21283` (stale `svg_render` baseline prune), `#21284` (Wave 3 handover sync), `#21285` (packed byte copy runtime doc), `#21286` (star import ambiguity) (including `w1-seed-llvm-p0` moving the last P0 bug `seed_llvm_imported_return_type_lost_2026-12-25` to `verification_pending`, `#21249` resolving `ftp_client_step_blocks_in_connect_and_lookup_2026-12-24`, `#21260` closing 7 Wave 2 bugs, `#21274` `w3-mir-expr-switch`, `#21275` consolidating 92 Wave 4 Group B TODOs, `#21276` `w5-fe-types` generic alpha-equivalence, `#21277` `w4-seed-interp-scope` fixing interpreter cross-module AOP and closing `seed_closure_runs_names_of_the_module_that_calls_it_2026-12-24` + `seed_same_named_module_lists_share_a_push_2026-12-24`, and `#21255`/`#21257` cleaning duplicate `carbon_lib_packs` `.csm`).
**1 unrelated open PR** (`#21289`, `work/rel100-p0-s2-receipts-20261226`) on `release/1.0.0` at sync time; **2 queued CI runs** (`51886239397`, `51900718570`, 0 zombies).

---

## 4. External CI — Full Remaining Queue & Runbooks

### 4.1 SDK `sdk-1.0.0-rc.2` Release (`TODO 1596`, `sdk_downloads_point_at_deleted_release_no_published_release_2026-12-21`)
User pre-approved: **ship `sdk-1.0.0-rc.2` without `smf-run`, no extra approval step needed**.

1. Check `platform-wide-tools-rc.yml` run **`51886239397`** (queued since `2026-12-26T03:33:42Z`):
   ```sh
   gh run view 51886239397 -R ormastes/simple --json status,conclusion,createdAt,updatedAt,jobs
   ```
2. Once `51886239397` succeeds, check for any existing `sdk-release.yml` run FIRST (avoid duplicate dispatch):
   ```sh
   gh run list -R ormastes/simple --workflow sdk-release.yml -L 3
   ```
   (Corrected 2026-12-31: `sdk-release.yml` now requires `simple_rc_tag`, refuses tools releases without a tool list, and refuses commit `4c7b648b53d` below because it lacks scripts the workflow runs.)
3. Run dry-run (`publish=false`), then publish (`publish=true`, `advance_index=true`) targeting `sdk-1.0.0-rc.2` at commit `4c7b648b53d18a2c19e631a76b28204191ebf08c`:
   ```sh
   gh workflow run sdk-release.yml -R ormastes/simple --ref release/1.0.0 \
     -f release_tag=sdk-1.0.0-rc.2 \
     -f simple_rc_tag=<rc tag built from the same commit> \
     -f tools_rc_tag=<tools tag that lists its tools> \
     -f commit=<commit of the next candidate> \
     -f publish=false \
     -f advance_index=false
   # After green dry-run:
   gh workflow run sdk-release.yml -R ormastes/simple --ref release/1.0.0 \
     -f release_tag=sdk-1.0.0-rc.2 \
     -f simple_rc_tag=<rc tag built from the same commit> \
     -f tools_rc_tag=<tools tag that lists its tools> \
     -f commit=<commit of the next candidate> \
     -f publish=true \
     -f advance_index=true
   ```
4. Trigger `ormastes/simply` index/ecosystem workflows and verify locally:
   ```sh
   gh workflow run daily-update.yml -R ormastes/simply
   gh workflow run spm-ecosystem-check.yml -R ormastes/simply
   spm sdk list --channel=rc
   ```
5. Update `TODO 1596` and `sdk_downloads_point_at_deleted_release_no_published_release_2026-12-21` with the verified release receipts and reseal.

### 4.2 Windows Phase Ladder & Stage 4 Rebuilds
- Active run: `phase-ladder.yml` run **`51900718570`** (`windows-x86_64`, `fresh=false`, `publish=false`, `queued` since `2026-12-26T11:20:50Z`).
  ```sh
  gh run view 51900718570 -R ormastes/simple --json status,conclusion,updatedAt,jobs
  ```
- Phase 3-4 climb with `publish=true` or patching protected `scripts/bootstrap/phase-ladder-resume.shs` requires owner approval (Section 6).
- Once a rebuilt Stage 4 compiler artifact is produced, use it to re-run and close the `616` `verification_pending` bug shards (including `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13` and all Windows/MIR/HIR/SimpleOS fixes).

### 4.3 Safe CI Queue-Drain Script (Cancel Only Zombies & Superseded Pushes)
20 stale queued/superseded CI runs were safely drained across two passes while preserving `51886239397` (`queued`) and `51900718570` (`in_progress`). If GitHub Actions accumulates stale queued runs, cancel ONLY zombie `pull_request` runs (closed/merged PR heads) and superseded `release/1.0.0` `push` runs (`rid > 50000000000`), strictly preserving open PR heads, `51886239397`, `51900718570`, all `workflow_dispatch` runs, and the latest `release/1.0.0` HEAD:
```sh
python3 - <<'PY'
import json, subprocess

PROTECTED = {51886239397, 51900718570}

def gh(*args):
    return subprocess.check_output(["gh", *args], text=True)

open_prs = json.loads(gh("pr", "list", "-R", "ormastes/simple", "--base", "release/1.0.0", "--state", "open", "--json", "headRefOid"))
open_shas = {p["headRefOid"] for p in open_prs}
latest_rel = gh("api", "repos/ormastes/simple/git/ref/heads/release/1.0.0", "--jq", ".object.sha").strip()

runs = json.loads(gh("run", "list", "-R", "ormastes/simple", "--status", "queued", "-L", "200",
                     "--json", "databaseId,event,headBranch,headSha,workflowName"))
for r in runs:
    rid = r["databaseId"]
    if rid <= 50000000000 or rid in PROTECTED or r["event"] == "workflow_dispatch":
        continue
    if r["event"] == "pull_request" and r["headSha"] not in open_shas:
        print("CANCEL zombie PR run:", rid, r["workflowName"], r["headSha"][:10])
        subprocess.run(["gh", "run", "cancel", str(rid), "-R", "ormastes/simple"])
    elif r["event"] == "push" and r["headBranch"] == "release/1.0.0" and r["headSha"] != latest_rel:
        print("CANCEL superseded release push:", rid, r["workflowName"], r["headSha"][:10])
        subprocess.run(["gh", "run", "cancel", str(rid), "-R", "ormastes/simple"])
PY
```

---

## 5. Non-CI Remaining Work (Complete Inventory)

### 5.1 SimpleOS Forward-Port Queue (`ormastes/simple-os` -> `ormastes/simple`)
- Check for any PRs newer than `#343` (`55d93876`):
  ```sh
  git -C /path/to/simple-os fetch origin main
  git -C /path/to/simple-os log --oneline 55d93876..origin/main
  ```
- Already ported / reconciled: `#265` (PR `#21230`), `#270` (PR `#21188`), `#276`, `#282`, `#340` (PR `#21189`), `#341` (PR `#21193`).
- Deferred (blocked on deferred commit `564aed44`): `#227`, `#251`, **`#342`** (`5aaacf44`), **`#343`** (`55d93876` — `compositor/engine2d_wm_frame_executor.spl` requires `564aed44`, `f0822151`, and `183fdecf`).

### 5.2 Bug & TODO Database (`doc/08_tracking/bug/db/*.sdn`, `4,634` shards)
Live counts at `9e0535ab9d1` (before this docs PR):
- `closed`: **3,209**
- `open`: **698** (`P0`: **0**, `P1`: **182**, `P2`: **322**, `P3`: **193**, `P4`: **1**)
- `verification_pending`: **616**
- `fixed`: **63**, `blocked`: **25**, `in_progress`: **17**, other states: **6**

**Appendix A Essential Bugs** (`essential_compiler_sdk_bug_todo_closure_carbon_plan_2026-12-26.md`, 83 IDs at `44dd5d172e3`): `17` `closed`, `3` `fixed`, `34` `verification_pending`, `7` `in_progress`, `1` `fixing`, **`21` `open`** (down from 83 open; all 21 remaining open P1s are gated on policy/cross-runtime/ADR-005/Stage-2/corpus blockers).

#### Remaining Open P0 Bugs (0)
No open P0 bugs remain. `seed_llvm_imported_return_type_lost_2026-12-25` moved to `verification_pending` (`w1-seed-llvm-p0`), and `ownership_flow_transfer_refinement_verification_2026-11-07` moved to `blocked` on Lean 4.30 (PR `#21209`).

#### Notable Blocked / External-Owner Bugs (Do NOT force-fix on `ormastes/simple`)
- `windows_p4_scv_admission_compiler_import_rss_2026_11_30` (P2) — honest receipt landed in `#21119`; `REQ-SCV-ADMITTED-MEMO-006` intentionally preserves scoped reclamation; closure-RSS half duplicates `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13` (already `verification_pending`).
- `freebsd_qemu_check_windows_host_prereq_2026-12-24` (P3) — host-blocked on missing `rsync` on Windows + no offline admitted FreeBSD qcow2 media.
- `dashboard_cli_refuses_fourteen_documented_subcommands_2026-12-24` — blocked on owner decision (dashboard migrated to `ormastes/simple-ide`).
- `caret_gateway_question_mark_passes_parser_error_2026-12-25` — frozen `phase1_frozen` owner (`ormastes/simple-caret-suite`).

#### Live Bug DB Audit Script (Works on Any Host)
```sh
python3 - <<'PY'
import csv, collections, subprocess

files = [f for f in subprocess.check_output(
    ["git", "ls-tree", "-r", "--name-only", "origin/release/1.0.0", "doc/08_tracking/bug/db/"],
    text=True).splitlines() if f.endswith(".sdn")]
p = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
out, _ = p.communicate("".join(f"origin/release/1.0.0:{f}\n" for f in files).encode())
st_cnt, sev_cnt, idx = collections.Counter(), collections.Counter(), 0
for f in files:
    nl = out.index(b"\n", idx)
    size = int(out[idx:nl].split()[2])
    body = out[nl+1:nl+1+size].decode("utf-8", "replace")
    idx = nl + 1 + size + 1
    lines = [ln for ln in body.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    for i, ln in enumerate(lines):
        if "|" in ln and "status" in ln and "id" in ln and i + 1 < len(lines):
            cols = [c.strip() for c in ln.split("|")[1].split(",")]
            row = next(csv.reader([lines[i+1].strip()], skipinitialspace=True))
            d = dict(zip(cols, row))
            st_cnt[d.get("status", "unknown")] += 1
            if d.get("status") == "open":
                sev_cnt[d.get("severity", "?")] += 1
            break
print("STATUS:", st_cnt.most_common())
print("OPEN_BY_SEV:", sorted(sev_cnt.items()))
PY
```

### 5.3 Closing `verification_pending` Shards After CI/Stage 4 Rebuilds
1. Run the shard's reproducer + prevention specs against the rebuilt Stage 4 / CI artifact.
2. Confirm both reproducer and prevention specs exist on disk (enforced by `check-bug-close-evidence.shs`).
3. Transition `status` from `verification_pending` -> `closed`, record the verified receipt commit/run ID, run `sh scripts/check/reseal-sdn-crc32.shs <shard.sdn>`, remove any stale `.csm`, and land in batches.

---

## 6. Pending Owner Decisions (Do NOT Act Without Explicit Approval)

| # | Decision Item | Status / Constraint |
| --- | --- | --- |
| 1 | `typed_queue_memory_bytes` per typed-queue task | Needs numeric budget decision |
| 2 | Phase-ladder `publish=true` OR patching protected `scripts/bootstrap/phase-ladder-resume.shs` to honor `inputs.commit` | Protected script + release publish gate |
| 3 | Protected `scripts/bootstrap/resolve-bootstrap-compiler.shs` | Protected P3/P4 bootstrap script |
| 4 | Draft PRs `#20690`, `#20880`, `#20884` | Leave untouched |
| 5 | `dashboard_cli_refuses_fourteen_documented_subcommands_2026-12-24` | Repair compatibility copy here vs remove (`ormastes/simple-ide` owns dashboard) |
| 6 | `config/bootstrap/windows-msvc.sdn` deadlock | Owner bootstrap-config decision |
| 7 | Forward-port CI fixes (`#21107`, baseline cleanup) from `release/1.0.0` to `main` | Branch policy decision |
| 8 | `git gc` / repack on primary repo | Repo maintenance decision |
| 9 | WSL `ubuntu-p2` rootfs `emergency_ro` fsck (`TODO 986`) | Note: `/tmp` is read-only on old Windows host; workaround is `TMPDIR=/dev/shm/...` |
| 10 | Windows `TODO 1579` (OD-4) | Needs owner disposition |

---

## 7. Recommended First-Hour Checklist on the New Host

1. Clone repos, configure `gh` auth, unset `GITHUB_TOKEN`/`GH_TOKEN`, set `MUST_CHECK_PUSH_BUDGET_S=3600`, deploy native `simple` via `sh scripts/release/deploy-gh-rc-local.shs`.
2. Check Section 3 / open PRs (`1` unrelated open PR `#21289` at sync time).
3. Check `platform-wide-tools-rc.yml` run `51886239397` -> execute Section 4.1 to ship `sdk-1.0.0-rc.2`.
4. Check `phase-ladder.yml` run `51900718570` -> follow up on Phase 3-4 / owner decisions.
5. Check `ormastes/simple-os` `main` past `55d93876` for `#344+`.
6. **0 open P0 bugs remain**; the remaining `21` open Appendix A P1s from `essential_compiler_sdk_bug_todo_closure_carbon_plan_2026-12-26.md` are gated on policy/cross-runtime/ADR-005/Stage-2/corpus blockers, and close the `verification_pending` shards once Stage 4 / seed rebuilds complete.
