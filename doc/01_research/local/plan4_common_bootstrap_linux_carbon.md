# Local Research — Plan 4: Common Bootstrap on Linux (`release/1.0.0`)

**Date:** 2026-12-11 (KST)
**Pinned Snapshot:** `release/1.0.0` @ `7dfdc5d890bcc08165a690383caa75f53a71683d` (PR `#15981`, 2026-12-11 10:15 KST)
**Synchronized Live Base:** `origin/release/1.0.0` @ `f53641eedff` (PR `#15986`, 2026-12-11)
**Worktree:** `/home/yoon/dev/simple-plan4-bootstrap-20261211` (branch `work/plan4-common-bootstrap-linux-carbon-20261211`)

---

## 1. Synchronized GitHub `release/1.0.0` Delta (`7dfdc5d890..f53641eedff`) & In-Flight PRs

Between the pinned Plan 4 snapshot (`7dfdc5d890bcc08165a690383caa75f53a71683d`, PR `#15981`) and live `origin/release/1.0.0` (`f53641eedff`), three PRs merged on `release/1.0.0`:
- **PR `#15983`** (`bdc6721f17f`): Pure-Simple parser `[T]` warning dedupe keyed on per-file position (`ParserState.par_warnings_file_start`, `FLAT_POOL_CODEC_VERSION` bumped to v20), adding follow-up bug shards (`bracket_generic_warning_dedupe_keyed_on_message_text_2026-12-11` fixed, `parser_deprecation_warnings_only_printed_under_frontend_trace_2026-12-11`, `pure_parser_comparison_chain_index_confirmed_as_generic_call_2026-12-11`).
- **PR `#15985`** (`b68f6670075`): Pure-Simple runtime, startup & bootstrap M2–M5 parallel cutover (`simple_common` bumped `1.23.0 -> 1.24.0`, `compiler_codegen` bumped `1.13.0 -> 1.14.0`, `scripts/bootstrap/authority-check-shs.shs`, `v2-pure-simple` ABI cutover receipts).
- **PR `#15986`** (`f53641eedff`): Moved `app.interpreter` off vendored tree-sitter snapshot onto `std.common.parser`.

Immediately prior baseline PRs already on `7dfdc5d890` that directly affect Plan 4 rows:
- **PR `#15980`** (`3858b04961b`): M0 census, M1 pilots 1–3 (`core_array_pure_v1.spl`, 17/17 `start.spl`, genuine `shs` 0.2 `phase1-shs-entry.shs`, SOSIX `process_session_posix_exec_v1.spl`), M3 `read_only_file_view` dual-run.
- **PR `#15976`** (`0ccb1b24a6c`) & **PR `#15968`** (`a6c5d43a90e`): 53 `std` library-unit manifests + strict closure-row binding on cached unit directories.
- **PR `#15971` / `#15966`**: Fixed seed `fn`-value array-literal E1003 on argument passing and filed the 4 remaining `seed_*_2026-12-10` P2 bugs in Plan 4.
- **PR `#15969` / `#15972`**: P4b diagnostic verification, RC74 probe, and worker `exit=139` vs SIGSEGV observation wording.
- **PR `#15961` / `#15962`**: Pure-Simple runtime, startup & bootstrap Carbon Plan & Design baseline.
- **PR `#15953` / `#15959`**: `TODO 957` `compiler-sync-io-audit.shs` 10-layer ratchet remediation (`compiler-sync-io-audit.shs --check` PASS, runtime-held portions explicit).
- **PR `#15941`**: `@extern` per-module alias binding (`TODO 1138`/`1141`).

### Open In-Flight `release/1.0.0` PR Overlaps (Observed at `2026-12-11 11:05 KST`)

| Open PR | Branch | Plan 4 Overlap | Coordination Requirement |
|---|---|---|---|
| **#15984** | `work/mir-typed-array-concat-20261211` | Rust seed HIR/MIR typed-array concat | Rebase/avoid conflicts in `src/compiler_rust/compiler/src/hir/lower/`. |
| **#15982** | `work/closure-untyped-1124-20261211` | `TODO 1121` (unannotated lambda JIT boxing) + 4 `seed_*_2026-12-10` bugs (`calls.rs`/`stmt_lowering.rs`) | Directly fixes `todo 1124`/`1140` and narrows `1121`; check merge status before editing `calls.rs`/`stmt_lowering.rs`. |
| **#15979** | `work/release-gates-red-20261211` | Required fast-gates portability (`check-runtime-mem-trace-append.shs`) | Affects Linux CI required gates. |
| **#15974** | `work/seed-link-no-external-sqlite-20261211` | `stage4_link_undefined_peer_symbols_2026-07-28`, `stage4_full_cli_unlinkable_579_unresolved_runtime_symbols_2026-09-01` | Drops external `-lsqlite3` from Linux `native_all` links in Rust seed and `native_all_support.spl`. |
| **#15973** | `work/lib-split-r2-integ-20261211` | `lib-split` Stage 1 round 2 (`174 -> 145` back-edges) | Keep `unit_map.txt` and `compiler_app_unit_map.txt` intact. |

---

## 2. Live 7-Phase Bootstrap CLI Inspection (`scripts/bootstrap/bootstrap.shs`)

Inspected `scripts/bootstrap/bootstrap.shs` and ran both `--dry-run` and `--path-check` on Linux `x86_64`:

```text
sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --dry-run
PHASE_PLAN|phase=1|product=all|--backend=llvm
PHASE_PLAN|phase=2|product=all|--backend=llvm
PHASE_PLAN|phase=3|product=all|--backend=llvm
PHASE_PLAN|phase=4|product=all|--backend=llvm --build-mode=file
PHASE_PLAN|phase=5|product=all|--backend=llvm
PHASE_PLAN|phase=6|product=all|--backend=llvm
PHASE_PLAN|phase=7|product=all|--backend=llvm
```

`sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --path-check` emitted `PATH_SUMMARY|script=bootstrap.shs|platform=linux|cpu=x86_64|target=x86_64-unknown-linux-gnu|product=all|actions=54|status=PASS` across all 7 phases (`phase1.shs`..`phase7.shs`).

### Critical Live Code Discovery on `phase7.shs` (`TODO 804`)

Contrary to the stale `2026-12-08` note in `todo_db.sdn` row `804` and `.claude/rules/bootstrap.md` ("currently always exits 75 with `SKIP: pure-Simple linker not implemented`"), reading `scripts/bootstrap/phase7.shs` directly reveals that `phase7.shs` already implements:
- CoW cache seeding (`seed_cache_cow`),
- `SIMPLE_LINKER=internal` native builds of `simple`, `simple-debug`, all 9 Stage-5 tools (`simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`, `simple_provider`, `simple_build_progress`, `simple_dynsmf_status`, `simple_lint`, `simple_smf_run`), and
- Second-generation smoke link & execution of `test/04_smoke/bootstrap_hello_world.spl` (asserting `stdout == "hello"`), exiting `75` (`SKIP`) only when `p4_bin` is not built or the host OS is unsupported.
Therefore, `TODO 804` requires executing `phase7.shs` against an admitted Phase-4 `simple` binary and closing any remaining internal-linker defect surfaced by that run.

### Protected Bootstrap Script Guard

`scripts/bootstrap/phase3.shs`, `phase4.shs`, `phase5.shs`, `build-phase3-phase4.shs` (`.sh`/`.bat`), `stage3-native-host-link-policy.{sdn,shs}`, and `bootstrap-from-scratch.sh` are hash-sealed in `config/check/bootstrap_protected_scripts.sdn` and checked by `scripts/check/fast-verify-bootstrap-scripts.shs` and `scripts/check/check-protected-bootstrap-user-permission.shs`. Plan 4 execution must not modify protected bootstrap scripts without explicit user permission (`allow-protected-bootstrap-change`).

---

## 3. Live Carbon 16-Pack & Closure Ceiling Baseline (`config/build/carbon_lib_packs.sdn`)

Observed at `f53641eedff`:
- **Wave 0:** `simple_common` `1.24.0` (`abi_minor: 24`)
- **Wave 1:** `simple_nogc_sync_immut` `1.0.0`, `simple_nogc_async_immut` `1.0.0`, `simple_nogc_noalloc` `1.1.0`, `simple_gc_sync_immut` `1.0.0`, `simple_gc_async_immut` `1.0.0`
- **Wave 2:** `simple_nogc_async_mut` `1.18.0`, `simple_gc_sync_mut` `1.4.0`, `simple_gc_async_mut` `1.13.0`
- **Wave 3:** `simple_nogc_sync_mut` `1.32.3`
- **Wave 4:** `compiler_front` `1.12.2`
- **Wave 5:** `compiler_hir` `1.13.2`
- **Wave 6:** `compiler_mir` `1.9.2`
- **Wave 7:** `compiler_codegen` `1.14.0`, `compiler_interp` `1.3.0`
- **Wave 8:** `compiler_driver` `1.26.2`
- **Slim-Core Closure Ceilings (`test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`):** `CLI_MAIN_CLOSURE_CEILING = 1669`, `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`.

---

## 4. Audit of the 76 Plan 4 Open Records (`26` TODOs + `50` Bugs)

Cross-checking `doc/08_tracking/todo/todo_db.sdn`, `doc/08_tracking/bug/db/*.sdn`, and companion `doc/08_tracking/bug/*.md` files yields five distinct engineering cohorts:

1. **Tracker vs Companion `.md` Desync / Blocked / Cross-Host Tails (`11` Bugs):**
   - `2` DB `open` rows already `Closed/SUPERSEDED` or `STALE` in `.md`: `bootstrap_diagnostic_multifile_check_startup_blocker_2026-08-02`, `docker_cross_language_profile_native_link_2026-06-08`.
   - `6` DB `open` rows explicitly marked `BLOCKED` in `.md` (awaiting Stage-2/3/4 admission or retained ABI proof): `interp_private_names_selfhost_check_2026-11-09`, `retained_manual_system_link_old_seed_abi_2026_10_25`, `stage3_driver_hir_lowering_spins_after_parse_fix_2026-09-21`, `stage3_no_gc_parse_hir_retention_2026-08-25`, `stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05`, `vhdl_manifest_selfhosted_test_runtime_misrouted_2026-08-12`.
   - `3` hardware/target/UI tails requiring platform-owner hardware or runtime admission: `gui_web_2d_vulkan_renderdoc_blockers_2026-06-23`, `tiny_ui_web_wm_integration_blockers_2026-08-14`, `starfive_dtb_policy_rv64_object_link_2026-08-20`.
2. **Phase-1 Rust Seed (`src/compiler_rust/**`) & C Runtime Twin Cohort (`8` rows):**
   - `seed_array_literal_lambda_into_typed_fn_local_false_e1003_2026-12-10`, `seed_bound_closure_direct_call_not_checked_2026-12-10`, `seed_closure_alias_escapes_fn_signature_binding_2026-12-10`, `seed_named_fn_array_literal_result_false_e1003_2026-12-10`, `jit_error_paths_followups_2026-12-03`, `TODO 1121`, `TODO 1134`, `TODO 1141`.
3. **Pure-Simple Parser, Borrow, MIR `@extern` & `std.platform` Direct Source Fixes (`10+` actionable rows):**
   - `TODO 1142` (`verified_cas_store.spl` & `borrow_check/mod.spl` short-borrow escape on copied `Result<[u8], text>`), `parser_parity_if_expression_else_indent_2026-11-15` (`parser_stmts.spl:2746`), `TODO 1138` (`module_lowering.spl:2503` & `provider_metadata.spl:383`), `platform_module_shadowing_and_unknown_import_segv_2026-09-01` (`platform.spl` vs `platform/__init__.spl`), `string_char_code_at_o_index_fallback_on_non_ascii_text_2026-08-28` (`runtime_native.c` + Rust runtime cursor), `TODO 324` (`require-self-hosted.shs`), `specs_assert_against_nonexistent_product_paths_2026-08-10`.
4. **Stage-2 / Stage-3 Compiler & Memory/Throughput Cohort (`17` rows):**
   - `TODO 1129` (Stage-2 HIR aggregate targets `sdn.spl`, `primary_attach_v1.spl`, `driver_public_compile_backends.spl`), `TODO 881` (`compiler_cli_build` 30 GiB worker estimate vs 12 GiB measured RSS), `TODO 437`, `TODO 439`, `TODO 440`, `TODO 923`, `char_literal_lexer_switch_staged_2026-11-03`, `text_len_codepoint_switch_2026-11-03`, plus Stage-3 HIR/MIR/RSS/SEGV bugs.
5. **Stage-4 / Stage-5 / Stage-7 Qualification & Tooling Cohort (`30` rows):**
   - `TODO 510` (P4 tiny-spec tree RSS), `TODO 804` (`phase7.shs` internal linker), `TODO 895`, `TODO 957`, `TODO 973`, `TODO 975`, `TODO 976..979`, `TODO 171`, `TODO 330`, `TODO 988`, `TODO 990`, Stage-4 symbol closure (`579` runtime symbols / peer symbols / receipt planner / CLI entry closure), and runtime-admission-blocked UI/perf/formal/SimpleOS rows.

---

## 5. Host Execution Environment Observed (Linux `x86_64`)

- Host: `Linux yoonnewxeon 7.0.0-44-generic x86_64`, `64` CPUs, `60 GiB` RAM, `/dev/sda2` `6.8G` free, `/tmp` `21G` free (`tmpfs`).
- Available binaries on host:
  - Admitted pure-Simple Stage-2 binary: `/home/yoon/dev/simple-completion-m0-build-attempt6/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple` (`Simple v1.0.0-rc.1`).
  - Warm Rust bootstrap seed: `/home/yoon/dev/simple-completion-m0-build-attempt6/rust-cargo-target-0b340674ff3a/x86_64-unknown-linux-gnu/bootstrap/simple`.
  - Concurrent workspace safety: `/home/yoon/dev/simple` has an active session on `work/spy-sanitizers-carbon-plan-20261211` and must remain untouched.
