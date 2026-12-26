# Carbon Parallel Bootstrap & Bug-Fix Execution Plan on `release/1.0.0` (Linux `x86_64`)

**Created:** 2026-12-25  
**Last Updated:** 2026-12-26 (at `a8176593e3`, PR `#21084`)  
**Target Branch:** `release/1.0.0` (campaign start `b3722b5299`, PR `#20726`)  
**Host Environment:** Linux `x86_64`, 32 CPUs, 183 GiB RAM, Clang/LLD 23.1.9, Rust 1.100.0-nightly  
**Bootstrap Producer:** Pure-Simple `rc-1.0.0-rc.85` (`simple-runtime`, `source_revision=03cbe1003403ce6e593daaace6904a69b4501503`) + freshly compiled `release/1.0.0` `libsimple_runtime.a` (`lto=off`, `runtime-symbol-table`) + freshly compiled `release/1.0.0` Rust seed (`simple-driver --features llvm`)

### Campaign Progress Snapshot (2026-12-26)

| Metric | Value | Notes |
|--------|-------|-------|
| **Carbon Linux `x86_64` Lane PRs Merged** | **70 PRs** (`#20726`..`#21084`) | Part of 120 `work/rel100-*` PRs / 357 total `release/1.0.0` PRs merged since `b3722b5299` |
| **Bugs Closed by Carbon Linux Lanes** | **168 bugs** | All closed with distinct passing `reproducer=` and `prevention=` `*_spec.spl` evidence |
| **Compiler / Security Fixes in `verification_pending`** | **26 bugs** (1 P0, 18 P1, 4 P2, 3 P3) | Landed in source on `release/1.0.0`; queued for immediate post-P3b/P4 binary verification |
| **Remaining Open P0s (`doc/08_tracking/bug/db/`)** | **1 open + 2 `verification_pending`** | `seed_llvm_imported_return_type_lost_2026-12-25` (open), `native_parameter_struct_fields_all_read_at_offset_zero_2026-12-24` (`verification_pending`), `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` (`verification_pending`) |
| **Live Bootstrap Status (`wt-rel100-bootstrap`)** | **P3a `1584 / 1819` modules (`87.1%+`)** | Single-MIR-worker crash-proof bridge running cleanly (`0` failed, `114.3 GiB` resident, `72.5 GiB` headroom) |

---

## Live Bootstrap Strategy & Chained `P3a -> P3b -> P4a -> P4b + Stage 5` Execution Graph

### Why P3a Uses a Single-MIR-Worker Shard Bridge

An overnight multi-shard P3a attempt exhausted host RAM under parallel MIR shard workers because each concurrent MIR shard pays `mir_setup` memory independently. To eliminate OOM risk while preserving warm frontend/HIR cache reuse, P3a runs as a **crash-proof 1-MIR-worker shard bridge** (`SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=140000000`, `SIMPLE_MIR_SHARD_WORKER_KB=80000000`, `SIMPLE_MIR_SHARD_COUNT=1`):

- Forces strictly **1 MIR worker** (paying `mir_setup` once: ~95–114 GiB peak resident, >70 GiB RAM headroom on the 183 GiB host).
- Keeps **12-way `llc` codegen parallelism** in `native_compile` (`--threads=12`).
- Uses `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1 --compile-mode=shard` **solely as the one-time P3a bridge** from `rc.85`; once `phase3-a/simple` links, all subsequent stages (`P3b`, `P4a`, `P4b`, Stage 5) run in **default `--compile-mode=file`** (`file -> obj`).

### Chained Automated Pipeline (`wt-rel100-bootstrap`)

```text
[STEP 1: P3a Bridge — LIVE at 1584+/1819 modules (87.1%+), 0 failed]
  SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1
  SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=140000000
  SIMPLE_MIR_SHARD_WORKER_KB=80000000
  SIMPLE_MIR_SHARD_COUNT=1
  sh scripts/bootstrap/build-phase3-phase4.shs \
    --phase=p3a --compile-mode=shard \
    --p2-bin=.../build/rc85-spk/bin/simple-runtime \
    --runtime-path=.../build/seed-runtime \
    --source-root=/home/yoon/dev/wt-rel100-bootstrap \
    --build-root=.../build/phased-selfhost --threads=12 --non-interactive
      │  outputs: build/phased-selfhost/phase3-a/simple + sha256
      ▼
[STEP 2: Auto Fast-Forward + P3b in DEFAULT --compile-mode=file]
  git fetch origin release/1.0.0 && git reset --hard origin/release/1.0.0
  (activates c93cd5c2c6 "scoped unit MIR ledger rows by row path" + all 70+ landed PRs)
  SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=100000000
  sh scripts/bootstrap/build-phase3-phase4.shs \
    --phase=p3b --p3a-bin=.../phase3-a/simple \
    --runtime-path=.../build/seed-runtime \
    --source-root=/home/yoon/dev/wt-rel100-bootstrap \
    --build-root=.../build/phased-selfhost --threads=12 --non-interactive
      │  outputs: build/phased-selfhost/phase3-b/simple + sha256
      ▼
[STEP 3: P4a -> P4b + Stage 5 Essentials in DEFAULT --compile-mode=file]
  SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=100000000
  sh scripts/bootstrap/build-phase3-phase4.shs \
    --phase=p4 --p3b-bin=.../phase3-b/simple \
    --runtime-path=.../build/seed-runtime \
    --source-root=/home/yoon/dev/wt-rel100-bootstrap \
    --build-root=.../build/phased-selfhost --threads=12 --non-interactive
      │  P4a: debug + XRay + dynlibs + Stage 4 sanity
      │  P4b: release + dynlibs + Stage 5 essentials (build/phased-selfhost/phase4/{bin,essentials}/)
      ▼
[STEP 4: Slim-Core Acceptance & Post-P4 Verification Sweep]
  sh scripts/check/check-slim-core-acceptance.shs
  -> Run Post-P4 Verification & Closure Sweep Checklist below
```

---

## Parallel Bug & TODO Execution Waves

Each lane operates in a dedicated disposable git worktree branched from `origin/release/1.0.0` with non-overlapping file ownership and zero heavy parallel builds while `wt-rel100-bootstrap` occupies host RAM.

| Wave / Lane | Status | Landed PRs | Scope & Key Outcomes |
|-------------|--------|------------|----------------------|
| **Lane B** (`wt-rel100-bootstrap`) | **LIVE (P3a 87.1%+)** | `#20762` (P3a unblock) | Chained `P3a (1-MIR-worker bridge) -> auto reset to origin/release/1.0.0 -> P3b (file mode) -> P4a -> P4b + Stage 5 + check-slim-core-acceptance.shs`. |
| **Wave 1 — Carbon Gate, SDK & Easy P3/P4** (`S1`, `S2`, `E1`–`E7`) | **DONE** | `#20726`, `#20728`, `#20731`, `#20733`, `#20735`, `#20743`, `#20752`, `#20765`, `#20772`, `#20792`, `#20805`, `#20830`, `#21079` | Closed all 4 Carbon version-gate bugs, symlink-safe library POSIX launchers, SDK `rc.2` follow-up tracking, C-backend symbol sanitization, flat-pool text slot validation, test-runner/stable-mode guards, `ld.lld` alias + Stage 2 triage. |
| **Wave 2 — Compiler HIR / MIR / Backend Core** (`C1`–`C15`, `F1`–`F5`) | **DONE** | `#20729`, `#20739`, `#20745`, `#20746`, `#20748`, `#20754`, `#20755`, `#20757`, `#20767`, `#20769`, `#20771`, `#20776`, `#20784`, `#20794`, `#20806`, `#20819`, `#20821`, `#20826`, `#20832`, `#20834`, `#20941`, `#20947`, `#20957` | Fixed `if-val` seed parity, `.?` match-arm lowering, unknown named ctor args (`E_CTOR_UNKNOWN_FIELD`), Cranelift bool/f32 widths, generic class/enum ABI & `Slot<T>` coalesce, AOP `after_error` weaving, `@cfg` multiline comments/combinators, `u64` compound ops, COFF weak extern check, HIR interpreter `[u64]`/dict/trait/float bugs. |
| **Wave 3 — Stdlib, Runtime, MCP & Security** (`L1`–`L14`, `M1`, `R2CT`, `R3C`) | **DONE** | `#20737`, `#20741`, `#20749`, `#20758`, `#20782`, `#20938`, `#20948`, `#20968`, `#20980`, `#20981`, `#20996`, `#21013`, `#21026`, `#21031`, `#21033`, `#21050`, `#21061` | Fixed base64/HTTP2/TLS alerts/constant-time secret comparisons (`R2CT`), 5 `R3C` seed regression specs, PureDatabase WAL recovery, FTP download caps & in-place password wiping, FAT32 cluster/dir handle safety, `SecretBytes` credential store, `Array.remove` bounds, SHB v4 signatures, MCP query handler imports. |
| **Wave 4 — Compiler P2/P3 Deep Sweep** (`C16`–`C28`, hygiene/reseal) | **DONE** | `#20984`, `#20989`, `#20991`, `#21002`, `#21018`, `#21024`, `#21040`, `#21049`, `#21051`, `#21057`, `#21066`, `#21069`, `#21073`, `#21075`, `#21080`, `#21084` | Fixed selected-export sibling cycles, `@cfg` inside triple-quoted text, `if-val`/COFF/depgraph, top-level `loop`/`with` & `SPL-PAT-001`, wildcard match on builtin reads & `W-MATCH-OPT-NO-EMPTY`, `u64` pow `>= 2^63`, optional ctor arg rejection, generic enum/lambda float return inference, unmatched AOP warnings, `f32` UFCS/narrowing, AOP denial ownership release & FAT32 dir cache (`#21084`, Lane C28). |
| **Active — Lane C29** (`wt-rel100-lane-c29`) | **IN PROGRESS** | — | Repair 4 open P2 red compiler specs on `release/1.0.0`: `spec_hir_import_registration_cov_fail_closed_red_on_release_2026-12-24`, `spec_representation_manifest_red_on_release_2026-12-24`, `spec_representation_manifest_pipeline_red_on_release_2026-12-24`, `spec_resolve_import_symbols_red_on_release_2026-12-24`. |
| **Active — Lane T1** (`wt-rel100-lane-t1`) | **IN PROGRESS** | — | Spec summary / TODO triage and cleanup lane on `release/1.0.0`. |
| **Active — Lane PLAN** (`wt-rel100-lane-plan`) | **IN PROGRESS** | This PR | Pure documentation & tracking sync of this Carbon plan to `release/1.0.0` state (zero builds). |
| **Queued — Remaining P1/P2 & Open TODO Targets** | **QUEUED (post-P4 / parallel light lanes)** | — | Remaining open P1s (`lambda_parameter_loses_against_function_imported_by_caller_2026-12-24`, `ftp_client_step_blocks_in_connect_and_lookup_2026-12-24`, `named_arg_function_value_warning_gaps_2026-12-24`), open P2 compiler/stdlib rows (`hir_accessor_guard_stops_in_optional_place_2026-12-24`, etc.), and open TODOs `todo:725`, `todo:1216`, `todo:782`, `todo:1293`, `todo:1294`, `todo:1299`. |

---

## Post-P4 Verification & Closure Sweep Checklist

Once `wt-rel100-bootstrap` finishes `P3b -> P4a -> P4b + Stage 5` and `sh scripts/check/check-slim-core-acceptance.shs` passes, run this ordered verification & closure sweep using the freshly built `phase3-b/simple` / `phase4/bin/simple` binaries and the rebuilt `release/1.0.0` Rust seed:

### 1. Remaining P0 & Stage 4 Bootstrap Gate Bugs
- [ ] **`native_parameter_struct_fields_all_read_at_offset_zero_2026-12-24`** (P0, `verification_pending`, `#20991`): Verify with rebuilt P3b/P4 native compiler that struct parameter fields load at true offsets (`std.common.sdn.parser.parse` accepts lists `[1]`, `[1, 2]` and inline maps) and close.
- [ ] **`seed_llvm_imported_return_type_lost_2026-12-25`** (P0, `open`): Verify with rebuilt `release/1.0.0` Rust seed (`--features llvm`) that imported `f64`/`f32`/`u64` return types and unsigned division/comparison compute accurately and close.
- [ ] **`stage4_debug_cli_native_build_objectless_module_name_segv_2026-12-22`** (P1, `in_progress`): Confirm P4a debug CLI `native-build` completes without exit 139 on objectless modules (`lib.common.render_scene.engine_types`) and close.
- [ ] **`isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12`** (P0, `verification_pending`): Re-verify repeated multi-order runs under rebuilt P4 runtime and close if green.

### 2. Compiler, Native Codegen & Backend `verification_pending` Queue (23 Bugs)
Re-run reproducer + prevention specs on the fresh P3b/P4 self-hosted compiler and close each verified row:
- [ ] `ctor_misspelt_argument_name_dropped_in_silence_2026-12-24` (P1, `#20729`)
- [ ] `dotq_match_arm_value_compiled_reads_true_2026-12-24` (P1, `#20739`)
- [ ] `span_intern_path_freed_with_transient_scope_2026-12-24` (P1, `#20769` / `#20991`)
- [ ] `native_array_repeat_shares_one_value_2026-12-23` (P1, `#20784` / `#20991`)
- [ ] `native_generic_field_text_default_prints_address_2026-12-24` (P1, `#20784`)
- [ ] `selfhosted_u64_divide_and_order_signed_2026-12-23` (P1, `#20794`)
- [ ] `coff_weak_external_judged_by_nm_size_refuses_windows_link_2026-12-25` (P1, `#20826` / `#20991` — verify with Windows COFF link receipt)
- [ ] `native_captured_record_field_reads_first_field_2026-12-24` (P1, `#20991`)
- [ ] `native_generic_call_in_branch_arm_stays_tagged_2026-12-23` (P1, `#20991`)
- [ ] `native_generic_filter_predicate_over_i64_gives_empty_list_2026-12-24` (P1, `#20991`)
- [ ] `native_generic_optional_coalesce_returns_eightfold_2026-12-23` (P1, `#20991`)
- [ ] `native_loop_over_any_list_concat_decodes_integers_2026-12-25` (P1, `#20991`)
- [ ] `native_negative_index_stops_2026-12-24` (P1, `#20991`)
- [ ] `native_optional_list_copy_breaks_search_and_equality_2026-12-23` (P1, `#20991`)
- [ ] `native_return_in_inlined_callback_leaves_caller_2026-12-24` (P1, `#20991`)
- [ ] `reassigned_lambda_variable_calls_first_lambda_native_2026-12-24` (P1, `#20991`)
- [ ] `selfhosted_lambda_reading_module_value_segfaults_2026-12-23` (P1, `#20991`)
- [ ] `untyped_lambda_lifted_with_i64_signature_native_2026-12-24` (P1, `#20991`)
- [ ] `cranelift_f32_value_demoted_again_verifier_error_2026-12-25` (P2, `#20745`)
- [ ] `sort_by_key_function_not_refused_2026-12-25` (P2, `#20947`)
- [ ] `match_on_builtin_read_stops_on_empty_list_2026-12-26` (P3, `#21049`)
- [ ] `untyped_param_callback_needs_single_statement_body_2026-12-24` (P3, `#21049`)
- [ ] `selfhosted_run_u64_pow_large_exponent_refused_2026-12-23` (P3, `#21057`)

### 3. Security Native Wipe & Rust Seed Preprocessor Gates
- [ ] **`test/01_unit/lib/crypto/native/secret_memory.shs`** (rebuilt P4 native compiler): Verify secret buffer wiping in compiled memory and close:
  - `credential_store_key_list_never_wiped_2026-12-24` (P1, `verification_pending`)
  - `credential_password_returned_as_unwipeable_text_2026-12-24` (P2, `verification_pending`, `#21061`)
- [ ] **`cargo test -p simple-parser cond_compile`** (run once host RAM is free post-P4): Record `crit_seed_cond_compile` passing receipt and close:
  - `cfg_line_inside_multi_line_text_is_taken_as_attribute_2026-12-26` (P2, `verification_pending`, `#20984`)

### 4. Open HIR / Warning Follow-Up Verification Targets
- [ ] **`named_arg_function_value_warning_gaps_2026-12-24`** (P1, `open`): Verify `W-NAMED-ARG-FUNCTION-VALUE` covers module-level lambdas and function values held in struct fields on rebuilt P3b/P4 compiler; fix any residual gap and close.
- [ ] **`hir_accessor_guard_stops_in_optional_place_2026-12-24`** (P2, `open`): Verify `pop`/`first`/`last` in untested bindings passed to optional places (`test/fixtures/compiler/array_accessor_absent/named_places.spl`) under rebuilt P3b/P4 compiler and close.

### 5. Post-Bootstrap Open TODO Execution Queue
- [ ] **`todo:725`** (P1, `compiler`): Rebuild and admit self-hosted `release/1.0.0` compiler artifacts on native Linux and Windows including merged performance fixes; run compiler, library, MCP, and LSP smoke checks.
- [ ] **`todo:1216`** (P1, `bootstrap`): Run `library_unit_partition_sources_v1_spec.spl` end-to-end and `scripts/check/check-library-activation-memory.shs` on the deployed P4 build; capture capped whole-build memory and exit verdict.
- [ ] **`todo:782`** (P1, `package`): Implement bounded safe extraction (`release-extraction`) for the acquired archive envelope (`doc/08_tracking/todo/package_registry_remaining_acceptance_2026-12-02.md:137`).
- [ ] **`todo:1293`** (P2, `compiler`): Record the successful Stage 3 self-build and complete ADR-005 raw-string migration batches before enabling character literals by default in both lexers.
- [ ] **`todo:1294`** (P2, `test_runner`): Run `scripts/check/check-test-runner-cover-admission.shs` on the source-matched P4 CLI and verify mixed, clean, rejected, and failing selections in stable and unstable modes.
- [ ] **`todo:1299`** (P3, `compiler`): Complete the declaration-side arity census by tracing remaining wiped symbols to original implementations and adding invocation checks.

---

## Carbon Verification & Landing Gates (Mandatory Per PR)

1. `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0` (bump & reseal `config/build/carbon_lib_packs.sdn` when any public pack surface changes).
2. `sh scripts/audit/direct-env-runtime-guard.shs --staged` and `sh scripts/audit/compiler-sync-io-audit.shs --check`.
3. `sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD`.
4. `sh scripts/check/check-nil-outside-unsafe-added.shs --changed origin/release/1.0.0..HEAD`.
5. `sh scripts/check/check-sdn-crc32-sealed.shs` (strictly one `.xxh3_*.csm` per `.sdn` after `reseal-sdn-crc32.shs`).
6. `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD` (distinct passing `reproducer=` and `prevention=` `*_spec.spl` files for every closed bug) and `sh scripts/check/check-bug-status-consistency.shs`.
7. `test "$(find doc/06_spec -name '*_spec.spl' | wc -l)" -eq 0`.
8. Exact-head diff review (`gh pr diff <n>`, zero P0/P1 findings), `gh pr review <n> --comment`, and `env -u GITHUB_TOKEN -u GH_TOKEN gh pr merge <n> --admin --merge --match-head-commit <sha>` onto `release/1.0.0`, followed by remote branch and scratch worktree cleanup.
